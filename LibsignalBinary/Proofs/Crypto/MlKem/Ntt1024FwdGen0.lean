/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# Kyber-1024 Decaps General Forward NTT Setup & Layers `128..8` (`Ntt1024FwdGen0`)

Proves:
- `kyber_decaps_fwd_gen_setup_ok` (`neon::kyber_decapsulate` `+0x04bc..+0x05f0`) initializing the
  23 stack vector constants (`DecGenStackConsts`) and `[sp + 0x88]`
- `dec_fwd_gen_layers8_ok` (`neon::kyber_decapsulate` `+0x0720..+0x14c4`) transforming
  `poly32Bytes f` in-place at `uPtr` into `poly32Bytes (vecGenAfter8 f)`
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Reaches regsOwn MachineRegs SimdRegs ptsTo ptsToUninit
  sepConj_assoc sepConj_comm sepConj_left_comm bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (cst16_off2120Atom cst16_off2130Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (nttLayer8hVecPair)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom zetaAtom kyberDecapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  cst16_off2120_word128 cst16_off2130_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (poly32Bytes vecStage8h vecGenAfter8)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (polySlot8 slots16 reaches_with_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom ptsTo_poly32_slots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon (
  trunc16_bv64_ofNat pts16Prefix pts16Prefix_append pts16Prefix_eq_slots16 polySlot8_sp_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (sub_pc_adv_gen sub_pc_enter_gen)

/-! ## 1. Sub-Atoms `3200..3201`, Stack Constants & GPR Preservation -/

@[expose] def decFwdGenSetupAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 3200 (slice_atom_bytes% kyberDecapsNeonAtom 0x04bc 0x118)
theorem decFwdGenSetupAtom_len : decFwdGenSetupAtom.bytes.length = 0x118 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem decFwdGenSetupAtom_norel : decFwdGenSetupAtom.relocs = [] := rfl
theorem decFwdGenSetupAtom_align : Nat.max decFwdGenSetupAtom.align 4 % 4 = 0 := rfl

@[expose] def decFwdGenEntryAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 3201 (slice_atom_bytes% kyberDecapsNeonAtom 0x0720 0x18)
theorem decFwdGenEntryAtom_len : decFwdGenEntryAtom.bytes.length = 0x18 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem decFwdGenEntryAtom_norel : decFwdGenEntryAtom.relocs = [] := rfl
theorem decFwdGenEntryAtom_align : Nat.max decFwdGenEntryAtom.align 4 % 4 = 0 := rfl

private meta def evalG0Nat? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalG0Bv32? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalG0Nat? (ec.getArg! 0) == some 32 then evalG0Nat? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalG0Nat? (ec.getArg! 1)
  else none

private theorem g0_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private meta def mkG0Word32FromTreeProof (atomExpr treeConst treeOkConst : Lean.Expr)
    (nWords : Nat) (offExpr wExpr : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
  let optBv32 := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) bv32Ty
  let modExpr ← Lean.Meta.mkAppM ``HMod.hMod #[offExpr, Lean.mkNatLit 4]
  let hAlign ← Lean.Meta.mkExpectedTypeHint
    (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0))
    (← Lean.Meta.mkEq modExpr (Lean.mkNatLit 0))
  let divExpr ← Lean.Meta.mkAppM ``HDiv.hDiv #[offExpr, Lean.mkNatLit 4]
  let lkpExpr := Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.lookupRaw) treeConst divExpr
  let someW := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) bv32Ty wExpr
  let hLookup ← Lean.Meta.mkExpectedTypeHint
    (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optBv32 someW)
    (← Lean.Meta.mkEq lkpExpr someW)
  return Lean.mkAppN (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw)
    #[atomExpr, treeConst, Lean.mkNatLit nWords, offExpr, wExpr, treeOkConst, hAlign, hLookup]

private meta partial def rewriteG0Proof (atomNm? : Option Lean.Name) (atomExpr? : Option Lean.Expr)
    (wtInfo? : Option (Lean.Expr × Lean.Expr × Nat)) (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsArg := (lhsC.getArg! 0).cleanupAnnotations
          let offExpr := lhsC.getArg! 1
          if let (some atomNm, some atomExpr, some (treeConst, treeOkConst, nWords)) := (atomNm?, atomExpr?, wtInfo?) then
            if bsArg.isAppOfArity ``AtomSep.ObjLink.CodeAtom.bytes 1 &&
               (bsArg.getArg! 0).cleanupAnnotations.isConstOf atomNm then
              if let some offVal := evalG0Nat? offExpr then
                if offVal % 4 == 0 && offVal / 4 < nWords then
                  return ← mkG0Word32FromTreeProof atomExpr treeConst treeOkConst nWords offExpr rhs
          if !bsArg.hasLooseBVars && !bsArg.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalG0Nat? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsArg)) rhs)
            return Lean.mkAppN (Lean.mkConst ``g0_fast_word32_eq) #[bsArg, offExpr, rhs, hFast]
        else if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalG0Bv32? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof
                  wNat.toUInt32 wArg (rhsC.getArg! 1) then
                return prf
        else if eqTy.cleanupAnnotations.isConstOf ``AtomSep.MachineRegs then
          if !lhs.hasLooseBVars && !rhs.hasLooseBVars then
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastWriteRbEq? lhs rhs then
              return prf
    match e with
    | .app f a => return e.updateApp! (← rewriteG0Proof atomNm? atomExpr? wtInfo? f) (← rewriteG0Proof atomNm? atomExpr? wtInfo? a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteG0Proof atomNm? atomExpr? wtInfo? b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteG0Proof atomNm? atomExpr? wtInfo? v) (← rewriteG0Proof atomNm? atomExpr? wtInfo? b)
    | .mdata _ b => return e.updateMData! (← rewriteG0Proof atomNm? atomExpr? wtInfo? b)
    | _ => return e

local syntax (name := g0NttSegTac)
  "g0_ntt_seg " ident ppSpace ident ppSpace ident ppSpace ident " to " num : tactic

@[local tactic g0NttSegTac]
private meta def elabG0NttSeg : Lean.Elab.Tactic.Tactic
  | `(tactic| g0_ntt_seg $atomId:ident $lenId:ident $norelId:ident $alignId:ident to $stopTok:num) => do
    let atomNm ← Lean.resolveGlobalConstNoOverload atomId
    let atomExpr := Lean.mkConst atomNm
    let wtInfo? ← Lean.withExporting (isExporting := false) do
      if let some (wtAtomNm, _, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomExpr then
        let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl wtAtomNm atomExpr tExpr nWords
        pure (some (Lean.mkConst defNm, Lean.mkConst okNm, nWords))
      else pure none
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| sym_ntt_seg $atomId $lenId $norelId $alignId to $stopTok))
    let remaining ← Lean.Elab.Tactic.getGoals
    g.withContext do
      g.assign (← (rewriteG0Proof (some atomNm) (some atomExpr) wtInfo? (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.setGoals remaining
  | _ => Lean.Elab.throwUnsupportedSyntax

local syntax (name := g0StepBigTac) "g0_step_big" : tactic

@[local tactic g0StepBigTac]
private meta def elabG0StepBig : Lean.Elab.Tactic.Tactic
  | `(tactic| g0_step_big) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| mlkem_step_big))
    let remaining ← Lean.Elab.Tactic.getGoals
    g.withContext do
      g.assign (← (rewriteG0Proof none none none (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.setGoals remaining
  | _ => Lean.Elab.throwUnsupportedSyntax

private noncomputable def checkSlicesG0 (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesG0 xs' start rest

private def SlicesMatchG0 (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchG0 orig rest

private def slicesSortedG0 (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedG0 start rest

private theorem checkSlicesG0_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedG0 pos slices = true →
      checkSlicesG0 (orig.drop pos) pos slices = true →
      SlicesMatchG0 orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedG0, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesG0, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1; rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem => rw [AtomSep.Process.fastMatchBytes_sound target hm, List.take_left]
    · exact checkSlicesG0_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_g0 {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

set_option maxRecDepth 8192 in
private def g0e : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x0720 0x18
set_option maxRecDepth 8192 in
private def g0s0 : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x0740 0x360
set_option maxRecDepth 8192 in
private def g0s1 : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x0aa0 0x360
set_option maxRecDepth 8192 in
private def g0s2 : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x0e00 0x360
set_option maxRecDepth 8192 in
private def g0s3 : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x1160 0x364

set_option maxRecDepth 8000 in
private theorem g0_all_slices : SlicesMatchG0 kyberDecapsNeonAtom.bytes
    [(0x04bc, decFwdGenSetupAtom.bytes), (0x0720, g0e), (0x0740, g0s0),
     (0x0aa0, g0s1), (0x0e00, g0s2), (0x1160, g0s3)] :=
  checkSlicesG0_sound kyberDecapsNeonAtom.bytes 0 _ (by decide) rfl

private theorem g0_norel_win :
    kyberDecapsNeonAtom.relocs.all (fun r => decide (r.offset < 0x0740 ∨ 0x14c4 ≤ r.offset)) = true := by
  decide

private theorem g0_norel {start len : Nat}
    (hge : 0x0740 ≤ start := by decide) (hle : start + len ≤ 0x14c4 := by decide) :
    kyberDecapsNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp g0_norel_win
  rw [List.all_eq_true]; intro r hr
  have h := of_decide_eq_true (hwin r hr); exact decide_eq_true (by omega)

/-- The 21 duplicated 16-byte zeta/precomp vectors at `[sp + 0x8b0 .. sp + 0x9f0]`. -/
@[expose] def DecGenZetaSlots (sp : BitVec 64) (dq : Dfrac) : SepProp :=
  polySlot8 (sp + 0x8b0#64) dq
    (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16)
    (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
  polySlot8 (sp + 0x930#64) dq
    (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16)
    (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
  ptsTo (sp + 0x9b0#64) dq (leBytes128 (dup8x16 0x3999#16)) ∗
  ptsTo (sp + 0x9c0#64) dq (leBytes128 (dup8x16 0xfe99#16)) ∗
  ptsTo (sp + 0x9d0#64) dq (leBytes128 (dup8x16 0x0d01#16)) ∗
  ptsTo (sp + 0x9e0#64) dq (leBytes128 (dup8x16 0x7b0a#16)) ∗
  ptsTo (sp + 0x9f0#64) dq (leBytes128 (dup8x16 0xfd0a#16))

/-- All 23 stack constants (`[sp + 0x180]`, `[sp + 0x190]`, `[sp + 0x8b0 .. 0x9f0]`) for `uHat` NTT. -/
@[expose] def DecGenStackConsts (sp : BitVec 64) (dq : Dfrac) : SepProp :=
  ptsTo (sp + 0x180#64) dq (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x190#64) dq (leBytes128 0x03020302030203020100010001000100#128) ∗
  DecGenZetaSlots sp dq

private theorem slots16_21_eq_polySlot8 (sp : BitVec 64)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 : BitVec 128)
    (R : SepProp) :
    slots16 sp 0x8b0
        [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] ∗ R =
      polySlot8 (sp + 0x8b0#64) .full z0 z1 z2 z3 z4 z5 z6 z7 ∗
      (polySlot8 (sp + 0x930#64) .full z8 z9 z10 z11 z12 z13 z14 z15 ∗
       (ptsTo (sp + 0x9b0#64) .full (leBytes128 z16) ∗
        (ptsTo (sp + 0x9c0#64) .full (leBytes128 z17) ∗
         (ptsTo (sp + 0x9d0#64) .full (leBytes128 z18) ∗
          (ptsTo (sp + 0x9e0#64) .full (leBytes128 z19) ∗
           (ptsTo (sp + 0x9f0#64) .full (leBytes128 z20) ∗ R)))))) := by
  have hl :
      [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] =
      [z0, z1, z2, z3, z4, z5, z6, z7] ++
      ([z8, z9, z10, z11, z12, z13, z14, z15] ++ [z16, z17, z18, z19, z20]) := rfl
  rw [← pts16Prefix_eq_slots16, hl, pts16Prefix_append, pts16Prefix_append]
  dsimp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
  rw [← polySlot8_sp_eq sp 0x8b0, ← polySlot8_sp_eq sp 0x930]
  dsimp only [Nat.reduceAdd, pts16Prefix]

@[expose] def DecFwdGenSetupPost (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧
  rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x23 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = 0#64 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x19 + 0x10#64 ∧ rb'.x25 = 0xf301#64 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.sp + 0x10c0#64 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
  rb'.sp = rb.sp

@[expose] def DecFwdGenPost (rb : MachineRegs) (x22' x24' : BitVec 64) (rb' : MachineRegs) :
    Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧
  rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = x22' ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = x24' ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
  rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.simd.v8 = rb.simd.v8

theorem DecFwdGenPost.trans {rb rb1 rb2 : MachineRegs} {a1 b1 a2 b2 : BitVec 64}
    (h1 : DecFwdGenPost rb a1 b1 rb1) (h2 : DecFwdGenPost rb1 a2 b2 rb2) :
    DecFwdGenPost rb a2 b2 rb2 := by
  unfold DecFwdGenPost at h1 h2 ⊢
  rcases h1 with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
    _, p19, _, p21, p22, p23, p24, p25, p26, p27, p28⟩
  rcases h2 with ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28⟩
  exact ⟨q0.trans p0, q1.trans p1, q2.trans p2, q3.trans p3, q4.trans p4, q5.trans p5,
    q6.trans p6, q7.trans p7, q8.trans p8, q9.trans p9, q10.trans p10, q11.trans p11,
    q12.trans p12, q13.trans p13, q14.trans p14, q15.trans p15, q16.trans p16, q17.trans p17,
    q18, q19.trans p19, q20, q21.trans p21, q22.trans p22, q23.trans p23, q24.trans p24,
    q25.trans p25, q26.trans p26, q27.trans p27, q28.trans p28⟩

/-! ## 2. Stack Constant-Table Setup Proof (`+0x04bc..+0x05f0`) -/

set_option maxHeartbeats 300000 in
theorem kyber_decaps_fwd_gen_setup_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hpost : ∀ rb' : MachineRegs,
      DecFwdGenSetupPost rb rb' →
      rb'.simd.v8 = 0x0d010d010d010d01#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
         RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
         regsOwn rb' ∗
         ptsTo (rb'.sp + 0x88#64) .full (leBytes64 rb.x23) ∗
         DecGenStackConsts rb'.sp .full ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x04bc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
       regsOwn rb ∗
       ptsToUninit (rb.sp + 0x88#64) 8 ∗
       ptsToUninit (rb.sp + 0x180#64) 32 ∗
       ptsToUninit (rb.sp + 0x8b0#64) 336 ∗ R) post := by
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
       regsOwn rb ∗ ptsToUninit (rb.sp + 0x88#64) 8 ∗
       ptsToUninit (rb.sp + 0x180#64) 32 ∗ ptsToUninit (rb.sp + 0x8b0#64) 336 ∗ R) =
      (ptsToUninit (rb.sp + 0x88#64) 8 ∗
       (ptsToUninit (rb.sp + BitVec.ofNat 64 0x180) (16 * 2) ∗
        (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
         (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
          regsOwn rb ∗ R)))) by
      change _ = (ptsToUninit (rb.sp + 0x88#64) 8 ∗
        (ptsToUninit (rb.sp + 0x180#64) 32 ∗
         (ptsToUninit (rb.sp + 0x8b0#64) 336 ∗ _))); sep_perm]
  refine Reaches.materialize_uninit (rb.sp + 0x88#64) 8 fun bs88 hbs88 => ?_
  rw [show (ptsTo (rb.sp + 0x88#64) .full bs88 ∗
       (ptsToUninit (rb.sp + BitVec.ofNat 64 0x180) (16 * 2) ∗
        (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
         (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
          regsOwn rb ∗ R)))) =
      (ptsToUninit (rb.sp + BitVec.ofNat 64 0x180) (16 * 2) ∗
       (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
         RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
         regsOwn rb ∗ ptsTo (rb.sp + 0x88#64) .full bs88 ∗ R))) by sep_perm]
  refine reaches_with_slots16 2 0x180 (by decide) fun vs2 hvs2 => ?_
  have ⟨c0, c1, hvs2_eq⟩ : ∃ c0 c1, vs2 = [c0, c1] := by
    match vs2, hvs2 with
    | [c0, c1], _ => exact ⟨c0, c1, rfl⟩
  subst hvs2_eq
  rw [show (slots16 rb.sp 0x180 [c0, c1] ∗
       (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
         RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
         regsOwn rb ∗ ptsTo (rb.sp + 0x88#64) .full bs88 ∗ R))) =
      (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
        regsOwn rb ∗ ptsTo (rb.sp + 0x88#64) .full bs88 ∗
        slots16 rb.sp 0x180 [c0, c1] ∗ R)) by sep_perm]
  refine reaches_with_slots16 21 0x8b0 (by decide) fun vs21 hvs21 => ?_
  have ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, hvs21_eq⟩ :
      ∃ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20,
        vs21 = [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] := by
    match vs21, hvs21 with
    | [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20], _ =>
      exact ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, rfl⟩
  subst hvs21_eq
  rw [show (slots16 rb.sp 0x8b0
        [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
        regsOwn rb ∗ ptsTo (rb.sp + 0x88#64) .full bs88 ∗
        slots16 rb.sp 0x180 [c0, c1] ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       (ptsTo (rb.sp + 0x88#64) .full bs88 ∗
        (slots16 rb.sp 0x180 [c0, c1] ∗
         (slots16 rb.sp 0x8b0
           [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] ∗
          (RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗ R))))) by
      sep_perm]
  rw [slots16_21_eq_polySlot8 rb.sp, ← pts16Prefix_eq_slots16 rb.sp 0x180]
  dsimp only [pts16Prefix, Nat.reduceAdd]
  refine reaches_enter_named_subAtom decFwdGenSetupAtom rfl (start := 0x04bc) (len := 0x118)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len_g0 g0_all_slices.1) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded decFwdGenSetupAtom pl' ∗ regsOwn rb ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       (ptsTo (rb.sp + 0x88#64) .full bs88 ∗
        (ptsTo (rb.sp + 0x180#64) .full (leBytes128 c0) ∗
         (ptsTo (rb.sp + 400#64) .full (leBytes128 c1) ∗
          (polySlot8 (rb.sp + 0x8b0#64) .full z0 z1 z2 z3 z4 z5 z6 z7 ∗
           (polySlot8 (rb.sp + 0x930#64) .full z8 z9 z10 z11 z12 z13 z14 z15 ∗
            (ptsTo (rb.sp + 0x9b0#64) .full (leBytes128 z16) ∗
             (ptsTo (rb.sp + 0x9c0#64) .full (leBytes128 z17) ∗
              (ptsTo (rb.sp + 0x9d0#64) .full (leBytes128 z18) ∗
               (ptsTo (rb.sp + 0x9e0#64) .full (leBytes128 z19) ∗
                (ptsTo (rb.sp + 0x9f0#64) .full (leBytes128 z20) ∗
                 (RODataAtomLoaded cst16_off2120Atom pl ∗
                  RODataAtomLoaded cst16_off2130Atom pl ∗ R)))))))))))) =
      (CodeAtomLoaded decFwdGenSetupAtom pl' ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x88#64) .full bs88 ∗
       ptsTo (rb.sp + 0x180#64) .full (leBytes128 c0) ∗
       ptsTo (rb.sp + 0x190#64) .full (leBytes128 c1) ∗
       polySlot8 (rb.sp + 0x8b0#64) .full z0 z1 z2 z3 z4 z5 z6 z7 ∗
       polySlot8 (rb.sp + 0x930#64) .full z8 z9 z10 z11 z12 z13 z14 z15 ∗
       ptsTo (rb.sp + 0x9b0#64) .full (leBytes128 z16) ∗
       ptsTo (rb.sp + 0x9c0#64) .full (leBytes128 z17) ∗
       ptsTo (rb.sp + 0x9d0#64) .full (leBytes128 z18) ∗
       ptsTo (rb.sp + 0x9e0#64) .full (leBytes128 z19) ∗
       ptsTo (rb.sp + 0x9f0#64) .full (leBytes128 z20) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗
        RODataAtomLoaded cst16_off2130Atom pl ∗ R)) by sep_perm]
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19_0, x20, x21, x22, x23_0, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  cases simd
  dsimp only at hsp hsp_al ⊢
  g0_ntt_seg decFwdGenSetupAtom decFwdGenSetupAtom_len decFwdGenSetupAtom_norel
    decFwdGenSetupAtom_align to 0x118
  have hperm_s1 : ∀ (reg p88 p180 p190 q0 q1 p16 p17 p18 p19 p20 : SepProp),
      (CodeAtomLoaded decFwdGenSetupAtom pl' ∗ reg ∗
       p88 ∗ p180 ∗ p190 ∗ q0 ∗ q1 ∗ p16 ∗ p17 ∗ p18 ∗ p19 ∗ p20 ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗
        RODataAtomLoaded cst16_off2130Atom pl ∗ R)) =
      (CodeAtomLoaded decFwdGenSetupAtom pl' ∗ reg ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗
        RODataAtomLoaded cst16_off2130Atom pl ∗
        p180 ∗ p190 ∗ (q0 ∗ (q1 ∗ p16 ∗ p17 ∗ p18 ∗ p19 ∗ p20 ∗ p88 ∗ R)))) := by
    intros; sep_perm
  rw [hperm_s1]
  refine reaches_exit_named_subAtom decFwdGenSetupAtom rfl hlink (endOff := 0x05d4) (by decide) ?_ rfl
  rw [polySlot8_sp_eq sp 0x8b0]
  dsimp only [pts16Prefix, Nat.reduceAdd]
  iterate 7 g0_step_big
  simp only [cst16_off2120_word128, cst16_off2130_word128, trunc16_bv64_ofNat, Nat.reduceMod]
  have hfold_z0 : ∀ (v1 v2 v3 v4 v5 v6 v7 : BitVec 128) (tail : SepProp),
      (ptsTo (sp + BitVec.ofNat 64 0x8b0) .full (leBytes128 (dup8x16 0x03c2#16)) ∗
       (ptsTo (sp + BitVec.ofNat 64 2240) .full (leBytes128 v1) ∗
        (ptsTo (sp + BitVec.ofNat 64 2256) .full (leBytes128 v2) ∗
         (ptsTo (sp + BitVec.ofNat 64 2272) .full (leBytes128 v3) ∗
          (ptsTo (sp + BitVec.ofNat 64 2288) .full (leBytes128 v4) ∗
           (ptsTo (sp + BitVec.ofNat 64 2304) .full (leBytes128 v5) ∗
            (ptsTo (sp + BitVec.ofNat 64 2320) .full (leBytes128 v6) ∗
             (ptsTo (sp + BitVec.ofNat 64 2336) .full (leBytes128 v7) ∗ tail)))))))) =
      (polySlot8 (sp + 0x8b0#64) .full (dup8x16 0x03c2#16) v1 v2 v3 v4 v5 v6 v7 ∗ tail) := by
    intros v1 v2 v3 v4 v5 v6 v7 tail
    rw [polySlot8_sp_eq sp 0x8b0]
    dsimp only [pts16Prefix, Nat.reduceAdd]
  rw [hfold_z0]
  have hperm_s2 : ∀ (reg : SepProp),
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ reg ∗
       ptsTo (sp + 0x180#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
       RODataAtomLoaded cst16_off2130Atom pl ∗
       ptsTo (sp + 400#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
       RODataAtomLoaded cst16_off2120Atom pl ∗
       polySlot8 (sp + 0x8b0#64) .full
         (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16)
         (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
       polySlot8 (sp + 0x930#64) .full
         (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16)
         (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
       ptsTo (sp + 0x9b0#64) .full (leBytes128 (dup8x16 0x3999#16)) ∗
       ptsTo (sp + 0x9c0#64) .full (leBytes128 (dup8x16 0xfe99#16)) ∗
       ptsTo (sp + 0x9d0#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
       ptsTo (sp + 0x9e0#64) .full (leBytes128 (dup8x16 0x7b0a#16)) ∗
       ptsTo (sp + 0x9f0#64) .full (leBytes128 (dup8x16 0xfd0a#16)) ∗
       ptsTo (sp + 0x88#64) .full (leBytes64 x23_0) ∗ R) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
       reg ∗
       ptsTo (sp + 0x88#64) .full (leBytes64 x23_0) ∗
       DecGenStackConsts sp .full ∗ R) := by
    intro reg; dsimp only [DecGenStackConsts, DecGenZetaSlots]; sep_perm
  rw [hperm_s2]
  refine hpost _ ?_
    (by dsimp +zetaDelta only [Arm64.mapSimdLanes]
        simp only [Std.Legacy.Range.forIn_eq_forIn_range']
        decide +kernel)
  unfold DecFwdGenSetupPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ## 3. 4-Slice Fast General Forward NTT Layers `128..8` (`+0x0720..+0x14c4`) -/

private def gnSlotsFrom (base : BitVec 64) (dq : Dfrac) (u : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) dq (leBytes128 (bnAt u k)) ∗
    gnSlotsFrom base dq u (startOff + 16) (k + 1) n

private theorem ptsTo_poly32_gn_eq (uPtr : BitVec 64) (u : Fin 32 → BitVec 128) :
    ptsTo uPtr .full (poly32Bytes u) = gnSlotsFrom uPtr .full u 0 0 32 := by
  rw [ptsTo_poly32_slots]
  dsimp only [polySlot8, gnSlotsFrom, bnAt]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp, BitVec.add_assoc, BitVec.add_zero,
    BitVec.reduceAdd, Nat.reduceAdd, Nat.reduceMod]
  rfl

private theorem vecGenAfter8_eq (f : Fin 32 → BitVec 128) :
    FromSeedPolyBase.vecStage8h 1 16
      (FromSeedPolyBase.vecStage8h 2 8
        (FromSeedPolyBase.vecStage8h 4 4
          (FromSeedPolyBase.vecStage8h 8 2
            (FromSeedPolyBase.vecStage8h 16 1 f)))) = vecGenAfter8 f := rfl

private theorem fast_len_eq_g0 {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_g0 (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_g0 (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_g0 _ _ b2.isLt, shift8_or_eq_add_g0 _ _ b1.isLt, shift8_or_eq_add_g0 _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseG0 where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupG0 : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupG0_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupG0 t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupG0 odd (Nat.div idx 2)) (fastNttLookupG0 even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupG0_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupG0_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeG0 (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseG0 → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseG0 → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseG0.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupG0 t base)))
        phase)

private theorem fastCheckNttWTreeG0_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeG0 t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeG0 t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupG0 t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupG0_eq, fastWordEq_g0]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeG0_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeG0_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeG0 t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeG0_eq]; exact h

private meta partial def buildNttWTreeExprG0 (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Lean.Expr := #[]
    let mut odds : Array Lean.Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprG0 evens) (buildNttWTreeExprG0 odds)

private meta partial def extractWordsFromNttTreeG0 (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeG0 (tc.getArg! 0)
    let od := extractWordsFromNttTreeG0 (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_g0" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let mut cur ← Lean.Meta.whnf bytesExpr
        let mut byteVals : Array Nat := #[]
        while cur.isAppOfArity ``List.cons 3 do
          let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1)
            | throwError "derive_ntt_cached_g0: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size; let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprG0 wLits)
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
  let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
  let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
  let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm []
        (Lean.mkConst ``Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
      Lean.enableRealizationsForConst tNm
      let tConst := Lean.mkConst tNm
      let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
        (Lean.mkApp3 (Lean.mkConst ``Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst)
        (Lean.mkConst ``Bool.true)
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeG0_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_g0)
        #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one])
        #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq
          (← Lean.Meta.mkAppM ``HMod.hMod #[
            ← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4],
            Lean.mkNatLit 4])
          (Lean.mkNatLit 0)
      let alignPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := alignPrf })
      Lean.enableRealizationsForConst aNm

private meta def regToExprG0 : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprG0? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprG0 base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprG0 rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprG0 rd, regToExprG0 rn, regToExprG0 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprG0 rd, regToExprG0 rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprG0 rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprG0 rd, regToExprG0 rn, regToExprG0 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttG0? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pC := (gTy.getArg! 2).cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return none
    let ctxC := (pC.getArg! 0).cleanupAnnotations
    unless ctxC.isAppOfArity ``CodeAtomLoaded 2 do return none
    let some atomDeclName := (ctxC.getArg! 0).cleanupAnnotations.constName? | return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
    let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
    let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
    let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
    let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
    let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
    let some (.defnInfo ti) := env.find? tNm | return none
    unless env.contains cNm && env.contains lNm && env.contains aNm do return none
    let atomExpr := Lean.mkConst atomDeclName
    let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let wordLits := extractWordsFromNttTreeG0 ti.value
    let cb : Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprG0? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr)
            let someInst := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr) instExpr
            Lean.Meta.mkExpectedTypeHint (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optInstr someInst)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨cb, Lean.mkConst tNm, Lean.mkConst cNm, wordLits, decoded⟩

private meta def rewriteDecodeFastCoreG0? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  if nm.toString.startsWith "LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.decode_" && e.getAppNumArgs ≥ 2 then
    let wLit := (e.getArg! 0).cleanupAnnotations
    let instExpr := e.getArg! 1
    if wLit.isAppOfArity ``BitVec.ofNat 2 then
      if let some nVal := (wLit.getArg! 1).cleanupAnnotations.rawNatLit? then
        let nLit := Lean.mkRawNatLit nVal
        let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
        let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
        let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
        if ← Lean.Meta.isDefEq encCall someN then
          let hEnc ← Lean.Meta.mkExpectedTypeHint
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
          return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
  return none

private meta partial def rewriteBinomProofG0 (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreG0? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteBinomProofG0 f) (← rewriteBinomProofG0 a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteBinomProofG0 b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteBinomProofG0 v) (← rewriteBinomProofG0 b)
    | .mdata _ b => return e.updateMData! (← rewriteBinomProofG0 b)
    | _ => return e

private meta def atStopOffG0 (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def latchFpsrG0 (mvarId0 : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
  let fpsrCand? ← mvarId0.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? (gTy.getArg! 2) (gTy.getArg! 2) | return none
    let (f34, _) := AtomSep.SymExecImpl.extractMachineRegsFields rbExpr
    let fp := f34[33]!
    if !fp.hasMVar && !fp.cleanupAnnotations.isFVar then return some fp
    return none
  let some fpVal := fpsrCand? | return mvarId0
  let (gIntro, fid) ← mvarId0.withContext do
    let freshNm ← AtomSep.InvFrameImpl.freshUserName `fpsr_c
    let gDef ← mvarId0.define freshNm (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  gIntro.withContext do
    let gTy := (← Lean.instantiateMVars (← gIntro.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return gIntro
    let (f34Init, sv32Init) := AtomSep.SymExecImpl.extractMachineRegsFields oldRb
    let rbNew := AtomSep.SymExecImpl.mkMachineRegsMk (f34Init.set! 33 (Lean.mkFVar fid))
      (AtomSep.SymExecImpl.mkSimdRegsMk sv32Init)
    let (PNew, _) := (AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    gIntro.replaceTargetDefEq (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

local syntax (name := fastBinomG0Syn) "fast_binom_steps_g0" " to " num : tactic

@[local tactic fastBinomG0Syn]
private meta def elabFastBinomG0 : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_binom_steps_g0 to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttG0? curGoal
        | throwError "fast_binom_steps_g0: missing cached FastNttAtomFacts"
      let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
      curGoal := packedGoal
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      for _ in [0 : 32] do
        if (← atStopOffG0 curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false
          while steps < 48 do
            if (← atStopOffG0 subGoal stopOff) then hit := true; break
            subGoal ← AutoFastNttStepper.stepDirectFast dCache subGoal c
            steps := steps + 1
            if steps % 8 == 0 then subGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache subGoal
          subGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache subGoal
          if (← atStopOffG0 subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_binom_steps_g0: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrfRaw ← Lean.instantiateMVars mChunk
          let chunkPrf ← (rewriteBinomProofG0 chunkPrfRaw).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (← latchFpsrG0 mNext.mvarId!, steps, hit)
        curGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache nextGoal
        if reachedStop || stepsDone < 48 then break
      curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private def g0eAtom : CodeAtom := Ntt768SimdBase.subAtom 3209 g0e
private def g0s0Atom : CodeAtom := Ntt768SimdBase.subAtom 3210 g0s0
private def g0s1Atom : CodeAtom := Ntt768SimdBase.subAtom 3211 g0s1
private def g0s2Atom : CodeAtom := Ntt768SimdBase.subAtom 3212 g0s2
private def g0s3Atom : CodeAtom := Ntt768SimdBase.subAtom 3213 g0s3
set_option maxRecDepth 8192 in #derive_ntt_cached_g0 g0eAtom
set_option maxRecDepth 8192 in #derive_ntt_cached_g0 g0s0Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_g0 g0s1Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_g0 g0s2Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_g0 g0s3Atom

private theorem sub_pc_enter_g0 (parent sub : CodeAtom) (pl : LinkPlacement) (off : BitVec 64) :
    pl.atomAddr parent.id + off = (shiftPl pl (pl.atomAddr parent.id + off)).atomAddr sub.id + 0#64 := by
  simp [shiftPl]

private theorem sub_pc_adv_g0 (parent sub : CodeAtom) (pl : LinkPlacement) (base delta res : BitVec 64)
    (h : base + delta = res) :
    (shiftPl pl (pl.atomAddr parent.id + base)).atomAddr sub.id + delta = pl.atomAddr parent.id + res := by
  rw [← h, ← BitVec.add_assoc]; rfl

private theorem cal_g0e (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded g0eAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0720#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3209) (start := 0x0720) (len := 0x18) (slice_eq_of_len_g0 g0_all_slices.2.1) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide)
private theorem cal_g0s0 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded g0s0Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0740#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3210) (start := 0x0740) (len := 0x360) (slice_eq_of_len_g0 g0_all_slices.2.2.1) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) g0_norel
private theorem cal_g0s1 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded g0s1Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0aa0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3211) (start := 0x0aa0) (len := 0x360) (slice_eq_of_len_g0 g0_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) g0_norel
private theorem cal_g0s2 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded g0s2Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0e00#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3212) (start := 0x0e00) (len := 0x360) (slice_eq_of_len_g0 g0_all_slices.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) g0_norel
private theorem cal_g0s3 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded g0s3Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1160#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3213) (start := 0x1160) (len := 0x364) (slice_eq_of_len_g0 g0_all_slices.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) g0_norel

attribute [local irreducible] bnAt FromSeedPolyBase.vecStage8h

set_option maxRecDepth 262144 in
set_option maxHeartbeats 600000 in
theorem dec_fwd_gen_layers8_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uPtr : BitVec 64} {dC : Dfrac}
    {f : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx22 : rb.x22 = uPtr) (hx24 : rb.x24 = uPtr + 0x10#64)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdGenPost rb uPtr (uPtr + 0x10#64) rb' →
      rb'.x8 = 0#64 → rb'.x9 = uPtr + 0x10#64 → rb'.x11 = pl.atomAddr zetaAtom.id →
      rb'.simd.v6 = 0x03020302030203020100010001000100#128 →
      rb'.simd.v10 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x14c4#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         DecGenStackConsts rb'.sp dC ∗
         ptsTo uPtr .full (poly32Bytes (vecGenAfter8 f)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0720#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       DecGenStackConsts rb.sp dC ∗
       ptsTo uPtr .full (poly32Bytes f) ∗ R) post := by
  rw [ptsTo_poly32_gn_eq uPtr f]
  dsimp only [DecGenStackConsts, DecGenZetaSlots, polySlot8, gnSlotsFrom, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx22 hx24 ⊢
  cases hx22.symm; cases hx24
  apply with_sub_front (cal_g0e pl); conv => arg 2; rw [sub_pc_enter_g0 kyberDecapsNeonAtom g0eAtom pl 0x0720#64]
  fast_binom_steps_g0 to 0x18
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_g0 kyberDecapsNeonAtom g0eAtom pl 0x0720#64 0x18#64 0x0738#64 rfl]
  g0_step_big
  apply with_sub_front (cal_g0s0 pl); conv => arg 2; rw [sub_pc_enter_g0 kyberDecapsNeonAtom g0s0Atom pl 0x0740#64]
  fast_binom_steps_g0 to 0x360
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_g0 kyberDecapsNeonAtom g0s0Atom pl 0x0740#64 0x360#64 0x0aa0#64 rfl]
  apply with_sub_front (cal_g0s1 pl); conv => arg 2; rw [sub_pc_enter_g0 kyberDecapsNeonAtom g0s1Atom pl 0x0aa0#64]
  fast_binom_steps_g0 to 0x360
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_g0 kyberDecapsNeonAtom g0s1Atom pl 0x0aa0#64 0x360#64 0x0e00#64 rfl]
  apply with_sub_front (cal_g0s2 pl); conv => arg 2; rw [sub_pc_enter_g0 kyberDecapsNeonAtom g0s2Atom pl 0x0e00#64]
  fast_binom_steps_g0 to 0x360
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_g0 kyberDecapsNeonAtom g0s2Atom pl 0x0e00#64 0x360#64 0x1160#64 rfl]
  apply with_sub_front (cal_g0s3 pl); conv => arg 2; rw [sub_pc_enter_g0 kyberDecapsNeonAtom g0s3Atom pl 0x1160#64]
  fast_binom_steps_g0 to 0x364
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_g0 kyberDecapsNeonAtom g0s3Atom pl 0x1160#64 0x364#64 0x14c4#64 rfl]
  apply bind_regs2; intro rb' hrb'
  have hfin_out := ptsTo_poly32_gn_eq uPtr
    (FromSeedPolyBase.vecStage8h 1 16 (FromSeedPolyBase.vecStage8h 2 8 (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecStage8h 16 1 f)))))
  dsimp only [gnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfin_out
  simp only [AtomSep.sepConj_emp] at hfin_out
  refine Reaches.mono_pre ?_
    (hcont rb'
      (by subst hrb'; dsimp only [DecFwdGenPost]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  rw [show rb'.sp = sp by subst hrb'; rfl, ← vecGenAfter8_eq f, hfin_out]
  dsimp only [DecGenStackConsts, DecGenZetaSlots, polySlot8]
  simp only [AtomSep.sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0
