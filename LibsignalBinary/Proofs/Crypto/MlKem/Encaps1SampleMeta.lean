/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64
public meta import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import

/-!
# `O(N)` `MetaM` Rate-Store, Block-Folding, & Stack-Freeing Tactics (`Encaps1SampleMeta`)

Shared `O(N)` `MetaM` tactics for `SampleNTT` rate unpacking, `SHAKE-128` block folding, and
stack-slot freeing (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta

open AtomSep.ObjLink (CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (
  sAbs scratchSlot_to_uninit sep_assoc_entails sep_unassoc_entails sep_swap_head sep_swap_pair
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  sp_add_split split_uninit_cons split_uninit_last split_stp128_gen unpackLane64_len
  len_append_unpack8 norm_zip1_store norm_zip2_store norm_lo_trunc_store norm_lane0_store
  norm_lane1_store norm_zext_lane1_store merge_ptsTo8_cons keccakExtractRate_21_right finish_rate168
  fold_3blocks_entails fold_const_slots_entails free_leBytes128 free_leBytes64 free_packHalfwords272
  free_shake128_3 free_shake128_1 merge_free_last merge_free_cons
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 unpackLane64 keccakExtractRate shake128BlockAt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (shake128FirstBlocks)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)

/-! ## 3. `O(N)` `MetaM` Rate-Store & Stack-Freeing Tactics -/

section InitMeta
open Lean Meta Elab Tactic
meta partial def collectAtomsI (e : Expr) : Array Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    collectAtomsI (ec.getArg! 0) ++ collectAtomsI (ec.getArg! 1)
  else #[ec]
meta def mkSepChainI (atoms : Array Expr) : Expr := Id.run do
  if atoms.isEmpty then return mkConst ``AtomSep.emp
  let mut acc := atoms[atoms.size - 1]!; let mut i := atoms.size - 1
  while i > 0 do i := i - 1; acc := mkApp2 (mkConst ``AtomSep.sepConj) atoms[i]! acc
  return acc
private meta partial def appendRightFwdI (xs : Array Expr) (py : Expr) : Expr × Expr :=
  if xs.size <= 1 then
    let out := mkApp2 (mkConst ``AtomSep.sepConj) xs[0]! py; (out, mkApp (mkConst ``AtomSep.Entails.refl) out)
  else
    let a := xs[0]!; let xsTail := xs.extract 1 xs.size; let pxTail := mkSepChainI xsTail
    let (tailOut, hRec) := appendRightFwdI xsTail py; let out := mkApp2 (mkConst ``AtomSep.sepConj) a tailOut
    let h1 := mkApp3 (mkConst ``sep_assoc_entails) a pxTail py
    let h2 := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[a, mkApp2 (mkConst ``AtomSep.sepConj) pxTail py, tailOut, hRec]
    (out, mkAppN (mkConst ``AtomSep.Entails.trans) #[mkApp2 (mkConst ``AtomSep.sepConj) (mkApp2 (mkConst ``AtomSep.sepConj) a pxTail) py,
      mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) pxTail py), out, h1, h2])
private meta partial def appendRightBwdI (xs : Array Expr) (py : Expr) : Expr × Expr :=
  if xs.size <= 1 then
    let out := mkApp2 (mkConst ``AtomSep.sepConj) xs[0]! py; (out, mkApp (mkConst ``AtomSep.Entails.refl) out)
  else
    let a := xs[0]!; let xsTail := xs.extract 1 xs.size; let pxTail := mkSepChainI xsTail
    let (tailIn, hRec) := appendRightBwdI xsTail py; let inE := mkApp2 (mkConst ``AtomSep.sepConj) a tailIn
    let out := mkApp2 (mkConst ``AtomSep.sepConj) (mkApp2 (mkConst ``AtomSep.sepConj) a pxTail) py
    let h1 := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[a, tailIn, mkApp2 (mkConst ``AtomSep.sepConj) pxTail py, hRec]
    let h2 := mkApp3 (mkConst ``sep_unassoc_entails) a pxTail py
    (inE, mkAppN (mkConst ``AtomSep.Entails.trans) #[inE, mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) pxTail py), out, h1, h2])
private meta partial def reassocToRightI (e : Expr) : Array Expr × Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (xs, hp) := reassocToRightI p; let (ys, hq) := reassocToRightI q
    let px := mkSepChainI xs; let py := mkSepChainI ys
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, px, q, py, hp, hq]
    let (out, hApp) := appendRightFwdI xs py
    (xs ++ ys, mkAppN (mkConst ``AtomSep.Entails.trans) #[e, mkApp2 (mkConst ``AtomSep.sepConj) px py, out, hMono, hApp])
  else (#[ec], mkApp (mkConst ``AtomSep.Entails.refl) e)
private meta partial def reassocFromRightI (e : Expr) : Array Expr × Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (xs, hp) := reassocFromRightI p; let (ys, hq) := reassocFromRightI q
    let px := mkSepChainI xs; let py := mkSepChainI ys
    let (inE, hApp) := appendRightBwdI xs py
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[px, p, py, q, hp, hq]
    (xs ++ ys, mkAppN (mkConst ``AtomSep.Entails.trans) #[inE, mkApp2 (mkConst ``AtomSep.sepConj) px py, e, hApp, hMono])
  else (#[ec], mkApp (mkConst ``AtomSep.Entails.refl) e)
private meta partial def pullIdxFrontI (xs : Array Expr) (idx : Nat) : Array Expr × Expr :=
  if idx == 0 || xs.size <= 1 then (xs, mkApp (mkConst ``AtomSep.Entails.refl) (mkSepChainI xs))
  else
    let head := xs[0]!; let tail := xs.extract 1 xs.size
    let (pulledTail, hTail) := pullIdxFrontI tail (idx - 1)
    let pulled := pulledTail[0]!; let rest := pulledTail.extract 1 pulledTail.size
    let tailOrig := mkSepChainI tail; let tailNew := mkSepChainI pulledTail
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[head, tailOrig, tailNew, hTail]
    if rest.isEmpty then
      (#[pulled, head], mkAppN (mkConst ``AtomSep.Entails.trans)
        #[mkApp2 (mkConst ``AtomSep.sepConj) head tailOrig, mkApp2 (mkConst ``AtomSep.sepConj) head pulled,
          mkApp2 (mkConst ``AtomSep.sepConj) pulled head, hMono, mkApp2 (mkConst ``sep_swap_pair) head pulled])
    else
      let restChain := mkSepChainI rest; let outArr := #[pulled, head] ++ rest
      (outArr, mkAppN (mkConst ``AtomSep.Entails.trans)
        #[mkApp2 (mkConst ``AtomSep.sepConj) head tailOrig, mkApp2 (mkConst ``AtomSep.sepConj) head tailNew,
          mkSepChainI outArr, hMono, mkApp3 (mkConst ``sep_swap_head) head pulled restChain])
private meta partial def permRightChainsI (src tgt : Array Expr) : MetaM Expr := do
  if tgt.size <= 1 then return mkApp (mkConst ``AtomSep.Entails.refl) (mkSepChainI src)
  let t0 := tgt[0]!; let mut foundIdx? : Option Nat := none
  for i in [:src.size] do if src[i]! == t0 then foundIdx? := some i; break
  if foundIdx?.isNone then
    for i in [:src.size] do
      if src[i]!.getAppFn == t0.getAppFn && (← withReducible (isDefEq src[i]! t0)) then foundIdx? := some i; break
  let some idx := foundIdx? | throwError m!"permRightChainsI: missing atom {t0}"
  let (pulledArr, hPull) := pullIdxFrontI src idx
  let srcRest := pulledArr.extract 1 pulledArr.size; let tgtRest := tgt.extract 1 tgt.size
  let hRest ← permRightChainsI srcRest tgtRest
  let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[pulledArr[0]!, mkSepChainI srcRest, mkSepChainI tgtRest, hRest]
  return mkAppN (mkConst ``AtomSep.Entails.trans) #[mkSepChainI src, mkSepChainI pulledArr, mkSepChainI tgt, hPull, hMono]
meta def proveDirectPermI (preNorm targetUnfolded : Expr) : MetaM Expr := do
  let (srcAtoms, hTo) := reassocToRightI preNorm; let (tgtAtoms, hFrom) := reassocFromRightI targetUnfolded
  let hPerm ← permRightChainsI srcAtoms tgtAtoms
  let srcChain := mkSepChainI srcAtoms; let tgtChain := mkSepChainI tgtAtoms
  return mkAppN (mkConst ``AtomSep.Entails.trans) #[preNorm, srcChain, targetUnfolded, hTo,
    mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, tgtChain, targetUnfolded, hPerm, hFrom]]
meta def evalClosedBv64Off? (e : Expr) : MetaM (Option Nat) := do
  return (← AtomSep.SymExecImpl.evalClosedBitVecNat? 64 e.cleanupAnnotations).map BitVec.toNat
meta def parseSpAddOffExt? (sp addr : Expr) : MetaM (Option Nat) := do
  let ac := addr.cleanupAnnotations
  if ac.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := (ac.getArg! 4).cleanupAnnotations; let rhs := ac.getArg! 5
    if lhs == sp.cleanupAnnotations then return (← evalClosedBv64Off? rhs)
    if lhs.isAppOfArity ``HAdd.hAdd 6 && (lhs.getArg! 4).cleanupAnnotations == sp.cleanupAnnotations then
      if let some b ← evalClosedBv64Off? (lhs.getArg! 5) then
        if let some imm ← evalClosedBv64Off? rhs then return some (b + imm)
  return none
meta def mkCanonSpOff (sp : Expr) (off : Nat) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[sp, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
meta def mkDecideBnd64 (sz : Nat) : MetaM Expr := do
  mkDecideProof (← mkAppM ``LE.le #[mkNatLit sz, mkNatLit (2 ^ 64)])

elab "sponge_with_sub" ppSpace hCalStx:term:max : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let hCal ← elabTerm hCalStx none
    let calTy ← whnf (← inferType hCal)
    let ctxExpr := calTy.getArg! 0; let subLoaded := calTy.getArg! 1
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let atoms := collectAtomsI preActual
    let mut ctxAtom? : Option Expr := none; let mut others : Array Expr := #[]
    for a in atoms do
      if ctxAtom?.isNone && a.cleanupAnnotations.isAppOfArity ``Encaps1Defs.Encaps1LoadedCtx 1 then
        ctxAtom? := some a; continue
      others := others.push a
    let some cAtom := ctxAtom? | throwError "sponge_with_sub: missing Encaps1LoadedCtx"
    let restChain := mkSepChainI others
    let pulled := mkApp2 (mkConst ``AtomSep.sepConj) cAtom restChain; let hPerm ← proveDirectPermI preActual pulled
    let dupPair := mkApp2 (mkConst ``AtomSep.sepConj) cAtom subLoaded
    let hDup ← mkAppM ``Encaps1Defs.dup_ctx_roData #[hCal]; let midPre := mkApp2 (mkConst ``AtomSep.sepConj) dupPair restChain
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[ctxExpr, dupPair, restChain, hDup]
    let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, pulled, midPre, hPerm, hMono]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc midPre post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, midPre, post, hFull, mCont])
    replaceMainGoal [mCont.mvarId!]
meta def mkSpOffEqAddr (sp addr : Expr) (off : Nat) : MetaM Expr := do
  let canon ← mkCanonSpOff sp off; let ac := addr.cleanupAnnotations
  if ac.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := (ac.getArg! 4).cleanupAnnotations
    if lhs.isAppOfArity ``HAdd.hAdd 6 && (lhs.getArg! 4).cleanupAnnotations == sp.cleanupAnnotations then
      if let some b ← evalClosedBv64Off? (lhs.getArg! 5) then
        if let some imm ← evalClosedBv64Off? (ac.getArg! 5) then
          if b + imm == off then
            return mkAppN (mkConst ``sp_add_split)
              #[sp, mkNatLit off, mkNatLit b, mkNatLit imm, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit off)]
  mkExpectedTypeHint (← mkEqRefl canon) (← mkEq canon addr)
meta def initRateSpecs : Array (Nat × Nat × Nat) := #[
    (0, 2224, 16), (0, 2240, 16), (0, 2256, 16), (0, 2272, 16), (0, 2288, 16), (0, 2304, 16), (0, 2320, 16), (0, 2336, 16), (0, 2352, 16),
    (0, 2368, 16), (0, 2384, 8), (2224, 168, 16), (2224, 184, 16), (2224, 200, 16), (2224, 216, 16), (2224, 232, 16), (2224, 248, 16), (0, 2488, 32),
    (2488, 32, 32), (0, 2552, 8), (0, 2560, 16), (0, 2576, 16), (0, 2592, 16), (0, 2608, 16), (0, 2624, 16), (0, 2640, 16), (0, 2656, 16),
    (0, 2672, 16), (0, 2688, 16), (0, 2704, 16), (0, 2720, 8), (2488, 240, 32), (2488, 272, 32), (2488, 304, 32), (2488, 336, 32), (2488, 368, 32),
    (0, 2888, 8), (0, 2896, 16), (0, 2912, 16), (0, 2928, 16), (0, 2944, 16), (0, 2960, 16), (0, 2976, 16), (0, 2992, 16), (0, 3008, 16),
    (0, 3024, 16), (0, 3040, 16), (0, 3056, 8), (2488, 576, 32), (2488, 608, 32), (2488, 640, 32), (2488, 672, 32), (2488, 704, 32), (0, 3224, 8),
    (0, 3232, 16), (0, 3248, 16), (0, 3264, 16), (0, 3280, 16), (0, 3296, 16), (0, 3312, 16), (0, 3328, 16), (0, 3344, 16), (0, 3360, 16),
    (0, 3376, 16), (0, 3392, 8), (2488, 912, 32), (2488, 944, 32), (2488, 976, 32), (2488, 1008, 32), (2488, 1040, 16), (2488, 1056, 16), (0, 3560, 8),
    (0, 3568, 16), (0, 3584, 16), (0, 3600, 16), (0, 3616, 16), (0, 3632, 16), (0, 3648, 16), (0, 3664, 16), (0, 3680, 16), (0, 3696, 16),
    (0, 3712, 16), (0, 3728, 8)
]
meta def refillRateSpecs : Array (Nat × Nat × Nat) := #[
    (0, 14016, 16), (0, 14032, 16), (0, 14048, 16), (0, 14064, 16), (0, 14080, 16), (0, 14096, 16), (0, 14112, 16), (0, 14128, 16), (0, 14144, 16),
    (0, 14160, 16), (0, 14176, 8), (14016, 168, 16), (14016, 184, 16), (14016, 200, 16), (14016, 216, 16), (14016, 232, 16), (14016, 248, 16), (0, 14280, 32),
    (14280, 32, 32), (0, 14344, 8), (0, 14352, 16), (0, 14368, 16), (0, 14384, 16), (0, 14400, 16), (0, 14416, 16), (0, 14432, 16), (0, 14448, 16),
    (0, 14464, 16), (0, 14480, 16), (0, 14496, 16), (0, 14512, 8)
]
meta partial def splitUninitSpecsAux (sp : Expr) (specs : Array (Nat × Nat × Nat)) (idx curOff remSz : Nat) :
    MetaM (Expr × Expr) := do
  let (b, imm, sz) := specs[idx]!
  let targetAddr ←
    if b == 0 then mkCanonSpOff sp imm
    else mkAppM ``HAdd.hAdd #[← mkCanonSpOff sp b, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit imm)]
  let atomE := mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit sz)
  let hAddr ← mkSpOffEqAddr sp targetAddr curOff
  if idx + 1 == specs.size then
    return (atomE, mkAppN (mkConst ``split_uninit_last) #[sp, targetAddr, mkNatLit curOff, mkNatLit sz, hAddr])
  else
    let mid := curOff + sz; let sz2 := remSz - sz
    let (restE, hRest) ← splitUninitSpecsAux sp specs (idx + 1) mid sz2
    let resE := mkApp2 (mkConst ``AtomSep.sepConj) atomE restE
    let hMid := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit mid)
    let hSum := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit remSz)
    return (resE, mkAppN (mkConst ``split_uninit_cons)
      #[sp, targetAddr, mkNatLit curOff, mkNatLit mid, mkNatLit sz, mkNatLit sz2, mkNatLit remSz,
        restE, hAddr, hMid, hSum, ← mkDecideBnd64 remSz, hRest])
meta def runSplitRateUninit (sp : Expr) (startOff totalSz : Nat) (specs : Array (Nat × Nat × Nat)) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let atoms := collectAtomsI preActual
    let mut targetAtom? : Option Expr := none; let mut others : Array Expr := #[]
    for a in atoms do
      let ac := a.cleanupAnnotations
      if targetAtom?.isNone && ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
        if let some offN ← parseSpAddOffExt? sp (ac.getArg! 0) then
          if offN == startOff then targetAtom? := some a; continue
      others := others.push a
    let some uAtom := targetAtom? | throwError m!"split_rate_uninit: missing ptsToUninit at {startOff}"
    let pulled := mkSepChainI (#[uAtom] ++ others); let hPerm ← proveDirectPermI preActual pulled
    let (splitChain, hSplit) ← splitUninitSpecsAux sp specs 0 startOff totalSz
    let restChain := mkSepChainI others; let finalPre := mkApp2 (mkConst ``AtomSep.sepConj) splitChain restChain
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[uAtom, splitChain, restChain, hSplit]
    let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, pulled, finalPre, hPerm, hMono]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc finalPre post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, finalPre, post, hFull, mCont])
    replaceMainGoal [mCont.mvarId!]

elab "init_split_uninit_8b0" ppSpace spStx:term:max : tactic => withMainContext do
  runSplitRateUninit (← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))) 0x8b0 0x5e8 initRateSpecs

elab "init_split_uninit_36c0" ppSpace spStx:term:max : tactic => withMainContext do
  runSplitRateUninit (← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))) 0x36c0 0x1f8 refillRateSpecs

elab "sponge_focus_offs_ext" ppSpace spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let keepOffs : Array Nat := offsStx.getElems.map (·.getNat)
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut keepAtoms : Array Expr := #[]; let mut frameAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let keep ←
          if (ac.isAppOfArity ``CodeAtomLoaded 2 && (ac.getArg! 0).cleanupAnnotations.isAppOfArity ``Ntt768SimdBase.subAtom 2) ||
             ac.isAppOfArity ``AtomSep.regsOwn 1 then pure true
          else if ac.isAppOfArity ``AtomSep.ptsTo 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
            match ← parseSpAddOffExt? sp (ac.getArg! 0) with
            | some offN => pure (keepOffs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainI frameAtoms; let targetPre := mkSepChainI (keepAtoms.push rChain)
      let hPerm ← proveDirectPermI preActual targetPre
      let subTy ← withLocalDeclD `R_bg (mkConst ``AtomSep.SepProp) fun rVar => do
        withLocalDeclD `hR_bg (← mkEq rVar rChain) fun hEqVar =>
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc (mkSepChainI (keepAtoms.push rVar)) post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre)
        #[onExit, pc, preActual, targetPre, post, hPerm, mkApp2 mSub rChain (← mkEqRefl rChain)])
      replaceMainGoal [mSub.mvarId!]
meta partial def normRateInTree (sp : Expr) (lo hi : Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let rl ← normRateInTree sp lo hi l; let rr ← normRateInTree sp lo hi r
    match rl, rr with
    | none, none => return none
    | some (l', hl), none => return some (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[r, l, l', hl])
    | none, some (r', hr) => return some (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[l, r, r', hr])
    | some (l', hl), some (r', hr) => return some (mkApp2 (mkConst ``AtomSep.sepConj) l' r', mkAppN (mkConst ``AtomSep.sepConj_mono) #[l, l', r, r', hl, hr])
  if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let addr := ec.getArg! 0; let bs := (ec.getArg! 2).cleanupAnnotations
    let some off ← parseSpAddOffExt? sp addr | return none
    if off < lo || hi <= off then return none
    if bs.isAppOfArity ``HAppend.hAppend 6 then
      let b0 := (bs.getArg! 4).cleanupAnnotations; let b1 := (bs.getArg! 5).cleanupAnnotations
      if b0.isAppOfArity ``Arm64.leBytes128 1 && b1.isAppOfArity ``Arm64.leBytes128 1 then
        let off16 := off + 16; let c0 ← mkCanonSpOff sp off; let c16 ← mkCanonSpOff sp off16
        let hSplit := mkAppN (mkConst ``split_stp128_gen) #[sp, addr, mkNatLit off, mkNatLit off16,
          b0.appArg!, b1.appArg!, ← mkSpOffEqAddr sp addr off, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit off16)]
        let mid := mkApp2 (mkConst ``AtomSep.sepConj)
          (mkApp3 (mkConst ``AtomSep.ptsTo) c0 (mkConst ``AtomSep.Dfrac.full) b0)
          (mkApp3 (mkConst ``AtomSep.ptsTo) c16 (mkConst ``AtomSep.Dfrac.full) b1)
        if let some (fin, hFin) ← normRateInTree sp lo hi mid then
          return some (fin, mkAppN (mkConst ``AtomSep.Entails.trans) #[e, mid, fin, hSplit, hFin])
        return some (mid, hSplit)
    if bs.isAppOfArity ``Arm64.leBytes128 1 then
      let v := bs.appArg!.cleanupAnnotations
      let isZ1 := v.isAppOfArity ``Ntt768SimdBase.simdZip1_2d 2
      let isZ2 := v.isAppOfArity ``Ntt768SimdBase.simdZip2_2d 2
      if isZ1 || isZ2 then
        let d0 := (v.getArg! 0).cleanupAnnotations; let d1 := (v.getArg! 1).cleanupAnnotations
        if d0.isAppOfArity ``KeccakNeonDefs.dualLane 3 && d1.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := d0.getArg! 0; let s1 := d0.getArg! 1; let k0 := d0.getArg! 2; let k1 := d1.getArg! 2
          let st := if isZ1 then s0 else s1; let off8 := off + 8
          let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
          let u0 ← mkAppM ``unpackLane64 #[mkAppN (mkConst ``List.getD [Level.zero]) #[mkApp (mkConst ``BitVec) (mkNatLit 64), st, k0, z64]]
          let u1 ← mkAppM ``unpackLane64 #[mkAppN (mkConst ``List.getD [Level.zero]) #[mkApp (mkConst ``BitVec) (mkNatLit 64), st, k1, z64]]
          let out := mkApp2 (mkConst ``AtomSep.sepConj)
            (mkApp3 (mkConst ``AtomSep.ptsTo) (← mkCanonSpOff sp off) (mkConst ``AtomSep.Dfrac.full) u0)
            (mkApp3 (mkConst ``AtomSep.ptsTo) (← mkCanonSpOff sp off8) (mkConst ``AtomSep.Dfrac.full) u1)
          let thm := if isZ1 then ``norm_zip1_store else ``norm_zip2_store
          return some (out, mkAppN (mkConst thm) #[sp, addr, mkNatLit off, mkNatLit off8, s0, s1, k0, k1,
            ← mkSpOffEqAddr sp addr off, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit off8)])
    if bs.isAppOfArity ``Arm64.leBytes64 1 then
      let w := bs.appArg!.cleanupAnnotations; let c0 ← mkCanonSpOff sp off; let ha ← mkSpOffEqAddr sp addr off
      let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      if w.isAppOfArity ``BitVec.truncate 3 then
        let arg := (w.getArg! 2).cleanupAnnotations
        if arg.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := arg.getArg! 0; let s1 := arg.getArg! 1; let k := arg.getArg! 2
          let u ← mkAppM ``unpackLane64 #[mkAppN (mkConst ``List.getD [Level.zero]) #[mkApp (mkConst ``BitVec) (mkNatLit 64), s0, k, z64]]
          return some (mkApp3 (mkConst ``AtomSep.ptsTo) c0 (mkConst ``AtomSep.Dfrac.full) u,
            mkAppN (mkConst ``norm_lo_trunc_store) #[sp, addr, mkNatLit off, s0, s1, k, ha])
        if arg.isAppOfArity ``BitVec.zeroExtend 3 then
          let inner := (arg.getArg! 2).cleanupAnnotations
          if inner.isAppOfArity ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 2 then
            let dl := (inner.getArg! 0).cleanupAnnotations
            if dl.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
              let s0 := dl.getArg! 0; let s1 := dl.getArg! 1; let k := dl.getArg! 2
              let u ← mkAppM ``unpackLane64 #[mkAppN (mkConst ``List.getD [Level.zero]) #[mkApp (mkConst ``BitVec) (mkNatLit 64), s1, k, z64]]
              return some (mkApp3 (mkConst ``AtomSep.ptsTo) c0 (mkConst ``AtomSep.Dfrac.full) u,
                mkAppN (mkConst ``norm_zext_lane1_store) #[sp, addr, mkNatLit off, s0, s1, k, ha])
      if w.isAppOfArity ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 2 then
        let dl := (w.getArg! 0).cleanupAnnotations
        if dl.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := dl.getArg! 0; let s1 := dl.getArg! 1; let k := dl.getArg! 2
          let fin0 ← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) (mkNatLit 2)), some (mkNatLit 0), none]
          let isZero ← isDefEq (w.getArg! 1) fin0
          let st := if isZero then s0 else s1
          let thm := if isZero then ``norm_lane0_store else ``norm_lane1_store
          let u ← mkAppM ``unpackLane64 #[mkAppN (mkConst ``List.getD [Level.zero]) #[mkApp (mkConst ``BitVec) (mkNatLit 64), st, k, z64]]
          return some (mkApp3 (mkConst ``AtomSep.ptsTo) c0 (mkConst ``AtomSep.Dfrac.full) u,
            mkAppN (mkConst thm) #[sp, addr, mkNatLit off, s0, s1, k, ha])
    return none
  return none

elab "sponge_norm_rate_stores" ppSpace spStx:term:max ppSpace loStx:num ppSpace hiStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
      let some (pre', hEnt) ← normRateInTree sp loStx.getNat hiStx.getNat pre
        | throwError "sponge_norm_rate_stores: no stores matched"
      let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mNext])
      replaceMainGoal [mNext.mvarId!]
meta partial def fold21Aux (sp st : Expr) (blkOff k : Nat) : MetaM (Expr × Expr × Nat × Expr × Expr) := do
  let curOff := blkOff + 8 * k
  let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
  let wE := mkAppN (mkConst ``List.getD [Level.zero]) #[mkApp (mkConst ``BitVec) (mkNatLit 64), st, mkNatLit k, z64]
  let bsE ← mkAppM ``unpackLane64 #[wE]; let cOff ← mkCanonSpOff sp curOff
  let atomE := mkApp3 (mkConst ``AtomSep.ptsTo) cOff (mkConst ``AtomSep.Dfrac.full) bsE
  if k == 20 then
    return (atomE, bsE, 8, mkApp (mkConst ``unpackLane64_len) wE, mkApp (mkConst ``AtomSep.Entails.refl) atomE)
  else
    let nextOff := curOff + 8
    let (restChain, restBs, restLen, hRestLen, hRest) ← fold21Aux sp st blkOff (k + 1)
    let inChain := mkApp2 (mkConst ``AtomSep.sepConj) atomE restChain
    let midChain := mkApp2 (mkConst ``AtomSep.sepConj) atomE
      (mkApp3 (mkConst ``AtomSep.ptsTo) (← mkCanonSpOff sp nextOff) (mkConst ``AtomSep.Dfrac.full) restBs)
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[atomE, restChain, midChain.appArg!, hRest]
    let fullBs ← mkAppM ``HAppend.hAppend #[bsE, restBs]; let newLen := 8 + restLen
    let outPts := mkApp3 (mkConst ``AtomSep.ptsTo) cOff (mkConst ``AtomSep.Dfrac.full) fullBs
    let h8 := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit nextOff)
    let hMerge := mkAppN (mkConst ``merge_ptsTo8_cons)
      #[sp, mkNatLit curOff, mkNatLit nextOff, mkNatLit restLen, wE, restBs, hRestLen, ← mkDecideBnd64 newLen, h8]
    let hNewLen := mkAppN (mkConst ``len_append_unpack8)
      #[wE, restBs, mkNatLit restLen, mkNatLit newLen, hRestLen,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit newLen)]
    return (inChain, fullBs, newLen, hNewLen, mkAppN (mkConst ``AtomSep.Entails.trans) #[inChain, midChain, outPts, hMono, hMerge])

elab "sponge_fold_rate168" ppSpace spStx:term:max ppSpace offStx:num ppSpace stStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let st ← elabTerm stStx (some (mkConst ``KeccakState)); let blkOff := offStx.getNat
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut laneMap : Std.HashMap Nat Expr := {}; let mut others : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``AtomSep.ptsTo 3 then
          if let some offN ← parseSpAddOffExt? sp (ac.getArg! 0) then
            if blkOff ≤ offN && offN < blkOff + 168 && (offN - blkOff) % 8 == 0 then
              laneMap := laneMap.insert ((offN - blkOff) / 8) a; continue
        others := others.push a
      if laneMap.size != 21 then throwError m!"sponge_fold_rate168: expected 21 lanes at {blkOff}, found {laneMap.size}"
      let mut laneAtoms : Array Expr := #[]
      for k in [0:21] do laneAtoms := laneAtoms.push (laneMap.getD k default)
      let (_, fullBs, _, _, hFold21) ← fold21Aux sp st blkOff 0
      let restChain := mkSepChainI others
      let pulledPre := mkApp2 (mkConst ``AtomSep.sepConj) (mkSepChainI laneAtoms) restChain
      let hPerm ← proveDirectPermI preActual pulledPre
      let cOff ← mkCanonSpOff sp blkOff
      let midPts := mkApp3 (mkConst ``AtomSep.ptsTo) cOff (mkConst ``AtomSep.Dfrac.full) fullBs
      let ratePts := mkApp3 (mkConst ``AtomSep.ptsTo) cOff (mkConst ``AtomSep.Dfrac.full) (mkApp2 (mkConst ``keccakExtractRate) (mkNatLit 21) st)
      let hFin := mkAppN (mkConst ``finish_rate168) #[sp, mkNatLit blkOff, st, fullBs, mkApp (mkConst ``keccakExtractRate_21_right) st]
      let hBlk := mkAppN (mkConst ``AtomSep.Entails.trans) #[mkSepChainI laneAtoms, midPts, ratePts, hFold21, hFin]
      let finalPre := mkApp2 (mkConst ``AtomSep.sepConj) ratePts restChain
      let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[mkSepChainI laneAtoms, ratePts, restChain, hBlk]
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, pulledPre, finalPre, hPerm, hMono]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc finalPre post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, finalPre, post, hFull, mCont])
      replaceMainGoal [mCont.mvarId!]
meta def mkCanonRangeAtom (sp : Expr) (off sz : Nat) (atom : Expr) : MetaM Expr := do
  let cAddr ← mkCanonSpOff sp off; let ac := atom.cleanupAnnotations
  if ac.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
    return mkApp (mkConst ``SampleNttLoopKeccakBase.scratchSlot) cAddr
  if ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
    return mkApp2 (mkConst ``AtomSep.ptsToUninit) cAddr (mkNatLit sz)
  return mkApp3 (mkConst ``AtomSep.ptsTo) cAddr (mkConst ``AtomSep.Dfrac.full) (ac.getArg! 2)
meta def mkAtomFreeBupd (sp atom : Expr) (off : Nat) : TacticM (Nat × Expr) := do
  let ac := atom.cleanupAnnotations; let cAddr ← mkCanonSpOff sp off
  if ac.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
    return (16, mkApp (mkConst ``scratchSlot_to_uninit) cAddr)
  if ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
    let some sz := (ac.getArg! 1).rawNatLit? | throwError m!"non-lit ptsToUninit size {ac}"
    return (sz, mkApp (mkConst ``AtomSep.bupd_intro) (mkApp2 (mkConst ``AtomSep.ptsToUninit) cAddr (mkNatLit sz)))
  if ac.isAppOfArity ``AtomSep.ptsTo 3 then
    let bs := (ac.getArg! 2).cleanupAnnotations
    if bs.isAppOfArity ``Arm64.leBytes128 1 then return (16, mkApp2 (mkConst ``free_leBytes128) cAddr bs.appArg!)
    if bs.isAppOfArity ``Arm64.leBytes64 1 then return (8, mkApp2 (mkConst ``free_leBytes64) cAddr bs.appArg!)
    if bs.isAppOfArity ``shake128FirstBlocks 2 then return (504, mkApp2 (mkConst ``free_shake128_3) cAddr (bs.getArg! 0))
    if bs.isAppOfArity ``shake128BlockAt 2 then return (168, mkApp3 (mkConst ``free_shake128_1) cAddr (bs.getArg! 0) (bs.getArg! 1))
    if bs.isAppOfArity ``packHalfwordsLE 1 then
      let hws := bs.appArg!
      let mH ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[hws]) (mkNatLit 272))
      discard <| evalTacticAt (← `(tactic| first | assumption | simp)) mH.mvarId!
      return (544, mkApp3 (mkConst ``free_packHalfwords272) cAddr hws (← instantiateMVars mH))
  throwError m!"sponge_free_range: unsupported atom {atom} at {off}"
meta partial def buildFreeChainAux (sp rRest : Expr) (items : Array (Nat × Nat × Expr × Expr)) (idx remSz : Nat) :
    MetaM Expr := do
  let (off, sz, aE, hFree) := items[idx]!; let canonA ← mkCanonRangeAtom sp off sz aE
  if idx + 1 == items.size then
    return mkAppN (mkConst ``merge_free_last) #[sp, mkNatLit off, mkNatLit sz, canonA, rRest, hFree]
  else
    let mid := off + sz; let sz2 := remSz - sz
    let hSub ← buildFreeChainAux sp rRest items (idx + 1) sz2
    let mut restChain := rRest; let mut j := items.size
    while j > idx + 1 do
      j := j - 1; let (oj, sj, aj, _) := items[j]!
      restChain := mkApp2 (mkConst ``AtomSep.sepConj) (← mkCanonRangeAtom sp oj sj aj) restChain
    let hMid := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit mid)
    let hSum := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit remSz)
    return mkAppN (mkConst ``merge_free_cons)
      #[sp, mkNatLit off, mkNatLit mid, mkNatLit sz, mkNatLit sz2, mkNatLit remSz,
        canonA, restChain, rRest, hFree, hSub, hMid, hSum, ← mkDecideBnd64 remSz]

elab "sponge_free_range" ppSpace spStx:term:max ppSpace loStx:num ppSpace hiStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let lo := loStx.getNat; let hi := hiStx.getNat
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut inRange : Array (Nat × Nat × Expr × Expr) := #[]; let mut keep : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let addr? :=
          if ac.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 ||
             ac.isAppOfArity ``AtomSep.ptsToUninit 2 || ac.isAppOfArity ``AtomSep.ptsTo 3 then some (ac.getArg! 0)
          else none
        if let some ad := addr? then
          if let some offN ← parseSpAddOffExt? sp ad then
            if lo ≤ offN && offN < hi then
              let (sz, hFree) ← mkAtomFreeBupd sp a offN
              inRange := inRange.push (offN, sz, a, hFree); continue
        keep := keep.push a
      let sorted := inRange.qsort (fun x y => x.1 < y.1)
      let mut cur := lo
      for (o, s, _, _) in sorted do
        if o != cur then throwError m!"sponge_free_range: gap/overlap at {cur} vs {o} in [{lo}..{hi})"
        cur := cur + s
      if cur != hi then throwError m!"sponge_free_range: ended at {cur} != {hi}"
      let keepChain := mkSepChainI keep; let mut canonChain := keepChain; let mut k := sorted.size
      while k > 0 do
        k := k - 1; let (ok, sk, ak, _) := sorted[k]!
        canonChain := mkApp2 (mkConst ``AtomSep.sepConj) (← mkCanonRangeAtom sp ok sk ak) canonChain
      let hPerm ← proveDirectPermI preActual canonChain; let totalSz := hi - lo
      let hBupd ← buildFreeChainAux sp keepChain sorted 0 totalSz
      let finalUninit := mkApp2 (mkConst ``AtomSep.ptsToUninit) (← mkCanonSpOff sp lo) (mkNatLit totalSz)
      let finalPre := mkApp2 (mkConst ``AtomSep.sepConj) finalUninit keepChain
      let hUpdFull := mkAppN (mkConst ``AtomSep.Entails.trans)
        #[preActual, canonChain, mkApp (mkConst ``AtomSep.bupd) finalPre, hPerm, hBupd]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc finalPre post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.bupd_left) #[onExit, pc, preActual, finalPre, post, hUpdFull, mCont])
      replaceMainGoal [mCont.mvarId!]

elab "sponge_fold_3blocks" ppSpace spStx:term:max ppSpace o0Stx:num ppSpace seedStx:term:max ppSpace rStx:term:max ppSpace cStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let seed ← elabTerm seedStx none; let rE ← elabTerm rStx (some (mkConst ``Nat))
      let o0 := o0Stx.getNat; let o1 := o0 + 168; let o2 := o0 + 336; let cN := cStx.getNat
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut m0? : Option Expr := none; let mut m1? : Option Expr := none; let mut m2? : Option Expr := none
      let mut others : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``AtomSep.ptsTo 3 then
          if let some offN ← parseSpAddOffExt? sp (ac.getArg! 0) then
            if offN == o0 && m0?.isNone then m0? := some a; continue
            if offN == o1 && m1?.isNone then m1? := some a; continue
            if offN == o2 && m2?.isNone then m2? := some a; continue
        others := others.push a
      let (some a0, some a1, some a2) := (m0?, m1?, m2?) | throwError "sponge_fold_3blocks: missing blocks"
      let restChain := mkSepChainI others
      let pulled := mkSepChainI (#[a0, a1, a2] ++ others)
      let hPerm ← proveDirectPermI preActual pulled
      let s1 := mkApp3 (mkConst ``sAbs) seed rE (mkNatLit cN)
      let s2 := mkApp (mkConst ``keccakF1600) s1; let s3 := mkApp (mkConst ``keccakF1600) s2
      let hStep := mkAppN (mkConst ``fold_3blocks_entails)
        #[sp, mkNatLit o0, mkNatLit o1, mkNatLit o2, seed, rE, mkNatLit cN, s1, s2, s3, restChain,
          ← mkEqRefl s1, ← mkEqRefl s2, ← mkEqRefl s3,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit o1),
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit o2)]
      let hEntTy ← inferType hStep
      let finalPre := hEntTy.appArg!
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, pulled, finalPre, hPerm, hStep]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc finalPre post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, finalPre, post, hFull, mCont])
      replaceMainGoal [mCont.mvarId!]

elab "sponge_fold_const_slots" ppSpace spStx:term:max ppSpace seedStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let seed ← elabTerm seedStx none
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let wantOffs : Array Nat := #[0x28, 0x30, 0x40, 0x50, 0x58, 0x60, 0x150]
      let mut slotMap : Std.HashMap Nat Expr := {}; let mut dupAtom? : Option Expr := none; let mut others : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``Encaps1Prologue.seedDupSlots 2 && dupAtom?.isNone then dupAtom? := some a; continue
        if ac.isAppOfArity ``AtomSep.ptsTo 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
          if let some offN ← parseSpAddOffExt? sp (ac.getArg! 0) then
            if wantOffs.contains offN && !slotMap.contains offN then slotMap := slotMap.insert offN a; continue
        others := others.push a
      let some dAtom := dupAtom? | throwError "sponge_fold_const_slots: missing seedDupSlots"
      let mut front : Array Expr := #[]
      for wo in wantOffs do front := front.push (slotMap.getD wo default)
      front := front.push dAtom
      let restChain := mkSepChainI others; let pulled := mkSepChainI (front ++ others)
      let hPerm ← proveDirectPermI preActual pulled
      let hStep := mkApp3 (mkConst ``fold_const_slots_entails) sp seed restChain
      let finalPre := (← inferType hStep).appArg!
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, pulled, finalPre, hPerm, hStep]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc finalPre post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, finalPre, post, hFull, mCont])
      replaceMainGoal [mCont.mvarId!]

elab "sponge_focus_with_ctx" ppSpace spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let keepOffs : Array Nat := offsStx.getElems.map (·.getNat)
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut keepAtoms : Array Expr := #[]; let mut frameAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let keep ←
          if ac.isAppOfArity ``Encaps1Defs.Encaps1LoadedCtx 1 || ac.isAppOfArity ``CodeAtomLoaded 2 || ac.isAppOfArity ``AtomSep.regsOwn 1 then pure true
          else if ac.isAppOfArity ``AtomSep.ptsTo 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
            match ← parseSpAddOffExt? sp (ac.getArg! 0) with
            | some offN => pure (keepOffs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainI frameAtoms; let targetPre := mkSepChainI (keepAtoms.push rChain)
      let hPerm ← proveDirectPermI preActual targetPre
      let subTy ← withLocalDeclD `R_bg (mkConst ``AtomSep.SepProp) fun rVar => do
        withLocalDeclD `hR_bg (← mkEq rVar rChain) fun hEqVar =>
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc (mkSepChainI (keepAtoms.push rVar)) post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre)
        #[onExit, pc, preActual, targetPre, post, hPerm, mkApp2 mSub rChain (← mkEqRefl rChain)])
      replaceMainGoal [mSub.mvarId!]

end InitMeta

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
