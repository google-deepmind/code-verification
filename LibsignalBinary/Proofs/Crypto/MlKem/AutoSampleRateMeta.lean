/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import

/-!
# Shared `SampleNTT` Rate-Unpacking, Unfocusing, & Rej-Loop `MetaM` Engine (`AutoSampleRateMeta`)

Unifies the duplicated `Array`-state rate-normalization, 21-lane rate-folding, background-frame
unfocusing, uninit-literal normalization, rejection sub-atom dropping, context focusing, and
aligned `rej_uniform` chunk stepping shared across `Encaps1Sample{Unpack,Init,Refill}`,
`Decaps768SampleNtt{Unpack,Init,Refill}`, and `FromSeedSampleNttExtract` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoSampleRateMeta

open Arm64 (PState)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches regsOwn ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (
  rejEncDecSubAtom rejEncDecRegs step_rej_chunks_ed
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure
)

theorem entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ AtomSep.Entails.refl P

theorem step_rej_chunks_ed_aligned {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {dq : AtomSep.Dfrac} {slotPtr bufPtr : BitVec 64}
    (rem : Nat) {sampled : Nat} {hws : List (BitVec 16)} {buf : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hx12 : rb.x12 = BitVec.ofNat 64 sampled) (hx13 : rb.x13 = slotPtr)
    (hx14 : rb.x14 = bufPtr + 11#64) (hx15 : rb.x15 = BitVec.ofNat 64 (rem + 1))
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id - 0x2c#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64)
            0#64 wbase' acc' x0' x1' x18' pst') ∗
          ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
        ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hrb : rb = rejEncDecRegs rb (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
      (BitVec.ofNat 64 (rem + 1)) rb.x16 rb.x17 rb.x0 rb.x1 rb.x18 rb.pstate := by
    cases rb; simp_all [rejEncDecRegs]
  refine Reaches.mono_pre ?_
    (step_rej_chunks_ed (x16 := rb.x16) (x17 := rb.x17) (x0 := rb.x0) (x1 := rb.x1)
      (x18 := rb.x18) (pst := rb.pstate) rb rem hs_le hrem hhws hbuf hbuf64 hnext)
  conv => lhs; rw [hrb]
  exact AtomSep.Entails.refl _

section MetaRateHelpers
open Lean Meta Elab Tactic
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  split_stp128_gen unpackLane64_len len_append_unpack8 norm_zip1_store norm_zip2_store
  norm_lo_trunc_store norm_lane0_store norm_lane1_store norm_zext_lane1_store
  merge_ptsTo8_cons keccakExtractRate_21_right finish_rate168
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta (
  collectAtomsI mkSepChainI proveDirectPermI parseSpAddOffExt? mkCanonSpOff mkDecideBnd64 mkSpOffEqAddr
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakExtractRate unpackLane64
)

meta partial def normRateInTreeArr (sp : Expr) (lo hi : Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let rl ← normRateInTreeArr sp lo hi l; let rr ← normRateInTreeArr sp lo hi r
    match rl, rr with
    | none, none => return none
    | some (l', hl), none => return some (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[l, l', r, hl])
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
        if let some (fin, hFin) ← normRateInTreeArr sp lo hi mid then
          return some (fin, mkAppN (mkConst ``AtomSep.Entails.trans) #[e, mid, fin, hSplit, hFin])
        return some (mid, hSplit)
    let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
    if bs.isAppOfArity ``Arm64.leBytes128 1 then
      let v := bs.appArg!.cleanupAnnotations
      let isZ1 := v.isAppOfArity ``Ntt768SimdBase.simdZip1_2d 2
      let isZ2 := v.isAppOfArity ``Ntt768SimdBase.simdZip2_2d 2
      if isZ1 || isZ2 then
        let d0 := (v.getArg! 0).cleanupAnnotations; let d1 := (v.getArg! 1).cleanupAnnotations
        if d0.isAppOfArity ``KeccakNeonDefs.dualLane 3 && d1.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := d0.getArg! 0; let s1 := d0.getArg! 1; let k0 := d0.getArg! 2; let k1 := d1.getArg! 2
          let st := if isZ1 then s0 else s1; let off8 := off + 8
          let u0 ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k0, z64]]
          let u1 ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k1, z64]]
          let out := mkApp2 (mkConst ``AtomSep.sepConj)
            (mkApp3 (mkConst ``AtomSep.ptsTo) (← mkCanonSpOff sp off) (mkConst ``AtomSep.Dfrac.full) u0)
            (mkApp3 (mkConst ``AtomSep.ptsTo) (← mkCanonSpOff sp off8) (mkConst ``AtomSep.Dfrac.full) u1)
          let thm := if isZ1 then ``norm_zip1_store else ``norm_zip2_store
          return some (out, mkAppN (mkConst thm) #[sp, addr, mkNatLit off, mkNatLit off8, s0, s1, k0, k1,
            ← mkSpOffEqAddr sp addr off, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit off8)])
    if bs.isAppOfArity ``Arm64.leBytes64 1 then
      let w := bs.appArg!.cleanupAnnotations; let c0 ← mkCanonSpOff sp off; let ha ← mkSpOffEqAddr sp addr off
      if w.isAppOfArity ``BitVec.truncate 3 then
        let arg := (w.getArg! 2).cleanupAnnotations
        if arg.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := arg.getArg! 0; let s1 := arg.getArg! 1; let k := arg.getArg! 2
          let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[s0, k, z64]]
          return some (mkApp3 (mkConst ``AtomSep.ptsTo) c0 (mkConst ``AtomSep.Dfrac.full) u,
            mkAppN (mkConst ``norm_lo_trunc_store) #[sp, addr, mkNatLit off, s0, s1, k, ha])
        if arg.isAppOfArity ``BitVec.zeroExtend 3 then
          let inner := (arg.getArg! 2).cleanupAnnotations
          if inner.isAppOfArity ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 2 then
            let dl := (inner.getArg! 0).cleanupAnnotations
            if dl.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
              let s0 := dl.getArg! 0; let s1 := dl.getArg! 1; let k := dl.getArg! 2
              let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[s1, k, z64]]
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
          let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k, z64]]
          return some (mkApp3 (mkConst ``AtomSep.ptsTo) c0 (mkConst ``AtomSep.Dfrac.full) u,
            mkAppN (mkConst thm) #[sp, addr, mkNatLit off, s0, s1, k, ha])
    return none
  return none

elab "sponge_norm_rate_stores_arr" ppSpace spStx:term:max ppSpace loStx:num ppSpace hiStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
      let some (pre', hEnt) ← normRateInTreeArr sp loStx.getNat hiStx.getNat pre
        | throwError "sponge_norm_rate_stores_arr: no stores matched"
      let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mNext])
      replaceMainGoal [mNext.mvarId!]

meta partial def fold21AuxArr (sp st : Expr) (blkOff k : Nat) : MetaM (Expr × Expr × Nat × Expr × Expr) := do
  let curOff := blkOff + 8 * k
  let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
  let wE ← mkAppM ``Array.getD #[st, mkNatLit k, z64]
  let bsE ← mkAppM ``unpackLane64 #[wE]; let cOff ← mkCanonSpOff sp curOff
  let atomE := mkApp3 (mkConst ``AtomSep.ptsTo) cOff (mkConst ``AtomSep.Dfrac.full) bsE
  if k == 20 then
    return (atomE, bsE, 8, mkApp (mkConst ``unpackLane64_len) wE, mkApp (mkConst ``AtomSep.Entails.refl) atomE)
  else
    let nextOff := curOff + 8
    let (restChain, restBs, restLen, hRestLen, hRest) ← fold21AuxArr sp st blkOff (k + 1)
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

meta def runFoldRate168Arr (permFn : Expr → Expr → MetaM Expr)
    (spStx : TSyntax `term) (offStx : TSyntax `num) (stStx : TSyntax `term) : TacticM Unit :=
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
      if laneMap.size != 21 then throwError m!"sponge_fold_rate168_arr: expected 21 lanes at {blkOff}, found {laneMap.size}"
      let mut laneAtoms : Array Expr := #[]
      for k in [0:21] do laneAtoms := laneAtoms.push (laneMap.getD k default)
      let (_, fullBs, _, _, hFold21) ← fold21AuxArr sp st blkOff 0
      let restChain := mkSepChainI others
      let pulledPre := mkApp2 (mkConst ``AtomSep.sepConj) (mkSepChainI laneAtoms) restChain
      let hPerm ← permFn preActual pulledPre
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

elab "sponge_fold_rate168_arr" ppSpace spStx:term:max ppSpace offStx:num ppSpace stStx:term:max : tactic =>
  runFoldRate168Arr proveDirectPermI spStx offStx stStx

meta partial def unfocusInTree (rFVarId : FVarId) (rChain hLeaf : Expr) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isFVar && ec.fvarId! == rFVarId then return some (rChain, hLeaf)
  else if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    if let some (r', hr) ← unfocusInTree rFVarId rChain hLeaf r then
      return some (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[l, r, r', hr])
    else if let some (l', hl) ← unfocusInTree rFVarId rChain hLeaf l then
      return some (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[l, l', r, hl])
    else return none
  else return none

elab "sponge_unfocus" ppSpace hId:ident : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let some hDecl := (← getLCtx).findFromUserName? hId.getId | throwError "sponge_unfocus: unknown hypothesis {hId}"
    let some (_, lhs, rhs) := (← instantiateMVars hDecl.type).cleanupAnnotations.eq? | throwError "sponge_unfocus: expected equality"
    let lhsC := lhs.cleanupAnnotations
    let rFVarId := lhsC.fvarId!
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let hLeaf := mkApp3 (mkConst ``entails_of_eq) lhsC rhs hDecl.toExpr
    let some (pre', hEnt) ← unfocusInTree rFVarId rhs hLeaf preActual | throwError "sponge_unfocus: not found"
    let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, pre', post, hEnt, mSub])
    replaceMainGoal [← mSub.mvarId!.tryClearMany #[hDecl.fvarId, rFVarId]]

meta partial def normUninitSpine (e : Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``AtomSep.sepConj) (← normUninitSpine (ec.getArg! 0)) (← normUninitSpine (ec.getArg! 1))
  else if ec.isAppOfArity ``AtomSep.ptsToUninit 2 then
    let bvE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (ec.getArg! 1)
    if let some bv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 64 bvE then
      return mkApp2 (mkConst ``AtomSep.ptsToUninit) (ec.getArg! 0) (mkRawNatLit bv.toNat)
  return e

elab "sponge_norm_uninit_lits" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let pre' ← normUninitSpine (tgt.getArg! 2)
    replaceMainGoal [← g.replaceTargetDefEq (mkApp4 (mkConst ``AtomSep.Reaches) (tgt.getArg! 0) (tgt.getArg! 1) pre' (tgt.getArg! 3))]

elab "sponge_perm" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    g.assign (← proveDirectPermI (tgt.getArg! 0) (tgt.getArg! 1))
    replaceMainGoal []

meta partial def dropCodeAtomInTree (atomConst : Name) (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let (l', hl) ← dropCodeAtomInTree atomConst l; let (r', hr) ← dropCodeAtomInTree atomConst r
    let mid := mkApp2 (mkConst ``AtomSep.sepConj) l' r'
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[l, l', r, r', hl, hr]
    let isMatch := fun (x : Expr) =>
      let xc := x.cleanupAnnotations
      xc.isAppOfArity ``CodeAtomLoaded 2 && (xc.getArg! 0).cleanupAnnotations.isConstOf atomConst
    if isMatch l' then
      return (r', mkAppN (mkConst ``AtomSep.Entails.trans) #[e, mid, r', hMono, mkApp2 (mkConst ``AtomSep.sepConj_elim_right) l' r'])
    if isMatch r' then
      return (l', mkAppN (mkConst ``AtomSep.Entails.trans) #[e, mid, l', hMono, mkApp2 (mkConst ``AtomSep.sepConj_elim_left) l' r'])
    return (mid, hMono)
  return (e, mkApp (mkConst ``AtomSep.Entails.refl) e)

meta def runDropCodeAtom (atomConst : Name) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let (pre', hEnt) ← dropCodeAtomInTree atomConst pre
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mCont])
    replaceMainGoal [mCont.mvarId!]

elab "sponge_drop_rej_sub" : tactic => runDropCodeAtom ``rejEncDecSubAtom

meta def runFocusOffs (permFn : Expr → Expr → MetaM Expr)
    (keepCode : Expr → Bool) (spStx : TSyntax `term) (offs : Array Nat) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut keepAtoms : Array Expr := #[]; let mut frameAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let keep ←
          if keepCode ac || ac.isAppOfArity ``AtomSep.regsOwn 1 then pure true
          else if ac.isAppOfArity ``AtomSep.ptsTo 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
            match ← parseSpAddOffExt? sp (ac.getArg! 0) with
            | some offN => pure (offs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainI frameAtoms; let targetPre := mkSepChainI (keepAtoms.push rChain)
      let hPerm ← permFn preActual targetPre
      let subTy ← withLocalDeclD `R_bg (mkConst ``AtomSep.SepProp) fun rVar => do
        withLocalDeclD `hR_bg (← mkEq rVar rChain) fun hEqVar =>
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc (mkSepChainI (keepAtoms.push rVar)) post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre)
        #[onExit, pc, preActual, targetPre, post, hPerm, mkApp2 mSub rChain (← mkEqRefl rChain)])
      replaceMainGoal [mSub.mvarId!]

end MetaRateHelpers

end LibsignalBinary.Proofs.Crypto.MlKem.AutoSampleRateMeta
