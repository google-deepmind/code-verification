/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import

/-!
# Micro-Sliced Sub-Atom Stepper (`Ntt1024InvSlice`)

Provides:
1. `reaches_micro_chunk`: slices a `CodeAtomLoaded bigAtom pl` window into a 128-byte micro
   `subAtom` per chunk so `symStepCore` never walks multi-kilobyte byte lists;
2. `lit_slice_bytes%` and `sym_inv_seg` stepping arbitrary relocation-free sub-atoms in `O(1)` per
   instruction (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Reaches sepConj)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)

theorem reaches_micro_chunk
    {onExit : ProcessOutcome → Prop}
    {bigAtom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {totalLen idx start len endOff : Nat} {bs : List (BitVec 8)}
    {baseStart : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (halen : bigAtom.bytes.length = totalLen)
    (hnorel : bigAtom.relocs = [])
    (halign : Nat.max bigAtom.align 4 % 4 = 0)
    (hbs : bs = (bigAtom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0)
    (hstart4 : start % 4 = 0)
    (hbnd : start + len ≤ totalLen)
    (hend : start + len = endOff)
    (hbase : pl.atomAddr bigAtom.id + BitVec.ofNat 64 start = baseStart)
    (hchunk : ∀ (plChunk : LinkPlacement),
      Reaches onExit
        (plChunk.atomAddr (subAtom idx bs).id + 0#64)
        (CodeAtomLoaded (subAtom idx bs) plChunk ∗ P)
        (fun pc' =>
          ⌜pc' = plChunk.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len⌝ ∗
          (CodeAtomLoaded (subAtom idx bs) plChunk ∗ R)))
    (hcont : Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded bigAtom pl ∗ R) post) :
    Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded bigAtom pl ∗ P) post := by
  have hrel : bigAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
    rw [hnorel]; rfl
  have hsub := codeAtomLoaded_subslice_noRelocs (atom := bigAtom) (pl := pl) (idx := idx)
    halen hbs hlen4 hstart4 halign hbnd hrel
  rw [hbase] at hsub
  rw [AtomSep.pers_dup_left (CodeAtomLoaded bigAtom pl) P]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hsub)) ?_
  have hpc0 : pl.atomAddr bigAtom.id + BitVec.ofNat 64 start =
      (shiftPl pl baseStart).atomAddr (subAtom idx bs).id + 0#64 := by
    change _ = baseStart + 0#64
    rw [BitVec.add_zero, hbase]
  conv => arg 2; rw [hpc0]
  refine Reaches.trans
    (Reaches.frame_left (CodeAtomLoaded bigAtom pl) (hchunk (shiftPl pl baseStart)))
    (fun pc' => ?_)
  rw [AtomSep.sepConj_left_comm]
  refine Reaches.pure_left (fun heq => ?_)
  subst heq
  have hpc1 : (shiftPl pl baseStart).atomAddr (subAtom idx bs).id +
      BitVec.ofNat 64 len = pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff := by
    change baseStart + BitVec.ofNat 64 len = _
    rw [← hbase, BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc1]
  exact Reaches.mono_pre (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _)) hcont

open Lean Meta Elab Tactic
open AtomSep (regsOwn)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdStep (tryStepMlkemPure?)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step (
  extractConstAtomBytes tryFastStepMVar? latchSegRegsAndFpsr
)

meta def mkBv8ListExpr (bytes : Array UInt8) (start len : Nat) : Expr := Id.run do
  let bv8Const := mkConst ``BitVec.ofNat
  let w8Raw := mkRawNatLit 8
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let nilE := mkApp (mkConst ``List.nil [0]) bv8Ty
  let consFn := mkApp (mkConst ``List.cons [0]) bv8Ty
  let mut res := nilE
  for idx in [0 : len] do
    let b := bytes[start + len - 1 - idx]!.toNat
    res := mkApp2 consFn (mkApp2 bv8Const w8Raw (mkRawNatLit b)) res
  return res

meta partial def rawifyBvLits (e : Expr) : Expr :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 then
    match (c.getArg! 0).nat?, (c.getArg! 1).nat? with
    | some w, some v => mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit (v % (2 ^ w)))
    | _, _ => e
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then
      match (ty.getArg! 0).nat?, (c.getArg! 1).nat? with
      | some w, some v => mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit (v % (2 ^ w)))
      | _, _ => e
    else e
  else
    match c with
    | .app f a =>
      let f' := rawifyBvLits f
      let a' := rawifyBvLits a
      if f' == f && a' == a then e else mkApp f' a'
    | _ => e

meta def ensureDecodeCached (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (wU32 : UInt32) : MetaM Unit := do
  let cache ← decCacheRef.get
  if cache.contains wU32 then return
  let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
  let decCall := mkApp (mkConst ``Arm64.decode) wLit
  let decW ← whnf decCall
  let res ← if decW.isAppOfArity ``Option.some 2 then
    let ie0 ← AtomSep.SymExecImpl.preReduceConcreteRegs (decW.getArg! 1)
    let ie := rawifyBvLits ie0
    let someInst := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Arm64.Instr) ie
    let hd ← mkExpectedTypeHint (← mkEqRefl someInst) (← mkEq decCall someInst)
    Pure.pure (some (ie, hd))
  else Pure.pure none
  decCacheRef.modify (·.insert wU32 res)

elab "lit_slice_bytes%" ppSpace atomId:ident ppSpace startStx:num ppSpace lenStx:num : term => do
  let start := startStx.getNat
  let len := lenStx.getNat
  let mut nm ← resolveGlobalConstNoOverload atomId
  for _ in [0 : 8] do
    let some (.const nm' _) := (← getConstInfo nm).value? | break
    nm := nm'
  let some val := (← getConstInfo nm).value? | throwError "lit_slice_bytes%: `{nm}` has no value"
  let valC := val.cleanupAnnotations
  let mut cur := if valC.isAppOfArity ``subAtom 2 then valC.getArg! 1 else valC.getArg! 3
  for _ in [0 : start] do
    unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
    unless cur.isAppOfArity ``List.cons 3 do
      throwError "lit_slice_bytes%: list shorter than start {start}"
    cur := cur.getArg! 2
  let mut arr : Array UInt8 := Array.mkEmpty len
  for _ in [0 : len] do
    unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
    unless cur.isAppOfArity ``List.cons 3 do
      throwError "lit_slice_bytes%: list shorter than start+len {start + len}"
    let some bv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1)
      | throwError "lit_slice_bytes%: non-ground byte in `{nm}`"
    arr := arr.push bv.toNat.toUInt8
    cur := cur.getArg! 2
  return mkBv8ListExpr arr 0 len

meta def ensureCodeAndRegsFront (mvarId : MVarId) : MetaM MVarId :=
  mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless ty.isAppOfArity ``Reaches 4 do return mvarId
    let onExit := ty.getArg! 0
    let pc := ty.getArg! 1
    let P := ty.getArg! 2
    let post := ty.getArg! 3
    let pC := P.cleanupAnnotations
    if pC.isAppOfArity ``sepConj 2 then
      let c0 := (pC.getArg! 0).cleanupAnnotations
      let r1 := (pC.getArg! 1).cleanupAnnotations
      if c0.isAppOfArity ``CodeAtomLoaded 2 &&
         r1.isAppOfArity ``sepConj 2 &&
         (r1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 then
        return mvarId
    let some (plExpr, atomIdExpr, _, _) ← AtomSep.SymExecImpl.parseAtomPc? pc | return mvarId
    let flat ← AtomSep.flattenSepConj P
    let some (_, ctx0, _, _, ctxIdxs0) ←
      (try some <$> AtomSep.SymExecImpl.resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none) | return mvarId
    let (regsIdx, rbExpr) ← AtomSep.SymExecImpl.findRegsOwnInAtoms flat.atoms ctxIdxs0
    let (arrGoal, _) ← AtomSep.SymExecImpl.rearrangeReachesGoal mvarId onExit pc pc none P post
      #[ctx0, mkApp (mkConst ``regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
    return arrGoal

meta def runMicroChunk (mvarId0 : MVarId) (bigAtomConst : Expr) (totalBytes : Array UInt8)
    (halenPrf hnorelPrf halignPrf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (microIdx stopOff maxByteLen : Nat) : MetaM (MVarId × Nat × Bool) := do
  let curGoal ← ensureCodeAndRegsFront
    (← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false))
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do
      throwError "sym_inv_seg: expected `Reaches` goal"
    let onExit := goalTy.getArg! 0
    let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let some (plExpr, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? pc0
      | throwError "sym_inv_seg: cannot parse PC `{pc0}`"
    if curOff >= stopOff then return (curGoal, 0, true)
    let chunkBytes := Nat.min maxByteLen (stopOff - curOff)
    let endOff := curOff + chunkBytes
    let pC := P0.cleanupAnnotations
    unless pC.isAppOfArity ``sepConj 2 do
      throwError "sym_inv_seg: expected `CodeAtomLoaded ∗ P`"
    let pRest := pC.getArg! 1
    let bsLit := mkBv8ListExpr totalBytes curOff chunkBytes
    let microIdxLit := mkNatLit microIdx
    let microAtom := mkApp2 (mkConst ``subAtom) microIdxLit bsLit
    let microBytesArr := totalBytes.extract curOff endOff
    let microLenLit := mkNatLit chunkBytes
    let startLit := mkNatLit curOff
    let endLit := mkNatLit endOff
    let totalLit := mkNatLit totalBytes.size
    let bigAddr := mkApp2 (mkConst ``LinkPlacement.atomAddr) plExpr
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) bigAtomConst)
    let rawBaseAdd ← mkAppM ``HAdd.hAdd #[bigAddr, AtomSep.SymExecImpl.mkBv64OfNat curOff]
    let (baseStart, hbase) ←
      if curOff == 0 then
        let hb := mkApp2 (mkConst ``BitVec.add_zero) (mkNatLit 64) bigAddr
        Pure.pure (bigAddr, ← mkExpectedTypeHint hb (← mkEq rawBaseAdd bigAddr))
      else
        Pure.pure (rawBaseAdd, ← mkEqRefl rawBaseAdd)
    let mRNext ← mkFreshExprMVar (mkConst ``SepProp)
    let microBytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) microAtom
    let lenCall ← mkAppM ``List.length #[microBytesExpr]
    let microHlen ← mkExpectedTypeHint (← mkEqRefl microLenLit) (← mkEq lenCall microLenLit)
    let microHnorel ← mkEqRefl (mkApp (mkConst ``List.nil [0]) (mkConst ``AtomSep.ObjLink.RelocSite))
    let microHal ← mkEqRefl (mkNatLit 0)
    let chunkLamPrf ← withLocalDeclD `plChunk (mkConst ``LinkPlacement) fun plChunkFVar => do
      let shBase := mkApp2 (mkConst ``LinkPlacement.atomAddr) plChunkFVar
        (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) microAtom)
      let microPc0 ← mkAppM ``HAdd.hAdd #[shBase, toExpr (0#64)]
      let microPcEnd ← mkAppM ``HAdd.hAdd #[shBase, AtomSep.SymExecImpl.mkBv64OfNat chunkBytes]
      let microCtx := mkApp2 (mkConst ``CodeAtomLoaded) microAtom plChunkFVar
      let microPre := mkApp2 (mkConst ``sepConj) microCtx pRest
      let microPost := Expr.lam `pc' AtomSep.SymExecImpl.bv64Type
        (mkApp2 (mkConst ``sepConj)
          (mkApp (mkConst ``AtomSep.pure)
            (mkApp3 (mkConst ``Eq [Level.one]) AtomSep.SymExecImpl.bv64Type (.bvar 0) microPcEnd))
          (mkApp2 (mkConst ``sepConj) microCtx mRNext))
        .default
      let mChunk ← mkFreshExprSyntheticOpaqueMVar
        (mkApp4 (mkConst ``Reaches) onExit microPc0 microPre microPost)
      let mut subGoal := mChunk.mvarId!
      let maxSteps := chunkBytes / 4
      let mut stepsDone := 0
      while stepsDone < maxSteps do
        let ty0 := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
        let P := ty0.getArg! 2
        let curSubOff := stepsDone * 4
        let rawOff64 := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit curSubOff)
        let pcRaw ← mkAppM ``HAdd.hAdd #[shBase, rawOff64]
        let wU32 : UInt32 :=
          microBytesArr[curSubOff]!.toUInt32 ||| (microBytesArr[curSubOff + 1]!.toUInt32 <<< 8) |||
          (microBytesArr[curSubOff + 2]!.toUInt32 <<< 16) ||| (microBytesArr[curSubOff + 3]!.toUInt32 <<< 24)
        ensureDecodeCached decCacheRef wU32
        match ← tryFastStepMVar? subGoal onExit microPost microAtom microBytesExpr microLenLit
                  microBytesArr microHlen microHnorel microHal decCacheRef pcRaw P with
        | some nextSub => subGoal := nextSub
        | none =>
          let saved ← saveState
          subGoal ← try
            AtomSep.SymExecImpl.symStepCore subGoal (isAutoLoop := false)
          catch err =>
            restoreState saved
            if let some g' ← tryStepMlkemPure? subGoal then Pure.pure g' else throw err
          subGoal ← ensureCodeAndRegsFront subGoal
        stepsDone := stepsDone + 1
      subGoal ← AtomSep.SymExecImpl.finishStepCont subGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0
        (normPcAndRegs := false) (reassocPre := true)
      subGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace subGoal (etaBareFVar := false)
      subGoal ← ensureCodeAndRegsFront subGoal
      subGoal.withContext do
        let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
        let pcE := endTy.getArg! 1
        let pE := endTy.getArg! 2
        unless pE.cleanupAnnotations.isAppOfArity ``sepConj 2 do
          throwError "sym_inv_seg: micro-chunk end state missing leading CodeAtomLoaded"
        let rTail := pE.cleanupAnnotations.getArg! 1
        if rTail.containsFVar plChunkFVar.fvarId! then
          throwError "sym_inv_seg: rTail unexpectedly depends on plChunk at {endOff}"
        unless (← isDefEq microPcEnd pcE) && (← isDefEq mRNext rTail) do
          throwError "sym_inv_seg: failed unifying micro-chunk end state at {endOff}"
        subGoal.assign (mkApp3 (mkConst ``Reaches.refl) onExit pcE pE)
      mkLambdaFVars #[plChunkFVar] (← instantiateMVars mChunk)
    let rNextVal ← instantiateMVars mRNext
    let maxSteps := chunkBytes / 4
    let stepsDone := maxSteps
    let bigBytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) bigAtomConst
    let dropExpr ← mkAppM ``List.drop #[startLit, bigBytesExpr]
    let takeExpr ← mkAppM ``List.take #[microLenLit, dropExpr]
    let hbs ← mkExpectedTypeHint (← mkEqRefl bsLit) (← mkEq bsLit takeExpr)
    let hlen4 ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[microLenLit, mkNatLit 4]) (mkNatLit 0))
    let hstart4 ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[startLit, mkNatLit 4]) (mkNatLit 0))
    let hbnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[startLit, microLenLit], totalLit])
    let hend ← mkEqRefl endLit
    let nextPc ← mkAppM ``HAdd.hAdd
      #[mkApp2 (mkConst ``LinkPlacement.atomAddr) plExpr
          (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) bigAtomConst),
        AtomSep.SymExecImpl.mkBv64OfNat endOff]
    let nextPre := mkApp2 (mkConst ``sepConj)
      (mkApp2 (mkConst ``CodeAtomLoaded) bigAtomConst plExpr) rNextVal
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre post)
    let prf := mkAppN (mkConst ``reaches_micro_chunk)
      #[onExit, bigAtomConst, plExpr, totalLit, microIdxLit, startLit, microLenLit, endLit, bsLit,
        baseStart, pRest, rNextVal, post, halenPrf, hnorelPrf, halignPrf, hbs, hlen4, hstart4,
        hbnd, hend, hbase, chunkLamPrf, mNext]
    curGoal.assign prf
    let latched ← latchSegRegsAndFpsr mNext.mvarId!
    return (latched, stepsDone, endOff >= stopOff)

meta def symInvSegCore (mvarId0 : MVarId) (atomNm : Name)
    (hlenPrf hnorelPrf halPrf : Expr) (stopOff : Nat) (maxByteLen : Nat := 128) : MetaM MVarId :=
  AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let (atomConst, rawBytes) ← extractConstAtomBytes atomNm
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
    let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    for chunkIdx in [0 : 128] do
      let (nextGoal, stepsDone, reachedStop) ←
        runMicroChunk curGoal atomConst rawBytes hlenPrf hnorelPrf halPrf decCacheRef
          (9000 + chunkIdx) stopOff maxByteLen
      curGoal := nextGoal
      if reachedStop || stepsDone == 0 then
        break
    return curGoal

elab "sym_inv_seg" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace "to" ppSpace stopStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    let atomNm ← resolveGlobalConstNoOverload atomId
    let hlen := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorel := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let hal := mkConst (← resolveGlobalConstNoOverload halId)
    let g' ← symInvSegCore g atomNm hlen hnorel hal stopStx.getNat
    replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice
