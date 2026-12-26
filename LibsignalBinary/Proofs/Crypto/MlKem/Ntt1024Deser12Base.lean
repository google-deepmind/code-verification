/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public meta import Lean
public meta import ProofLib.Arm64
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import

/-!
# Kyber-1024 `deserialize_12` Shared Algebra & `Poly16` Framing (`Ntt1024Deser12Base`)

Provides:
1. `kyber_slice_bytes%` and `sym_kyber_fast` (keeping `CodeAtomLoaded ∗ (regsOwn ∗ R)` right-associated
   across memory/GP instructions so `Ntt1024Step.tryFastStepMVar?` steps every pure AdvSIMD instruction
   directly into `Poly.SimdOps` in `O(1)`).
2. Universal `Poly16` ↔ `512`-byte buffer bridges (`polyVecPrefixBytes`, `polyPairPrefixBytes`,
   `bytesToPoly16_polyVecPrefixBytes`, `word128_readSlice16_eq_polyVec128`).
3. Pure NEON `deserialize_12` lane and polynomial bridges (`deser12RawVec`, `deser12ModVec`,
   `deser12RawPoly_spec`, `deser12ModPoly_spec`) for Round-3 Kyber-1024 (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp sepConj Entails Reaches regsOwn MachineRegs SimdRegs
  ptsTo ptsTo_append ptsToUninit ptsToUninit_add emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly Poly16 mlkemQ byteDecodeRaw byteDecodeMod bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 pack16x8 pack8x16 dup8x16 PolyVec128 vec128ToPoly16 readLE
  fin8_cases ext_lane16 lane16_pack8x16 lane16_dup8x16
  getLsbD_readLE polyVec128_bytesToPoly16 vec128ToPoly16_polyVec128 getD_vec128ToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdUshl8h simdUshlElem16 simdCmhs8h simdTbl16b
  lane16_and lane16_simdAdd8h lane16_simdUshl8h lane16_simdCmhs8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 (
  byteDecodeRaw_lt_two_pow
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  decodeCoeff16 getLsbD_decodeCoeff16 decodeCoeff16_chunk_toNat_eq_byteDecodeRaw
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom dup4x32 lane32_dup4x32
)

/-! ## 1. Sub-Atom Byte Slicing & Fast Right-Associated Stepper (`sym_kyber_fast`) -/

open Lean Meta Elab Tactic in
elab "kyber_slice_bytes%" ppSpace atomId:ident ppSpace startStx:num ppSpace lenStx:num : term => do
  let start := startStx.getNat
  let len := lenStx.getNat
  let mut nm ← resolveGlobalConstNoOverload atomId
  for _ in [0 : 8] do
    let some (.const nm' _) := (← getConstInfo nm).value? | break
    nm := nm'
  let some val := (← getConstInfo nm).value? | throwError "kyber_slice_bytes%: `{nm}` has no value"
  let valC := val.cleanupAnnotations
  let bytesExpr := if valC.isAppOfArity ``subAtom 2 then valC.getArg! 1 else valC.getArg! 3
  let mut cur := bytesExpr
  for _ in [0 : start] do
    unless cur.isAppOfArity ``List.cons 3 do
      cur ← whnf cur
    unless cur.isAppOfArity ``List.cons 3 do
      throwError "kyber_slice_bytes%: list shorter than start {start}"
    cur := cur.getArg! 2
  let mut elems : Array Nat := Array.mkEmpty len
  for _ in [0 : len] do
    unless cur.isAppOfArity ``List.cons 3 do
      cur ← whnf cur
    unless cur.isAppOfArity ``List.cons 3 do
      throwError "kyber_slice_bytes%: list shorter than start+len {start + len}"
    let hd := cur.getArg! 1
    let some bv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 hd
      | throwError "kyber_slice_bytes%: non-closed byte {hd}"
    elems := elems.push bv.toNat
    cur := cur.getArg! 2
  let bv8Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 8)
  let nilE := mkApp (mkConst ``List.nil [0]) bv8Ty
  let consFn := mkApp (mkConst ``List.cons [0]) bv8Ty
  let mut res := nilE
  for idx in [0 : elems.size] do
    let bVal := elems[elems.size - 1 - idx]!
    let bLit := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 8) (mkRawNatLit bVal)
    res := mkApp2 consFn bLit res
  return res

open Lean Meta in
meta def ensureFastLayout (mvarId : MVarId) (atomConst : Expr) : MetaM MVarId := do
  let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId (etaBareFVar := true)
  curGoal ← curGoal.withContext do
    let ty := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless ty.isAppOfArity ``Reaches 4 do return curGoal
    let (onExit, pc, P, post) := (ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3)
    let mut pcCanon := pc
    if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? pc then
      let pcC := pc.cleanupAnnotations
      if pcC.isAppOfArity ``HAdd.hAdd 6 then
        let rawOff := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit curOff)
        pcCanon := mkApp2 pcC.appFn!.appFn! (pcC.getArg! 4) rawOff
    let g1 ← if pcCanon != pc then
        curGoal.replaceTargetDefEq (mkApp4 (mkConst ``Reaches) onExit pcCanon P post)
      else pure curGoal
    let pC := P.cleanupAnnotations
    if pC.isAppOfArity ``sepConj 2 && (pC.getArg! 0).cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
       (pC.getArg! 0).cleanupAnnotations.getArg! 0 == atomConst && (pC.getArg! 1).cleanupAnnotations.isAppOfArity ``sepConj 2 &&
       ((pC.getArg! 1).cleanupAnnotations.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 then return g1
    let flat ← AtomSep.flattenSepConj P
    let mut codeIdx? : Option Nat := none
    let mut regsIdx? : Option Nat := none
    for idx in [0 : flat.atoms.size] do
      let a := flat.atoms[idx]!.cleanupAnnotations
      if codeIdx?.isNone && a.isAppOfArity ``CodeAtomLoaded 2 && a.getArg! 0 == atomConst then codeIdx? := some idx
      else if regsIdx?.isNone && a.isAppOfArity ``regsOwn 1 then regsIdx? := some idx
    let (some cIdx, some rIdx) := (codeIdx?, regsIdx?) | return g1
    let (arrGoal, _) ← AtomSep.SymExecImpl.rearrangeReachesGoal g1 onExit pcCanon pcCanon none P post
      #[flat.atoms[cIdx]!, flat.atoms[rIdx]!] flat.atoms #[cIdx, rIdx]
    AtomSep.SymExecImpl.finishStepCont arrGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0 (normPcAndRegs := false) (reassocPre := true)
  AtomSep.SymExecImpl.normGoalRegsInPlace curGoal (etaBareFVar := true)

open Lean Meta in
meta def runFastSegChunk (mvarId0 : MVarId) (atomConst atomBytesExpr segLenExpr : Expr)
    (rawBytes : Array UInt8) (hlenPrf hnorelPrf halPrf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (stopOff maxSteps : Nat) : MetaM (MVarId × Nat × Bool) := do
  let curGoal ← ensureFastLayout mvarId0 atomConst
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do throwError "sym_kyber_fast: expected `Reaches` goal"
    let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    if let some (_, _, off0, _) ← AtomSep.SymExecImpl.parseAtomPc? pc0 then
      if off0 == stopOff then return (curGoal, 0, true)
    let mPcNext ← mkFreshExprMVar AtomSep.SymExecImpl.bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``SepProp)
    let midPost := Expr.lam `pc' AtomSep.SymExecImpl.bv64Type
      (mkApp2 (mkConst ``sepConj)
        (mkApp (mkConst ``AtomSep.pure) (mkApp3 (mkConst ``Eq [Level.one]) AtomSep.SymExecImpl.bv64Type (.bvar 0) mPcNext)) mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``Reaches) onExit pc0 P0 midPost
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    while stepsDone < maxSteps do
      let ty := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pc, P) := (ty.getArg! 1, ty.getArg! 2)
      if let some (_, _, curOffCheck, _) ← subGoal.withContext (AtomSep.SymExecImpl.parseAtomPc? pc) then
        if curOffCheck == stopOff then reachedStop := true; break
      match ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step.tryFastStepMVar?
                subGoal onExit midPost atomConst atomBytesExpr segLenExpr
                rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P with
      | some nextSub =>
        subGoal := nextSub
        let nTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
        let nPc := nTy.getArg! 1
        let nPcC := nPc.cleanupAnnotations
        if nPcC.isAppOfArity ``HAdd.hAdd 6 then
          if let some (_, _, nOff, _) ← subGoal.withContext (AtomSep.SymExecImpl.parseAtomPc? nPc) then
            let rawOff := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit nOff)
            let nPcCanon := mkApp2 nPcC.appFn!.appFn! (nPcC.getArg! 4) rawOff
            if nPcCanon != nPc then
              subGoal ← subGoal.replaceTargetDefEq
                (mkApp4 (mkConst ``Reaches) onExit nPcCanon (nTy.getArg! 2) midPost)
      | none =>
        subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.stepSingleMlkemInstr subGoal
        subGoal ← ensureFastLayout subGoal atomConst
      stepsDone := stepsDone + 1
    subGoal ← AtomSep.SymExecImpl.finishStepCont subGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0
      (normPcAndRegs := false) (reassocPre := true)
    subGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace subGoal (etaBareFVar := true)
    let (pcEnd, PEnd, endHit) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pcE := endTy.getArg! 1
      let pE := endTy.getArg! 2
      let hit ← match ← AtomSep.SymExecImpl.parseAtomPc? pcE with
        | some (_, _, curOffCheck, _) => Pure.pure (curOffCheck == stopOff)
        | none => Pure.pure false
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "sym_kyber_fast: failed unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE, hit)
    if endHit then reachedStop := true
    let chunkPrf ← instantiateMVars mChunk
    let chunkTy ← instantiateMVars rawChunkTy
    let nextGoalTy := mkApp4 (mkConst ``Reaches) onExit pcEnd PEnd post
    let mNext ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at)
      #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    let cutLam := Expr.lam `_hChunk chunkTy cutBody .default
    curGoal.assign (mkApp cutLam chunkPrf)
    let latchedNext ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step.latchSegRegsAndFpsr mNext.mvarId!
    return (latchedNext, stepsDone, reachedStop)

open Lean Meta Elab Tactic in
elab "sym_kyber_fast" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace "to" ppSpace stopStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    let atomNm ← resolveGlobalConstNoOverload atomId
    let hlen := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorel := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let hal := mkConst (← resolveGlobalConstNoOverload halId)
    let stopOff := stopStx.getNat
    let g' ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let (atomConst, rawBytes) ←
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step.extractConstAtomBytes atomNm
      let segLenExpr := mkNatLit rawBytes.size
      let atomBytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst
      let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
      let mut curGoal := g
      for _ in [0 : 96] do
        let (nextGoal, stepsInChunk, reachedStop) ←
          runFastSegChunk curGoal atomConst atomBytesExpr segLenExpr rawBytes
            hlen hnorel hal decCacheRef stopOff 64
        curGoal := nextGoal
        if reachedStop || stepsInChunk == 0 then
          break
      return curGoal
    replaceMainGoal [g']

theorem reaches_keep_ctx_subslice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} [AtomSep.SepPersistent ctx] {post : BitVec 64 → SepProp}
    {sub : AtomSep.ObjLink.CodeAtom} {plSub : LinkPlacement}
    (hsub : ctx ⊢ CodeAtomLoaded sub plSub)
    (h : Reaches onExit pc (CodeAtomLoaded sub plSub ∗ (P ∗ ctx)) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  refine AtomSep.Reaches.mono_pre ?_ h
  nth_rw 1 [AtomSep.pers_dup ctx]
  have hPerm : ((ctx ∗ ctx) ∗ P) = (ctx ∗ (P ∗ ctx)) := by sep_perm
  rw [hPerm]
  exact AtomSep.sepConj_mono_left (P ∗ ctx) hsub

theorem reaches_drop_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sub : AtomSep.ObjLink.CodeAtom} {plSub : LinkPlacement}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc Q post) :
    Reaches onExit pc (CodeAtomLoaded sub plSub ∗ Q) post :=
  AtomSep.Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) h

theorem shiftPl_addr_zero (pl : LinkPlacement) (base : BitVec 64)
    (sub : AtomSep.ObjLink.CodeAtom) :
    (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.shiftPl pl base).atomAddr sub.id + 0#64 =
      base := by
  simp [LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.shiftPl]

theorem shiftPl_addr_off (pl : LinkPlacement) (atomId : AtomSep.ObjLink.AtomId)
    (sub : AtomSep.ObjLink.CodeAtom) (start off endOff : Nat) (h : start + off = endOff) :
    (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.shiftPl pl
      (pl.atomAddr atomId + BitVec.ofNat 64 start)).atomAddr sub.id + BitVec.ofNat 64 off =
    pl.atomAddr atomId + BitVec.ofNat 64 endOff := by
  dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.shiftPl]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

/-! ## 2. Universal `Poly16` ↔ `512`-Byte Memory Layout Bridges -/

/-- Concatenate the little-endian bytes of the first `n` 128-bit NEON vectors `vecs 0 .. vecs (n-1)`. -/
@[expose] def polyVecPrefixBytes (vecs : Nat → BitVec 128) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => polyVecPrefixBytes vecs n ++ Arm64.leBytes128 (vecs n)

@[simp] theorem polyVecPrefixBytes_zero (vecs : Nat → BitVec 128) :
    polyVecPrefixBytes vecs 0 = [] := rfl

theorem polyVecPrefixBytes_succ (vecs : Nat → BitVec 128) (n : Nat) :
    polyVecPrefixBytes vecs (n + 1) = polyVecPrefixBytes vecs n ++ Arm64.leBytes128 (vecs n) := rfl

@[simp] theorem polyVecPrefixBytes_length (vecs : Nat → BitVec 128) :
    ∀ n : Nat, (polyVecPrefixBytes vecs n).length = 16 * n
  | 0 => rfl
  | n + 1 => by
    rw [polyVecPrefixBytes_succ, List.length_append, polyVecPrefixBytes_length vecs n,
        AtomSep.Pure.leBytes128_length]
    omega

theorem getD_polyVecPrefixBytes (vecs : Nat → BitVec 128) :
    ∀ (n k : Nat), k < 16 * n →
      (polyVecPrefixBytes vecs n).getD k 0#8 =
        (Arm64.leBytes128 (vecs (k / 16))).getD (k % 16) 0#8
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    rw [polyVecPrefixBytes_succ]
    by_cases hlt : k < 16 * n
    · have hlen : k < (polyVecPrefixBytes vecs n).length := by
        rw [polyVecPrefixBytes_length]; exact hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
          ← List.getD_eq_getElem?_getD]
      exact getD_polyVecPrefixBytes vecs n k hlt
    · have hlen : (polyVecPrefixBytes vecs n).length ≤ k := by
        rw [polyVecPrefixBytes_length]; omega
      have hdiv : k / 16 = n := by omega
      have hsub : k - (polyVecPrefixBytes vecs n).length = k % 16 := by
        rw [polyVecPrefixBytes_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen, hsub, hdiv,
          ← List.getD_eq_getElem?_getD]

private theorem bytesToPoly16_size_local (bs : List (BitVec 8)) : (bytesToPoly16 bs).size = 256 := by
  simp [bytesToPoly16]

/-- `bytesToPoly16` on `32` consecutive stored 128-bit NEON vectors equals `vec128ToPoly16`. -/
theorem bytesToPoly16_polyVecPrefixBytes (vecs : Nat → BitVec 128) :
    bytesToPoly16 (polyVecPrefixBytes vecs 32) = vec128ToPoly16 (fun v => vecs v.val) := by
  have hpv : PolyVec128 (bytesToPoly16 (polyVecPrefixBytes vecs 32)) = fun v => vecs v.val := by
    funext v
    rw [polyVec128_bytesToPoly16]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [BitVec.getLsbD_append]
    by_cases hb64 : b < 64
    · simp only [hb64, ↓reduceIte, getLsbD_readLE _ _ 8 b hb64]
      have hk : 16 * v.val + b / 8 < 16 * 32 := by omega
      rw [getD_polyVecPrefixBytes vecs 32 _ hk,
          show (16 * v.val + b / 8) / 16 = v.val by omega,
          show (16 * v.val + b / 8) % 16 = b / 8 by omega,
          AtomSep.Pure.getD_leBytes128, AtomSep.Pure.lane8_eq_extractLsb',
          BitVec.getLsbD_extractLsb']
      simp [show b % 8 < 8 by omega, show (b / 8) * 8 + b % 8 = b by omega]
    · have hbSub : b - 64 < 64 := by omega
      simp only [hb64, ↓reduceIte, getLsbD_readLE _ _ 8 (b - 64) hbSub, hbSub]
      have hk : (16 * v.val + 8) + (b - 64) / 8 < 16 * 32 := by omega
      rw [getD_polyVecPrefixBytes vecs 32 _ hk,
          show ((16 * v.val + 8) + (b - 64) / 8) / 16 = v.val by omega,
          show ((16 * v.val + 8) + (b - 64) / 8) % 16 = 8 + (b - 64) / 8 by omega,
          AtomSep.Pure.getD_leBytes128, AtomSep.Pure.lane8_eq_extractLsb',
          BitVec.getLsbD_extractLsb']
      simp [show (b - 64) % 8 < 8 by omega,
            show (8 + (b - 64) / 8) * 8 + (b - 64) % 8 = b by omega]
  rw [← vec128ToPoly16_polyVec128 (bytesToPoly16_size_local _), hpv]

/-- Prefix byte buffer for `c` pairs of 128-bit NEON vectors (`stp q0, q1`). -/
@[expose] def polyPairPrefixBytes (pairs : Nat → BitVec 128 × BitVec 128) (c : Nat) :
    List (BitVec 8) :=
  polyVecPrefixBytes (fun v => if v % 2 = 0 then (pairs (v / 2)).1 else (pairs (v / 2)).2) (2 * c)

@[simp] theorem polyPairPrefixBytes_zero (pairs : Nat → BitVec 128 × BitVec 128) :
    polyPairPrefixBytes pairs 0 = [] := rfl

@[simp] theorem polyPairPrefixBytes_length (pairs : Nat → BitVec 128 × BitVec 128) (c : Nat) :
    (polyPairPrefixBytes pairs c).length = 32 * c := by
  unfold polyPairPrefixBytes
  rw [polyVecPrefixBytes_length]; omega

theorem polyPairPrefixBytes_succ (pairs : Nat → BitVec 128 × BitVec 128) (c : Nat) :
    polyPairPrefixBytes pairs (c + 1) =
      polyPairPrefixBytes pairs c ++
        Arm64.leBytes128 (pairs c).1 ++ Arm64.leBytes128 (pairs c).2 := by
  unfold polyPairPrefixBytes
  rw [show 2 * (c + 1) = (2 * c + 1) + 1 by omega,
      polyVecPrefixBytes_succ, polyVecPrefixBytes_succ]
  simp [show (2 * c) % 2 = 0 by omega, show (2 * c) / 2 = c by omega,
        show (2 * c + 1) % 2 = 1 by omega, show (2 * c + 1) / 2 = c by omega, List.append_assoc]

theorem bytesToPoly16_polyPairPrefixBytes (pairs : Nat → BitVec 128 × BitVec 128) :
    bytesToPoly16 (polyPairPrefixBytes pairs 16) =
      vec128ToPoly16 (fun v => if v.val % 2 = 0 then (pairs (v.val / 2)).1 else (pairs (v.val / 2)).2) :=
  bytesToPoly16_polyVecPrefixBytes _

theorem ptsTo_polyVecPrefixBytes_snoc (base : BitVec 64)
    (vecs : Nat → BitVec 128) (c : Nat) (hc : c < 32) :
    (ptsTo base .full (polyVecPrefixBytes vecs c) ∗
     ptsTo (base + BitVec.ofNat 64 (16 * c)) .full (Arm64.leBytes128 (vecs c))) =
    ptsTo base .full (polyVecPrefixBytes vecs (c + 1)) := by
  have _ := hc
  rw [polyVecPrefixBytes_succ]
  have hl1 : (polyVecPrefixBytes vecs c).length = 16 * c := polyVecPrefixBytes_length vecs c
  have hl2 : (Arm64.leBytes128 (vecs c)).length = 16 := AtomSep.Pure.leBytes128_length _
  rw [ptsTo_append (by rw [hl1, hl2]; omega), hl1]

theorem ptsTo_polyPairPrefixBytes_snoc (base : BitVec 64)
    (pairs : Nat → BitVec 128 × BitVec 128) (c : Nat) (hc : c < 16) :
    (ptsTo base .full (polyPairPrefixBytes pairs c) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (pairs c).1) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c + 16)) .full (Arm64.leBytes128 (pairs c).2)) =
    ptsTo base .full (polyPairPrefixBytes pairs (c + 1)) := by
  have _ := hc
  rw [polyPairPrefixBytes_succ]
  have hl1 : (polyPairPrefixBytes pairs c).length = 32 * c := polyPairPrefixBytes_length pairs c
  have hl2 : (Arm64.leBytes128 (pairs c).1).length = 16 := AtomSep.Pure.leBytes128_length _
  have hl3 : (Arm64.leBytes128 (pairs c).2).length = 16 := AtomSep.Pure.leBytes128_length _
  rw [ptsTo_append (by rw [List.length_append, hl1, hl2, hl3]; omega),
      ptsTo_append (by rw [hl1, hl2]; omega)]
  have ha1 : base + BitVec.ofNat 64 (polyPairPrefixBytes pairs c).length =
      base + BitVec.ofNat 64 (32 * c) := by rw [hl1]
  have ha2 : base + BitVec.ofNat 64 (polyPairPrefixBytes pairs c ++ Arm64.leBytes128 (pairs c).1).length =
      base + BitVec.ofNat 64 (32 * c + 16) := by rw [List.length_append, hl1, hl2]
  rw [ha1, ha2]; sep_perm

/-- Reading a 16-byte slice at `16 * vIdx` from a 512-byte buffer gives `PolyVec128 (bytesToPoly16 bs) vIdx`. -/
theorem word128_readSlice16_eq_polyVec128 {bs : List (BitVec 8)} (hbs : bs.length = 512)
    (vIdx : Fin 32) :
    Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs (16 * vIdx.val) 16) 0 =
      PolyVec128 (bytesToPoly16 bs) vIdx := by
  rw [polyVec128_bytesToPoly16]
  have hsub_len : (AtomSep.Pure.readSlice bs (16 * vIdx.val) 16).length = 16 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hbytes : Arm64.leBytes128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs (16 * vIdx.val) 16) 0) =
      AtomSep.Pure.readSlice bs (16 * vIdx.val) 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := AtomSep.Pure.readSlice bs (16 * vIdx.val) 16)
          (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hget : ∀ k < 16,
      (AtomSep.Pure.readSlice bs (16 * vIdx.val) 16).getD k 0#8 = bs.getD (16 * vIdx.val + k) 0#8 := by
    intro k hk; simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_drop, hk]
  have hlhs : (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs (16 * vIdx.val) 16) 0).getLsbD b =
      (bs.getD (16 * vIdx.val + b / 8) 0#8).getLsbD (b % 8) := by
    have hext : ((Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs (16 * vIdx.val) 16) 0).extractLsb'
        ((b / 8) * 8) 8).getLsbD (b % 8) =
        (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs (16 * vIdx.val) 16) 0).getLsbD b := by
      rw [BitVec.getLsbD_extractLsb']
      simp [show b % 8 < 8 by omega, show (b / 8) * 8 + b % 8 = b by omega]
    rw [← hext, ← AtomSep.Pure.lane8_eq_extractLsb', ← AtomSep.Pure.getD_leBytes128, hbytes,
        hget (b / 8) (by omega)]
  rw [hlhs, BitVec.getLsbD_append]
  by_cases hb64 : b < 64
  · simp only [hb64, ↓reduceIte]; rw [getLsbD_readLE _ _ 8 b hb64]; simp [hb64]
  · have hbSub : b - 64 < 64 := by omega
    simp only [hb64, ↓reduceIte]
    rw [getLsbD_readLE _ _ 8 (b - 64) hbSub,
        show (16 * vIdx.val + 8) + (b - 64) / 8 = 16 * vIdx.val + b / 8 by omega,
        show (b - 64) % 8 = b % 8 by omega]
    simp [hbSub]

/-! ## 3. 24-Byte Input Split & Pure NEON `deserialize_12` Algebra -/

theorem ptsTo_readSlice24_split (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hoff : off + 24 ≤ bs.length) :
    ptsTo p dq (AtomSep.Pure.readSlice bs off 24) =
      (ptsTo p dq (AtomSep.Pure.readSlice bs off 8) ∗
       ptsTo (p + 8#64) dq (AtomSep.Pure.readSlice bs (off + 8) 4) ∗
       ptsTo (p + 12#64) dq (AtomSep.Pure.readSlice bs (off + 12) 8) ∗
       ptsTo (p + 20#64) dq (AtomSep.Pure.readSlice bs (off + 20) 4)) := by
  have hs : AtomSep.Pure.readSlice bs off 24 =
      (AtomSep.Pure.readSlice bs off 8 ++ AtomSep.Pure.readSlice bs (off + 8) 4) ++
      (AtomSep.Pure.readSlice bs (off + 12) 8 ++ AtomSep.Pure.readSlice bs (off + 20) 4) := by
    dsimp only [AtomSep.Pure.readSlice]
    have h1 : ((bs.drop off).take 24).take 12 = (bs.drop off).take 12 := by rw [List.take_take]; rfl
    have h2 : ((bs.drop off).take 24).drop 12 = (bs.drop (off + 12)).take 12 := by rw [List.drop_take, List.drop_drop]
    have h1a : ((bs.drop off).take 12).take 8 = (bs.drop off).take 8 := by rw [List.take_take]; rfl
    have h1b : ((bs.drop off).take 12).drop 8 = (bs.drop (off + 8)).take 4 := by rw [List.drop_take, List.drop_drop]
    have h2a : ((bs.drop (off + 12)).take 12).take 8 = (bs.drop (off + 12)).take 8 := by rw [List.take_take]; rfl
    have h2b : ((bs.drop (off + 12)).take 12).drop 8 = (bs.drop (off + 20)).take 4 := by
      rw [List.drop_take, List.drop_drop, show off + 12 + 8 = off + 20 by omega]
    calc (bs.drop off).take 24
        = (bs.drop off).take 12 ++ (bs.drop (off + 12)).take 12 := by
            rw [← h1, ← h2]; exact (List.take_append_drop 12 _).symm
      _ = ((bs.drop off).take 8 ++ (bs.drop (off + 8)).take 4) ++
          ((bs.drop (off + 12)).take 8 ++ (bs.drop (off + 20)).take 4) := by
            rw [← h1a, ← h1b, ← h2a, ← h2b, List.take_append_drop 8, List.take_append_drop 8]
  have hl0 : (AtomSep.Pure.readSlice bs off 8).length = 8 := AtomSep.Pure.readSlice_length (by omega)
  have hl1 : (AtomSep.Pure.readSlice bs (off + 8) 4).length = 4 := AtomSep.Pure.readSlice_length (by omega)
  have hl2 : (AtomSep.Pure.readSlice bs (off + 12) 8).length = 8 := AtomSep.Pure.readSlice_length (by omega)
  have hl3 : (AtomSep.Pure.readSlice bs (off + 20) 4).length = 4 := AtomSep.Pure.readSlice_length (by omega)
  rw [hs,
      ptsTo_append (by rw [List.length_append, List.length_append, hl0, hl1, hl2, hl3]; decide),
      ptsTo_append (by rw [hl0, hl1]; decide),
      ptsTo_append (by rw [hl2, hl3]; decide)]
  simp only [List.length_append, hl0, hl1, hl2, BitVec.add_assoc]
  change (ptsTo p dq _ ∗ ptsTo (p + 8#64) dq _) ∗
         (ptsTo (p + 12#64) dq _ ∗ ptsTo (p + 20#64) dq _) = _
  sep_perm

/-- 12-byte → 8-lane (`8 × u16`) raw NEON `deserialize_12` vector (`tbl + ushl + bic #0xf0, lsl #8`). -/
@[expose] def deser12RawVec (lo64 : BitVec 64) (hi32 : BitVec 32) : BitVec 128 :=
  let vLoad := setSimdLane (lo64.zeroExtend 128) 32 2 ((hi32.zeroExtend 64).zeroExtend 128)
  let vTbl := simdTbl16b vLoad 0x0b0a0a09080707060504040302010100#128
  simdUshl8h vTbl (dup4x32 0xfffc0000#32) &&& dup8x16 0x0fff#16

/-- Mod-`3329` conditional subtraction (`cmhs 3329`, `bic #0xd, lsl #8`, `add`) on an 8-lane vector. -/
@[expose] def deser12ModVec (vRaw : BitVec 128) : BitVec 128 :=
  simdAdd8h (simdCmhs8h vRaw (dup8x16 3329#16) &&& dup8x16 0xf2ff#16) vRaw

@[simp] theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (i : Fin 16) :
    lane8 (pack16x8 f) i = f i := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩
  all_goals first
    | omega
    | (apply BitVec.eq_of_getLsbD_eq; intro b hb
       dsimp only [lane8, pack16x8]
       rw [BitVec.getLsbD_extractLsb']
       repeat rw [BitVec.getLsbD_append]
       rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b8 <;>
         first | omega | simp)

private theorem getLsbD_setSimdLane32_2 (lo64 : BitVec 64) (hi32 : BitVec 32) (k : Nat) (hk : k < 96) :
    (setSimdLane (lo64.zeroExtend 128) 32 2 ((hi32.zeroExtend 64).zeroExtend 128)).getLsbD k =
      if k < 64 then lo64.getLsbD k else hi32.getLsbD (k - 64) := by
  dsimp only [setSimdLane]
  have hm1 : ((~~~(((1#128 <<< 32) - 1#128) <<< (2 * 32)))).getLsbD k = decide (k < 64) := by
    have hall : ∀ j : Fin 96,
        ((~~~(((1#128 <<< 32) - 1#128) <<< 64)) : BitVec 128).getLsbD j.val = decide (j.val < 64) := by
      decide +kernel
    exact hall ⟨k, hk⟩
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, show k < 128 by omega, decide_true, Bool.true_and,
    show 2 * 32 = 64 from rfl, hm1]
  by_cases h64 : k < 64
  · simp [h64]
  · have hlt32 : k - 64 < 32 := by omega
    simp [h64, hlt32, show k - 64 < 64 by omega, show k - 64 < 128 by omega]

private theorem lane8_vLoad_12 (s : List (BitVec 8)) (k : Fin 12) :
    lane8 (setSimdLane ((word64OfBytesLE (s.take 8) 0).zeroExtend 128) 32 2
      (((word32OfBytesLE ((s.drop 8).take 4) 0).zeroExtend 64).zeroExtend 128)) ⟨k.val, by omega⟩ =
      s.getD k.val 0#8 := by
  rcases k with ⟨kVal, hk12⟩
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [lane8, BitVec.getLsbD_extractLsb', getLsbD_setSimdLane32_2 _ _ (8 * kVal + b) (by omega)]
  simp only [hb, decide_true, Bool.true_and]
  by_cases hk8 : kVal < 8
  · simp only [show 8 * kVal + b < 64 by omega, ↓reduceIte]
    rcases kVal with _ | _ | _ | _ | _ | _ | _ | _ | k8
    all_goals first
      | omega
      | (dsimp only [word64OfBytesLE, word32OfBytesLE]
         repeat rw [BitVec.getLsbD_append]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
         rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b8 <;>
           first | omega | simp)
  · simp only [show ¬(8 * kVal + b < 64) by omega, ↓reduceIte]
    rcases kVal with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k12
    all_goals first
      | omega
      | (dsimp only [word32OfBytesLE]
         repeat rw [BitVec.getLsbD_append]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
         rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b8 <;>
           first | omega | simp)

@[simp] private theorem simdUshlElem16_zero (x : BitVec 16) : simdUshlElem16 x 0#16 = x := by
  simp [simdUshlElem16]

@[simp] private theorem simdUshlElem16_neg4 (x : BitVec 16) : simdUshlElem16 x 0xfffc#16 = x >>> 4 := by
  simp [simdUshlElem16]

/-- `deser12RawVec` unpacks 12 bytes into the exact 8 `decodeCoeff16 12` 12-bit lanes. -/
theorem lane16_deser12RawVec (s12 : List (BitVec 8)) (hs12 : s12.length = 12) (j : Fin 8) :
    lane16 (deser12RawVec (word64OfBytesLE (s12.take 8) 0)
      (word32OfBytesLE ((s12.drop 8).take 4) 0)) j =
      decodeCoeff16 12 s12 j.val := by
  unfold deser12RawVec
  rw [lane16_and, lane16_dup8x16, lane16_simdUshl8h]
  have hsh : lane16 (dup4x32 0xfffc0000#32) j = if j.val % 2 = 0 then 0#16 else 0xfffc#16 := by
    induction j using fin8_cases <;> decide
  rw [hsh]
  have htbl_byte : ∀ m : Fin 16,
      lane8 (simdTbl16b (setSimdLane ((word64OfBytesLE (s12.take 8) 0).zeroExtend 128) 32 2
        (((word32OfBytesLE ((s12.drop 8).take 4) 0).zeroExtend 64).zeroExtend 128))
        0x0b0a0a09080707060504040302010100#128) m =
        s12.getD (lane8 0x0b0a0a09080707060504040302010100#128 m).toNat 0#8 := by
    intro m
    have hidx : (lane8 0x0b0a0a09080707060504040302010100#128 m).toNat < 12 := by revert m; decide
    dsimp only [simdTbl16b]
    have hlt16 : (lane8 0x0b0a0a09080707060504040302010100#128 m).toNat < 16 := by omega
    rw [lane8_pack16x8]; simp only [hlt16, ↓reduceDIte]
    exact lane8_vLoad_12 s12 ⟨_, hidx⟩
  have htbl16 : ∀ i : Fin 8,
      lane16 (simdTbl16b (setSimdLane ((word64OfBytesLE (s12.take 8) 0).zeroExtend 128) 32 2
        (((word32OfBytesLE ((s12.drop 8).take 4) 0).zeroExtend 64).zeroExtend 128))
        0x0b0a0a09080707060504040302010100#128) i =
        (s12.getD (lane8 0x0b0a0a09080707060504040302010100#128 ⟨2 * i.val + 1, by omega⟩).toNat 0#8) ++
        (s12.getD (lane8 0x0b0a0a09080707060504040302010100#128 ⟨2 * i.val, by omega⟩).toNat 0#8) := by
    intro i
    rw [← htbl_byte ⟨2 * i.val + 1, by omega⟩, ← htbl_byte ⟨2 * i.val, by omega⟩]
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [lane16, lane8, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
    by_cases hr8 : r < 8
    · simp [hr8, show 8 * (2 * i.val) + r = 16 * i.val + r by omega]
    · simp [hr8, show r - 8 < 8 by omega, show 8 * (2 * i.val + 1) + (r - 8) = 16 * i.val + r by omega]
  rw [htbl16 j]
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | j8, hj⟩
  all_goals first
    | omega
    | (dsimp only
       simp [lane8]
       apply BitVec.eq_of_getLsbD_eq; intro r hr
       rw [getLsbD_decodeCoeff16 12 s12 _ r (by decide) (by omega), BitVec.getLsbD_and]
       try rw [BitVec.getLsbD_ushiftRight]
       repeat rw [BitVec.getLsbD_append]
       rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
         first | omega | simp [BitVec.getLsbD_of_ge])

/-- Second 12-byte half of a 24-byte `deserialize_12` chunk matches `decodeCoeff16 12 s24 (8 + j)`. -/
theorem decodeCoeff16_12_second_half (s24 : List (BitVec 8)) (hs24 : s24.length = 24) (j : Fin 8) :
    decodeCoeff16 12 (s24.drop 12) j.val = decodeCoeff16 12 s24 (8 + j.val) := by
  have hd_len : (s24.drop 12).length = 12 := by rw [List.length_drop, hs24]
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_decodeCoeff16 12 (s24.drop 12) j.val r (by decide) (by rw [hd_len]; omega),
      getLsbD_decodeCoeff16 12 s24 (8 + j.val) r (by decide) (by rw [hs24]; omega)]
  by_cases hr12 : r < 12
  · have hdiv : ((8 + j.val) * 12 + r) / 8 = 12 + (j.val * 12 + r) / 8 := by omega
    have hmod : ((8 + j.val) * 12 + r) % 8 = (j.val * 12 + r) % 8 := by omega
    rw [hdiv, hmod]
    simp [hr12, List.getD_eq_getElem?_getD, List.getElem?_drop]
  · simp [hr12]

/-- `deser12ModVec` reduces every 12-bit lane (`< 4096`) modulo `3329`. -/
theorem lane16_deser12ModVec (vRaw : BitVec 128) (j : Fin 8)
    (hlt : (lane16 vRaw j).toNat < 4096) :
    lane16 (deser12ModVec vRaw) j = BitVec.ofNat 16 ((lane16 vRaw j).toNat % 3329) := by
  unfold deser12ModVec
  rw [lane16_simdAdd8h, lane16_and, lane16_simdCmhs8h, lane16_dup8x16, lane16_dup8x16,
      show (3329#16).toNat = 3329 from rfl]
  by_cases hge : 3329 ≤ (lane16 vRaw j).toNat
  · simp only [hge, ↓reduceIte, show (0xffff#16 &&& 0xf2ff#16) = 0xf2ff#16 from rfl]
    apply BitVec.eq_of_toNat_eq
    have hmod : (lane16 vRaw j).toNat % 3329 = (lane16 vRaw j).toNat - 3329 := by omega
    rw [hmod, BitVec.toNat_add, BitVec.toNat_ofNat]
    change (62207 + (lane16 vRaw j).toNat) % 65536 = ((lane16 vRaw j).toNat - 3329) % 65536; omega
  · simp only [hge, ↓reduceIte, show (0#16 &&& 0xf2ff#16) = 0#16 from rfl, BitVec.zero_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Pair of raw 128-bit vectors produced on chunk `c` (`24` bytes) of `bs`. -/
@[expose] def deser12RawPairAt (bs : List (BitVec 8)) (c : Nat) : BitVec 128 × BitVec 128 :=
  (deser12RawVec (word64OfBytesLE (AtomSep.Pure.readSlice bs (24 * c) 8) 0)
     (word32OfBytesLE (AtomSep.Pure.readSlice bs (24 * c + 8) 4) 0),
   deser12RawVec (word64OfBytesLE (AtomSep.Pure.readSlice bs (24 * c + 12) 8) 0)
     (word32OfBytesLE (AtomSep.Pure.readSlice bs (24 * c + 20) 4) 0))

/-- Pair of mod-`3329` 128-bit vectors produced on chunk `c` (`24` bytes) of `bs`. -/
@[expose] def deser12ModPairAt (bs : List (BitVec 8)) (c : Nat) : BitVec 128 × BitVec 128 :=
  let raw := deser12RawPairAt bs c
  (deser12ModVec raw.1, deser12ModVec raw.2)

private theorem rawPair_slices_eq (bs : List (BitVec 8)) (c : Nat) (hlen : 24 * (c + 1) ≤ bs.length) :
    let chunk24 := (bs.drop (24 * c)).take 24
    AtomSep.Pure.readSlice bs (24 * c) 8 = (chunk24.take 12).take 8 ∧
    AtomSep.Pure.readSlice bs (24 * c + 8) 4 = ((chunk24.take 12).drop 8).take 4 ∧
    AtomSep.Pure.readSlice bs (24 * c + 12) 8 = (chunk24.drop 12).take 8 ∧
    AtomSep.Pure.readSlice bs (24 * c + 20) 4 = ((chunk24.drop 12).drop 8).take 4 ∧
    (chunk24.take 12).length = 12 ∧ chunk24.length = 24 := by
  have _ := hlen
  dsimp only [AtomSep.Pure.readSlice]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.take_take, List.take_take]; rfl
  · rw [List.take_take, List.drop_take, List.drop_drop, List.take_take]; rfl
  · rw [List.drop_take, List.drop_drop, List.take_take]; rfl
  · rw [List.drop_take, List.drop_drop, List.drop_take, List.drop_drop, List.take_take,
        show 24 * c + 12 + 8 = 24 * c + 20 by omega]; rfl
  · rw [List.length_take, List.length_take, List.length_drop]; omega
  · rw [List.length_take, List.length_drop]; omega

private theorem decodeCoeff16_12_take12 (s24 : List (BitVec 8)) (hs24 : s24.length = 24) (j : Fin 8) :
    decodeCoeff16 12 (s24.take 12) j.val = decodeCoeff16 12 s24 j.val := by
  have ht_len : (s24.take 12).length = 12 := by rw [List.length_take, hs24]; decide
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_decodeCoeff16 12 (s24.take 12) j.val r (by decide) (by rw [ht_len]; omega),
      getLsbD_decodeCoeff16 12 s24 j.val r (by decide) (by rw [hs24]; omega)]
  by_cases hr12 : r < 12
  · have hlt12 : (j.val * 12 + r) / 8 < 12 := by omega
    simp only [hr12, decide_true, Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_take,
      hlt12, ↓reduceIte]
  · simp only [hr12, decide_false, Bool.false_and]

theorem lane16_deser12RawPairAt_fst (bs : List (BitVec 8)) (c : Nat) (hc : c < 16)
    (hlen : 384 ≤ bs.length) (j : Fin 8) :
    lane16 (deser12RawPairAt bs c).1 j = BitVec.ofNat 16 ((byteDecodeRaw 12 bs).getD (16 * c + j.val) 0) := by
  obtain ⟨h0, h1, _, _, hl12, hl24⟩ := rawPair_slices_eq bs c (by omega)
  dsimp only [deser12RawPairAt]; rw [h0, h1, lane16_deser12RawVec _ hl12 j, decodeCoeff16_12_take12 _ hl24 j]
  apply BitVec.eq_of_toNat_eq
  rw [decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 bs c j.val (by decide) (by omega) (by omega) (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (byteDecodeRaw_lt_two_pow 12 (by decide) bs _ (by omega)) (by decide))]

theorem lane16_deser12RawPairAt_snd (bs : List (BitVec 8)) (c : Nat) (hc : c < 16)
    (hlen : 384 ≤ bs.length) (j : Fin 8) :
    lane16 (deser12RawPairAt bs c).2 j = BitVec.ofNat 16 ((byteDecodeRaw 12 bs).getD (16 * c + (8 + j.val)) 0) := by
  obtain ⟨_, _, h2, h3, _, hl24⟩ := rawPair_slices_eq bs c (by omega)
  have hdl12 : (((bs.drop (24 * c)).take 24).drop 12).length = 12 := by rw [List.length_drop, hl24]
  dsimp only [deser12RawPairAt]; rw [h2, h3, lane16_deser12RawVec _ hdl12 j, decodeCoeff16_12_second_half _ hl24 j]
  apply BitVec.eq_of_toNat_eq
  rw [decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 bs c (8 + j.val) (by decide) (by omega) (by omega) (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (byteDecodeRaw_lt_two_pow 12 (by decide) bs _ (by omega)) (by decide))]

private theorem byteDecodeRaw12_size (bs : List (BitVec 8)) : (byteDecodeRaw 12 bs).size = 256 := by
  simp [byteDecodeRaw]

attribute [local irreducible] byteDecodeRaw vec128ToPoly16 Array.ofFn

/-- Full 16-iteration raw `deserialize_12` output matches `byteDecodeRaw 12`, with `PolyBounded16 4095`
    and `PolyRepresents · (byteDecodeMod 12 bs)`. -/
theorem deser12RawPoly_spec {bs : List (BitVec 8)} (hbs : 384 ≤ bs.length) :
    let outBytes := polyPairPrefixBytes (deser12RawPairAt bs) 16
    let p := bytesToPoly16 outBytes
    p = (byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·) ∧ PolyBounded16 4095 p ∧ PolyRepresents p (byteDecodeMod 12 bs) := by
  dsimp only
  have hsize_raw : (byteDecodeRaw 12 bs).size = 256 := byteDecodeRaw12_size bs
  have hp_eq : bytesToPoly16 (polyPairPrefixBytes (deser12RawPairAt bs) 16) = (byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·) := by
    rw [bytesToPoly16_polyPairPrefixBytes]
    let fv : Fin 32 → BitVec 128 := fun v => if v.val % 2 = 0 then (deser12RawPairAt bs (v.val / 2)).1 else (deser12RawPairAt bs (v.val / 2)).2
    change vec128ToPoly16 fv = _; apply Array.ext
    · simp [hsize_raw]
    · intro idx h1 h2
      have hidx : idx < 256 := by simpa using h1
      rw [show ((byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·))[idx]'h2 = BitVec.ofNat 16 ((byteDecodeRaw 12 bs).getD idx 0) by simp [Array.getD, hsize_raw, hidx],
          show (vec128ToPoly16 fv)[idx]'h1 = (vec128ToPoly16 fv).getD idx 0#16 by simp [Array.getD]; omega,
          getD_vec128ToPoly16 fv idx hidx]
      dsimp only [fv]; by_cases hev : (idx / 8) % 2 = 0
      · simp only [hev, ↓reduceIte, lane16_deser12RawPairAt_fst bs ((idx / 8) / 2) (by omega) hbs ⟨idx % 8, by omega⟩]; congr 2; omega
      · simp only [hev, ↓reduceIte, lane16_deser12RawPairAt_snd bs ((idx / 8) / 2) (by omega) hbs ⟨idx % 8, by omega⟩]; congr 2; omega
  refine ⟨hp_eq, ?_, ?_⟩ <;> rw [hp_eq] <;> refine ⟨by simp [hsize_raw], fun i hi => ?_⟩
  · have hlt := byteDecodeRaw_lt_two_pow 12 (by decide) bs i hi
    have hmap : ((byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·)).getD i 0#16 =
        BitVec.ofNat 16 ((byteDecodeRaw 12 bs).getD i 0) := by simp [Array.getD, hsize_raw, hi]
    rw [hmap, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt := byteDecodeRaw_lt_two_pow 12 (by decide) bs i hi
    have hmap : ((byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·)).getD i 0#16 =
        BitVec.ofNat 16 ((byteDecodeRaw 12 bs).getD i 0) := by simp [Array.getD, hsize_raw, hi]
    have hmod_get : (byteDecodeMod 12 bs).getD i 0 = (byteDecodeRaw 12 bs).getD i 0 % mlkemQ := by
      simp [byteDecodeMod, Array.getD, hsize_raw, hi]
    rw [hmap, hmod_get, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp [mlkemQ]; simp only [show 2 * ((byteDecodeRaw 12 bs).getD i 0) < 65536 by omega, ↓reduceIte]; omega

/-- Full 16-iteration mod-`3329` `deserialize_12` output matches `byteDecodeMod 12`, with
    `PolyBounded16 3328` and `PolyRepresents · (byteDecodeMod 12 bs)`. -/
theorem deser12ModPoly_spec {bs : List (BitVec 8)} (hbs : 384 ≤ bs.length) :
    let outBytes := polyPairPrefixBytes (deser12ModPairAt bs) 16
    let p := bytesToPoly16 outBytes
    p = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) ∧
    PolyBounded16 3328 p ∧
    PolyRepresents p (byteDecodeMod 12 bs) := by
  dsimp only
  have hsize_raw : (byteDecodeRaw 12 bs).size = 256 := byteDecodeRaw12_size bs
  have hsize_mod : (byteDecodeMod 12 bs).size = 256 := by simp [byteDecodeMod, hsize_raw]
  have hp_eq : bytesToPoly16 (polyPairPrefixBytes (deser12ModPairAt bs) 16) =
      (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) := by
    rw [bytesToPoly16_polyPairPrefixBytes]
    let fv : Fin 32 → BitVec 128 :=
      fun v => if v.val % 2 = 0 then (deser12ModPairAt bs (v.val / 2)).1 else (deser12ModPairAt bs (v.val / 2)).2
    change vec128ToPoly16 fv = _
    apply Array.ext
    · simp [hsize_mod]
    · intro idx h1 h2
      have hidx : idx < 256 := by simpa using h1
      rw [show ((byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·))[idx]'h2 =
            BitVec.ofNat 16 ((byteDecodeRaw 12 bs).getD idx 0 % mlkemQ) by
            simp [byteDecodeMod, Array.getD, hsize_raw, hidx],
          show (vec128ToPoly16 fv)[idx]'h1 = (vec128ToPoly16 fv).getD idx 0#16 by simp [Array.getD]; omega,
          getD_vec128ToPoly16 fv idx hidx]
      dsimp only [fv, deser12ModPairAt, mlkemQ]
      by_cases hev : (idx / 8) % 2 = 0
      · have hraw := lane16_deser12RawPairAt_fst bs ((idx / 8) / 2) (by omega) hbs ⟨idx % 8, by omega⟩
        dsimp only at hraw
        have hlt_raw := byteDecodeRaw_lt_two_pow 12 (by decide) bs (16 * ((idx / 8) / 2) + idx % 8) (by omega)
        have hlt_bv : (lane16 (deser12RawPairAt bs ((idx / 8) / 2)).1 ⟨idx % 8, by omega⟩).toNat < 4096 := by
          rw [hraw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt_raw
        simp only [hev, ↓reduceIte]
        rw [lane16_deser12ModVec _ _ hlt_bv, hraw, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (b := 2 ^ 16) (by omega)]
        congr 3; omega
      · have hraw := lane16_deser12RawPairAt_snd bs ((idx / 8) / 2) (by omega) hbs ⟨idx % 8, by omega⟩
        dsimp only at hraw
        have hlt_raw := byteDecodeRaw_lt_two_pow 12 (by decide) bs (16 * ((idx / 8) / 2) + (8 + idx % 8)) (by omega)
        have hlt_bv : (lane16 (deser12RawPairAt bs ((idx / 8) / 2)).2 ⟨idx % 8, by omega⟩).toNat < 4096 := by
          rw [hraw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt_raw
        simp only [hev, ↓reduceIte]
        rw [lane16_deser12ModVec _ _ hlt_bv, hraw, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (b := 2 ^ 16) (by omega)]
        congr 3; omega
  refine ⟨hp_eq, ?_, ?_⟩ <;> rw [hp_eq] <;> refine ⟨by simp [hsize_mod], fun i hi => ?_⟩ <;> {
    have hmod_get : (byteDecodeMod 12 bs).getD i 0 = (byteDecodeRaw 12 bs).getD i 0 % mlkemQ := by
      simp [byteDecodeMod, Array.getD, hsize_raw, hi]
    have hlt : (byteDecodeMod 12 bs).getD i 0 < 3329 :=
      hmod_get ▸ Nat.mod_lt _ (show 0 < mlkemQ by decide)
    have hmap : ((byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·)).getD i 0#16 =
        BitVec.ofNat 16 ((byteDecodeMod 12 bs).getD i 0) := by simp [Array.getD, hsize_mod, hi]
    rw [hmap, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  }

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
