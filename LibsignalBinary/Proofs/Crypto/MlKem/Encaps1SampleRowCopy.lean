/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
public meta import Lean
public meta import ProofLib.Arm64
public meta import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import

/-!
# `encapsulate1_serialized` Phase 1 Row Write-Back & Pure `SampleNTT` Bridges (`Encaps1SampleRowCopy`)

Proves the pure `RejSlotClampedInv -> sampleNtt` representation lemmas and the 3-column `512`-byte
matrix copy block (`+0x026c -> +0x0504 / +0x3280`) for `Encaps1SampleRow` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRowCopy

open Lean Meta Elab Tactic
open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches Dfrac emp regsOwn ptsTo ptsTo_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.SymExecImpl (
  parseAtomPc? evalClosedBitVecNat? mkCheckedDecideProof? proveCheckMemSPAligned
  proveSpMod16Zero? tryCanonSignedAtomPc? preReduceConcreteRegs mkBv64OfNat
  applyStepLemma finishStepCont normGoalRegsInPlace bv64Type
  withStepperRecDepth withDeepSliceMode fmtHexOff
)
open CryptoGames.MLKEM (
  mlkemQ Poly Poly16 zeroPoly parseRej12Candidates shake128FirstBlocks
  sampleNtt sampleMatrixWith bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  sampleNttAt sampler_eq_sampleNttAt packHalfwordsLE RejSlotClampedInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser
  poly16VecBytes vecs128Bytes polySlots128 vecSlotsFrom
  polySlots128_eq_ptsTo poly16VecBytes_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (sampleNttOuterRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (step_atom_stpQ128_two16)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  bind_regs2 with_sub_front drop_sub_front parseClosedNat37?
)

/-! ## 1. Pure `RejSlotClampedInv -> sampleNtt` & `packHalfwordsLE -> spSlots16` Bridges -/

private theorem mem_parseRej12Candidates_lt_q {bs : List (BitVec 8)} {c : Nat}
    (hc : c ∈ parseRej12Candidates bs) : c < mlkemQ := by
  unfold parseRej12Candidates at hc
  rw [List.mem_flatten] at hc
  rcases hc with ⟨sub, hsub, hc_sub⟩
  rw [List.mem_map] at hsub
  rcases hsub with ⟨t, _, rfl⟩
  rw [List.mem_append] at hc_sub
  rcases hc_sub with h1 | h2
  · split at h1 <;> simp_all
  · split at h2 <;> simp_all

private theorem sampleNtt_eq_sampleNttAt {seed34 : List (BitVec 8)} {extra : Nat}
    (hge : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).length) :
    sampleNtt seed34 = sampleNttAt seed34 extra :=
  sampler_eq_sampleNttAt
    (fun s hs => by unfold sampleNtt; simp only [hs, ↓reduceDIte]; rfl)
    hge

private theorem sampleMatrixATrans_getD {seed : List (BitVec 8)} {r j : Nat}
    (hseed : seed.length = 32) (hr : r < 3) (hj : j < 3) :
    ((sampleMatrixWith sampleNtt 3 seed false).getD r #[]).getD j zeroPoly =
      sampleNtt (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]) := by
  unfold sampleMatrixWith
  have hs32 : seed.take 32 = seed := List.take_of_length_le (by omega)
  rw [hs32]
  simp [Array.getD, hr, hj]

private theorem bv16_ofNat_toInt_of_lt_q {c : Nat} (hc : c < mlkemQ) :
    (BitVec.ofNat 16 c).toInt = (c : Int) := by
  have hlt1 : c < 65536 := by dsimp [mlkemQ] at hc; omega
  have hlt2 : 2 * c < 65536 := by dsimp [mlkemQ] at hc; omega
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1,
      Int.bmod_eq_of_le (by omega) (by omega)]

theorem rejSlot_exit_poly_spec {seed : List (BitVec 8)} {r j extra : Nat}
    {hws : List (BitVec 16)} (hseed : seed.length = 32) (hr : r < 3) (hj : j < 3)
    (hcl : RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]) (extra + 3)))
      256 hws) :
    PolyBounded16 4095 (bytesToPoly16 ((packHalfwordsLE hws).take 512)) ∧
    PolyRepresents (bytesToPoly16 ((packHalfwordsLE hws).take 512))
      (((sampleMatrixWith sampleNtt 3 seed false).getD r #[]).getD j zeroPoly) := by
  let a := bytesToPoly16 ((packHalfwordsLE hws).take 512)
  let seed34 := seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]
  let cands := parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))
  have ha_eq : a = (cands.take 256).toArray.map (BitVec.ofNat 16) :=
    hcl.bytesToPoly16_take512 rfl
  have hcge : 256 ≤ cands.length := hcl.eq256_iff.mp rfl
  have ha_sz : a.size = 256 := by simp [ha_eq, hcge]
  have hmat_eq : ((sampleMatrixWith sampleNtt 3 seed false).getD r #[]).getD j zeroPoly =
      (cands.take 256).toArray := by
    rw [sampleMatrixATrans_getD hseed hr hj, sampleNtt_eq_sampleNttAt hcge]
    rfl
  refine ⟨⟨ha_sz, fun idx hidx => ?_⟩, ⟨ha_sz, fun idx hidx => ?_⟩⟩
  · have hmem : (cands.take 256)[idx]'(by simp [hcge]; omega) ∈ cands :=
      List.mem_of_mem_take (List.getElem_mem _)
    have hlt_q : (cands.take 256)[idx]'(by simp [hcge]; omega) < mlkemQ := mem_parseRej12Candidates_lt_q hmem
    have hget : a.getD idx 0#16 = BitVec.ofNat 16 ((cands.take 256)[idx]'(by simp [hcge]; omega)) := by
      simp [ha_eq, Array.getD, hcge, hidx]
    rw [hget, bv16_ofNat_toInt_of_lt_q hlt_q]
    dsimp [mlkemQ] at hlt_q
    omega
  · have hmem : (cands.take 256)[idx]'(by simp [hcge]; omega) ∈ cands :=
      List.mem_of_mem_take (List.getElem_mem _)
    have hlt_q : (cands.take 256)[idx]'(by simp [hcge]; omega) < mlkemQ := mem_parseRej12Candidates_lt_q hmem
    have hget_a : a.getD idx 0#16 = BitVec.ofNat 16 ((cands.take 256)[idx]'(by simp [hcge]; omega)) := by
      simp [ha_eq, Array.getD, hcge, hidx]
    have hget_m : (((sampleMatrixWith sampleNtt 3 seed false).getD r #[]).getD j zeroPoly).getD idx 0 =
        (cands.take 256)[idx]'(by simp [hcge]; omega) := by
      rw [hmat_eq]; simp [Array.getD, hcge, hidx]
    rw [hget_a, hget_m, bv16_ofNat_toInt_of_lt_q hlt_q]

@[expose] def spSlots16 (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) (off k : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      spSlots16 sp vecs (off + 16) (k + 1) n

private theorem vecSlotsFrom_sp_eq_spSlots16 (sp : BitVec 64) (vecs : Fin 32 → BitVec 128)
    (baseOff off k n : Nat) :
    vecSlotsFrom (sp + BitVec.ofNat 64 baseOff) .full vecs off k n =
      spSlots16 sp vecs (baseOff + off) k n := by
  induction n generalizing off k with
  | zero => rfl
  | succ m ih =>
    dsimp only [vecSlotsFrom, spSlots16]
    rw [ih (off + 16) (k + 1), show (sp + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 off =
          sp + BitVec.ofNat 64 (baseOff + off) by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        show baseOff + (off + 16) = baseOff + off + 16 by omega]

theorem ptsTo_packHalfwordsLE_eq_spSlots16 (sp : BitVec 64) (baseOff : Nat)
    {hws : List (BitVec 16)} (hhws : hws.length = 272) :
    ptsTo (sp + BitVec.ofNat 64 baseOff) .full (packHalfwordsLE hws) =
      (spSlots16 sp (PolyVec128 (bytesToPoly16 ((packHalfwordsLE hws).take 512))) baseOff 0 32 ∗
       ptsTo (sp + BitVec.ofNat 64 (baseOff + 512)) .full ((packHalfwordsLE hws).drop 512)) := by
  let a := bytesToPoly16 ((packHalfwordsLE hws).take 512)
  have hlen544 : (packHalfwordsLE hws).length = 544 := by simp [hhws]
  have hlen512 : ((packHalfwordsLE hws).take 512).length = 512 := by simp [hlen544]
  conv => lhs; rw [← List.take_append_drop 512 (packHalfwordsLE hws),
    ptsTo_append (by simp [hlen544]), hlen512,
    show (sp + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 512 =
      sp + BitVec.ofNat 64 (baseOff + 512) by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
    ← poly16VecBytes_bytesToPoly16 hlen512,
    show poly16VecBytes (bytesToPoly16 ((packHalfwordsLE hws).take 512)) =
      vecs128Bytes (PolyVec128 a) from rfl,
    ← polySlots128_eq_ptsTo (sp + BitVec.ofNat 64 baseOff) .full (PolyVec128 a),
    polySlots128, vecSlotsFrom_sp_eq_spSlots16, Nat.add_zero]

private theorem vecs128Bytes_zero : vecs128Bytes (fun _ => 0#128) = List.replicate 512 0#8 := by decide

theorem ptsTo_zero_1536_eq_vecSlots (rowBase : BitVec 64) :
    ptsTo rowBase .full (List.replicate 1536 0#8) =
      (vecSlotsFrom rowBase .full (fun _ => 0#128) 0 0 32 ∗
       vecSlotsFrom rowBase .full (fun _ => 0#128) 0x200 0 32 ∗
       vecSlotsFrom rowBase .full (fun _ => 0#128) 0x400 0 32) := by
  have hz : List.replicate 1536 (0#8 : BitVec 8) =
      List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++ List.replicate 512 0#8) := by
    rw [List.replicate_append_replicate, List.replicate_append_replicate]
  rw [hz, ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [← vecs128Bytes_zero, Encaps1Defs.vecs128Bytes_length]
  rw [← polySlots128_eq_ptsTo, ← polySlots128_eq_ptsTo, ← polySlots128_eq_ptsTo]
  dsimp only [polySlots128]
  have shift_slots : ∀ (b : BitVec 64) (vecs : Fin 32 → BitVec 128) (s off k n : Nat),
      vecSlotsFrom (b + BitVec.ofNat 64 s) .full vecs off k n =
        vecSlotsFrom b .full vecs (s + off) k n := by
    intro b vecs s off k n
    induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vecSlotsFrom]
      rw [ih (off + 16) (k + 1), BitVec.add_assoc, ← BitVec.ofNat_add,
          show s + (off + 16) = s + off + 16 by omega]
  rw [show (rowBase + BitVec.ofNat 64 512) + BitVec.ofNat 64 512 = rowBase + BitVec.ofNat 64 0x400 by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      shift_slots rowBase _ 512 0 0 32, shift_slots rowBase _ 0x400 0 0 32,
      Nat.add_zero, Nat.add_zero]

theorem vecSlotsFrom_eq_polySlots128_off (rowBase : BitVec 64) (vecs : Fin 32 → BitVec 128)
    (s : Nat) :
    vecSlotsFrom rowBase .full vecs s 0 32 =
      polySlots128 (rowBase + BitVec.ofNat 64 s) .full vecs := by
  unfold polySlots128
  have h : ∀ off k n, vecSlotsFrom rowBase .full vecs (s + off) k n =
      vecSlotsFrom (rowBase + BitVec.ofNat 64 s) .full vecs off k n := by
    intro off k n
    induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vecSlotsFrom]
      rw [← ih (off + 16) (k + 1), BitVec.add_assoc, ← BitVec.ofNat_add,
          show s + (off + 16) = s + off + 16 by omega]
  simpa using h 0 0 32

/-! ## 2. Zero-`SepTacImpl` Direct `ldr q` / `str q` / `stp q` Copy Stepper -/

private theorem add_off_16 (base : BitVec 64) (m n : Nat) (h : m + 16 = n) :
    (base + BitVec.ofNat 64 m) + 16#64 = base + BitVec.ofNat 64 n := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private meta def bv128Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)

private meta def parseBaseOff? (e : Expr) : Option (Expr × Nat) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``HAdd.hAdd 6 then
    let (b, rhs) := ((ec.getArg! 4).cleanupAnnotations, (ec.getArg! 5).cleanupAnnotations)
    let off? :=
      if rhs.isAppOfArity ``BitVec.ofNat 2 && parseClosedNat37? (rhs.getArg! 0) == some 64 then
        parseClosedNat37? (rhs.getArg! 1)
      else if rhs.isAppOfArity ``OfNat.ofNat 3 then parseClosedNat37? (rhs.getArg! 1) else none
    off?.map ((b, ·))
  else none

private meta def gprIdx? (r : Expr) : MetaM (Option Nat) := do
  let rc := r.cleanupAnnotations
  if rc.isConstOf ``Arm64.Reg.sp then return some 31
  if rc.isAppOfArity ``Arm64.Reg.gpr 1 then
    if let some bv ← evalClosedBitVecNat? 5 (rc.getArg! 0) then
      if bv.toNat < 31 then return some bv.toNat
  return none

private meta def fastSpAlignCopy (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool)
        (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint (mkApp2 (mkConst ``AtomSep.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

private meta def fastFinishCopy (contGoal : MVarId) (baseExpr : Expr) (curOff : Nat)
    (rbPrev : Expr) : MetaM MVarId :=
  contGoal.withContext do
    let goalTy := (← instantiateMVars (← contGoal.getType)).cleanupAnnotations
    if goalTy.isAppOfArity ``AtomSep.Reaches 4 then
      let (onExit, pcRaw, preRaw, post) := (goalTy.getArg! 0, goalTy.getArg! 1, (goalTy.getArg! 2).cleanupAnnotations, goalTy.getArg! 3)
      if preRaw.isAppOfArity ``AtomSep.sepConj 2 then
        let ctx := preRaw.getArg! 0; let rest1 := (preRaw.getArg! 1).cleanupAnnotations
        if rest1.isAppOfArity ``AtomSep.sepConj 2 && (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.regsOwn 1 then
          let rbRaw := (rest1.getArg! 0).cleanupAnnotations.getArg! 0; let rTail := rest1.getArg! 1
          let rbPrevC := rbPrev.cleanupAnnotations; let rbRawC := rbRaw.cleanupAnnotations
          if let some (pcNorm, hPc) ← tryCanonSignedAtomPc? baseExpr curOff pcRaw then
            if rbRawC == rbPrevC then
              let hRb := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.MachineRegs) rbPrev
              let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctx
                (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.regsOwn) rbPrev) rTail)
              let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcNorm newPre post)
              contGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc_regs_ctx)
                #[onExit, pcRaw, pcNorm, ctx, rTail, rbRaw, rbPrev, post, hPc, hRb, mNext])
              return mNext.mvarId!
            if rbPrevC.isAppOfArity ``AtomSep.MachineRegs.mk 35 &&
               (rbPrevC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 &&
               rbRawC.isAppOfArity ``AtomSep.MachineRegs.writeVReg128 3 &&
               (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
              if let some vtBv ← evalClosedBitVecNat? 5 (rbRawC.getArg! 1) then
                if vtBv.toNat < 32 then
                  let f34 := rbPrevC.getAppArgs.extract 0 34
                  let sv32 := (rbPrevC.getArg! 34).cleanupAnnotations.getAppArgs
                  let rbNorm := mkAppN (mkConst ``AtomSep.MachineRegs.mk)
                    (f34.push (mkAppN (mkConst ``AtomSep.SimdRegs.mk) (sv32.set! vtBv.toNat (rbRawC.getArg! 2))))
                  let hRb ← mkExpectedTypeHint
                    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.MachineRegs) rbNorm)
                    (← mkEq rbRaw rbNorm)
                  let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctx
                    (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.regsOwn) rbNorm) rTail)
                  let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcNorm newPre post)
                  contGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc_regs_ctx)
                    #[onExit, pcRaw, pcNorm, ctx, rTail, rbRaw, rbNorm, post, hPc, hRb, mNext])
                  return mNext.mvarId!
    finishStepCont contGoal baseExpr curOff (normPcAndRegs := true)

private meta def stepCopyOne (mvarId : MVarId) (c : Ntt768Step.CachedAtomFacts) : MetaM MVarId :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let pC := P.cleanupAnnotations; let ctx0 := pC.getArg! 0; let p1 := (pC.getArg! 1).cleanupAnnotations
    let regsAtom := p1.getArg! 0; let restChain := p1.getArg! 1
    let (atomExpr, plExpr, rbExpr) := (ctx0.cleanupAnnotations.getArg! 0, ctx0.cleanupAnnotations.getArg! 1, regsAtom.cleanupAnnotations.getArg! 0)
    let some (_, _, curOff, hPcEq?) ← parseAtomPc? pcOrig | throwError "copy: bad PC"
    let some (treeE, hChk, wLits) := c.wordTree? | throwError "copy: missing WordTree"
    let kWord := curOff / 4
    let wLit := wLits[kWord]!
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let instC := instExpr.cleanupAnnotations
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let hCode0 := mkApp (mkConst ``AtomSep.Entails.refl) ctx0
    let some hLeLit ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen])
      | throwError "copy: bound decide failed"
    let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm, hLeLit]
    let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
      (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
    let some hDecLit ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) wLit)
      (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr))
      | throwError "copy: decode decide failed"
    let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
      (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
    let hLookup ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
      (← mkEq (mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.lookup) treeE (mkNatLit kWord)) wLit)
    let hDec := mkAppN (mkConst ``Ntt768SimdMoves.decode_of_checkWordTree)
      #[c.bytesExpr, treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, hChk, hMul4, hBnd, hLookup, hDecLit]
    let baseArgs : Array (Name × Expr) := #[(`hctx, hCode0), (`hoff_align, hOffAlign),
      (`hoff_bound, hBnd), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
    let isStpQ := instC.isAppOfArity ``Arm64.Instr.stpSimd 4
    let isLdrQ := instC.isAppOfArity ``Arm64.Instr.ldrSimd 3
    let isStrQ := instC.isAppOfArity ``Arm64.Instr.strSimd 3
    unless isStpQ || isLdrQ || isStrQ do
      throwError "copy: unsupported instruction {instExpr} at {fmtHexOff curOff}"
    let am := (instC.getArg! (if isStpQ then 3 else 2)).cleanupAnnotations
    let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
    let rbC := rbExpr.cleanupAnnotations
    let some gIdx ← gprIdx? baseReg | throwError "copy: unknown baseReg {baseReg}"
    let baseVal := (rbC.getArg! gIdx).cleanupAnnotations
    let some immBv ← evalClosedBitVecNat? 64 imm | throwError "copy: non-const imm"
    let immNat := immBv.toNat
    let hSp ← fastSpAlignCopy instExpr baseReg rbExpr
    let restAtoms := Encaps1SampleMeta.collectAtomsI restChain
    let prepPerm (frontRest : Array Expr) (usedIdxs : Array Nat) : MetaM MVarId := do
      let mut rem : Array Expr := #[]
      for i in [:restAtoms.size] do
        if !usedIdxs.contains i then rem := rem.push restAtoms[i]!
      let targetRest := Encaps1SampleMeta.mkSepChainI (frontRest ++ rem)
      let targetPre := mkApp2 (mkConst ``AtomSep.sepConj) ctx0
        (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom targetRest)
      let hPerm ← Encaps1SampleMeta.proveDirectPermI P targetPre
      let curG ← do
        if let some hPc := hPcEq? then
          let mPc ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit targetPc P post)
          mvarId.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc) #[onExit, pcOrig, targetPc, P, post, hPc, mPc])
          Pure.pure mPc.mvarId!
        else Pure.pure mvarId
      let mPre ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit targetPc targetPre post)
      curG.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, targetPc, P, targetPre, post, hPerm, mPre])
      return mPre.mvarId!
    let simdArgs := (rbC.getArg! 34).cleanupAnnotations.getAppArgs
    if isStpQ then
      let (vt1, vt2) := (instC.getArg! 1, instC.getArg! 2)
      let (some v1Bv, some v2Bv) := (← evalClosedBitVecNat? 5 vt1, ← evalClosedBitVecNat? 5 vt2)
        | throwError "copy: non-const vt"
      let (vtVal1, vtVal2) := (simdArgs[v1Bv.toNat]!, simdArgs[v2Bv.toNat]!)
      let mut hit1? : Option (Nat × Expr) := none; let mut hit2? : Option (Nat × Expr) := none
      for i in [:restAtoms.size] do
        let a := restAtoms[i]!.cleanupAnnotations
        if a.isAppOfArity ``AtomSep.ptsTo 3 then
          if let some (pb, po) := parseBaseOff? (a.getArg! 0) then
            if hit1?.isNone && pb == baseVal && po == immNat then hit1? := some (i, a.getArg! 0)
            else if hit2?.isNone && pb == baseVal && po == immNat + 16 then hit2? := some (i, a.getArg! 0)
      let (some (idx1, pAddr1), some (idx2, _)) := (hit1?, hit2?)
        | throwError "copy: missing stp two16 slots at offset {immNat}"
      let hA1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr1)
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg, imm]) pAddr1)
      let nNext := mkNatLit (immNat + 16)
      let hA2 := mkApp4 (mkConst ``add_off_16) baseVal (mkNatLit immNat) nNext
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) nNext)
      let hV1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty vtVal1)
        (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt1) vtVal1)
      let hV2 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty vtVal2)
        (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt2) vtVal2)
      let arrGoal ← prepPerm #[restAtoms[idx1]!, restAtoms[idx2]!] #[idx1, idx2]
      let contGoal ← applyStepLemma arrGoal ``step_atom_stpQ128_two16
        (baseArgs ++ #[(`hsp, hSp), (`ha1, hA1), (`ha2, hA2), (`hv1, hV1), (`hv2, hV2)])
      return (← fastFinishCopy contGoal baseExpr curOff rbExpr)
    else
      let vt := instC.getArg! 1
      let mut ptsHit? : Option (Nat × Expr × Expr) := none
      for i in [:restAtoms.size] do
        let a := restAtoms[i]!.cleanupAnnotations
        if a.isAppOfArity ``AtomSep.ptsTo 3 && parseBaseOff? (a.getArg! 0) == some (baseVal, immNat) then
          ptsHit? := some (i, a.getArg! 0, (a.getArg! 2).cleanupAnnotations.getArg! 0); break
      let some (ptsIdx, pAddr, oldVal) := ptsHit?
        | throwError "copy: missing q128 slot at offset {immNat}"
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr)
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg, imm]) pAddr)
      let arrGoal ← prepPerm #[restAtoms[ptsIdx]!] #[ptsIdx]
      if isLdrQ then
        let hAd := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr) #[targetPc, vt, baseReg, imm, pAddr, rbExpr, hAddr]
        let hFin := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, vt, baseReg, imm, rbExpr, oldVal]
        let contGoal ← applyStepLemma arrGoal ``AtomSep.step_atom_memRead_noReloc
          (baseArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``AtomSep.length_leBytes128) oldVal), (`hfin, hFin)])
        return (← fastFinishCopy contGoal baseExpr curOff rbExpr)
      else
        let some vtBv ← evalClosedBitVecNat? 5 vt | throwError "copy: non-const vt"
        let vtVal := simdArgs[vtBv.toNat]!
        let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty vtVal)
          (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt) vtVal)
        let hEval := mkAppN (mkConst ``Ntt768SimdMoves.evalMemWrite_strQ128_addr) #[targetPc, vt, baseReg, imm, pAddr, rbExpr, vtVal, hAddr, hVal]
        let contGoal ← applyStepLemma arrGoal ``AtomSep.step_atom_memWrite_ptsTo_noReloc
          (baseArgs ++ #[(`hsp, hSp), (`heval, hEval), (`hlen, mkApp2 (mkConst ``Ntt768SimdMoves.leBytes128_len_eq) oldVal vtVal)])
        return (← fastFinishCopy contGoal baseExpr curOff rbExpr)

private meta def atStopOffCopy (goal : MVarId) (stopOff : Nat) : MetaM Bool :=
  goal.withContext do
    let gTy := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

elab "copy_slots_steps" "to" off:num : tactic => withMainContext do
  let stopOff := off.getNat
  let mainG ← getMainGoal
  let g0 ← withStepperRecDepth <| withDeepSliceMode do
    let mut g ← normGoalRegsInPlace mainG (etaBareFVar := false)
    let some c ← Ntt768Step.buildCachedAtomFacts? g | throwError "copy_slots_steps: missing cached facts"
    let mut n := 0
    while n < 128 do
      if (← atStopOffCopy g stopOff) then break
      g ← stepCopyOne g c
      n := n + 1
    unless (← atStopOffCopy g stopOff) do
      throwError "copy_slots_steps: did not reach {fmtHexOff stopOff}"
    return g
  replaceMainGoal [g0]

/-! ## 3. 3-Column Row Write-Back (`+0x026c -> +0x0504 / +0x3280`) -/

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

private def copyHdrBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x026c 0x1c
private def copyCol0Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x0288 0xb8
private def copyCol1Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x0340 0xc0
private def copyCol2Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x0400 0x104

private theorem cal_copyHdr (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 280 copyHdrBytes)
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 280) (start := 0x026c) (len := 0x1c)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem cal_copyCol0 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 281 copyCol0Bytes)
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x288#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 281) (start := 0x0288) (len := 0xb8)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem cal_copyCol1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 282 copyCol1Bytes)
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x340#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 282) (start := 0x0340) (len := 0xc0)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem cal_copyCol2 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 283 copyCol2Bytes)
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 283) (start := 0x0400) (len := 0x104)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

attribute [local irreducible] PolyVec128

theorem step_copy_col0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp rowBase : BitVec 64} {rb : MachineRegs} {a0 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0) (hrb_sp : rb.sp = sp) (hrb_x9 : rb.x9 = rowBase)
    (hv0 : rb.simd.v0 = PolyVec128 a0 0) (hv1 : rb.simd.v1 = PolyVec128 a0 1)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x8 = rb.x8 → rb'.x9 = rowBase → rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
      rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x27 = rb.x27 → rb'.x28 = rb.x28 →
      rb'.x29 = rb.x29 → rb'.pstate = rb.pstate →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x340#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          spSlots16 sp (PolyVec128 a0) 0x10f0 2 30 ∗
          vecSlotsFrom rowBase .full (PolyVec128 a0) 0 0 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x288#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        spSlots16 sp (PolyVec128 a0) 0x10f0 2 30 ∗
        vecSlotsFrom rowBase .full (fun _ => 0#128) 0 0 32 ∗ R) post := by
  dsimp only [spSlots16, vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  simp only [AtomSep.sepConj_emp]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hrb_sp hrb_x9 hv0 hv1
  change v0 = PolyVec128 a0 ⟨0, by decide⟩ at hv0
  change v1 = PolyVec128 a0 ⟨1, by decide⟩ at hv1
  subst spR x9 v0 v1
  apply with_sub_front (cal_copyCol0 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x288#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x288#64)).atomAddr (subAtom 281 copyCol0Bytes).id from rfl]
  copy_slots_steps to 0xb8
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x288#64)).atomAddr (subAtom 281 copyCol0Bytes).id + 0xb8#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x340#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x288#64) + 0xb8#64 = _; rw [BitVec.add_assoc]; rfl]
  refine (fun {r R} (h : ∀ rb', rb' = r → Reaches onExit _ (regsOwn rb' ∗ R) post) => h r rfl) fun rb' hrb' => ?_
  refine Reaches.mono_pre ?_
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl))
  dsimp only [spSlots16, vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  simp only [AtomSep.sepConj_emp]
  invntt_frame

theorem step_copy_col1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp rowBase : BitVec 64} {rb : MachineRegs} {a1 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0) (hrb_sp : rb.sp = sp) (hrb_x9 : rb.x9 = rowBase)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x8 = rb.x8 → rb'.x9 = rowBase → rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
      rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x27 = rb.x27 → rb'.x28 = rb.x28 →
      rb'.x29 = rb.x29 → rb'.pstate = rb.pstate →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          spSlots16 sp (PolyVec128 a1) 0x12f0 0 32 ∗
          vecSlotsFrom rowBase .full (PolyVec128 a1) 0x200 0 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x340#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        spSlots16 sp (PolyVec128 a1) 0x12f0 0 32 ∗
        vecSlotsFrom rowBase .full (fun _ => 0#128) 0x200 0 32 ∗ R) post := by
  dsimp only [spSlots16, vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hrb_sp hrb_x9
  subst spR x9
  apply with_sub_front (cal_copyCol1 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x340#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x340#64)).atomAddr (subAtom 282 copyCol1Bytes).id from rfl]
  copy_slots_steps to 0xc0
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x340#64)).atomAddr (subAtom 282 copyCol1Bytes).id + 0xc0#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x340#64) + 0xc0#64 = _; rw [BitVec.add_assoc]; rfl]
  refine (fun {r R} (h : ∀ rb', rb' = r → Reaches onExit _ (regsOwn rb' ∗ R) post) => h r rfl) fun rb' hrb' => ?_
  refine Reaches.mono_pre ?_
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl))
  dsimp only [spSlots16, vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  invntt_frame

theorem step_copy_col2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp rowBase : BitVec 64} {rb : MachineRegs} {a2 : Poly16} {r : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hr : r < 3) (hsp_al : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x8 : rb.x8 = BitVec.ofNat 64 (r + 1)) (hrb_x9 : rb.x9 = rowBase)
    (hrb_x19 : rb.x19 = pl.atomAddr keccakRcAtom.id) (hrb_x20 : rb.x20 = sp + 0x10d0#64)
    (hrb_x21 : rb.x21 = sp + 0x30c0#64) (hrb_x23 : rb.x23 = sp + 0x9b8#64)
    (hrb_x24 : rb.x24 = 544#64) (hrb_x25 : rb.x25 = sp + 0x37c8#64)
    (hrb_x26 : rb.x26 = (sp + 0x36c0#64) + 11#64) (hrb_x27 : rb.x27 = 256#64)
    (hrb_x28 : rb.x28 = sp + 0x36c0#64) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hrb_pst : rb.pstate = AtomSep.subPState (BitVec.ofNat 64 (r + 1)) 3#64)
    (hcont : ∀ rb' : MachineRegs,
      rb' = sampleNttOuterRegs rb' pl sp (BitVec.ofNat 64 (r + 1)) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if r = 2 then 0x3280#64 else 0x504#64))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          spSlots16 sp (PolyVec128 a2) 0x1510 0 32 ∗
          vecSlotsFrom rowBase .full (PolyVec128 a2) 0x400 0 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        spSlots16 sp (PolyVec128 a2) 0x1510 0 32 ∗
        vecSlotsFrom rowBase .full (fun _ => 0#128) 0x400 0 32 ∗ R) post := by
  dsimp only [spSlots16, vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hrb_sp hrb_x8 hrb_x9 hrb_x19 hrb_x20 hrb_x21 hrb_x23 hrb_x24 hrb_x25 hrb_x26 hrb_x27 hrb_x28 hrb_x29 hrb_pst
  subst spR x8 x9 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 pst
  apply with_sub_front (cal_copyCol2 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64)).atomAddr (subAtom 283 copyCol2Bytes).id from rfl]
  copy_slots_steps to 0x100
  sym_branch hbr
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · exfalso; exact absurd hbr (by decide)
    · exfalso; exact absurd hbr (by decide)
    · simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64)).atomAddr (subAtom 283 copyCol2Bytes).id + 0x2e80#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x3280#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64) + 0x2e80#64 = _; rw [BitVec.add_assoc]; rfl]
      refine (fun {r R} (h : ∀ rb', rb' = r → Reaches onExit _ (regsOwn rb' ∗ R) post) => h r rfl) fun rb' hrb' => ?_
      refine Reaches.mono_pre ?_ (hcont rb' (by subst hrb'; rfl))
      dsimp only [spSlots16, vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
      simp only [AtomSep.sepConj_emp]
      invntt_frame
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64)).atomAddr (subAtom 283 copyCol2Bytes).id + 0x104#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64) + 0x104#64 = _; rw [BitVec.add_assoc]; rfl]
      refine (fun {r R} (h : ∀ rb', rb' = r → Reaches onExit _ (regsOwn rb' ∗ R) post) => h r rfl) fun rb' hrb' => ?_
      refine Reaches.mono_pre ?_ (hcont rb' (by subst hrb'; rfl))
      dsimp only [spSlots16, vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
      simp only [AtomSep.sepConj_emp]
      invntt_frame
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64)).atomAddr (subAtom 283 copyCol2Bytes).id + 0x104#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x400#64) + 0x104#64 = _; rw [BitVec.add_assoc]; rfl]
      refine (fun {r R} (h : ∀ rb', rb' = r → Reaches onExit _ (regsOwn rb' ∗ R) post) => h r rfl) fun rb' hrb' => ?_
      refine Reaches.mono_pre ?_ (hcont rb' (by subst hrb'; rfl))
      dsimp only [spSlots16, vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
      simp only [AtomSep.sepConj_emp]
      invntt_frame
    · exfalso; exact absurd hbr (by decide)

theorem step_copy_hdr {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp rowBase : BitVec 64} {rb : MachineRegs} {a0 : Poly16} {r : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hr : r < 3) (hsp_al : sp.toNat % 16 = 0)
    (hrowBase : rowBase = sp + BitVec.ofNat 64 (0x1ad0 + 0x600 * r))
    (hrb_sp : rb.sp = sp) (hrb_x8 : rb.x8 = BitVec.ofNat 64 (r + 1))
    (hrb_x22 : rb.x22 = BitVec.ofNat 64 r)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x8 = BitVec.ofNat 64 (r + 1) → rb1.x9 = rowBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x23 = rb.x23 →
      rb1.x24 = rb.x24 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 → rb1.x27 = rb.x27 →
      rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.pstate = AtomSep.subPState (BitVec.ofNat 64 (r + 1)) 3#64 →
      rb1.simd.v0 = PolyVec128 a0 0 → rb1.simd.v1 = PolyVec128 a0 1 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x288#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x10d0#64) .full (leBytes128 (PolyVec128 a0 0)) ∗
          ptsTo (sp + 0x10e0#64) .full (leBytes128 (PolyVec128 a0 1)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x10d0#64) .full (leBytes128 (PolyVec128 a0 0)) ∗
        ptsTo (sp + 0x10e0#64) .full (leBytes128 (PolyVec128 a0 1)) ∗ R) post := by
  apply with_sub_front (cal_copyHdr pl)
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hrb_sp hrb_x8 hrb_x22
  subst spR x8 x22
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)).atomAddr (subAtom 280 copyHdrBytes).id from rfl]
  ntt768_chunk_steps to 0x1c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)).atomAddr (subAtom 280 copyHdrBytes).id + 0x1c#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x288#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64) + 0x1c#64 = _; rw [BitVec.add_assoc]; rfl]
  have hx9_eq : Add.add (Add.add sp 4096#64) 2768#64 +
      BitVec.ofNat 64 r * BitVec.zeroExtend 64 (BitVec.truncate 32 1536#64) = rowBase := by
    subst hrowBase
    change ((sp + 4096#64) + 2768#64) + BitVec.ofNat 64 r * 1536#64 = _
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> bv_omega
  refine (fun {r R} (h : ∀ rb1, rb1 = r → Reaches onExit _ (regsOwn rb1 ∗ R) post) => h r rfl) fun rb1 hrb1 => ?_
  exact Reaches.mono_pre (by invntt_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; exact hx9_eq)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl))

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRowCopy
