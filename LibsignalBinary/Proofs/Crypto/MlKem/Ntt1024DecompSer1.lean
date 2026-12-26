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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import GeneratedLean.CryptoAtoms
meta import Lean
meta import ProofLib.Arm64
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase

/-!
# Kyber-1024 `kyber_decapsulate` NEON `compress_1 + serialize_1` Loop (`Ntt1024DecompSer1`)

Proves the `16`-iteration NEON `compress_1 + serialize_1` loop in `kyber_decapsulate`
(`+0x3918..+0x3990`, `subAtom 2200`), writing `32` bytes equal to `compressAndEncode 1 f` at `outPtr`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DecompSer1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Reaches SepPersistent regsOwn MachineRegs ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly bytesToPoly16 compressCoeff compressAndEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 dup8x16 PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdCmltZero8h simdUshl8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonCompress1PreShift8h neonCompress1Lane16
  lane16_neonCompress1PreShift8h neonCompress1Lane16_of_mod
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  simdAddv8h byteEncodeHalf byteEncodeChunk_eq_append_half byteEncode_eq_flatten_chunks
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (
  neonSerialize1MsbHalf neonSerialize1MsbHalf_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  reaches_keep_ctx_subslice reaches_drop_sub shiftPl_addr_zero shiftPl_addr_off
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw (
  atomsep_ushl8h_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase (
  polyBounded16_imp_compress_bounds chunkPrefixBytes chunkPrefixBytes_eq_flatten_range
  ptsTo_chunkPrefixBytes_snoc ptsToUninit_init_chunks uninitSlots_step_stride
  ptsTo_focus_slice32 word128_readSlice32_lo word128_readSlice32_hi
  atomsep_cmltZero8h_eq atomsep_add8h_eq
)

/-! ## 1. Sub-Atom `2200` & Pure `compress_1 + serialize_1` Algebra -/

@[expose] def ser1LoopAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 2200 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3918 0x78)
theorem ser1LoopAtom_len : ser1LoopAtom.bytes.length = 0x78 := by decide +kernel
theorem ser1LoopAtom_norel : ser1LoopAtom.relocs = [] := rfl
theorem ser1LoopAtom_align : Nat.max ser1LoopAtom.align 4 % 4 = 0 := rfl

@[expose] def ser1ChunkAt (inBytes : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  let v0 := PolyVec128 (bytesToPoly16 inBytes) ⟨2 * (c % 16), by omega⟩
  let v1 := PolyVec128 (bytesToPoly16 inBytes) ⟨2 * (c % 16) + 1, by omega⟩
  [(neonSerialize1MsbHalf (neonCompress1PreShift8h v0)).truncate 8,
   (neonSerialize1MsbHalf (neonCompress1PreShift8h v1)).truncate 8]

private theorem ser1ChunkAt_length (inBytes : List (BitVec 8)) (c : Nat) :
    (ser1ChunkAt inBytes c).length = 2 := rfl

private theorem array_map_getD_nat (f : Array Nat) (g : Nat → Nat) (idx : Nat)
    (hidx : idx < f.size) : (f.map g).getD idx 0 = g (f.getD idx 0) := by
  simp [Array.getD, hidx]

private theorem ser1ChunkAt_flatten_eq_compressAndEncode
    {inBytes : List (BitVec 8)} {f : Poly}
    (hf : f.size = 256)
    (hbnd : ∀ i < 256,
      -3329 ≤ ((bytesToPoly16 inBytes).getD i 0#16).toInt ∧
      ((bytesToPoly16 inBytes).getD i 0#16).toInt < 3329)
    (hrep : PolyRepresents (bytesToPoly16 inBytes) f) :
    chunkPrefixBytes (ser1ChunkAt inBytes) 16 = compressAndEncode 1 f := by
  rw [chunkPrefixBytes_eq_flatten_range, compressAndEncode,
      byteEncode_eq_flatten_chunks 1 (by decide) (f.map (compressCoeff 1))]
  congr 1
  apply List.map_congr_left
  intro c hc_mem
  have hc : c < 16 := List.mem_range.mp hc_mem
  unfold ser1ChunkAt
  simp only [Nat.mod_eq_of_lt hc]
  change [(neonSerialize1MsbHalf (neonCompress1PreShift8h
      (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * c, by omega⟩))).truncate 8] ++
    [(neonSerialize1MsbHalf (neonCompress1PreShift8h
      (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * c + 1, by omega⟩))).truncate 8] = _
  rw [neonSerialize1MsbHalf_eq, neonSerialize1MsbHalf_eq, byteEncodeChunk_eq_append_half]
  have h0 : (fun j : Fin 8 =>
        lane16 (neonCompress1PreShift8h (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * c, by omega⟩)) j >>> 15) =
      fun j : Fin 8 => BitVec.ofNat 16 ((f.map (compressCoeff 1)).getD (16 * c + j.val) 0) := by
    funext j
    have hidx : 16 * c + j.val < 256 := by omega
    rw [lane16_neonCompress1PreShift8h, lane16_polyVec128]
    change neonCompress1Lane16 _ = _
    rw [show 8 * (2 * c) + j.val = 16 * c + j.val by omega,
        array_map_getD_nat f (compressCoeff 1) (16 * c + j.val) (by omega),
        ← neonCompress1Lane16_of_mod (hbnd _ hidx).1 (hbnd _ hidx).2 (hrep.2 _ hidx),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 : (fun j : Fin 8 =>
        lane16 (neonCompress1PreShift8h (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * c + 1, by omega⟩)) j >>> 15) =
      fun j : Fin 8 => BitVec.ofNat 16 ((f.map (compressCoeff 1)).getD (16 * c + (8 + j.val)) 0) := by
    funext j
    have hidx : 16 * c + (8 + j.val) < 256 := by omega
    rw [lane16_neonCompress1PreShift8h, lane16_polyVec128]
    change neonCompress1Lane16 _ = _
    rw [show 8 * (2 * c + 1) + j.val = 16 * c + (8 + j.val) by omega,
        array_map_getD_nat f (compressCoeff 1) (16 * c + (8 + j.val)) (by omega),
        ← neonCompress1Lane16_of_mod (hbnd _ hidx).1 (hbnd _ hidx).2 (hrep.2 _ hidx),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h0, h1]

private theorem cmp16_bne_lt15 {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 c + 1#64 != 16#64) = true := by
  have hall : ∀ j : Fin 15, (BitVec.ofNat 64 j.val + 1#64 != 16#64) = true := by decide
  exact hall ⟨c, hc⟩

private theorem cmp16_bne_eq15 :
    (BitVec.ofNat 64 15 + 1#64 != 16#64) = false := by decide

private theorem addr_mul2_eq_shl1 (outPtr : BitVec 64) {c : Nat} (hc : c < 16) :
    outPtr + BitVec.ofNat 64 (2 * c) = outPtr + (BitVec.ofNat 64 c <<< 1) := by
  have hall : ∀ j : Fin 16, BitVec.ofNat 64 (2 * j.val) = (BitVec.ofNat 64 j.val <<< 1) := by
    decide
  exact congrArg (outPtr + ·) (hall ⟨c, hc⟩)

private theorem mask_0xf2ff_128_eq :
    (0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 : BitVec 128) = dup8x16 0xf2ff#16 := by decide

private theorem mask_bic_0xf2ff_128_eq :
    (~~~advSimdExpandImm true 11#4 13#8 ++ ~~~advSimdExpandImm true 11#4 13#8) =
      dup8x16 0xf2ff#16 := by decide

private theorem atomsep_sub8h_eq (vn vm : BitVec 128) :
    zipSimdLanes true 16 vn vm (fun a b => a - b) = simdSub8h vn vm := by
  let s0 : AtomSep.SimdRegs := ⟨vn, vm, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128⟩
  let rb : MachineRegs := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    ⟨false, false, false, false⟩, 0#32, s0⟩
  have h := Ntt1024Base.evalPure_simdSub8h 0#64 1#5 0#5 2#5 rb
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?] at h
  simp (config := { decide := true }) only [↓reduceIte] at h
  exact congrArg (fun x => x.2.simd.v2) (Option.some.inj h)

private theorem atomsep_addv8h_sum_eq (v : BitVec 128) :
    (((((((((0#128 + (v &&& 65535#128)) + ((v >>> 16) &&& 65535#128)) +
        ((v >>> 32) &&& 65535#128)) + ((v >>> 48) &&& 65535#128)) +
        ((v >>> 64) &&& 65535#128)) + ((v >>> 80) &&& 65535#128)) +
        ((v >>> 96) &&& 65535#128)) + ((v >>> 112) &&& 65535#128)) &&& 65535#128) =
      (simdAddv8h v).zeroExtend 128 := by
  let s0 : AtomSep.SimdRegs := ⟨v, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128⟩
  let rb : MachineRegs := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    ⟨false, false, false, false⟩, 0#32, s0⟩
  have h := Ntt1024Simd.evalPure_simdAddv8h 0#64 0#5 1#5 rb
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdAcrossLanesPure?] at h
  simp (config := { decide := true }) only [↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', bind, pure, Id.run] at h
  exact congrArg (fun x => x.2.simd.v1) (Option.some.inj h)

open Lean Meta Elab Tactic in
elab "let_goal_pts_at" addrStx:term " => " id:ident : tactic => withMainContext do
  let addrTarget ← elabTerm addrStx (some (mkApp (mkConst ``BitVec) (mkRawNatLit 64)))
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let flat ← AtomSep.flattenSepConj (ty.getArg! 2)
  let mut found? : Option Expr := none
  for a in flat.atoms do
    let ac := a.cleanupAnnotations
    if ac.isAppOfArity ``ptsTo 3 then
      if ← withReducible (isDefEq (ac.getArg! 0) addrTarget) then
        found? := some (ac.getArg! 2)
        break
  let some bsExpr := found?
    | throwError "let_goal_pts_at: no matching ptsTo in goal"
  let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkRawNatLit 8))
  let (_, gIntro) ← (← g.define id.getId listBv8Ty bsExpr).intro1P
  replaceMainGoal [gIntro]

/-! ## 2. Single-Iteration & Full `16`-Iteration Loop (`+0x3918..+0x3990`) -/

@[expose] def ser1Clobbered (rb0 rb : MachineRegs) (x8Val x9Val outPtr : BitVec 64) : Prop :=
  ∃ x10 x11 x12 nz v4 v5 v6 v7,
    rb = { rb0 with
      x8 := x8Val, x9 := x9Val, x10 := x10, x11 := x11, x12 := x12,
      x19 := outPtr, pstate := nz,
      simd := { rb0.simd with v4 := v4, v5 := v5, v6 := v6, v7 := v7 } }

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
private theorem ser1Loop_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {inPtr outPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 512)
    (hv0 : rb0.simd.v0 = dup8x16 1664#16)
    (hv1 : rb0.simd.v1 = dup8x16 0xfcc0#16)
    (hv2 : rb0.simd.v2 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128)
    (hv3 : rb0.simd.v3 = 0x00800040002000100008000400020001#128)
    (hrb : ser1Clobbered rb0 rb (BitVec.ofNat 64 c) (inPtr + BitVec.ofNat 64 (32 * c + 16)) outPtr)
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      ser1Clobbered rb0 rb' (BitVec.ofNat 64 (c + 1))
        (inPtr + BitVec.ofNat 64 (32 * (c + 1) + 16)) outPtr →
      Reaches onExit (plSub.atomAddr ser1LoopAtom.id + 0#64)
        (CodeAtomLoaded ser1LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo outPtr .full (chunkPrefixBytes (ser1ChunkAt bs) (c + 1)) ∗
          uninitSlots outPtr (2 * (c + 1)) 2 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      ser1Clobbered rb0 rb' 16#64 (inPtr + 528#64) outPtr →
      Reaches onExit (plSub.atomAddr ser1LoopAtom.id + 0x78#64)
        (CodeAtomLoaded ser1LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo outPtr .full (chunkPrefixBytes (ser1ChunkAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr ser1LoopAtom.id + 0#64)
      (CodeAtomLoaded ser1LoopAtom plSub ∗ regsOwn rb ∗ ptsTo inPtr dq bs ∗
        ptsTo outPtr .full (chunkPrefixBytes (ser1ChunkAt bs) c) ∗
        uninitSlots outPtr (2 * c) 2 (16 - c) ∗ R) post := by
  rcases hrb with ⟨x10, x11, x12, nz, v4, v5, v6, v7, rfl⟩
  have hsl_len : (AtomSep.Pure.readSlice bs (32 * c) 32).length = 32 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hfocus := ptsTo_focus_slice32 inPtr dq bs hbs c hc
  have hoff : inPtr + BitVec.ofNat 64 (32 * c) =
      inPtr + BitVec.ofNat 64 (32 * c + 16 + 18446744073709551600) := by
    have hall : ∀ j : Fin 16,
        BitVec.ofNat 64 (32 * j.val) = BitVec.ofNat 64 (32 * j.val + 16 + 18446744073709551600) := by
      decide
    exact congrArg (inPtr + ·) (hall ⟨c, hc⟩)
  rw [hoff] at hfocus
  have huninit := uninitSlots_step_stride outPtr 2 c hc
  have haddr := addr_mul2_eq_shl1 outPtr hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv2, hv3]
  conv in ptsTo inPtr dq bs => rw [hfocus]
  conv in uninitSlots _ _ _ _ => rw [huninit, haddr]
  sym_kyber_seg ser1LoopAtom ser1LoopAtom_len ser1LoopAtom_norel ser1LoopAtom_align to 0x14
  conv in regsOwn _ =>
    rw [word128_readSlice32_lo hbs c hc, word128_readSlice32_hi hbs c hc]
  sym_kyber_seg ser1LoopAtom ser1LoopAtom_len ser1LoopAtom_norel ser1LoopAtom_align to 0x74
  let_goal_pts_at (outPtr + (BitVec.ofNat 64 c <<< 1)) => bsActual
  have hbytes_eq : bsActual = ser1ChunkAt bs c := by
    unfold_local_lets
    clear bsActual htaken hdone hfocus huninit haddr hsl_len hoff
    have hrng : List.range' ([0:8] : Std.Legacy.Range).start
        ([0:8] : Std.Legacy.Range).size ([0:8] : Std.Legacy.Range).step =
        [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    simp only [
      show (BitfieldOp.BFM == BitfieldOp.UBFM) = false from rfl,
      show (BitfieldOp.BFM == BitfieldOp.SBFM) = false from rfl,
      show Nat.shiftLeft 1 24 - 1 = 16777215 from rfl,
      Bool.false_eq_true, ↓reduceIte, atomsep_cmltZero8h_eq, mask_0xf2ff_128_eq, mask_bic_0xf2ff_128_eq,
      atomsep_sub8h_eq, atomsep_add8h_eq, atomsep_ushl8h_eq,
      Std.Legacy.Range.forIn_eq_forIn_range', hrng,
      List.forIn_cons, List.forIn_nil, bind, pure, Id.run,
      Nat.zero_mul, Nat.reduceMul, BitVec.ushiftRight_zero, atomsep_addv8h_sum_eq]
    unfold ser1ChunkAt neonSerialize1MsbHalf neonCompress1PreShift8h
    simp only [Nat.mod_eq_of_lt hc]
    set s0 := simdAddv8h
      (simdUshl8h
        (simdAdd8h
          (simdCmltZero8h
              (simdAdd8h
                (simdSub8h
                  (simdCmltZero8h (PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩) &&& dup8x16 0xf2ff#16)
                  (PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩))
                (dup8x16 1664#16)) ^^^
            simdAdd8h
              (simdSub8h
                (simdCmltZero8h (PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩) &&& dup8x16 0xf2ff#16)
                (PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩))
              (dup8x16 1664#16))
          (dup8x16 0xfcc0#16))
        0xfff8fff7fff6fff5fff4fff3fff2fff1#128 &&&
      0x00800040002000100008000400020001#128)
    set s1 := simdAddv8h
      (simdUshl8h
        (simdAdd8h
          (simdCmltZero8h
              (simdAdd8h
                (simdSub8h
                  (simdCmltZero8h (PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩) &&& dup8x16 0xf2ff#16)
                  (PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩))
                (dup8x16 1664#16)) ^^^
            simdAdd8h
              (simdSub8h
                (simdCmltZero8h (PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩) &&& dup8x16 0xf2ff#16)
                (PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩))
              (dup8x16 1664#16))
          (dup8x16 0xfcc0#16))
        0xfff8fff7fff6fff5fff4fff3fff2fff1#128 &&&
      0x00800040002000100008000400020001#128)
    clear_value s0 s1
    dsimp only [Arm64.leBytes16]
    simp only [List.cons.injEq, and_true]
    constructor
    all_goals
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b <;>
        first | omega | simp (config := { decide := true }) [BitVec.truncate_eq_setWidth,
          BitVec.zeroExtend, BitVec.getLsbD_ofNat,
          LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.getLsbD_0xffffffff_64]
  conv in ptsTo (outPtr + (BitVec.ofNat 64 c <<< 1)) .full _ =>
    change ptsTo (outPtr + (BitVec.ofNat 64 c <<< 1)) .full bsActual
    rw [← haddr, hbytes_eq]
  clear hbytes_eq bsActual
  have hmerge_in := hfocus.symm
  have hmerge_out := ptsTo_chunkPrefixBytes_snoc outPtr (ser1ChunkAt bs)
    (ser1ChunkAt_length bs) c (by omega)
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp16_bne_eq15.symm.trans hbr)
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    let_goal_rb rbEnd
    have hnext := htaken hc15 rbEnd
      ⟨rbEnd.x10, rbEnd.x11, rbEnd.x12, rbEnd.pstate,
       rbEnd.simd.v4, rbEnd.simd.v5, rbEnd.simd.v6, rbEnd.simd.v7, by
         dsimp +zetaDelta only [rbEnd]; rw [hv0, hv1, hv2, hv3]
         rw [← BitVec.ofNat_add c 1,
             show 32 * c + 16 + 32 = 32 * (c + 1) + 16 by omega]⟩
    exact AtomSep.Reaches.mono_pre (by sep_perm) hnext
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp16_bne_lt15 (by omega)))
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots outPtr (2 * (15 + 1)) 2 (16 - (15 + 1)) = AtomSep.emp from rfl]
    let_goal_rb rbEnd
    have hnext := hdone rfl rbEnd
      ⟨rbEnd.x10, rbEnd.x11, rbEnd.x12, rbEnd.pstate,
       rbEnd.simd.v4, rbEnd.simd.v5, rbEnd.simd.v6, rbEnd.simd.v7, by
         dsimp +zetaDelta only [rbEnd]; rw [hv0, hv1, hv2, hv3]; rfl⟩
    exact AtomSep.Reaches.mono_pre (by sep_perm) hnext

private theorem ser1Loop_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {inPtr outPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 512 →
      rb0.simd.v0 = dup8x16 1664#16 →
      rb0.simd.v1 = dup8x16 0xfcc0#16 →
      rb0.simd.v2 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 →
      rb0.simd.v3 = 0x00800040002000100008000400020001#128 →
      ser1Clobbered rb0 rb (BitVec.ofNat 64 (15 - m))
        (inPtr + BitVec.ofNat 64 (32 * (15 - m) + 16)) outPtr →
      (∀ rb' : MachineRegs,
        ser1Clobbered rb0 rb' 16#64 (inPtr + 528#64) outPtr →
        Reaches onExit (plSub.atomAddr ser1LoopAtom.id + 0x78#64)
          (CodeAtomLoaded ser1LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
            ptsTo outPtr .full (chunkPrefixBytes (ser1ChunkAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr ser1LoopAtom.id + 0#64)
        (CodeAtomLoaded ser1LoopAtom plSub ∗ regsOwn rb ∗ ptsTo inPtr dq bs ∗
          ptsTo outPtr .full (chunkPrefixBytes (ser1ChunkAt bs) (15 - m)) ∗
          uninitSlots outPtr (2 * (15 - m)) 2 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb inPtr outPtr dq bs post _hm hbs hv0 hv1 hv2 hv3 hrb hcont
    exact ser1Loop_step 15 (by decide) hbs hv0 hv1 hv2 hv3 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb inPtr outPtr dq bs post hm hbs hv0 hv1 hv2 hv3 hrb hcont
    exact ser1Loop_step (15 - (m' + 1)) (by omega) hbs hv0 hv1 hv2 hv3 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv1 hv2 hv3 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_decapsulate` `+0x3918..+0x3990`: 16-iteration NEON `compress_1 + serialize_1` loop
    writing `32` bytes equal to `compressAndEncode 1 f` at `outPtr`. -/
theorem dec_ser1_loop_3918 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {inPtr outPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {f : Poly} {B : Int} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 512) (hf : f.size = 256) (hB : B < 3329)
    (hbnd : PolyBounded16 B (bytesToPoly16 bs))
    (hrep : PolyRepresents (bytesToPoly16 bs) f)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = inPtr + 16#64) (hx19 : rb.x19 = outPtr)
    (hv0 : rb.simd.v0 = dup8x16 1664#16)
    (hv1 : rb.simd.v1 = dup8x16 0xfcc0#16)
    (hv2 : rb.simd.v2 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128)
    (hv3 : rb.simd.v3 = 0x00800040002000100008000400020001#128)
    (hcont : ∀ rb' : MachineRegs,
      ser1Clobbered rb rb' 16#64 (inPtr + 528#64) outPtr →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3990#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo outPtr .full (compressAndEncode 1 f) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3918#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo inPtr dq bs ∗ ptsToUninit outPtr 32 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded ser1LoopAtom
      (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3918#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x78)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3918#64) ser1LoopAtom]
  conv in ptsToUninit _ 32 => change ptsToUninit _ (2 * 16)
  sep_rw [ptsToUninit_init_chunks outPtr 2 (ser1ChunkAt bs) (by decide)]
  have hloop := ser1Loop_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3918#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (inPtr := inPtr) (outPtr := outPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv1 hv2 hv3
    ⟨rb.x10, rb.x11, rb.x12, rb.pstate,
     rb.simd.v4, rb.simd.v5, rb.simd.v6, rb.simd.v7, by
       cases rb; dsimp only at hx8 hx9 hx19 ⊢; subst hx8 hx9 hx19; rfl⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberDecapsNeonAtom.id ser1LoopAtom 0x3918 0x78 0x3990 rfl,
          ser1ChunkAt_flatten_eq_compressAndEncode hf
            (polyBounded16_imp_compress_bounds hB hbnd) hrep]
      exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rb' hrb'))
  exact AtomSep.Reaches.mono_pre (by sep_perm) hloop

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DecompSer1
