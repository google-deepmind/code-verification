/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.MlkemValidatePkDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.MemcmpStrlen
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs

/-!
# Top-Level VDec V2 Proof of `mlkem768::incremental::validate_pk_bytes` (`ValidatePk`)

Proves unconditional `+0x0` `AbiCallOk` contracts (`validate_pk_bytes_atom_ok`,
`validate_pk_bytes_sym_ok`) for `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes`
via ProofLib V2 (`GeneratedLean.VDec.MlkemValidatePkDecomp`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails MachineRegs AbiCallOk emp
  ptsTo ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_elim_left sepConj_elim_right bupd_sepConj
  step_atom_tail_jump26
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt)
open VerifiedLibraries.MuslRust (
  memcpyAtom memsetAtom memcpy_uninit_sym_ok memset_uninit_sym_ok
)
open LibsignalBinary.Generated.Crypto (cst16_off3bc0Atom)
open LibsignalBinary.Generated.Runtime (bcmpAtom memcmpAtom)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec)
open LibsignalBinary.Proofs.Runtime.MemcmpStrlen (memcmp_atom_ok)
open CryptoGames.MLKEM (byteEncode mlkem768Incremental)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdUshl8h simdCmhs8h simdCmltZero8h simdTbl16b simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSli4s simdSli2d
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes keccak2_136_06SingleSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (evalPure_simdAnd16b evalPure_simdAdd8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd (
  evalPure_simdUshl8h evalPure_bic8h_0xf0_lsl8 evalPure_simdCmltZero8h
  evalPure_simdExt16b_8 evalPure_simdTbl16b evalPure_simdTrn1_8h evalPure_simdTrn2_8h
  evalPure_simdTrn1_4s evalPure_simdTrn2_4s evalPure_dup8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure (
  cst3bc0Vec reducePolyModQ reducePoly16ModQ deserModQHalfVec deserModQ_chunk_eq_polyVec128
  ser12VecPipe ser12StoreBytes_eq_slice ofNat64_eq_64_iff ofNat64_eq_1152_iff
  validPkBytes_false_of_hdr_ne validPkBytes_false_of_ek_ne eq32_iff_four_word64
  validPkBytes_false_of_hash_ne validPkBytes_eq_reencoded_decide
  evalPure_bic8h_0x0d_lsl8 evalPure_simdCmhs8h evalPure_simdSli4s_12 evalPure_simdSli2d_24
  evalPure_dupScalar_h2
)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (
  validatePkBytesSym validatePkAtom ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec
)
open GeneratedLean.VDec.MlkemValidatePkDecomp (
  mlkemValidatePkMachCFG mlkemValidatePkHints mlkemValidatePkIR mlkemValidatePk_decompiled
)
open VDec.IR (AllocaId Val)
open VDec.Lift (FrameLayout)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  abiToCallSpec3 fnSpecAt_of_abiCallOk_3 memcpyCallSpec fnSpecAt_memcpy memsetCallSpec fnSpecAt_memset
  liftFn_abiCallOk_liveVen noLiveVen_of_offsets
  ptsTo_to_uninit_exact ptsToU64_to_uninit ptsToU128_to_uninit ptsTo_slice_split ptsTo_carve_chunk
  wpOps_discard_storeQ wpOps_discard_storeQ4_step
  wpOps_discard_storePairQ wpOps_discard_storePairQ4_step
)

export LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (
  validatePkBytesSym validatePkAtom ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec
)

/-! ## 1. AdvSIMD Bridges & Pure Memory Helpers -/

private def vpkSimdRegs (v0 v1 v2 : BitVec 128) (x0 : BitVec 64 := 0#64) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := x0,
    simd := { (default : MachineRegs).simd with v0 := v0, v1 := v1, v2 := v2 } }

private theorem vpk_extract_v2 {instr : Arm64.Instr} (rb : MachineRegs) {a b : BitVec 128}
    (h1 : AtomSep.evalPureInstr? 0#64 instr rb = some (4#64, rb.writeVReg128 2#5 a))
    (h2 : AtomSep.evalPureInstr? 0#64 instr rb = some (4#64, rb.writeVReg128 2#5 b)) : a = b := by
  have heq := congrArg (fun o => o.map fun p => p.2.readVReg128 2#5) (h1.symm.trans h2)
  dsimp only [Option.map, AtomSep.MachineRegs.readVReg128, AtomSep.MachineRegs.writeVReg128] at heq
  exact Option.some.inj heq

private theorem vdec_simdAnd16b (vn vm vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 vn vm vd = (vn &&& vm) :=
  vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdAnd16b 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdAdd8h (vn vm vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true false 1#2 16#5 vn vm vd = simdAdd8h vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdAdd8h 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdUshl8h (vn vm vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 8#5 vn vm vd = simdUshl8h vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdUshl8h 0#64 1#5 0#5 2#5 _)

private theorem vdec_bic8h_0xf0_lsl8 (vd : BitVec 128) :
    VDec.IR.evalSimdModImmRmwVal true true 7#3 22#5 16#5 vd = (vd &&& dup8x16 0x0fff#16) :=
  vpk_extract_v2 (vpkSimdRegs 0#128 0#128 vd) rfl (evalPure_bic8h_0xf0_lsl8 0#64 2#5 _)

private theorem vdec_simdCmltZero8h (vn vd : BitVec 128) :
    VDec.IR.evalSimdTwoRegMiscVal true false 1#2 10#5 vn vd = simdCmltZero8h vn :=
  vpk_extract_v2 (vpkSimdRegs vn 0#128 vd) rfl (evalPure_simdCmltZero8h 0#64 0#5 2#5 _)

private theorem vdec_simdExt16b_8 (vn vm : BitVec 128) :
    VDec.IR.evalSimdExtVal true 8#4 vn vm = simdExt16b vn vm 8 :=
  vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdExt16b_8 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdTbl16b (vn vm vd : BitVec 128) :
    VDec.IR.evalSimdTblVal true 0#2 false vn 0#128 0#128 0#128 vm vd = simdTbl16b vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdTbl16b 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdTrn1_8h (vn vm : BitVec 128) :
    VDec.IR.evalSimdPermuteVal true 1#2 2#3 vn vm = simdTrn1_8h vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdTrn1_8h 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdTrn2_8h (vn vm : BitVec 128) :
    VDec.IR.evalSimdPermuteVal true 1#2 6#3 vn vm = simdTrn2_8h vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdTrn2_8h 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdTrn1_4s (vn vm : BitVec 128) :
    VDec.IR.evalSimdPermuteVal true 2#2 2#3 vn vm = simdTrn1_4s vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdTrn1_4s 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdTrn2_4s (vn vm : BitVec 128) :
    VDec.IR.evalSimdPermuteVal true 2#2 6#3 vn vm = simdTrn2_4s vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdTrn2_4s 0#64 1#5 0#5 2#5 _)

private theorem vdec_dup8h (x : BitVec 64) (vd : BitVec 128) :
    VDec.IR.evalSimdInsDupVecVal true false 2#5 1#4 (x.zeroExtend 128) vd =
      dup8x16 (x.truncate 16) :=
  vpk_extract_v2 (vpkSimdRegs 0#128 0#128 vd x) rfl (evalPure_dup8h 0#64 0#5 2#5 _)

private theorem vdec_bic8h_0x0d_lsl8 (vd : BitVec 128) :
    VDec.IR.evalSimdModImmRmwVal true true 0#3 22#5 13#5 vd = vd &&& dup8x16 0xf2ff#16 :=
  vpk_extract_v2 (vpkSimdRegs 0#128 0#128 vd) rfl (evalPure_bic8h_0x0d_lsl8 0#64 2#5 _)

private theorem vdec_simdCmhs8h (vn vm vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 7#5 vn vm vd = simdCmhs8h vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdCmhs8h 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdSli4s_12 (vn vd : BitVec 128) :
    VDec.IR.evalSimdImmShiftVal true true 5#4 4#3 10#5 vn vd = simdSli4s vd vn 12 :=
  vpk_extract_v2 (vpkSimdRegs vn 0#128 vd) rfl (evalPure_simdSli4s_12 0#64 0#5 2#5 _)

private theorem vdec_simdSli2d_24 (vn vd : BitVec 128) :
    VDec.IR.evalSimdImmShiftVal true true 11#4 0#3 10#5 vn vd = simdSli2d vd vn 24 :=
  vpk_extract_v2 (vpkSimdRegs vn 0#128 vd) rfl (evalPure_simdSli2d_24 0#64 0#5 2#5 _)

private theorem vdec_dupScalar_h2 (vn : BitVec 128) :
    Arm64.evalSimdDupScalar 10#5 vn = (lane16 vn 2).zeroExtend 128 :=
  vpk_extract_v2 (vpkSimdRegs vn 0#128 0#128) rfl (evalPure_dupScalar_h2 0#64 0#5 2#5 _)

private theorem vdec_dup8h_0d01 :
    VDec.IR.evalSimdInsDupVecVal true false 2#5 1#4 3329#128 0#128 = dup8x16 0x0d01#16 := by
  simpa using vdec_dup8h (BitVec.zeroExtend 64 0xd01#32) 0#128

local macro "simp_dup8h" : tactic => `(tactic|
  simp only [Bool.not_false, beq_self_eq_true, show (1#4 == 7#4) = false from rfl,
    show (1#4 == 5#4) = false from rfl, Bool.or_false, Bool.true_or, Bool.and_false,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, Option.getD_some, List.getElem?_nil,
    Option.getD_none, show BitVec.zeroExtend 128 (BitVec.zeroExtend 64 3329#32) = 3329#128 from rfl,
    show BitVec.zeroExtend 128 3329#64 = 3329#128 from rfl, vdec_dup8h_0d01])

private theorem bv64_add_const_right (a x c1 c2 : BitVec 64) :
    a + c1 + x + c2 = a + (c1 + c2) + x := by
  rw [BitVec.add_assoc (a + c1) x c2, BitVec.add_comm x c2, ← BitVec.add_assoc (a + c1) c2 x,
      BitVec.add_assoc a c1 c2]

private theorem bv64_shift_sub (a x c1 c2 c3 : BitVec 64) :
    a + c1 + (x - c2) + c3 = a + (c1 - c2 + c3) + x := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_comm x (-c2), ← BitVec.add_assoc (a + c1) (-c2) x,
      bv64_add_const_right, BitVec.add_assoc a c1 (-c2 + c3), ← BitVec.add_assoc c1 (-c2) c3]

private theorem bv64_shift_sub_off (a x c1 c2 c3 d : BitVec 64) :
    a + c1 + (x - c2) + (c3 + d) = a + (c1 - c2 + c3) + x + d := by
  rw [← BitVec.add_assoc _ c3 d, bv64_shift_sub]

private theorem bv64_ofNat_step (base : BitVec 64) (s c : Nat) :
    base + BitVec.ofNat 64 (s * c) + BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * (c + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show s * c + s = s * (c + 1) by rw [Nat.mul_succ]]

private theorem bv64_ofNat_add (s c : Nat) :
    BitVec.ofNat 64 (s * c) + BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (c + 1)) := by
  rw [← BitVec.ofNat_add, show s * c + s = s * (c + 1) by rw [Nat.mul_succ]]

private theorem bv64_neg_step (s c : Nat) (k : BitVec 64) :
    BitVec.ofNat 64 (s * c) - k + BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (c + 1)) - k := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-k),
      ← BitVec.add_assoc, bv64_ofNat_add]

private theorem roData_cst3bc0 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3bc0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3bc0Atom.id) .discarded (leBytes128 cst3bc0Vec) := by
  have h16 : cst16_off3bc0Atom.bytes = leBytes128 cst3bc0Vec := by decide
  rw [← h16]; exact roDataAtomLoaded_noRelocs (atom := cst16_off3bc0Atom) (pl := pl)

private def polyChunk32 (ekSlice : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  if hc : c < 16 then
    leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩) ++
    leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)
  else []

private theorem polyChunk32_length (ekSlice : List (BitVec 8)) {c : Nat} (hc : c < 16) :
    (polyChunk32 ekSlice c).length = 32 := by
  simp [polyChunk32, hc, AtomSep.Pure.leBytes128_length]

private def polyModQBytes (ekSlice : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range 16).map (polyChunk32 ekSlice)).flatten

private theorem polyModQBytes_length (ekSlice : List (BitVec 8)) :
    (polyModQBytes ekSlice).length = 512 := by
  have hr16 : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := rfl
  unfold polyModQBytes; rw [hr16]; simp [polyChunk32_length]

private theorem take_drop_flatten_fixed {α : Type} (w : Nat) :
    ∀ (xs : List (List α)) (i : Nat), (∀ l ∈ xs, l.length = w) → (hi : i < xs.length) →
      (xs.flatten.drop (w * i)).take w = xs[i]
  | [], _, _, hi => by simp at hi
  | x :: rest, 0, hw, _ => by
    have hx : x.length = w := hw x (by simp)
    simp [List.take_append_of_le_length (le_of_eq hx.symm), List.take_of_length_le (le_of_eq hx)]
  | x :: rest, i + 1, hw, hi => by
    have hx : x.length = w := hw x (by simp)
    rw [List.flatten_cons, show w * (i + 1) = w + w * i by rw [Nat.mul_succ, Nat.add_comm],
        List.drop_append, hx, Nat.add_sub_cancel_left,
        List.drop_of_length_le (by omega), List.nil_append]
    exact take_drop_flatten_fixed w rest i (fun l hl => hw l (by simp [hl])) (by simpa using hi)

private theorem polyModQBytes_take_chunk (ekSlice : List (BitVec 8)) {c : Nat} (hc : c < 16) :
    ((polyModQBytes ekSlice).drop (32 * c)).take 32 = polyChunk32 ekSlice c := by
  unfold polyModQBytes
  have h := take_drop_flatten_fixed 32 ((List.range 16).map (polyChunk32 ekSlice)) c
    (by intro l hl; simp only [List.mem_map, List.mem_range] at hl; rcases hl with ⟨k, hk, rfl⟩; exact polyChunk32_length ekSlice hk)
    (by simp [hc])
  simpa [hc] using h

private theorem polyModQBytes_prefix_step (ekSlice : List (BitVec 8)) {c : Nat} (hc : c < 16) :
    (polyModQBytes ekSlice).take (32 * (c + 1)) =
      (polyModQBytes ekSlice).take (32 * c) ++ polyChunk32 ekSlice c := by
  rw [← polyModQBytes_take_chunk ekSlice hc, show 32 * (c + 1) = 32 * c + 32 by omega, List.take_add]

private theorem polyModQ_merge_chunk (base : BitVec 64) (ekSlice : List (BitVec 8))
    {c : Nat} (hc16 : c < 16) :
    (ptsTo base .full ((polyModQBytes ekSlice).take (32 * c)) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c)) .full
       (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c) + 16#64) .full
       (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩))) ⊢
    ptsTo base .full ((polyModQBytes ekSlice).take (32 * (c + 1))) := by
  rw [polyModQBytes_prefix_step ekSlice hc16,
      ptsTo_append (by rw [List.length_take_of_le (by rw [polyModQBytes_length]; omega), polyChunk32_length ekSlice hc16]; omega),
      List.length_take_of_le (by rw [polyModQBytes_length]; omega)]
  dsimp only [polyChunk32]; simp only [hc16, ↓reduceDIte]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
  iStart; iFrame

private theorem byteEncode12_prefix_step (ekSlice : List (BitVec 8)) (c : Nat) :
    (byteEncode 12 (reducePolyModQ ekSlice)).take (24 * (c + 1)) =
      (byteEncode 12 (reducePolyModQ ekSlice)).take (24 * c) ++
        AtomSep.Pure.readSlice (byteEncode 12 (reducePolyModQ ekSlice)) (24 * c) 24 := by
  rw [show 24 * (c + 1) = 24 * c + 24 by omega, List.take_add]; rfl

private theorem vpk_ek_msg_split (p : BitVec 64) {ek hdr : List (BitVec 8)}
    (hek1152 : ek.length = 1152) (hhdr64 : hdr.length = 64) :
    ptsTo (p + 16#64) .full (ek ++ hdr.take 32) =
      (ptsTo (p + 16#64) .full ((ek.drop 0).take 384) ∗
       ptsTo (p + 400#64) .full ((ek.drop 384).take 384) ∗
       ptsTo (p + 784#64) .full ((ek.drop 768).take 384) ∗
       ptsTo (p + 1168#64) .full (hdr.take 32)) := by
  set ek0 := (ek.drop 0).take 384
  set ek1 := (ek.drop 384).take 384
  set ek2 := (ek.drop 768).take 384
  have h0 : ek0.length = 384 := by simp [ek0, hek1152]
  have h1 : ek1.length = 384 := by simp [ek1, hek1152]
  have h2 : ek2.length = 384 := by simp [ek2, hek1152]
  have hek_parts : ek ++ hdr.take 32 = ek0 ++ ek1 ++ ek2 ++ hdr.take 32 := by
    have s1 : ek = ek0 ++ ek.drop 384 := by dsimp [ek0]; rw [List.drop_zero]; exact (List.take_append_drop 384 ek).symm
    have s2 : ek.drop 384 = ek1 ++ (ek.drop 384).drop 384 := (List.take_append_drop 384 _).symm
    have s3 : (ek.drop 384).drop 384 = ek2 := by
      dsimp [ek2]; rw [List.drop_drop, show 384 + 384 = 768 from rfl]
      symm; exact List.take_of_length_le (by simp [hek1152])
    rw [s1, s2, s3]; simp [List.append_assoc]
  rw [hek_parts, ptsTo_append (by simp [h0, h1, h2, hhdr64]),
      ptsTo_append (by simp [h0, h1, h2]), ptsTo_append (by simp [h0, h1])]
  simp only [List.length_append, h0, h1, h2, BitVec.add_assoc, AtomSep.sepConj_assoc]
  rw [show (16#64 : BitVec 64) + 384#64 = 400#64 from rfl,
      show (16#64 : BitVec 64) + BitVec.ofNat 64 (384 + 384) = 784#64 from rfl,
      show (16#64 : BitVec 64) + BitVec.ofNat 64 (384 + 384 + 384) = 1168#64 from rfl]

private theorem ptsTo_carve_chunk24 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbs : bs.length = 384) {c : Nat} (hc : c < 16) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take (24 * c)) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * c)) dq (AtomSep.Pure.readSlice bs (24 * c) 8) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * c) + 8#64) dq (AtomSep.Pure.readSlice bs (24 * c + 8) 4) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * c) + 12#64) dq (AtomSep.Pure.readSlice bs (24 * c + 12) 8) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * c) + 20#64) dq (AtomSep.Pure.readSlice bs (24 * c + 20) 4) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * (c + 1))) dq (bs.drop (24 * (c + 1)))) := by
  have hlen : ∀ o n, o + n ≤ 384 → (AtomSep.Pure.readSlice bs o n).length = n := fun o n h => by
    simp [AtomSep.Pure.readSlice, hbs]; omega
  have h24 : (bs.drop (24 * c)).take 24 =
      AtomSep.Pure.readSlice bs (24 * c) 8 ++ AtomSep.Pure.readSlice bs (24 * c + 8) 4 ++
      AtomSep.Pure.readSlice bs (24 * c + 12) 8 ++ AtomSep.Pure.readSlice bs (24 * c + 20) 4 := by
    dsimp only [AtomSep.Pure.readSlice]
    rw [show (24 : Nat) = 8 + 16 from rfl, List.take_add, List.drop_drop,
        show (16 : Nat) = 4 + 12 from rfl, List.take_add, List.drop_drop,
        show (12 : Nat) = 8 + 4 from rfl, List.take_add, List.drop_drop]
    simp [Nat.add_assoc, List.append_assoc]
  rw [ptsTo_carve_chunk (24 * c) 24 (by omega) (by omega), h24,
      ptsTo_append (by simp [hlen, show 24 * c + 8 ≤ 384 by omega, show 24 * c + 8 + 4 ≤ 384 by omega,
        show 24 * c + 12 + 8 ≤ 384 by omega, show 24 * c + 20 + 4 ≤ 384 by omega]),
      ptsTo_append (by simp [hlen, show 24 * c + 8 ≤ 384 by omega, show 24 * c + 8 + 4 ≤ 384 by omega,
        show 24 * c + 12 + 8 ≤ 384 by omega]),
      ptsTo_append (by simp [hlen, show 24 * c + 8 ≤ 384 by omega, show 24 * c + 8 + 4 ≤ 384 by omega])]
  simp only [List.length_append, hlen _ _ (show 24 * c + 8 ≤ 384 by omega),
    hlen _ _ (show 24 * c + 8 + 4 ≤ 384 by omega), hlen _ _ (show 24 * c + 12 + 8 ≤ 384 by omega),
    show 24 * c + 24 = 24 * (c + 1) by omega, AtomSep.sepConj_assoc]

private theorem vpk_bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") (ValidatePkLoadedCtx pl) (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_bcmp]; apply AbiCallOk.of_exact_stack; intro rb hsp
  have hbcmp : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded bcmpAtom pl := by
    unfold ValidatePkLoadedCtx; iStart as [_ _ _ h _ _]; iExact h
  have hmemcmp : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded memcmpAtom pl := by
    unfold ValidatePkLoadedCtx; iStart as [_ _ _ _ h _]; iExact h
  have htgt : pl.callTarget bcmpAtom.id 0 (.sym "memcmp" false) = pl.atomAddr memcmpAtom.id := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_bcmp]; exact hpl.sym_memcmp
  rw [show pl.atomAddr bcmpAtom.id = pl.atomAddr bcmpAtom.id + BitVec.ofNat 64 0 by simp]
  refine step_atom_tail_jump26 hbcmp rfl rfl rfl rfl (by decide) (by decide) hsp (Nat.le_refl _) ?_
  rw [htgt]; exact memcmp_atom_ok hmemcmp p1 p2 dq1 dq2 bs1 bs2

/-! ## 2. V2 `FnSpecAt` Lifts & Shared Call Specs -/

private abbrev vpkCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl mlkemValidatePkMachCFG mlkemValidatePkHints 1040 .sysv

private theorem vpk_symAddr_0 (pl : LinkPlacement) : (vpkCfg pl).symAddr 0 = pl.symAddr "bcmp" := rfl
private theorem vpk_symAddr_1 (pl : LinkPlacement) : (vpkCfg pl).symAddr 1 = pl.symAddr "memcpy" := rfl
private theorem vpk_symAddr_2 (pl : LinkPlacement) : (vpkCfg pl).symAddr 2 = pl.symAddr "memset" := rfl

private theorem vpk_symAddr_3 (pl : LinkPlacement) :
    (vpkCfg pl).symAddr 3 = pl.atomAddr keccak2_136_06Atom.id := by
  dsimp [vpkCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, mlkemValidatePkMachCFG, LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem vpk_symAddr_4 (pl : LinkPlacement) :
    (vpkCfg pl).symAddr 4 = pl.atomAddr cst16_off3bc0Atom.id := by
  dsimp [vpkCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, mlkemValidatePkMachCFG, LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem vpk_memcpy_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) (n : Nat)
    (hn : n < 2 ^ 64 := by decide) :
    ValidatePkLoadedCtx pl ⊢
      FnSpecAt onExit ((vpkCfg pl).symAddr 1) (memcpyCallSpec dq srcBs n 1040) := by
  have hmemcpy : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl := by
    unfold ValidatePkLoadedCtx; iStart as [_ hkn _ _ _ _]
    unfold KeccakNeonLoadedCtx; iDestruct hkn as [_ _ _ _ _ h _]; iExact h
  rw [vpk_symAddr_1]
  exact fnSpecAt_memcpy (AbiCallOk.mono_ctx hmemcpy (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)) hn
    (by dsimp [VerifiedLibraries.MuslRust.memcpyUninitSpec]; decide)

private theorem vpk_memset_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (n : Nat) (hn : n < 2 ^ 64 := by decide) :
    ValidatePkLoadedCtx pl ⊢
      FnSpecAt onExit ((vpkCfg pl).symAddr 2) (memsetCallSpec n 1040) := by
  have hmemset : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded memsetAtom pl := by
    unfold ValidatePkLoadedCtx; iStart as [_ _ h _ _ _]; iExact h
  rw [vpk_symAddr_2]
  exact fnSpecAt_memset (AbiCallOk.mono_ctx hmemset (memset_uninit_sym_ok hpl.sym_memset)) hn
    (by dsimp [VerifiedLibraries.MuslRust.memsetUninitSpec]; decide)

private theorem vpk_bcmp_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    ValidatePkLoadedCtx pl ⊢
      FnSpecAt onExit ((vpkCfg pl).symAddr 0) (abiToCallSpec3 (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) 1040) := by
  rw [vpk_symAddr_0]
  exact fnSpecAt_of_abiCallOk_3 (vpk_bcmp_sym_ok hpl p1 p2 dq1 dq2 bs1 bs2)
    (hsn := by dsimp [bcmpSpec]; decide)

private theorem vpk_keccak_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    ValidatePkLoadedCtx pl ⊢
      FnSpecAt onExit ((vpkCfg pl).symAddr 3) (abiToCallSpec3 (keccak2_136_06SingleSpec dqDesc dq p msg) 1040) := by
  have hkctx : ValidatePkLoadedCtx pl ⊢ KeccakNeonLoadedCtx pl := by
    unfold ValidatePkLoadedCtx; iStart as [_ h _ _ _ _]; iExact h
  rw [vpk_symAddr_3]
  exact fnSpecAt_of_abiCallOk_3
    (AbiCallOk.mono_ctx hkctx ((keccak_neon_holds hpl.toKeccakNeonPlacement).keccak2_136_06_single_ok onExit dqDesc dq p msg))
    (hsn := by dsimp [keccak2_136_06SingleSpec]; decide)

/-! ## 3. Shared NEON Deserialize (`B4`, `B6`, `B9`) & Serialize (`B11`, `B13`, `B15`) Loops -/

private theorem deser_step_eq (w64 : BitVec 64) (w32 : BitVec 32) :
    let v0 : BitVec 128 := 0xfffc0000fffc0000fffc0000fffc0000#128
    let v1 : BitVec 128 := dup8x16 0x0d01#16
    let loaded := Arm64.setSimdLane (BitVec.zeroExtend 128 w64) (4 * 8) 2 (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 w32))
    let t := simdTbl16b loaded cst3bc0Vec
    let sh := VDec.IR.evalSimdThreeSameVal true true 1#2 8#5 t v0 0#128
    let m := VDec.IR.evalSimdModImmRmwVal true true 7#3 22#5 16#5 sh
    let cm := VDec.IR.evalSimdThreeSameVal true true 1#2 7#5 m v1 0#128
    let adj := VDec.IR.evalSimdModImmRmwVal true true 0#3 22#5 13#5 cm
    VDec.IR.evalSimdThreeSameVal true false 1#2 16#5 adj m 0#128 = deserModQHalfVec w64 w32 := by
  dsimp only
  rw [vdec_simdUshl8h, vdec_bic8h_0xf0_lsl8, vdec_simdCmhs8h, vdec_bic8h_0x0d_lsl8, vdec_simdAdd8h]
  have h128 : BitVec.zeroExtend 128 (BitVec.zeroExtend 64 w32) = BitVec.zeroExtend 128 w32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [h128]; rfl

private theorem ser_step_eq (v : BitVec 128) :
    let v0 : BitVec 128 := dup8x16 0x0d01#16
    let c0 := VDec.IR.evalSimdTwoRegMiscVal true false 1#2 10#5 v 0#128
    let c1 := VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 c0 v0 0#128
    let c2 := VDec.IR.evalSimdThreeSameVal true false 1#2 16#5 c1 v 0#128
    let t1 := VDec.IR.evalSimdPermuteVal true 1#2 2#3 c2 c2
    let t2 := VDec.IR.evalSimdPermuteVal true 1#2 6#3 c2 c2
    let s1 := VDec.IR.evalSimdImmShiftVal true true 5#4 4#3 10#5 t2 t1
    let u1 := VDec.IR.evalSimdPermuteVal true 2#2 2#3 s1 s1
    let u2 := VDec.IR.evalSimdPermuteVal true 2#2 6#3 s1 s1
    VDec.IR.evalSimdImmShiftVal true true 11#4 0#3 10#5 u2 u1 = ser12VecPipe v := by
  dsimp only
  rw [vdec_simdCmltZero8h, vdec_simdAnd16b, vdec_simdAdd8h, vdec_simdTrn1_8h, vdec_simdTrn2_8h,
      vdec_simdSli4s_12, vdec_simdTrn1_4s, vdec_simdTrn2_4s, vdec_simdSli2d_24]
  rfl

private theorem vpk_deser_b4_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (ek0 : List (BitVec 8)) (hek0 : ek0.length = 384) :
    ∀ n c, c + n = 16 → c < 16 →
      (ptsTo (ab 0 + 16#64) .full ek0 ∗
       ptsTo (ab 0 + 2736#64) .full ((polyModQBytes ek0).take (32 * c)) ∗
       ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) ∗
       ((ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0)) -∗
         wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab post 5 [.v128 cst3bc0Vec] tailPost)) ⊢
      wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab post 4
        [.i64 (ab 0 + 16#64 + BitVec.ofNat 64 (24 * c)), .i64 (BitVec.ofNat 64 (32 * c)),
         .v128 cst3bc0Vec, .v128 0xfffc0000fffc0000fffc0000fffc0000#128, .v128 (dup8x16 0x0d01#16)]
        tailPost := by
  intro n
  induction n with
  | zero => intro c hc hc16; omega
  | succ k ih =>
    intro c hc hc16
    have hun_split : ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) =
        (ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) 16 ∗
         ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c) + 16#64) 16 ∗
         ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * (c + 1))) (512 - 32 * (c + 1))) := by
      rw [show 512 - 32 * c = 32 + (512 - 32 * (c + 1)) by omega, ptsToUninit_add (by omega),
          show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide),
          bv64_ofNat_step (ab 0 + 2736#64) 32 c, AtomSep.sepConj_assoc]
    have hch := deserModQ_chunk_eq_polyVec128 ek0 c hc16 hek0
    have hstep_off : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := bv64_ofNat_add 32 c
    have hstep_src : ab 0 + BitVec.ofNat 64 (16 + 24 * c + 24) = ab 0 + 16#64 + BitVec.ofNat 64 (24 * (c + 1)) := by
      rw [show 16 + 24 * c + 24 = 16 + 24 * (c + 1) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    have hcarve := ptsTo_carve_chunk24 (base := ab 0 + 16#64) (dq := .full) hek0 hc16
    have hl0 : (AtomSep.Pure.readSlice ek0 (24 * c) 8).length = 8 := by simp [AtomSep.Pure.readSlice, hek0]; omega
    have hl1 : (AtomSep.Pure.readSlice ek0 (24 * c + 8) 4).length = 4 := by simp [AtomSep.Pure.readSlice, hek0]; omega
    have hl2 : (AtomSep.Pure.readSlice ek0 (24 * c + 12) 8).length = 8 := by simp [AtomSep.Pure.readSlice, hek0]; omega
    have hl3 : (AtomSep.Pure.readSlice ek0 (24 * c + 20) 4).length = 4 := by simp [AtomSep.Pure.readSlice, hek0]; omega
    iStart as [hek hpoly hun hcont]
    iDestruct (Entails.of_eq hun_split) with [hun] as [hu16a hu16b hunRest]
    iDestruct (Entails.of_eq hcarve) with [hek] as [hekPre h0 h1 h2 h3 hekSuf]
    wp_steps
    iApply (VDec.V2.wpOps_storePairQ_split_uninit)
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as128]
    rw [BitVec.add_assoc (ab 0) (BitVec.ofNat 64 (2736 + 32 * c)) 16#64, ← BitVec.ofNat_add]
    iSplitL [hu16a]; · iExact hu16a
    iSplitL [hu16b]; · iExact hu16b
    iIntros [hu16a hu16b]
    wp_steps
    simp only [Option.getD_some, BitVec.toNat_ofNat, Nat.zero_mod, List.getElem?_cons_zero,
      beq_self_eq_true, show (0#2 == 2#2) = false from rfl, show (0#2 == 3#2) = false from rfl,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, vdec_simdTbl16b, deser_step_eq, hch.1, hch.2]
    have hdst_m := polyModQ_merge_chunk (ab 0 + 2736#64) ek0 hc16
    rw [BitVec.add_assoc (ab 0) 2736#64 _, ← BitVec.ofNat_add,
        BitVec.add_assoc (ab 0) (BitVec.ofNat 64 (2736 + 32 * c)) 16#64, ← BitVec.ofNat_add] at hdst_m
    iDestruct (hdst_m) with [hpoly hu16a hu16b] as hpoly'
    have hcarve_norm := hcarve
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hcarve_norm
    iDestruct (Entails.of_eq hcarve_norm.symm) with [hekPre h0 h1 h2 h3 hekSuf] as hek'
    have hun_unfold : ab 0 + BitVec.ofNat 64 (2736 + 32 * (c + 1)) =
        ab 0 + 2736#64 + BitVec.ofNat 64 (32 * (c + 1)) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    wp_branch hne
    · have hk_pos : k ≠ 0 := by intro hk0; subst hk0; rw [show c = 15 by omega] at hne; simp at hne
      rcases k with _ | k'
      · exact (hk_pos rfl).elim
      · rw [hstep_src, hstep_off, hun_unfold]
        iApply (ih (c + 1) (by omega) (by omega)); iFrame
    · have hc15 : c = 15 := by
        rw [hstep_off] at hne
        have h512 : BitVec.ofNat 64 (32 * (c + 1)) = 512#64 := by
          simpa [Arm64.ConditionHolds, AtomSep.subPState_z] using hne
        have := congrArg BitVec.toNat h512; simp [BitVec.toNat_ofNat] at this; omega
      have h512 : (polyModQBytes ek0).take 512 = polyModQBytes ek0 :=
        List.take_of_length_le (by rw [polyModQBytes_length])
      rw [show 32 * (c + 1) = 512 by omega, h512,
          show 512 - 512 = 0 by rfl, AtomSep.ptsToUninit_zero]
      iApply hcont; iFrame

private theorem vpk_deser_neg_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (bid nextBid : Nat) (ekOff : BitVec 64)
    (hbid : (bid = 6 ∧ nextBid = 7 ∧ ekOff = 400#64) ∨ (bid = 9 ∧ nextBid = 10 ∧ ekOff = 784#64))
    (ekSlice : List (BitVec 8)) (hek : ekSlice.length = 384) :
    ∀ n c, c + n = 16 → c < 16 →
      (ptsTo (ab 0 + ekOff) .full ekSlice ∗
       ptsTo (ab 0 + 2736#64) .full ((polyModQBytes ekSlice).take (32 * c)) ∗
       ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) ∗
       ((ptsTo (ab 0 + ekOff) .full ekSlice ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ekSlice)) -∗
         wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab post nextBid [] tailPost)) ⊢
      wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab post bid
        [.i64 (BitVec.ofNat 64 (24 * c) - 384#64), .v128 cst3bc0Vec,
         .v128 0xfffc0000fffc0000fffc0000fffc0000#128, .v128 (dup8x16 0x0d01#16),
         .i64 (ab 0 + 2752#64 + BitVec.ofNat 64 (32 * c))]
        tailPost := by
  intro n
  induction n with
  | zero => intro c hc hc16; omega
  | succ k ih =>
    intro c hc hc16
    have hdst_addr : ab 0 + BitVec.ofNat 64 (2752 + 32 * c + 18446744073709551600) =
        ab 0 + BitVec.ofNat 64 (2736 + 32 * c) := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551600 = (-16#64 : BitVec 64) from rfl,
          BitVec.ofNat_add, BitVec.add_comm 2752#64, BitVec.add_assoc,
          show (2752#64 : BitVec 64) + (-16#64) = 2736#64 from rfl,
          BitVec.add_comm _ 2736#64, ← BitVec.ofNat_add]
    have hun_split : ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) =
        (ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) 16 ∗
         ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c) + 16#64) 16 ∗
         ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * (c + 1))) (512 - 32 * (c + 1))) := by
      rw [show 512 - 32 * c = 32 + (512 - 32 * (c + 1)) by omega, ptsToUninit_add (by omega),
          show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide),
          bv64_ofNat_step (ab 0 + 2736#64) 32 c, AtomSep.sepConj_assoc]
    have hch := deserModQ_chunk_eq_polyVec128 ekSlice c hc16 hek
    have hstep_neg : BitVec.ofNat 64 (24 * c) - 384#64 + 24#64 = BitVec.ofNat 64 (24 * (c + 1)) - 384#64 :=
      bv64_neg_step 24 c 384#64
    have hstep_dst : ab 0 + BitVec.ofNat 64 (2752 + 32 * c + 32) =
        ab 0 + 2752#64 + BitVec.ofNat 64 (32 * (c + 1)) := by
      rw [show 2752 + 32 * c + 32 = 2752 + 32 * (c + 1) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    have hl0 : (AtomSep.Pure.readSlice ekSlice (24 * c) 8).length = 8 := by simp [AtomSep.Pure.readSlice, hek]; omega
    have hl1 : (AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4).length = 4 := by simp [AtomSep.Pure.readSlice, hek]; omega
    have hl2 : (AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8).length = 8 := by simp [AtomSep.Pure.readSlice, hek]; omega
    have hl3 : (AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4).length = 4 := by simp [AtomSep.Pure.readSlice, hek]; omega
    let srcAdd : BitVec 64 := if bid == 6 then 0x300#64 else 0x480#64
    have hcarve : ptsTo (ab 0 + ekOff) .full ekSlice =
        (ptsTo (ab 0 + ekOff) .full (ekSlice.take (24 * c)) ∗
         ptsTo (ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + srcAdd) .full (AtomSep.Pure.readSlice ekSlice (24 * c) 8) ∗
         ptsTo (ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 8#64)) .full (AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4) ∗
         ptsTo (ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 12#64)) .full (AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8) ∗
         ptsTo (ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 20#64)) .full (AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4) ∗
         ptsTo (ab 0 + ekOff + BitVec.ofNat 64 (24 * (c + 1))) .full (ekSlice.drop (24 * (c + 1)))) := by
      have ha0 : ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + srcAdd = ab 0 + ekOff + BitVec.ofNat 64 (24 * c) := by
        rcases hbid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simpa [srcAdd] using bv64_shift_sub (ab 0) (BitVec.ofNat 64 (24 * c)) 16#64 384#64 srcAdd
      have ha8 : ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 8#64) = ab 0 + ekOff + BitVec.ofNat 64 (24 * c) + 8#64 := by
        rcases hbid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simpa [srcAdd] using bv64_shift_sub_off (ab 0) (BitVec.ofNat 64 (24 * c)) 16#64 384#64 srcAdd 8#64
      have ha12 : ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 12#64) = ab 0 + ekOff + BitVec.ofNat 64 (24 * c) + 12#64 := by
        rcases hbid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simpa [srcAdd] using bv64_shift_sub_off (ab 0) (BitVec.ofNat 64 (24 * c)) 16#64 384#64 srcAdd 12#64
      have ha20 : ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 20#64) = ab 0 + ekOff + BitVec.ofNat 64 (24 * c) + 20#64 := by
        rcases hbid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simpa [srcAdd] using bv64_shift_sub_off (ab 0) (BitVec.ofNat 64 (24 * c)) 16#64 384#64 srcAdd 20#64
      rw [ptsTo_carve_chunk24 (base := ab 0 + ekOff) (dq := .full) hek hc16, ha0, ha8, ha12, ha20]
    rcases hbid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (
      simp only [srcAdd, beq_self_eq_true, show (9 == 6) = false from rfl,
        Bool.false_eq_true, ↓reduceIte,
        show (0x300#64 : BitVec 64) + 8#64 = 0x308#64 from rfl,
        show (0x300#64 : BitVec 64) + 12#64 = 0x30c#64 from rfl,
        show (0x300#64 : BitVec 64) + 20#64 = 0x314#64 from rfl,
        show (0x480#64 : BitVec 64) + 8#64 = 0x488#64 from rfl,
        show (0x480#64 : BitVec 64) + 12#64 = 0x48c#64 from rfl,
        show (0x480#64 : BitVec 64) + 20#64 = 0x494#64 from rfl] at hcarve
      iStart as [hek hpoly hun hcont]
      iDestruct (Entails.of_eq hun_split) with [hun] as [hu16a hu16b hunRest]
      iDestruct (Entails.of_eq hcarve) with [hek] as [hekPre h0 h1 h2 h3 hekSuf]
      wp_steps
      rw [hdst_addr]
      iApply (VDec.V2.wpOps_storePairQ_split_uninit)
      dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as128]
      rw [BitVec.add_assoc (ab 0) (BitVec.ofNat 64 (2736 + 32 * c)) 16#64, ← BitVec.ofNat_add]
      iSplitL [hu16a]; · iExact hu16a
      iSplitL [hu16b]; · iExact hu16b
      iIntros [hu16a hu16b]
      wp_steps
      simp only [Option.getD_some, BitVec.toNat_ofNat, Nat.zero_mod, List.getElem?_cons_zero,
        beq_self_eq_true, show (0#2 == 2#2) = false from rfl, show (0#2 == 3#2) = false from rfl,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, vdec_simdTbl16b, deser_step_eq, hch.1, hch.2]
      have hdst_m := polyModQ_merge_chunk (ab 0 + 2736#64) ekSlice hc16
      rw [BitVec.add_assoc (ab 0) 2736#64 _, ← BitVec.ofNat_add,
          BitVec.add_assoc (ab 0) (BitVec.ofNat 64 (2736 + 32 * c)) 16#64, ← BitVec.ofNat_add] at hdst_m
      iDestruct (hdst_m) with [hpoly hu16a hu16b] as hpoly'
      have hcarve_norm := hcarve
      rw [BitVec.add_assoc (ab 0) _ (BitVec.ofNat 64 (24 * (c + 1))), ← BitVec.ofNat_add] at hcarve_norm
      iDestruct (Entails.of_eq hcarve_norm.symm) with [hekPre h0 h1 h2 h3 hekSuf] as hek'
      have hun_unfold : ab 0 + BitVec.ofNat 64 (2736 + 32 * (c + 1)) =
          ab 0 + 2736#64 + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      wp_branch hne
      · have hk_pos : k ≠ 0 := by intro hk0; subst hk0; rw [show c = 15 by omega] at hne; revert hne; decide
        rcases k with _ | k'
        · exact (hk_pos rfl).elim
        · rw [hstep_neg, hstep_dst, hun_unfold]
          iApply (ih (c + 1) (by omega) (by omega)); iFrame
      · have hc15 : c = 15 := by
          have h0 : BitVec.ofNat 64 (24 * c) - 384#64 + 24#64 = 0#64 := by
            simpa [Arm64.ConditionHolds, AtomSep.addPState_z] using hne
          rw [hstep_neg] at h0
          have h384 : BitVec.ofNat 64 (24 * (c + 1)) = 384#64 := by
            rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (24 * (c + 1))) 384#64, h0, BitVec.zero_add]
          have := congrArg BitVec.toNat h384; simp [BitVec.toNat_ofNat] at this; omega
        have h512 : (polyModQBytes ekSlice).take 512 = polyModQBytes ekSlice :=
          List.take_of_length_le (by rw [polyModQBytes_length])
        rw [show 32 * (c + 1) = 512 by omega, h512,
            show 512 - 512 = 0 by rfl, AtomSep.ptsToUninit_zero]
        iApply hcont; iFrame)

private theorem ptsToUninit_ser24_split (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 2 ∗ ptsToUninit (p + 6#64) 4 ∗
       ptsToUninit (p + 10#64) 2 ∗ ptsToUninit (p + 12#64) 4 ∗ ptsToUninit (p + 16#64) 2 ∗
       ptsToUninit (p + 18#64) 4 ∗ ptsToUninit (p + 22#64) 2) := by
  have sp : ∀ a m n, m + n ≤ 2 ^ 64 → ptsToUninit a (m + n) = ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n :=
    fun a m n h => ptsToUninit_add (addr := a) h
  rw [show (24 : Nat) = 4 + 20 from rfl, sp _ 4 20 (by decide),
      show (20 : Nat) = 2 + 18 from rfl, sp _ 2 18 (by decide),
      show (18 : Nat) = 4 + 14 from rfl, sp _ 4 14 (by decide),
      show (14 : Nat) = 2 + 12 from rfl, sp _ 2 12 (by decide),
      show (12 : Nat) = 4 + 8 from rfl, sp _ 4 8 (by decide),
      show (8 : Nat) = 2 + 6 from rfl, sp _ 2 6 (by decide),
      show (6 : Nat) = 4 + 2 from rfl, sp _ 4 2 (by decide)]
  simp only [BitVec.add_assoc,
    show (4#64 : BitVec 64) + 2#64 = 6#64 from rfl, show (6#64 : BitVec 64) + 4#64 = 10#64 from rfl,
    show (10#64 : BitVec 64) + 2#64 = 12#64 from rfl, show (12#64 : BitVec 64) + 4#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 2#64 = 18#64 from rfl, show (18#64 : BitVec 64) + 4#64 = 22#64 from rfl]

private theorem ptsTo_ser24_merge (p : BitVec 64) (w0 w2 w4 w6 : BitVec 32) (h1 h3 h5 h7 : BitVec 16) :
    (ptsTo p .full (leBytes32 w0) ∗ ptsTo (p + 4#64) .full (leBytes16 h1) ∗
     ptsTo (p + 6#64) .full (leBytes32 w2) ∗ ptsTo (p + 10#64) .full (leBytes16 h3) ∗
     ptsTo (p + 12#64) .full (leBytes32 w4) ∗ ptsTo (p + 16#64) .full (leBytes16 h5) ∗
     ptsTo (p + 18#64) .full (leBytes32 w6) ∗ ptsTo (p + 22#64) .full (leBytes16 h7)) ⊢
    ptsTo p .full (leBytes32 w0 ++ leBytes16 h1 ++ leBytes32 w2 ++ leBytes16 h3 ++
      leBytes32 w4 ++ leBytes16 h5 ++ leBytes32 w6 ++ leBytes16 h7) := by
  have hlen32 : ∀ x, (leBytes32 x).length = 4 := AtomSep.Pure.leBytes32_length
  have hlen16 : ∀ x, (leBytes16 x).length = 2 := AtomSep.Pure.leBytes16_length
  simp only [List.append_assoc]
  repeat rw [ptsTo_append (by simp [hlen32, hlen16])]
  simp only [hlen32, hlen16, BitVec.add_assoc,
    show (4#64 : BitVec 64) + 2#64 = 6#64 from rfl, show (6#64 : BitVec 64) + 4#64 = 10#64 from rfl,
    show (10#64 : BitVec 64) + 2#64 = 12#64 from rfl, show (12#64 : BitVec 64) + 4#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 2#64 = 18#64 from rfl, show (18#64 : BitVec 64) + 4#64 = 22#64 from rfl]
  iStart; iFrame

private theorem vpk_ser_ops_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {K : List Val → SepProp}
    (polyOff : BitVec 64) (ekSlice : List (BitVec 8)) (hek : ekSlice.length = 384)
    {c : Nat} (hc16 : c < 16) :
    (ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
     ptsTo (ab 0 + 4304#64) .full ((byteEncode 12 (reducePolyModQ ekSlice)).take (24 * c)) ∗
     ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) (384 - 24 * c) ∗
     ((ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
       ptsTo (ab 0 + 4304#64) .full ((byteEncode 12 (reducePolyModQ ekSlice)).take (24 * (c + 1))) ∗
       ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * (c + 1))) (384 - 24 * (c + 1))) -∗
       K [.flags (AtomSep.subPState (BitVec.ofNat 64 (24 * (c + 1))) 384#64),
          .i64 (ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * (c + 1))),
          .i64 (BitVec.ofNat 64 (24 * (c + 1))),
          .v128 (dup8x16 0x0d01#16)])) ⊢
    VDec.V2.wpOps onExit (vpkCfg pl) ab GeneratedLean.VDec.MlkemValidatePkDecomp.mlkemValidatePk_ir_11.ops
      [.v128 (dup8x16 0x0d01#16), .i64 (BitVec.ofNat 64 (24 * c)),
       .i64 (ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * c))]
      (fun env' => K [VDec.IR.envGet env' 46, VDec.IR.envGet env' 49, VDec.IR.envGet env' 51, VDec.IR.envGet env' 59]) := by
  have h24_split : ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) (384 - 24 * c) =
      (ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) 24 ∗
       ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * (c + 1))) (384 - 24 * (c + 1))) := by
    rw [show 384 - 24 * c = 24 + (384 - 24 * (c + 1)) by omega, ptsToUninit_add (by omega),
        bv64_ofNat_step (ab 0 + 4304#64) 24 c]
  have hpoly_addr : ab 0 + polyOff + BitVec.ofNat 64 (16 + 32 * c + 18446744073709551600) =
      ab 0 + polyOff + BitVec.ofNat 64 (32 * c) := by
    have h : BitVec.ofNat 64 (16 + 32 * c + 18446744073709551600) = BitVec.ofNat 64 (32 * c) := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551600 = (-16#64 : BitVec 64) from rfl,
          BitVec.ofNat_add, BitVec.add_comm 16#64, BitVec.add_assoc,
          show (16#64 : BitVec 64) + (-16#64) = 0#64 from rfl, BitVec.add_zero]
    rw [h]
  have hp0_len : (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)).length = 16 :=
    AtomSep.Pure.leBytes128_length _
  have hp1_len : (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)).length = 16 :=
    AtomSep.Pure.leBytes128_length _
  have hpoly_carve : ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) =
      (ptsTo (ab 0 + polyOff) .full ((polyModQBytes ekSlice).take (32 * c)) ∗
       ptsTo (ab 0 + polyOff + BitVec.ofNat 64 (32 * c)) .full
         (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)) ∗
       ptsTo (ab 0 + polyOff + BitVec.ofNat 64 (32 * c + 16)) .full
         (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)) ∗
       ptsTo (ab 0 + polyOff + BitVec.ofNat 64 (32 * (c + 1))) .full ((polyModQBytes ekSlice).drop (32 * (c + 1)))) := by
    rw [ptsTo_carve_chunk (32 * c) 32 (by rw [polyModQBytes_length]; omega) (by rw [polyModQBytes_length]; decide),
        polyModQBytes_take_chunk ekSlice hc16]
    dsimp only [polyChunk32]; simp only [hc16, ↓reduceDIte]
    rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length,
        BitVec.add_assoc (ab 0 + polyOff) (BitVec.ofNat 64 (32 * c)) 16#64, ← BitVec.ofNat_add,
        show 32 * c + 32 = 32 * (c + 1) by omega, AtomSep.sepConj_assoc]
  have hstep_src : ab 0 + polyOff + BitVec.ofNat 64 (16 + 32 * c + 32) =
      ab 0 + polyOff + BitVec.ofNat 64 (16 + 32 * (c + 1)) := by
    rw [show 16 + 32 * c + 32 = 16 + 32 * (c + 1) by omega]
  have hstep_off : BitVec.ofNat 64 (24 * c) + 24#64 = BitVec.ofNat 64 (24 * (c + 1)) := bv64_ofNat_add 24 c
  have hser_bytes := ser12StoreBytes_eq_slice ekSlice c hc16 hek
  have htrunc_zext : ∀ x : BitVec 16, BitVec.truncate 16 (BitVec.truncate 32 (BitVec.zeroExtend 128 x)) = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have htrunc32_64 : ∀ x : BitVec 128, BitVec.truncate 32 (BitVec.truncate 64 x) = BitVec.truncate 32 x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have h24_eq : (ptsTo (ab 0 + 4304#64) .full ((byteEncode 12 (reducePolyModQ ekSlice)).take (24 * c)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4304 + 24 * c)) .full
        (AtomSep.Pure.readSlice (byteEncode 12 (reducePolyModQ ekSlice)) (24 * c) 24)) ⊢
      ptsTo (ab 0 + 4304#64) .full ((byteEncode 12 (reducePolyModQ ekSlice)).take (24 * (c + 1))) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, byteEncode12_prefix_step ekSlice c,
        ptsTo_append (by rw [List.length_take_of_le (by rw [byteEncode_length]; omega)]; simp [AtomSep.Pure.readSlice, byteEncode_length]; omega),
        List.length_take_of_le (by rw [byteEncode_length]; omega)]
    exact Entails.rfl
  iStart as [hpoly hser hun hcont]
  iDestruct (Entails.of_eq h24_split) with [hun] as [hun24 hunRest]
  iDestruct (Entails.of_eq (ptsToUninit_ser24_split (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c))))
    with [hun24] as [hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7]
  iDestruct (Entails.of_eq hpoly_carve) with [hpoly] as [hpPre hp0 hp1 hpSuf]
  wp_steps
  rw [hpoly_addr]
  iApply (VDec.V2.wpOps_loadPairQ (dq := .full) hp0_len hp1_len)
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  rw [BitVec.add_assoc (ab 0 + polyOff) (BitVec.ofNat 64 (32 * c)) 16#64, ← BitVec.ofNat_add]
  iSplitL [hp0]; · iExact hp0
  iSplitL [hp1]; · iExact hp1
  iIntros [hp0 hp1]
  wp_steps
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]
  simp only [ser_step_eq, vdec_simdExt16b_8, vdec_dupScalar_h2, htrunc_zext, htrunc32_64]
  have hser24_m := ptsTo_ser24_merge (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c))
    (BitVec.truncate 32 (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)))
    (BitVec.truncate 32 (simdExt16b (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩))
      (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)) 8))
    (BitVec.truncate 32 (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)))
    (BitVec.truncate 32 (simdExt16b (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩))
      (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)) 8))
    (lane16 (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)) 2)
    (lane16 (simdExt16b (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩))
      (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)) 8) 2)
    (lane16 (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)) 2)
    (lane16 (simdExt16b (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩))
      (ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)) 8) 2)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hser24_m
  iDestruct (hser24_m) with [hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7] as hchunk24
  rw [hser_bytes]
  iDestruct (h24_eq) with [hser hchunk24] as hser'
  iDestruct (Entails.of_eq hpoly_carve.symm) with [hpPre hp0 hp1 hpSuf] as hpoly'
  have hun_unfold : ab 0 + BitVec.ofNat 64 (4304 + 24 * (c + 1)) =
      ab 0 + 4304#64 + BitVec.ofNat 64 (24 * (c + 1)) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [hun_unfold, hstep_src, hstep_off]
  iApply hcont; iFrame

private theorem vpk_ser_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (bid nextBid : Nat) (hbid : (bid = 11 ∧ nextBid = 12) ∨ (bid = 13 ∧ nextBid = 14) ∨ (bid = 15 ∧ nextBid = 16))
    (polyOff : BitVec 64) (ekSlice : List (BitVec 8)) (hek : ekSlice.length = 384) :
    ∀ n c, c + n = 16 → c < 16 →
      (ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
       ptsTo (ab 0 + 4304#64) .full ((byteEncode 12 (reducePolyModQ ekSlice)).take (24 * c)) ∗
       ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) (384 - 24 * c) ∗
       ((ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
         ptsTo (ab 0 + 4304#64) .full (byteEncode 12 (reducePolyModQ ekSlice))) -∗
         wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab post nextBid [] tailPost)) ⊢
      wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab post bid
        [.i64 (ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * c)), .i64 (BitVec.ofNat 64 (24 * c)),
         .v128 (dup8x16 0x0d01#16)]
        tailPost := by
  intro n
  induction n with
  | zero => intro c hc hc16; omega
  | succ k ih =>
    intro c hc hc16
    rcases hbid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      iStart as [hpoly hser hun hcont]
      iApply (VDec.V2.wpBlock_step rfl)
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      iApply (vpk_ser_ops_step (K := fun xs =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit (vpkCfg pl)
          (fun nb na => wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab post nb na tailPost) post
          (.condBr (.flags .NE 0) _ [1, 2, 3] _ []) xs mlkemValidatePkIR.allocas ab tailPost)
        polyOff ekSlice hek hc16)
      iSplitL [hpoly]; · iExact hpoly
      iSplitL [hser]; · iExact hser
      iSplitL [hun]; · iExact hun
      iIntros [hpoly' hser' hunRest]
      wp_branch hne
      · have hk_pos : k ≠ 0 := by intro hk0; subst hk0; rw [show c = 15 by omega] at hne; simp at hne
        rcases k with _ | k'
        · exact (hk_pos rfl).elim
        · rw [show ab 0 + polyOff + BitVec.ofNat 64 (16 + 32 * (c + 1)) =
                ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * (c + 1)) by
                rw [BitVec.ofNat_add, ← BitVec.add_assoc],
              show ab 0 + BitVec.ofNat 64 (4304 + 24 * (c + 1)) =
                ab 0 + 4304#64 + BitVec.ofNat 64 (24 * (c + 1)) by
                rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
          iApply (ih (c + 1) (by omega) (by omega)); iFrame
      · have hc15 : c = 15 := by
          have h384 : BitVec.ofNat 64 (24 * (c + 1)) = 384#64 := by
            simpa [Arm64.ConditionHolds, AtomSep.subPState_z] using hne
          have := congrArg BitVec.toNat h384; simp [BitVec.toNat_ofNat] at this; omega
        have h384t : (byteEncode 12 (reducePolyModQ ekSlice)).take 384 = byteEncode 12 (reducePolyModQ ekSlice) :=
          List.take_of_length_le (by rw [byteEncode_length])
        rw [show 24 * (c + 1) = 384 by omega, h384t,
            show 384 - 384 = 0 by rfl, AtomSep.ptsToUninit_zero]
        iApply hcont; iFrame)

/-! ## 4. Top-Level `AbiCallOk` Theorems (`validate_pk_bytes_atom_ok`, `validate_pk_bytes_sym_ok`) -/

private theorem ptsToUninit_4720_b0 (p : BitVec 64) :
    ptsToUninit p 4720 = (ptsToUninit p 624 ∗ ptsToUninit (p + 624#64) 8 ∗ ptsToUninit (p + 632#64) 4088) := by
  have h1 := ptsToUninit_add (addr := p) (m := 624) (n := 4096) (by decide)
  have h2 := ptsToUninit_add (addr := p + 624#64) (m := 8) (n := 4088) (by decide)
  rw [show (4720 : Nat) = 624 + 4096 from rfl, h1, show (4096 : Nat) = 8 + 4088 from rfl, h2,
      BitVec.add_assoc, show (624#64 : BitVec 64) + 8#64 = 632#64 from rfl]

private theorem ptsToUninit_4720_main (p : BitVec 64) :
    ptsToUninit p 4720 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 1152 ∗ ptsToUninit (p + 1168#64) 16 ∗
       ptsToUninit (p + 1184#64) 16 ∗ ptsToUninit (p + 1200#64) 32 ∗ ptsToUninit (p + 1232#64) 480 ∗
       ptsToUninit (p + 1712#64) 512 ∗ ptsToUninit (p + 2224#64) 512 ∗ ptsToUninit (p + 2736#64) 32 ∗
       ptsToUninit (p + 2768#64) 480 ∗ ptsToUninit (p + 3248#64) 672 ∗ ptsToUninit (p + 3920#64) 384 ∗
       ptsToUninit (p + 4304#64) 384 ∗ ptsToUninit (p + 4688#64) 32) := by
  have sp : ∀ a m n, m + n ≤ 2 ^ 64 → ptsToUninit a (m + n) = ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n :=
    fun a m n h => ptsToUninit_add (addr := a) h
  rw [show (4720 : Nat) = 16 + 4704 from rfl, sp _ 16 4704 (by decide),
      show (4704 : Nat) = 1152 + 3552 from rfl, sp _ 1152 3552 (by decide),
      show (3552 : Nat) = 16 + 3536 from rfl, sp _ 16 3536 (by decide),
      show (3536 : Nat) = 16 + 3520 from rfl, sp _ 16 3520 (by decide),
      show (3520 : Nat) = 32 + 3488 from rfl, sp _ 32 3488 (by decide),
      show (3488 : Nat) = 480 + 3008 from rfl, sp _ 480 3008 (by decide),
      show (3008 : Nat) = 512 + 2496 from rfl, sp _ 512 2496 (by decide),
      show (2496 : Nat) = 512 + 1984 from rfl, sp _ 512 1984 (by decide),
      show (1984 : Nat) = 32 + 1952 from rfl, sp _ 32 1952 (by decide),
      show (1952 : Nat) = 480 + 1472 from rfl, sp _ 480 1472 (by decide),
      show (1472 : Nat) = 672 + 800 from rfl, sp _ 672 800 (by decide),
      show (800 : Nat) = 384 + 416 from rfl, sp _ 384 416 (by decide),
      show (416 : Nat) = 384 + 32 from rfl, sp _ 384 32 (by decide)]
  simp only [BitVec.add_assoc,
    show (16#64 : BitVec 64) + 1152#64 = 1168#64 from rfl,
    show (1168#64 : BitVec 64) + 16#64 = 1184#64 from rfl,
    show (1184#64 : BitVec 64) + 16#64 = 1200#64 from rfl,
    show (1200#64 : BitVec 64) + 32#64 = 1232#64 from rfl,
    show (1232#64 : BitVec 64) + 480#64 = 1712#64 from rfl,
    show (1712#64 : BitVec 64) + 512#64 = 2224#64 from rfl,
    show (2224#64 : BitVec 64) + 512#64 = 2736#64 from rfl,
    show (2736#64 : BitVec 64) + 32#64 = 2768#64 from rfl,
    show (2768#64 : BitVec 64) + 480#64 = 3248#64 from rfl,
    show (3248#64 : BitVec 64) + 672#64 = 3920#64 from rfl,
    show (3920#64 : BitVec 64) + 384#64 = 4304#64 from rfl,
    show (4304#64 : BitVec 64) + 384#64 = 4688#64 from rfl]

private abbrev vpkPost (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) (ret : BitVec 64) : SepProp :=
  ⌜(if mlkem768Incremental.validPkBytes hdr ek then ret = 0xff#64
    else (ret = 0#64 ∨ ret = 2#64)) ∧
    (ret.truncate 8 == 0xff#8) = mlkem768Incremental.validPkBytes hdr ek⌝ ∗
  ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek

private abbrev validatePkBytesCallSpec (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) : CallSpec :=
  .fn4 (stackNeed := 5824)
    (pre := fun a0 a1 a2 a3 =>
      ⌜a0 = hdrPtr ∧ a1 = BitVec.ofNat 64 hdr.length ∧
        a2 = ekPtr ∧ a3 = BitVec.ofNat 64 ek.length ∧
        hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64⌝ ∗
      ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek)
    (post := fun _ _ _ _ r0 => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek r0)

private theorem vpk_chkShape :
    checkFnCallSpecShape mlkemValidatePkMachCFG mlkemValidatePkHints mlkemValidatePkIR
      (CallSig.c 4 1 5824).argLocs (CallSig.c 4 1 5824).retLocs = true := by
  decide

private theorem vpk_noLiveVen {pl : LinkPlacement} (hpl : ValidatePkPlacement pl) :
    ∀ r ∈ validatePkAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ mlkemValidatePkMachCFG.liveCallOffsets → pl.veneerAt validatePkAtom.id r.offset = none :=
  noLiveVen_of_offsets [0x048, 0x088, 0x24c, 0x360, 0x434, 0x448, 0x578, 0x588, 0x6b4, 0x6c4, 0x7e8, 0x7fc, 0x818]
    (by
      intro off h; simp at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpl.ven_048
      · exact hpl.ven_088
      · exact hpl.ven_24c
      · exact hpl.ven_360
      · exact hpl.ven_434
      · exact hpl.ven_448
      · exact hpl.ven_578
      · exact hpl.ven_588
      · exact hpl.ven_6b4
      · exact hpl.ven_6c4
      · exact hpl.ven_7e8
      · exact hpl.ven_7fc
      · exact hpl.ven_818)
    (by decide)

private theorem vpk_ab_add_bnd {ab0 : BitVec 64} (hab0 : ab0.toNat + 4720 ≤ 2 ^ 64)
    {off len : Nat} (h : off + len ≤ 4720) (hlen : 0 < len := by omega) :
    (ab0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega)]
  omega

local macro "dsimp_call" : tactic =>
  `(tactic| conv => arg 3; dsimp only [memcpyCallSpec, memsetCallSpec, abiToCallSpec3, CallSpec.fn3,
    CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64])

private theorem wpOps_discard_storeQ4_wand {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {off : BitVec 64} {vIdx : Nat} {ops : List VDec.IR.Op}
    {env : List Val} {K : List Val → SepProp} {baseOff len : Nat}
    (hlo : baseOff ≤ off.toNat) (hhi : off.toNat + 16 ≤ baseOff + len) (hlen : len ≤ 2 ^ 64) :
    (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗
     (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len -∗
       VDec.V2.wpOps onExit cfg ab ops (.i64 (ab 0 + off) :: .i64 off :: .i64 (ab 0) :: env) K)) ⊢
    VDec.V2.wpOps onExit cfg ab
      (.pure (.allocaAddr 0 0) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] :: .storeQ 0 vIdx :: ops)
      env K :=
  wpOps_discard_storeQ4_step hlo hhi hlen (by iStart as [h hc]; iApply hc; iExact h)

private theorem wpOps_discard_storePairQ4_wand {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {baseOff : Nat} {off : BitVec 64} {v1Idx v2Idx : Nat}
    {ops : List VDec.IR.Op} {env : List Val} {K : List Val → SepProp} {len : Nat}
    (hhi : off.toNat + 32 ≤ len) (hlen : len ≤ 2 ^ 64) :
    (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗
     (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len -∗
       VDec.V2.wpOps onExit cfg ab ops
         (.i64 ((ab 0 + BitVec.ofNat 64 baseOff) + off) :: .i64 off :: .i64 (ab 0 + BitVec.ofNat 64 baseOff) :: env) K)) ⊢
    VDec.V2.wpOps onExit cfg ab
      (.pure (.allocaAddr 0 baseOff) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] ::
        .storePairQ 0 v1Idx v2Idx :: ops)
      env K := by
  have hcast : BitVec.ofInt 64 (baseOff : Int) = BitVec.ofNat 64 baseOff := BitVec.ofInt_natCast 64 baseOff
  rw [← hcast]
  exact wpOps_discard_storePairQ4_step (baseOff := (baseOff : Int)) hhi hlen (by iStart as [h hc]; iApply hc; iExact h)

/-- Phase 3c (`B16 → B17/B19 → B18`): copy `ser2`, append `hdr[0..32)`, run `bcmp`, free stack,
    and return `0xff` or `2`. -/
private theorem vpk_b16_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hhash_eq : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    (ValidatePkLoadedCtx pl ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
     ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
     ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗
     ptsTo (ab 0 + 2736#64) .full (byteEncode 12 (reducePolyModQ ek0)) ∗
     ptsTo (ab 0 + 3120#64) .full (byteEncode 12 (reducePolyModQ ek1)) ∗
     ptsTo (ab 0 + 4304#64) .full (byteEncode 12 (reducePolyModQ ek2)) ∗
     ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗
     ptsToUninit (ab 0 + 3504#64) 384 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
     ptsToUninit (ab 0 + 3904#64) 16 ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗
     ptsToUninit (ab 0 + 4688#64) 32 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (ab 0) 4720 ∗ emp)
      16 []
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  intro ek0 ek1 ek2
  let ser0 := byteEncode 12 (reducePolyModQ ek0)
  let ser1 := byteEncode 12 (reducePolyModQ ek1)
  let ser2 := byteEncode 12 (reducePolyModQ ek2)
  have hser0_len : ser0.length = 384 := byteEncode_length 12 _
  have hser1_len : ser1.length = 384 := byteEncode_length 12 _
  have hser2_len : ser2.length = 384 := byteEncode_length 12 _
  iStart as [#hctx hek0 hek1 hek2 hhdr32 hp0 hp1 hp2 h2736 h3120 hser2 hcst hu3504 hu3888 hu3904 hu3920 hu4688 hhdr hek]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full ser2 384 (by decide)) with [#hctx] as #hmcSer2
  -- B16: memcpy ser2 [4304→3920→3504], copy hdr[0..32) to [3888..3920), bcmp
  wp_steps
  wp_call (memcpyCallSpec .full ser2 384 1040)
  iSplitL [hser2 hu3920]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨hser2_len, rfl, vpk_ab_add_bnd hab0 (off := 3920) (len := 384) (by omega), vpk_ab_add_bnd hab0 (off := 4304) (len := 384) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc8 [%_hr8 h3920 hser2]
  wp_steps
  wp_call (memcpyCallSpec .full ser2 384 1040)
  iSplitL [h3920 hu3504]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨hser2_len, rfl, vpk_ab_add_bnd hab0 (off := 3504) (len := 384) (by omega), vpk_ab_add_bnd hab0 (off := 3920) (len := 384) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc9 [%_hr9 h3504 h3920]
  have hhdr32_split : ptsTo (ab 0 + 1168#64) .full (hdr.take 32) =
      (ptsTo (ab 0 + 1168#64) .full (hdr.take 16) ∗
       ptsTo (ab 0 + 1168#64 + 16#64) .full ((hdr.drop 16).take 16)) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add,
        ptsTo_append (by simp [hhdr64]), List.length_take_of_le (by omega)]
  have h16a : (hdr.take 16).length = 16 := by simp [hhdr64]
  have h16b : ((hdr.drop 16).take 16).length = 16 := by simp [hhdr64]
  rw [hhdr32_split]
  iDestruct hhdr32 as [hhdr16a hhdr16b]
  wp_steps
  iApply (VDec.V2.wpOps_loadPairQ (dq := .full) h16a h16b)
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hhdr16a]; · iExact hhdr16a
  iSplitL [hhdr16b]; · rw [BitVec.add_assoc, show (1168#64 : BitVec 64) + 16#64 = BitVec.ofNat 64 (1168 + 16) from rfl]; iExact hhdr16b
  iIntros [hhdr16a hhdr16b]
  wp_steps
  set reenc := ser0 ++ ser1 ++ ser2 ++ hdr.take 32
  have hreenc_len : reenc.length = 1184 := by simp [reenc, hser0_len, hser1_len, hser2_len, hhdr64]
  have hmsgBack : (ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
      ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 16) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (1168 + 16)) .full ((hdr.drop 16).take 16)) ⊢
      ptsTo (ab 0 + 16#64) .full (ek ++ hdr.take 32) := by
    rw [vpk_ek_msg_split (ab 0) hek1152 hhdr64, hhdr32_split,
        show ab 0 + BitVec.ofNat 64 (1168 + 16) = ab 0 + 1168#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
    iStart; iFrame
  have hreencBack :
      (ptsTo (ab 0 + 2736#64) .full ser0 ∗ ptsTo (ab 0 + 3120#64) .full ser1 ∗
       ptsTo (ab 0 + 3504#64) .full ser2 ∗
       ptsTo (ab 0 + 3888#64) .full (leBytes128 (word128OfBytesLE (hdr.take 16) 0)) ∗
       ptsTo (ab 0 + 3904#64) .full (leBytes128 (word128OfBytesLE ((hdr.drop 16).take 16) 0))) ⊢
      ptsTo (ab 0 + 2736#64) .full reenc := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.drop_zero, List.drop_zero,
        List.take_of_length_le (by omega : (hdr.take 16).length ≤ 16),
        List.take_of_length_le (by omega : ((hdr.drop 16).take 16).length ≤ 16)]
    dsimp only [reenc]
    rw [show hdr.take 32 = hdr.take 16 ++ (hdr.drop 16).take 16 by rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add]]
    rw [ptsTo_append (by simp [hser0_len, hser1_len, hser2_len, hhdr64]),
        ptsTo_append (by simp [hser0_len, hser1_len, hser2_len]),
        ptsTo_append (by simp [hser0_len, hser1_len]), ptsTo_append (by simp [hhdr64])]
    simp only [List.length_append, hser0_len, hser1_len, hser2_len, h16a, BitVec.add_assoc]
    rw [show (2736#64 : BitVec 64) + 384#64 = 3120#64 from rfl,
        show (2736#64 : BitVec 64) + BitVec.ofNat 64 (384 + 384) = 3504#64 from rfl,
        show (2736#64 : BitVec 64) + BitVec.ofNat 64 (384 + 384 + 384) = 3888#64 from rfl,
        show (2736#64 : BitVec 64) + (BitVec.ofNat 64 (384 + 384 + 384) + 16#64) = 3904#64 from rfl]
    iStart; iFrame
  iDestruct (hmsgBack) with [hek0 hek1 hek2 hhdr16a hhdr16b] as hmsg
  iDestruct (hreencBack) with [h2736 h3120 h3504 hu3888 hu3904] as hreenc
  iDestruct (vpk_bcmp_fnSpec (onExit := onExit) hpl (ab 0 + 16#64) (ab 0 + 2736#64) .full .full (ek ++ hdr.take 32) reenc)
    with [#hctx] as #hbcmpFn
  wp_call (abiToCallSpec3 (bcmpSpec (ab 0 + 16#64) (ab 0 + 2736#64) .full .full (ek ++ hdr.take 32) reenc) 1040)
  iSplitL [hmsg hreenc]
  · dsimp only [abiToCallSpec3, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, bcmpSpec]
    iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, by simp [hek1152, hhdr64], by simp [hek1152, hhdr64, hreenc_len],
        by simpa [hek1152, hhdr64] using vpk_ab_add_bnd hab0 (off := 16) (len := 1184) (by omega),
        by simpa [hreenc_len] using vpk_ab_add_bnd hab0 (off := 2736) (len := 1184) (by omega)⟩
    · iFrame
  dsimp only [abiToCallSpec3, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, bcmpSpec]
  iIntros %bcmpRet [%hbcmp hmsg hreenc]
  iMod (ptsTo_to_uninit_exact (AtomSep.Pure.leBytes128_length cst3bc0Vec)) with [hcst] as hu0
  iMod (ptsTo_to_uninit_exact (by simp [hek1152, hhdr64] : (ek ++ hdr.take 32).length = 1184)) with [hmsg] as hu16
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek0)) with [hp0] as hu1200
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek1)) with [hp1] as hu1712
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek2)) with [hp2] as hu2224
  iMod (ptsTo_to_uninit_exact hreenc_len) with [hreenc] as hu2736
  iMod (ptsTo_to_uninit_exact hser2_len) with [h3920] as hu3920
  iMod (ptsTo_to_uninit_exact hser2_len) with [hser2] as hu4304
  have hremerge_4720 :
      (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 1184 ∗
       ptsToUninit (ab 0 + 1200#64) 512 ∗ ptsToUninit (ab 0 + 1712#64) 512 ∗
       ptsToUninit (ab 0 + 2224#64) 512 ∗ ptsToUninit (ab 0 + 2736#64) 1184 ∗
       ptsToUninit (ab 0 + 3920#64) 384 ∗ ptsToUninit (ab 0 + 4304#64) 384 ∗
       ptsToUninit (ab 0 + 4688#64) 32) ⊢ ptsToUninit (ab 0) 4720 := by
    have sp : ∀ a m n, m + n ≤ 2 ^ 64 → ptsToUninit a (m + n) = ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n :=
      fun a m n h => ptsToUninit_add (addr := a) h
    rw [show (4720 : Nat) = 16 + 4704 from rfl, sp _ 16 4704 (by decide),
        show (4704 : Nat) = 1184 + 3520 from rfl, sp _ 1184 3520 (by decide),
        show (3520 : Nat) = 512 + 3008 from rfl, sp _ 512 3008 (by decide),
        show (3008 : Nat) = 512 + 2496 from rfl, sp _ 512 2496 (by decide),
        show (2496 : Nat) = 512 + 1984 from rfl, sp _ 512 1984 (by decide),
        show (1984 : Nat) = 1184 + 800 from rfl, sp _ 1184 800 (by decide),
        show (800 : Nat) = 384 + 416 from rfl, sp _ 384 416 (by decide),
        show (416 : Nat) = 384 + 32 from rfl, sp _ 384 32 (by decide)]
    simp only [BitVec.add_assoc,
      show (16#64 : BitVec 64) + 1184#64 = 1200#64 from rfl,
      show (1200#64 : BitVec 64) + 512#64 = 1712#64 from rfl,
      show (1712#64 : BitVec 64) + 512#64 = 2224#64 from rfl,
      show (2224#64 : BitVec 64) + 512#64 = 2736#64 from rfl,
      show (2736#64 : BitVec 64) + 1184#64 = 3920#64 from rfl,
      show (3920#64 : BitVec 64) + 384#64 = 4304#64 from rfl,
      show (4304#64 : BitVec 64) + 384#64 = 4688#64 from rfl]
    iStart; iFrame
  iDestruct (hremerge_4720) with [hu0 hu16 hu1200 hu1712 hu2224 hu2736 hu3920 hu4304 hu4688] as huAll
  wp_steps
  have hvalid := validPkBytes_eq_reencoded_decide hhdr64 hek1152 hhash_eq
  wp_branch hbcmp0
  · have heq : ek ++ hdr.take 32 = reenc := hbcmp.mp (by simpa using hbcmp0)
    wp_steps; wp_jump; wp_steps; wp_ret
    dsimp only [vpkPost]; iSplitL []
    · iPureIntro; rw [hvalid]; simp [reenc, ser0, ser1, ser2, ek0, ek1, ek2] at heq; simp [heq]
    · iFrame
  · have hne : ek ++ hdr.take 32 ≠ reenc := fun h => by
      have hz := hbcmp.mpr h; simp [hz] at hbcmp0
    wp_steps; wp_jump; wp_steps; wp_ret
    dsimp only [vpkPost]; iSplitL []
    · iPureIntro; rw [hvalid]; simp [reenc, ser0, ser1, ser2, ek0, ek1, ek2] at hne; simp [hne]
    · iFrame

/-- Phase 3b (`B14 → B15 → B16`): copy `ser1`, zero scratch, serialize `poly2`, hand off to `vpk_b16_to_end`. -/
private theorem vpk_b14_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hhash_eq : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    (ValidatePkLoadedCtx pl ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
     ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
     ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗
     ptsTo (ab 0 + 2736#64) .full (byteEncode 12 (reducePolyModQ ek0)) ∗
     ptsTo (ab 0 + 4304#64) .full (byteEncode 12 (reducePolyModQ ek1)) ∗
     ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗
     ptsToUninit (ab 0 + 3120#64) 800 ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗
     ptsToUninit (ab 0 + 4688#64) 32 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (ab 0) 4720 ∗ emp)
      14 []
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  intro ek0 ek1 ek2
  have hek2_len : ek2.length = 384 := by simp [ek2, hek1152]
  let ser1 := byteEncode 12 (reducePolyModQ ek1)
  have hser1_len : ser1.length = 384 := byteEncode_length 12 _
  iStart as [#hctx hek0 hek1 hek2 hhdr32 hp0 hp1 hp2 h2736 hser1 hcst hu3120 hu3920 hu4688 hhdr hek]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full ser1 384 (by decide)) with [#hctx] as #hmcSer1
  have h3120_split : ptsToUninit (ab 0 + 3120#64) 800 =
      (ptsToUninit (ab 0 + 3120#64) 384 ∗ ptsToUninit (ab 0 + 3504#64) 384 ∗
       ptsToUninit (ab 0 + 3888#64) 16 ∗ ptsToUninit (ab 0 + 3904#64) 16) := by
    rw [show (800 : Nat) = 384 + 416 from rfl, ptsToUninit_add (by decide),
        show (416 : Nat) = 384 + 32 from rfl, ptsToUninit_add (by decide),
        show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide),
        BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
        show (3120#64 : BitVec 64) + 384#64 = 3504#64 from rfl,
        show (3120#64 : BitVec 64) + (384#64 + 384#64) = 3888#64 from rfl,
        BitVec.add_assoc, show (3888#64 : BitVec 64) + 16#64 = 3904#64 from rfl]
  rw [h3120_split]
  iDestruct hu3120 as [hu3120a hu3504 hu3888 hu3904]
  wp_steps
  wp_call (memcpyCallSpec .full ser1 384 1040)
  iSplitL [hser1 hu3920]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨hser1_len, rfl, vpk_ab_add_bnd hab0 (off := 3920) (len := 384) (by omega), vpk_ab_add_bnd hab0 (off := 4304) (len := 384) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc6 [%_hr6 h3920 hser1]
  wp_steps
  wp_call (memcpyCallSpec .full ser1 384 1040)
  iSplitL [h3920 hu3120a]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨hser1_len, rfl, vpk_ab_add_bnd hab0 (off := 3120) (len := 384) (by omega), vpk_ab_add_bnd hab0 (off := 3920) (len := 384) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc7 [%_hr7 h3120 h3920]
  iMod (ptsTo_to_uninit_exact hser1_len) with [h3920] as hu3920
  iMod (ptsTo_to_uninit_exact hser1_len) with [hser1] as hu4304
  wp_steps
  iApply (wpOps_discard_storeQ (base := ab 0 + 4304#64) (len := 384) (off := 368)
    (by simp [VDec.IR.envGet, BitVec.add_assoc]) (by decide) (by decide))
  iSplitL [hu4304]; · iExact hu4304
  iIntros hu4304
  repeat (
    iApply (wpOps_discard_storeQ4_wand (baseOff := 4304) (len := 384) (by decide) (by decide) (by decide))
    iSplitL [hu4304] <;> (first | iExact hu4304 | iIntros hu4304))
  wp_steps; wp_jump
  simp_dup8h
  rw [show ab 0 + 2240#64 = ab 0 + 2224#64 + 16#64 + BitVec.ofNat 64 (32 * 0) by
    rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]; rfl]
  iApply (vpk_ser_loop 15 16 (Or.inr (Or.inr ⟨rfl, rfl⟩)) 2224#64 ek2 hek2_len 16 0 rfl (by decide))
  iSplitL [hp2]; · iExact hp2
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu4304]; · rw [show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu4304
  iIntros [hp2 hser2]
  iApply (vpk_b16_to_end hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhash_eq)
  iFrame

/-- Phase 3a (`B12 → B13 → B14`): copy `ser0`, zero scratch, serialize `poly1`, hand off to `vpk_b14_to_end`. -/
private theorem vpk_b12_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hhash_eq : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    (ValidatePkLoadedCtx pl ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
     ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
     ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗
     ptsTo (ab 0 + 4304#64) .full (byteEncode 12 (reducePolyModQ ek0)) ∗
     ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗
     ptsToUninit (ab 0 + 2736#64) 384 ∗ ptsToUninit (ab 0 + 3120#64) 800 ∗
     ptsToUninit (ab 0 + 3920#64) 384 ∗ ptsToUninit (ab 0 + 4688#64) 32 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (ab 0) 4720 ∗ emp)
      12 []
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  intro ek0 ek1 ek2
  have hek1_len : ek1.length = 384 := by simp [ek1, hek1152]
  let ser0 := byteEncode 12 (reducePolyModQ ek0)
  have hser0_len : ser0.length = 384 := byteEncode_length 12 _
  iStart as [#hctx hek0 hek1 hek2 hhdr32 hp0 hp1 hp2 hser0 hcst hu2736 hu3120 hu3920 hu4688 hhdr hek]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full ser0 384 (by decide)) with [#hctx] as #hmcSer0
  wp_steps
  wp_call (memcpyCallSpec .full ser0 384 1040)
  iSplitL [hser0 hu3920]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨hser0_len, rfl, vpk_ab_add_bnd hab0 (off := 3920) (len := 384) (by omega), vpk_ab_add_bnd hab0 (off := 4304) (len := 384) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc4 [%_hr4 h3920 hser0]
  wp_steps
  wp_call (memcpyCallSpec .full ser0 384 1040)
  iSplitL [h3920 hu2736]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨hser0_len, rfl, vpk_ab_add_bnd hab0 (off := 2736) (len := 384) (by omega), vpk_ab_add_bnd hab0 (off := 3920) (len := 384) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc5 [%_hr5 h2736 h3920]
  iMod (ptsTo_to_uninit_exact hser0_len) with [h3920] as hu3920
  iMod (ptsTo_to_uninit_exact hser0_len) with [hser0] as hu4304
  wp_steps
  iApply (wpOps_discard_storeQ (base := ab 0 + 4304#64) (len := 384) (off := 368)
    (by simp [VDec.IR.envGet, BitVec.add_assoc]) (by decide) (by decide))
  iSplitL [hu4304]; · iExact hu4304
  iIntros hu4304
  repeat (
    iApply (wpOps_discard_storeQ4_wand (baseOff := 4304) (len := 384) (by decide) (by decide) (by decide))
    iSplitL [hu4304] <;> (first | iExact hu4304 | iIntros hu4304))
  wp_steps; wp_jump
  simp_dup8h
  rw [show ab 0 + 1728#64 = ab 0 + 1712#64 + 16#64 + BitVec.ofNat 64 (32 * 0) by
    rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]; rfl]
  iApply (vpk_ser_loop 13 14 (Or.inr (Or.inl ⟨rfl, rfl⟩)) 1712#64 ek1 hek1_len 16 0 rfl (by decide))
  iSplitL [hp1]; · iExact hp1
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu4304]; · rw [show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu4304
  iIntros [hp1 hser1]
  iApply (vpk_b14_to_end hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhash_eq)
  iFrame

/-- Phase 2c (`B10 → B11 → B12`): copy `poly2`, `memset` scratch, serialize `poly0`, hand off to `vpk_b12_to_end`. -/
private theorem vpk_b10_to_b12 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hhash_eq : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    (ValidatePkLoadedCtx pl ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
     ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
     ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek2) ∗
     ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗
     ptsToUninit (ab 0 + 2224#64) 512 ∗ ptsToUninit (ab 0 + 3248#64) 672 ∗
     ptsToUninit (ab 0 + 3920#64) 384 ∗ ptsToUninit (ab 0 + 4304#64) 384 ∗
     ptsToUninit (ab 0 + 4688#64) 32 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (ab 0) 4720 ∗ emp)
      10 []
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  intro ek0 ek1 ek2
  have hek0_len : ek0.length = 384 := by simp [ek0, hek1152]
  iStart as [#hctx hek0 hek1 hek2 hhdr32 hp0 hp1 hpoly2 hu0 hu2224 hu3248 hu3920 hu4304 hu4688 hhdr hek]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full (polyModQBytes ek2) 512 (by decide)) with [#hctx] as #hmcP2
  iDestruct (vpk_memset_fnSpec (onExit := onExit) hpl 800 (by decide)) with [#hctx] as #hmsFn
  wp_steps
  wp_call (memcpyCallSpec .full (polyModQBytes ek2) 512 1040)
  iSplitL [hpoly2 hu2224]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨polyModQBytes_length ek2, rfl, vpk_ab_add_bnd hab0 (off := 2224) (len := 512) (by omega), vpk_ab_add_bnd hab0 (off := 2736) (len := 512) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc3 [%_hr3 hp2 hpoly2]
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek2)) with [hpoly2] as hu2736
  have h2736_split : (ptsToUninit (ab 0 + 2736#64) 512 ∗ ptsToUninit (ab 0 + 3248#64) 672) ⊢
      (ptsToUninit (ab 0 + 2736#64) 384 ∗ ptsToUninit (ab 0 + 3120#64) 800) := by
    have ha := ptsToUninit_add (addr := ab 0 + 2736#64) (m := 384) (n := 128) (by decide)
    have hb := ptsToUninit_add (addr := ab 0 + 3120#64) (m := 128) (n := 672) (by decide)
    rw [show (512 : Nat) = 384 + 128 from rfl, ha, show (800 : Nat) = 128 + 672 from rfl, hb,
        BitVec.add_assoc, BitVec.add_assoc,
        show (2736#64 : BitVec 64) + 384#64 = 3120#64 from rfl,
        show (3120#64 : BitVec 64) + 128#64 = 3248#64 from rfl]
    iStart; iFrame
  iDestruct (h2736_split) with [hu2736 hu3248] as [hu2736a hu3120]
  wp_steps
  wp_call (memsetCallSpec 800 1040)
  iSplitL [hu3120]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨rfl, vpk_ab_add_bnd hab0 (off := 3120) (len := 800) (by omega)⟩
    iExact hu3120
  dsimp_call; iIntros %_ms0 [%_hrs0 h3120]
  iMod (ptsTo_to_uninit_exact (by rw [List.length_replicate]; rfl : (List.replicate (BitVec.zeroExtend 64 800#32).toNat (BitVec.truncate 8 (BitVec.zeroExtend 64 0#32))).length = 800))
    with [h3120] as hu3120
  wp_steps
  iApply (wpOps_discard_storeQ (base := ab 0 + 4304#64) (len := 384) (off := 368)
    (by simp [VDec.IR.envGet, BitVec.add_assoc]) (by decide) (by decide))
  iSplitL [hu4304]; · iExact hu4304
  iIntros hu4304
  repeat (
    iApply (wpOps_discard_storeQ4_wand (baseOff := 4304) (len := 384) (by decide) (by decide) (by decide))
    iSplitL [hu4304] <;> (first | iExact hu4304 | iIntros hu4304))
  wp_steps; wp_jump
  simp_dup8h
  rw [show ab 0 + 1216#64 = ab 0 + 1200#64 + 16#64 + BitVec.ofNat 64 (32 * 0) by
    rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]; rfl]
  iApply (vpk_ser_loop 11 12 (Or.inl ⟨rfl, rfl⟩) 1200#64 ek0 hek0_len 16 0 rfl (by decide))
  iSplitL [hp0]; · iExact hp0
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu4304]; · rw [show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu4304
  iIntros [hp0 hser0]
  iApply (vpk_b12_to_end hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhash_eq)
  iFrame

/-- Phase 2b (`B7 → B8 → B9 → B10`): copy `poly1`, zero scratch, deserialize `ek2`, hand off to `vpk_b10_to_b12`. -/
private theorem vpk_b7_to_b10 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hhash_eq : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    (ValidatePkLoadedCtx pl ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
     ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek1) ∗
     ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗
     ptsToUninit (ab 0 + 1712#64) 512 ∗ ptsToUninit (ab 0 + 2224#64) 512 ∗
     ptsToUninit (ab 0 + 3248#64) 672 ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗
     ptsToUninit (ab 0 + 4304#64) 384 ∗ ptsToUninit (ab 0 + 4688#64) 32 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (ab 0) 4720 ∗ emp)
      7 []
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  intro ek0 ek1 ek2
  have hek2_len : ek2.length = 384 := by simp [ek2, hek1152]
  iStart as [#hctx hek0 hek1 hek2 hhdr32 hp0 hpoly1 hu0 hu1712 hu2224 hu3248 hu3920 hu4304 hu4688 hhdr hek]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full (polyModQBytes ek1) 512 (by decide)) with [#hctx] as #hmcP1
  wp_steps
  wp_call (memcpyCallSpec .full (polyModQBytes ek1) 512 1040)
  iSplitL [hpoly1 hu1712]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨polyModQBytes_length ek1, rfl, vpk_ab_add_bnd hab0 (off := 1712) (len := 512) (by omega), vpk_ab_add_bnd hab0 (off := 2736) (len := 512) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc2 [%_hr2 hp1 hpoly1]
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek1)) with [hpoly1] as hu2736
  wp_steps
  iApply (wpOps_discard_storePairQ (base := ab 0 + 2736#64) (len := 512) (off := 0)
    (by simp [VDec.IR.envGet]) (by decide) (by decide))
  iSplitL [hu2736]; · iExact hu2736
  iIntros hu2736
  repeat (
    iApply (wpOps_discard_storePairQ4_wand (baseOff := 2736) (len := 512) (by decide) (by decide))
    iSplitL [hu2736] <;> (first | iExact hu2736 | iIntros hu2736))
  wp_steps; wp_jump
  wp_steps
  iApply (wpOps_discard_storePairQ (base := ab 0 + 2736#64) (len := 512) (off := 384)
    (by simp [VDec.IR.envGet, BitVec.add_assoc]) (by decide) (by decide))
  iSplitL [hu2736]; · iExact hu2736
  iIntros hu2736
  repeat (
    iApply (wpOps_discard_storePairQ4_wand (baseOff := 2736) (len := 512) (by decide) (by decide))
    iSplitL [hu2736] <;> (first | iExact hu2736 | iIntros hu2736))
  wp_steps; wp_jump
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  simp_dup8h
  rw [show (18446744073709551232#64 : BitVec 64) = BitVec.ofNat 64 (24 * 0) - 384#64 from rfl,
      show ab 0 + 2752#64 = ab 0 + 2752#64 + BitVec.ofNat 64 (32 * 0) by simp]
  iApply (vpk_deser_neg_loop 9 10 784#64 (Or.inr ⟨rfl, rfl, rfl⟩) ek2 hek2_len 16 0 rfl (by decide))
  iSplitL [hek2]; · iExact hek2
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu2736]; · rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu2736
  iIntros [hek2 hpoly2]
  iApply (vpk_b10_to_b12 hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhash_eq)
  iFrame

/-- Phase 2a (`B5 → B6 → B7`): spill `cst3bc0Vec`, copy `poly0`, zero scratch, deserialize `ek1`,
    and hand off to `vpk_b7_to_b10`. -/
private theorem vpk_b5_to_b12 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hhash_eq : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    (ValidatePkLoadedCtx pl ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0) ∗
     ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 1200#64) 512 ∗
     ptsToUninit (ab 0 + 1712#64) 512 ∗ ptsToUninit (ab 0 + 2224#64) 512 ∗
     ptsToUninit (ab 0 + 3248#64) 672 ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗
     ptsToUninit (ab 0 + 4304#64) 384 ∗ ptsToUninit (ab 0 + 4688#64) 32 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (ab 0) 4720 ∗ emp)
      5 [.v128 cst3bc0Vec]
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  intro ek0 ek1 ek2
  have hek1_len : ek1.length = 384 := by simp [ek1, hek1152]
  iStart as [#hctx hek0 hek1 hek2 hhdr32 hpoly0 hu0 hu1200 hu1712 hu2224 hu3248 hu3920 hu4304 hu4688 hhdr hek]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full (polyModQBytes ek0) 512 (by decide)) with [#hctx] as #hmcP0
  wp_steps
  wp_call (memcpyCallSpec .full (polyModQBytes ek0) 512 1040)
  iSplitL [hpoly0 hu1200]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨polyModQBytes_length ek0, rfl, vpk_ab_add_bnd hab0 (off := 1200) (len := 512) (by omega), vpk_ab_add_bnd hab0 (off := 2736) (len := 512) (by omega)⟩
    iFrame
  dsimp_call; iIntros %_mc1 [%_hr1 hp0 hpoly0]
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek0)) with [hpoly0] as hu2736
  wp_steps
  iApply (wpOps_discard_storeQ (base := ab 0 + 2736#64) (len := 512) (off := 496)
    (by simp [VDec.IR.envGet, BitVec.add_assoc]) (by decide) (by decide))
  iSplitL [hu2736]; · iExact hu2736
  iIntros hu2736
  repeat (
    iApply (wpOps_discard_storeQ4_wand (baseOff := 2736) (len := 512) (by decide) (by decide) (by decide))
    iSplitL [hu2736] <;> (first | iExact hu2736 | iIntros hu2736))
  wp_steps; wp_jump
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  simp_dup8h
  rw [show (18446744073709551232#64 : BitVec 64) = BitVec.ofNat 64 (24 * 0) - 384#64 from rfl,
      show ab 0 + 2752#64 = ab 0 + 2752#64 + BitVec.ofNat 64 (32 * 0) by simp]
  iApply (vpk_deser_neg_loop 6 7 400#64 (Or.inl ⟨rfl, rfl, rfl⟩) ek1 hek1_len 16 0 rfl (by decide))
  iSplitL [hek1]; · iExact hek1
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu2736]; · rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu2736
  iIntros [hek1 hpoly1]
  iApply (vpk_b7_to_b10 hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhash_eq)
  iFrame

private theorem vpk_hash_ccmp_iff {hdr h32 : List (BitVec 8)}
    (hhdr64 : hdr.length = 64) (hhash_len : h32.length = 32) :
    (Arm64.ConditionHolds .NE
      (if Arm64.ConditionHolds .EQ
        (if Arm64.ConditionHolds .EQ
          (if Arm64.ConditionHolds .EQ
            (AtomSep.subPState (word64OfBytesLE (h32.take 8) 0) (word64OfBytesLE ((hdr.drop 32).take 8) 0))
            then AtomSep.subPState (word64OfBytesLE ((h32.drop 8).take 8) 0) (word64OfBytesLE ((hdr.drop 40).take 8) 0)
            else Arm64.PState.ofBits4 0#4)
          then AtomSep.subPState (word64OfBytesLE ((h32.drop 16).take 8) 0) (word64OfBytesLE ((hdr.drop 48).take 8) 0)
          else Arm64.PState.ofBits4 0#4)
        then AtomSep.subPState (word64OfBytesLE (h32.drop 24) 0) (word64OfBytesLE (hdr.drop 56) 0)
        else Arm64.PState.ofBits4 0#4) = false) ↔
    h32 = (hdr.drop 32).take 32 := by
  have hhdr_tail_len : ((hdr.drop 32).take 32).length = 32 := by simp [hhdr64]
  have hw8 : ∀ (xs : List (BitVec 8)) (off : Nat), off + 8 ≤ xs.length →
      word64OfBytesLE ((xs.drop off).take 8) 0 = word64OfBytesLE xs off := fun xs off h => by
    dsimp only [word64OfBytesLE, word32OfBytesLE]
    have hg : ∀ j < 8, ((xs.drop off).take 8).getD j 0#8 = xs.getD (off + j) 0#8 := fun j hj => by
      simp [List.getD_eq_getElem?_getD, hj]
    have h0 := hg 0 (by decide); simp only [Nat.add_zero] at h0
    simp only [h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
      hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
  have hht : ∀ off, off + 8 ≤ 32 → word64OfBytesLE hdr (32 + off) = word64OfBytesLE ((hdr.drop 32).take 32) off := fun off ho => by
    dsimp only [word64OfBytesLE, word32OfBytesLE]
    have hg : ∀ j < 8, ((hdr.drop 32).take 32).getD (off + j) 0#8 = hdr.getD (32 + off + j) 0#8 := fun j hj => by
      simp [List.getD_eq_getElem?_getD, show off + j < 32 by omega, Nat.add_assoc]
    have hg4 : ∀ j < 4, ((hdr.drop 32).take 32).getD (off + 4 + j) 0#8 = hdr.getD (32 + off + 4 + j) 0#8 := fun j hj => by
      have := hg (4 + j) (by omega); simpa [Nat.add_assoc] using this
    have h0 := hg 0 (by decide); have h4 := hg 4 (by decide); simp only [Nat.add_zero] at h0
    simp only [← h0, ← h4, ← hg 1 (by decide), ← hg 2 (by decide), ← hg 3 (by decide),
      ← hg4 1 (by decide), ← hg4 2 (by decide), ← hg4 3 (by decide)]
  have ht0 : h32.take 8 = (h32.drop 0).take 8 := by simp
  have hd24 : h32.drop 24 = (h32.drop 24).take 8 := (List.take_of_length_le (by simp [hhash_len])).symm
  have hdr56 : hdr.drop 56 = (hdr.drop 56).take 8 := (List.take_of_length_le (by simp [hhdr64])).symm
  rw [ht0, hd24, hdr56,
      hw8 h32 0 (by omega), hw8 h32 8 (by omega), hw8 h32 16 (by omega), hw8 h32 24 (by omega),
      hw8 hdr 32 (by omega), hw8 hdr 40 (by omega), hw8 hdr 48 (by omega), hw8 hdr 56 (by omega),
      show word64OfBytesLE hdr 32 = word64OfBytesLE hdr (32 + 0) from rfl,
      show (40 : Nat) = 32 + 8 from rfl, show (48 : Nat) = 32 + 16 from rfl, show (56 : Nat) = 32 + 24 from rfl,
      hht 0 (by decide), hht 8 (by decide), hht 16 (by decide), hht 24 (by decide),
      eq32_iff_four_word64 hhash_len hhdr_tail_len]
  by_cases h0 : word64OfBytesLE h32 0 = word64OfBytesLE ((hdr.drop 32).take 32) 0 <;>
  by_cases h8 : word64OfBytesLE h32 8 = word64OfBytesLE ((hdr.drop 32).take 32) 8 <;>
  by_cases h16 : word64OfBytesLE h32 16 = word64OfBytesLE ((hdr.drop 32).take 32) 16 <;>
  by_cases h24 : word64OfBytesLE h32 24 = word64OfBytesLE ((hdr.drop 32).take 32) 24 <;>
  simp [Arm64.ConditionHolds, AtomSep.subPState_z, h0, h8, h16, h24,
    show (Arm64.PState.ofBits4 0#4).z = false from rfl]

/-- Phase 1b (`B3 → B4 → B5`): load `cst3bc0Vec`, zero `[2224..3248)`, deserialize `ek0`, hand off to `vpk_b5_to_b12`. -/
private theorem vpk_b3_to_b5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hhash_eq : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    (ValidatePkLoadedCtx pl ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 1200#64) 512 ∗
     ptsToUninit (ab 0 + 1712#64) 512 ∗ ptsToUninit (ab 0 + 2224#64) 1024 ∗
     ptsToUninit (ab 0 + 3248#64) 672 ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗
     ptsToUninit (ab 0 + 4304#64) 384 ∗ ptsToUninit (ab 0 + 4688#64) 32 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (ab 0) 4720 ∗ emp)
      3 []
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  intro ek0 ek1 ek2
  have hek0_len : ek0.length = 384 := by simp [ek0, hek1152]
  have hro : ValidatePkLoadedCtx pl ⊢ ptsTo (pl.atomAddr cst16_off3bc0Atom.id) .discarded (leBytes128 cst3bc0Vec) := by
    refine Entails.trans ?_ (roData_cst3bc0 pl)
    unfold ValidatePkLoadedCtx; iStart as [_ _ _ _ _ h]; iExact h
  iStart as [#hctx hek0 hek1 hek2 hhdr32 hu0 hu1200_all hu1712 hu2224_all hu3248 hu3920 hu4304 hu4688 hhdr hek]
  iDestruct (hro) with [#hctx] as #hroCell
  iApply (VDec.V2.wpBlock_step rfl)
  iApply (VDec.V2.wpOps_pure); iApply (VDec.V2.wpOps_pure); iApply (VDec.V2.wpOps_pure)
  iApply (VDec.V2.wpOps_pure); iApply (VDec.V2.wpOps_pure); iApply (VDec.V2.wpOps_pure)
  iApply (VDec.V2.wpOps_loadQ (dq := .discarded) (AtomSep.Pure.leBytes128_length cst3bc0Vec))
  iSplitL []
  · dsimp only [VDec.IR.envGet, VDec.IR.evalPureOp, VDec.IR.Val.as64]
    rw [vpk_symAddr_4, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    iExact hroCell
  iIntros _
  iApply (VDec.V2.wpOps_pure); iApply (VDec.V2.wpOps_pure); iApply (VDec.V2.wpOps_pure)
  iApply (VDec.V2.wpOps_pure); iApply (VDec.V2.wpOps_pure); iApply (VDec.V2.wpOps_pure)
  iApply (wpOps_discard_storeQ (base := ab 0 + 2224#64) (len := 1024) (off := 496)
    (by dsimp only [VDec.IR.envGet, VDec.IR.evalPureOp, VDec.IR.Val.as64]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]; rfl)
    (by decide) (by decide))
  iSplitL [hu2224_all]; · iExact hu2224_all
  iIntros hu2224_all
  repeat (
    iApply (wpOps_discard_storeQ4_wand (baseOff := 2224) (len := 1024) (by decide) (by decide) (by decide))
    iSplitL [hu2224_all] <;> (first | iExact hu2224_all | iIntros hu2224_all))
  wp_steps; wp_jump
  have hsplit1024 : ptsToUninit (ab 0 + 2224#64) 1024 =
      (ptsToUninit (ab 0 + 2224#64) 512 ∗ ptsToUninit (ab 0 + 2736#64) 512) := by
    rw [show (1024 : Nat) = 512 + 512 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc,
        show (2224#64 : BitVec 64) + 512#64 = 2736#64 from rfl]
  rw [hsplit1024]
  iDestruct hu2224_all as [hu2224 hu2736]
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  simp_dup8h
  conv => arg 3; rw [show ab 0 + 16#64 = ab 0 + 16#64 + BitVec.ofNat 64 (24 * 0) by simp]
  iApply (vpk_deser_b4_loop ek0 hek0_len 16 0 rfl (by decide))
  iSplitL [hek0]; · iExact hek0
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu2736]; · rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu2736
  iIntros [hek0 hpoly0]
  iApply (vpk_b5_to_b12 hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhash_eq)
  iFrame

/-- Phase 1a (`B2 → B3/B18`): copy `ek` & `hdr[0..32)`, run `keccak2<136, 0x06>`, compare 32-byte
    hash against `hdr[32..64)`, and hand off to `vpk_b3_to_b5` on match. -/
private theorem vpk_b2_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {allocaBase : AllocaId → BitVec 64}
    (hab0 : (allocaBase 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (_hhdr_bnd : hdrPtr.toNat + hdr.length ≤ 2 ^ 64)
    (hek_bnd : ekPtr.toNat + ek.length ≤ 2 ^ 64) :
    (ValidatePkLoadedCtx pl ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗
     ptsToUninit (allocaBase 0) 4720) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR allocaBase
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (allocaBase 0) 4720 ∗ emp)
      2 [.i64 ekPtr, .i64 hdrPtr]
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  iStart as [#hctx hhdr hek halloca]
  iDestruct (Entails.of_eq (ptsToUninit_4720_main (allocaBase 0))) with [halloca] as
    [hu0 hu16 hu1168 hu1184 hu1200 hu1232 hu1712 hu2224 hu2736 hu2768 hu3248 hu3920 hu4304 hu4688]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl dqEk ek 1152 (by decide)) with [#hctx] as #hmcEk
  iDestruct (vpk_keccak_fnSpec (onExit := onExit) hpl .full .full (allocaBase 0 + 16#64) (ek ++ hdr.take 32)) with [#hctx] as #hkFn
  wp_steps
  wp_call (memcpyCallSpec dqEk ek 1152 1040)
  iSplitL [hek hu16]
  · dsimp_call; iSplitL []; · iPureIntro; exact ⟨hek1152, rfl, vpk_ab_add_bnd hab0 (off := 16) (len := 1152) (by omega), by simpa [hek1152] using hek_bnd⟩
    iFrame
  dsimp_call; iIntros %_mc0 [%_hr0 hekCopy hek]
  have hhdr_split4 : ptsTo hdrPtr dqHdr hdr =
      (ptsTo hdrPtr dqHdr (hdr.take 16) ∗ ptsTo (hdrPtr + 16#64) dqHdr ((hdr.drop 16).take 16) ∗
       ptsTo (hdrPtr + 32#64) dqHdr ((hdr.drop 32).take 8) ∗ ptsTo (hdrPtr + 40#64) dqHdr ((hdr.drop 40).take 8) ∗
       ptsTo (hdrPtr + 48#64) dqHdr ((hdr.drop 48).take 8) ∗ ptsTo (hdrPtr + 56#64) dqHdr (hdr.drop 56)) := by
    rw [ptsTo_slice_split 16 (by omega) (by omega),
        ptsTo_slice_split (base := hdrPtr + 16#64) 16 (by simp [hhdr64]) (by simp [hhdr64]),
        List.drop_drop, BitVec.add_assoc, show (16#64 : BitVec 64) + 16#64 = 32#64 from rfl,
        ptsTo_slice_split (base := hdrPtr + 32#64) 8 (by simp [hhdr64]) (by simp [hhdr64]),
        List.drop_drop, BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
        ptsTo_slice_split (base := hdrPtr + 40#64) 8 (by simp [hhdr64]) (by simp [hhdr64]),
        List.drop_drop, BitVec.add_assoc, show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
        ptsTo_slice_split (base := hdrPtr + 48#64) 8 (by simp [hhdr64]) (by simp [hhdr64]),
        List.drop_drop, BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]
  have h16a : (hdr.take 16).length = 16 := by simp [hhdr64]
  have h16b : ((hdr.drop 16).take 16).length = 16 := by simp [hhdr64]
  have h8a : ((hdr.drop 32).take 8).length = 8 := by simp [hhdr64]
  have h8b : ((hdr.drop 40).take 8).length = 8 := by simp [hhdr64]
  have h8c : ((hdr.drop 48).take 8).length = 8 := by simp [hhdr64]
  have h8d : (hdr.drop 56).length = 8 := by simp [hhdr64]
  have h1200_4x8 : ptsToUninit (allocaBase 0 + 1200#64) 32 =
      (ptsToUninit (allocaBase 0 + 1200#64) 8 ∗ ptsToUninit (allocaBase 0 + 1208#64) 8 ∗
       ptsToUninit (allocaBase 0 + 1216#64) 8 ∗ ptsToUninit (allocaBase 0 + 1224#64) 8) := by
    rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (by decide),
        BitVec.add_assoc, show (1200#64 : BitVec 64) + 8#64 = 1208#64 from rfl,
        show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide),
        BitVec.add_assoc, show (1208#64 : BitVec 64) + 8#64 = 1216#64 from rfl,
        show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide),
        BitVec.add_assoc, show (1216#64 : BitVec 64) + 8#64 = 1224#64 from rfl]
  have h4688_2x16 : ptsToUninit (allocaBase 0 + 4688#64) 32 =
      (ptsToUninit (allocaBase 0 + 4688#64) 16 ∗ ptsToUninit (allocaBase 0 + 4704#64) 16) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc,
        show (4688#64 : BitVec 64) + 16#64 = 4704#64 from rfl]
  iDestruct (Entails.of_eq hhdr_split4) with [hhdr] as [hh0 hh1 hh2 hh3 hh4 hh5]
  iDestruct (Entails.of_eq h1200_4x8) with [hu1200] as [hd0 hd1 hd2 hd3]
  iDestruct (Entails.of_eq h4688_2x16) with [hu4688] as [hz0 hz1]
  wp_steps
  iApply (VDec.V2.wpOps_storePairQ_split_uninit)
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as128]
  rw [show BitVec.ofNat 64 (4720 + 18446744073709551584) = 4688#64 from rfl,
      BitVec.add_assoc (allocaBase 0) 4688#64 16#64, show (4688#64 : BitVec 64) + 16#64 = 4704#64 from rfl]
  iSplitL [hz0]; · iExact hz0
  iSplitL [hz1]; · iExact hz1
  iIntros [hz0 hz1]
  wp_steps
  have h1200_msg : (ptsTo (allocaBase 0 + 16#64) .full ek ∗
      ptsTo (allocaBase 0 + 1168#64) .full (leBytes128 (word128OfBytesLE (hdr.take 16) 0)) ∗
      ptsTo (allocaBase 0 + 1184#64) .full (leBytes128 (word128OfBytesLE ((hdr.drop 16).take 16) 0))) ⊢
      ptsTo (allocaBase 0 + 16#64) .full (ek ++ hdr.take 32) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.drop_zero, List.drop_zero,
        List.take_of_length_le (by omega : (hdr.take 16).length ≤ 16),
        List.take_of_length_le (by omega : ((hdr.drop 16).take 16).length ≤ 16),
        show hdr.take 32 = hdr.take 16 ++ (hdr.drop 16).take 16 by rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add],
        ptsTo_append (by simp [hek1152, hhdr64]), hek1152,
        ptsTo_append (by simp [hhdr64]), h16a, BitVec.add_assoc, BitVec.add_assoc,
        show (16#64 : BitVec 64) + 1152#64 = 1168#64 from rfl,
        show (1168#64 : BitVec 64) + 16#64 = 1184#64 from rfl]
    iStart; iFrame
  have hdesc_eq :
      (ptsTo (allocaBase 0 + 1200#64) .full (leBytes64 (allocaBase 0 + 16#64)) ∗
       ptsTo (allocaBase 0 + 1208#64) .full (leBytes64 1184#64) ∗
       ptsTo (allocaBase 0 + 1216#64) .full (leBytes64 (allocaBase 0 + 16#64)) ∗
       ptsTo (allocaBase 0 + 1224#64) .full (leBytes64 1184#64)) ⊢
      ptsTo (allocaBase 0 + 1200#64) .full
        (keccakSlicePairBytes (allocaBase 0 + 16#64) (ek ++ hdr.take 32).length
          (allocaBase 0 + 16#64) (ek ++ hdr.take 32).length) := by
    have hlen : (ek ++ hdr.take 32).length = 1184 := by simp [hek1152, hhdr64]
    rw [hlen]; unfold keccakSlicePairBytes
    repeat rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
    simp only [List.length_append, AtomSep.Pure.leBytes64_length, BitVec.add_assoc]
    rw [show (1200#64 : BitVec 64) + 8#64 = 1208#64 from rfl,
        show (1200#64 : BitVec 64) + 16#64 = 1216#64 from rfl,
        show (1200#64 : BitVec 64) + 24#64 = 1224#64 from rfl]
    iStart; iFrame
  have h4688_uninit : (ptsTo (allocaBase 0 + 4688#64) .full (leBytes128 0#128) ∗
      ptsTo (allocaBase 0 + 4704#64) .full (leBytes128 0#128)) ⊢
      |==> ptsToUninit (allocaBase 0 + 4688#64) 32 := by
    rw [h4688_2x16]
    exact Entails.trans (sepConj_mono (ptsToU128_to_uninit _ _) (ptsToU128_to_uninit _ _)) (bupd_sepConj _ _)
  iMod (h4688_uninit) with [hz0 hz1] as hu4688
  iDestruct (h1200_msg) with [hekCopy hu1168 hu1184] as hmsg
  iDestruct (hdesc_eq) with [hd0 hd1 hd2 hd3] as hdesc
  wp_call (abiToCallSpec3 (keccak2_136_06SingleSpec .full .full (allocaBase 0 + 16#64) (ek ++ hdr.take 32)) 1040)
  iSplitL [hdesc hmsg hu4688 hu2736]
  · dsimp only [abiToCallSpec3, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, keccak2_136_06SingleSpec]
    iSplitL []
    · iPureIntro; exact ⟨by simp [hek1152, hhdr64], by simpa [hek1152, hhdr64] using vpk_ab_add_bnd hab0 (off := 16) (len := 1184) (by omega)⟩
    · iFrame
  dsimp only [abiToCallSpec3, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, keccak2_136_06SingleSpec]
  iIntros %_k0 [hdesc hmsg hhash hhash2]
  have hhash_len : (sha3_256List (ek ++ hdr.take 32)).length = 32 := sha3_256List_length _
  iMod (ptsTo_to_uninit_exact (by unfold keccakSlicePairBytes; simp [AtomSep.Pure.leBytes64_length] :
    (keccakSlicePairBytes (allocaBase 0 + 16#64) (ek ++ hdr.take 32).length (allocaBase 0 + 16#64) (ek ++ hdr.take 32).length).length = 32))
    with [hdesc] as hu1200
  iMod (ptsTo_to_uninit_exact hhash_len) with [hhash2] as hu2736
  set h32 := sha3_256List (ek ++ hdr.take 32)
  have hh32_split : ptsTo (allocaBase 0 + 4688#64) .full h32 =
      (ptsTo (allocaBase 0 + 4688#64) .full (h32.take 8) ∗
       ptsTo (allocaBase 0 + 4688#64 + 8#64) .full ((h32.drop 8).take 8) ∗
       ptsTo (allocaBase 0 + 4688#64 + 16#64) .full ((h32.drop 16).take 8) ∗
       ptsTo (allocaBase 0 + 4688#64 + 24#64) .full (h32.drop 24)) := by
    have hsplit : h32 = h32.take 8 ++ (h32.drop 8).take 8 ++ (h32.drop 16).take 8 ++ h32.drop 24 := by
      symm
      rw [List.append_assoc, List.append_assoc,
          show h32.drop 24 = (h32.drop 16).drop 8 by rw [List.drop_drop],
          List.take_append_drop,
          show h32.drop 16 = (h32.drop 8).drop 8 by rw [List.drop_drop],
          List.take_append_drop, List.take_append_drop]
    conv => lhs; rw [hsplit]
    repeat rw [ptsTo_append (by simp [hhash_len])]
    simp only [List.length_append, List.length_take_of_le (show 8 ≤ h32.length by omega),
      List.length_take_of_le (show 8 ≤ (h32.drop 8).length by simp [hhash_len]),
      List.length_take_of_le (show 8 ≤ (h32.drop 16).length by simp [hhash_len]),
      BitVec.add_assoc, AtomSep.sepConj_assoc]
  have hk8a : (h32.take 8).length = 8 := by simp [hhash_len]
  have hk8b : ((h32.drop 8).take 8).length = 8 := by simp [hhash_len]
  have hk8c : ((h32.drop 16).take 8).length = 8 := by simp [hhash_len]
  have hk8d : (h32.drop 24).length = 8 := by simp [hhash_len]
  iDestruct (Entails.of_eq hh32_split) with [hhash] as [hk0 hk1 hk2 hk3]
  rw [show hdrPtr + 40#64 = hdrPtr + 32#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      show hdrPtr + 56#64 = hdrPtr + 48#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      show allocaBase 0 + 4688#64 + 24#64 = allocaBase 0 + 4704#64 + 8#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
      show allocaBase 0 + 4688#64 + 16#64 = allocaBase 0 + 4704#64 by rw [BitVec.add_assoc]; rfl]
  wp_steps
  iApply (VDec.V2.wpOps_loadPair64 (dq := dqHdr) h8a h8b)
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hh2]; · iExact hh2
  iSplitL [hh3]; · rw [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 (32 + 8) from rfl]; iExact hh3
  iIntros [hh2 hh3]
  wp_steps
  rw [show BitVec.ofNat 64 (4720 + 18446744073709551584) = 4688#64 from rfl]
  iApply (VDec.V2.wpOps_loadPair64 (dq := .full) hk8a hk8b)
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hk0]; · iExact hk0
  iSplitL [hk1]; · rw [BitVec.add_assoc, show (4688#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 (4688 + 8) from rfl]; iExact hk1
  iIntros [hk0 hk1]
  wp_steps
  iApply (VDec.V2.wpOps_loadPair64 (dq := dqHdr) h8c h8d)
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hh4]; · iExact hh4
  iSplitL [hh5]; · rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 (48 + 8) from rfl]; iExact hh5
  iIntros [hh4 hh5]
  wp_steps
  rw [show BitVec.ofNat 64 (4720 + 18446744073709551600) = 4704#64 from rfl]
  iApply (VDec.V2.wpOps_loadPair64 (dq := .full) hk8c hk8d)
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hk2]; · iExact hk2
  iSplitL [hk3]; · rw [BitVec.add_assoc, show (4704#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 (4704 + 8) from rfl]; iExact hk3
  iIntros [hk2 hk3]
  wp_steps
  have hhdrBack : (ptsTo hdrPtr dqHdr (hdr.take 16) ∗ ptsTo (hdrPtr + 16#64) dqHdr ((hdr.drop 16).take 16) ∗
      ptsTo (hdrPtr + 32#64) dqHdr ((hdr.drop 32).take 8) ∗ ptsTo (hdrPtr + BitVec.ofNat 64 (32 + 8)) dqHdr ((hdr.drop 40).take 8) ∗
      ptsTo (hdrPtr + 48#64) dqHdr ((hdr.drop 48).take 8) ∗ ptsTo (hdrPtr + BitVec.ofNat 64 (48 + 8)) dqHdr (hdr.drop 56)) ⊢
      ptsTo hdrPtr dqHdr hdr := by
    rw [hhdr_split4]; exact Entails.rfl
  have hh32Back : (ptsTo (allocaBase 0 + 4688#64) .full (h32.take 8) ∗
      ptsTo (allocaBase 0 + BitVec.ofNat 64 (4688 + 8)) .full ((h32.drop 8).take 8) ∗
      ptsTo (allocaBase 0 + 4704#64) .full ((h32.drop 16).take 8) ∗
      ptsTo (allocaBase 0 + BitVec.ofNat 64 (4704 + 8)) .full (h32.drop 24)) ⊢ ptsTo (allocaBase 0 + 4688#64) .full h32 := by
    rw [hh32_split,
        show allocaBase 0 + BitVec.ofNat 64 (4688 + 8) = allocaBase 0 + 4688#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
        show allocaBase 0 + 4704#64 = allocaBase 0 + 4688#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
        show allocaBase 0 + BitVec.ofNat 64 (4704 + 8) = allocaBase 0 + 4688#64 + 24#64 by rw [BitVec.add_assoc]; rfl]
    exact Entails.rfl
  iDestruct (hhdrBack) with [hh0 hh1 hh2 hh3 hh4 hh5] as hhdr
  iDestruct (hh32Back) with [hk0 hk1 hk2 hk3] as hhash
  iMod (ptsTo_to_uninit_exact hhash_len) with [hhash] as hu4688
  have hccmp_iff := vpk_hash_ccmp_iff hhdr64 hhash_len
  wp_branch hhash_ne
  · have hne : h32 ≠ (hdr.drop 32).take 32 := fun heq => by
      have hf := hccmp_iff.mpr heq; rw [hf] at hhash_ne; exact Bool.false_ne_true hhash_ne
    iMod (ptsTo_to_uninit_exact (by simp [hek1152, hhdr64] : (ek ++ hdr.take 32).length = 1184)) with [hmsg] as hu16all
    have hreMain : (ptsToUninit (allocaBase 0) 16 ∗ ptsToUninit (allocaBase 0 + 16#64) 1184 ∗
        ptsToUninit (allocaBase 0 + 1200#64) 32 ∗ ptsToUninit (allocaBase 0 + 1232#64) 480 ∗
        ptsToUninit (allocaBase 0 + 1712#64) 512 ∗ ptsToUninit (allocaBase 0 + 2224#64) 512 ∗
        ptsToUninit (allocaBase 0 + 2736#64) 32 ∗ ptsToUninit (allocaBase 0 + 2768#64) 480 ∗
        ptsToUninit (allocaBase 0 + 3248#64) 672 ∗ ptsToUninit (allocaBase 0 + 3920#64) 384 ∗
        ptsToUninit (allocaBase 0 + 4304#64) 384 ∗ ptsToUninit (allocaBase 0 + 4688#64) 32) ⊢
        ptsToUninit (allocaBase 0) 4720 := by
      rw [ptsToUninit_4720_main (allocaBase 0)]
      have h1184 : ptsToUninit (allocaBase 0 + 16#64) 1184 =
          (ptsToUninit (allocaBase 0 + 16#64) 1152 ∗ ptsToUninit (allocaBase 0 + 1168#64) 16 ∗
           ptsToUninit (allocaBase 0 + 1184#64) 16) := by
        rw [show (1184 : Nat) = 1152 + 32 from rfl, ptsToUninit_add (by decide),
            show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc, BitVec.add_assoc,
            show (16#64 : BitVec 64) + 1152#64 = 1168#64 from rfl,
            show (1168#64 : BitVec 64) + 16#64 = 1184#64 from rfl]
      rw [h1184]; iStart; iFrame
    iDestruct (hreMain) with [hu0 hu16all hu1200 hu1232 hu1712 hu2224 hu2736 hu2768 hu3248 hu3920 hu4304 hu4688] as halloca
    wp_steps; wp_jump; wp_steps; wp_ret
    dsimp only [vpkPost]; iSplitL []
    · iPureIntro; simp [validPkBytes_false_of_hash_ne hne]
    · iFrame
  have hhash_eq : h32 = (hdr.drop 32).take 32 := hccmp_iff.mp hhash_ne
  have h2224_1024 : (ptsToUninit (allocaBase 0 + 2224#64) 512 ∗ ptsToUninit (allocaBase 0 + 2736#64) 32 ∗
      ptsToUninit (allocaBase 0 + 2768#64) 480) ⊢ ptsToUninit (allocaBase 0 + 2224#64) 1024 := by
    rw [show (1024 : Nat) = 512 + 512 from rfl, ptsToUninit_add (by decide),
        show (512 : Nat) = 32 + 480 from rfl, ptsToUninit_add (addr := allocaBase 0 + 2224#64 + 512#64) (by decide),
        BitVec.add_assoc, BitVec.add_assoc,
        show (2224#64 : BitVec 64) + 512#64 = 2736#64 from rfl,
        show (2736#64 : BitVec 64) + 32#64 = 2768#64 from rfl]
    iStart; iFrame
  have h1200_512 : (ptsToUninit (allocaBase 0 + 1200#64) 32 ∗ ptsToUninit (allocaBase 0 + 1232#64) 480) ⊢
      ptsToUninit (allocaBase 0 + 1200#64) 512 := by
    rw [show (512 : Nat) = 32 + 480 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc,
        show (1200#64 : BitVec 64) + 32#64 = 1232#64 from rfl]
    exact Entails.rfl
  iDestruct (Entails.of_eq (vpk_ek_msg_split (allocaBase 0) hek1152 hhdr64)) with [hmsg] as [hek0 hek1 hek2 hhdr32]
  iDestruct (h2224_1024) with [hu2224 hu2736 hu2768] as hu2224_all
  iDestruct (h1200_512) with [hu1200 hu1232] as hu1200_all
  iApply (vpk_b3_to_b5 hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhash_eq)
  iFrame

/-- Unconditional atom-level `+0x0` `AbiCallOk` contract for `validate_pk_bytes`. -/
theorem validate_pk_bytes_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr validatePkAtom.id) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  have hcode : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded validatePkAtom pl := by
    unfold ValidatePkLoadedCtx; exact sepConj_elim_left _ _
  refine liftFn_abiCallOk_liveVen
    validatePkAtom mlkemValidatePkMachCFG mlkemValidatePkHints mlkemValidatePkIR
    (validatePkBytesCallSpec hdrPtr ekPtr dqHdr dqEk hdr ek) 1040
    hcode (vpk_noLiveVen hpl) mlkemValidatePk_decompiled ?_
    (hstack := by dsimp [validatePkBytesCallSpec, CallSpec.fn4, CallSig.c]; rfl)
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by decide))
    (hchkShape := vpk_chkShape)
  v2_start as [#hctx [[%hpre hhdr hek] halloca]]
  rcases hpre with ⟨ha0, ha1, ha2, ha3, hhdr_bnd, hek_bnd⟩
  rw [ha0, ha1, ha2, ha3]
  have hab0 : (allocaBase 0).toNat + 4720 ≤ 2 ^ 64 := le_trans (hab 0 4720 rfl).2 (by decide)
  -- B0: stack probe at allocaBase 0 + 624, check hdr.length == 64
  iDestruct (Entails.of_eq (ptsToUninit_4720_b0 (allocaBase 0))) with [halloca] as [hu624 huProbe hu4088]
  wp_steps
  wp_branch hhdr_ne
  · iMod (ptsToU64_to_uninit (allocaBase 0 + 624#64) 0#64) with [huProbe] as huProbe'
    have hre4720 : (ptsToUninit (allocaBase 0) 624 ∗ ptsToUninit (allocaBase 0 + 624#64) 8 ∗
        ptsToUninit (allocaBase 0 + 632#64) 4088) ⊢ ptsToUninit (allocaBase 0) 4720 := by
      rw [ptsToUninit_4720_b0]; exact Entails.rfl
    iDestruct (hre4720) with [hu624 huProbe' hu4088] as halloca
    have hne : hdr.length ≠ 64 := by intro heq; rw [heq] at hhdr_ne; simp at hhdr_ne
    wp_steps; wp_ret
    dsimp only [vpkPost]; iSplitL []
    · iPureIntro; simp [validPkBytes_false_of_hdr_ne hne]
    · iFrame
  -- B1: check ek.length == 1152
  iMod (ptsToU64_to_uninit (allocaBase 0 + 624#64) 0#64) with [huProbe] as huProbe'
  have hre4720 : (ptsToUninit (allocaBase 0) 624 ∗ ptsToUninit (allocaBase 0 + 624#64) 8 ∗
      ptsToUninit (allocaBase 0 + 632#64) 4088) ⊢ ptsToUninit (allocaBase 0) 4720 := by
    rw [ptsToUninit_4720_b0]; exact Entails.rfl
  iDestruct (hre4720) with [hu624 huProbe' hu4088] as halloca
  have hhdr64 : hdr.length = 64 :=
    (ofNat64_eq_64_iff (by omega)).mp (by simpa [Arm64.ConditionHolds, AtomSep.subPState_z] using hhdr_ne)
  wp_steps
  wp_branch hek_ne
  · have hne : ek.length ≠ 1152 := by intro heq; rw [heq] at hek_ne; simp at hek_ne
    wp_steps; wp_ret
    dsimp only [vpkPost]; iSplitL []
    · iPureIntro; simp [validPkBytes_false_of_ek_ne hne]
    · iFrame
  have hek1152 : ek.length = 1152 :=
    (ofNat64_eq_1152_iff (by omega)).mp (by simpa [Arm64.ConditionHolds, AtomSep.subPState_z] using hek_ne)
  iApply (vpk_b2_to_end hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhdr_bnd hek_bnd)
  iFrame

/-- Unconditional symbol-level `+0x0` `AbiCallOk` contract for `validate_pk_bytes`. -/
theorem validate_pk_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr validatePkBytesSym) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  rw [hpl.sym_validate_pk_bytes]
  exact validate_pk_bytes_atom_ok hpl hdrPtr ekPtr dqHdr dqEk hdr ek

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk
