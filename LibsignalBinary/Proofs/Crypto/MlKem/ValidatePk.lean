/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5ValidatePkDecomp
import VerifiedLibraries.MuslRust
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
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure

/-!
# Top-Level ProofLib V5 Proof of `mlkem768::incremental::validate_pk_bytes` (`ValidatePk`)

Proves unconditional `+0x0` `AbiCallOk` contracts (`validate_pk_bytes_atom_ok`,
`validate_pk_bytes_sym_ok`) for `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes`
via ProofLib V5 (`MidProg` + `GeneratedLean.VDec.MlKemV5ValidatePkDecomp`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs AbiCallOk emp ptsTo ptsToUninit ptsTo_append
  ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left bupd_mono bupd_frame_r
  step_atom_tail_jump26)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt atomVeneersLoaded_of_relocs)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec memcpy_uninit_sym_ok memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (cst16_off3bc0Atom)
open LibsignalBinary.Generated.Runtime (bcmpAtom memcmpAtom)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec)
open LibsignalBinary.Proofs.Runtime.MemcmpStrlen (memcmp_atom_ok)
open CryptoGames.MLKEM (mlkem768Incremental)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdUshl8h simdCmhs8h
  simdCmltZero8h simdTbl16b simdExt16b simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSli4s simdSli2d)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes keccak2_136_06SingleSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (evalPure_simdAdd8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts (evalPure_simdCmhs8h evalPure_simdSli4s evalPure_simdSli2d)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves (evalPure_dupScalar_h2)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd (evalPure_simdUshl8h evalPure_simdCmltZero8h
  evalPure_dup8h evalPure_simdExt16b_8 evalPure_simdTbl16b evalPure_simdTrn1_8h evalPure_simdTrn2_8h
  evalPure_simdTrn1_4s evalPure_simdTrn2_4s)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure (cst3bc0Vec reducePolyModQ reducePoly16ModQ
  word64OfBytesLE_congr deserModQHalfVec deserModQ_chunk_eq_polyVec128 ser12VecPipe ser12StoreBytes_eq_slice
  ofNat64_eq_iff validPkBytes_false_of_hdr_ne validPkBytes_false_of_ek_ne eq32_iff_four_word64
  validPkBytes_false_of_hash_ne validPkBytes_eq_reencoded_decide)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (validatePkBytesSym validatePkAtom
  ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec)
open AtomSep.Pure (readSlice leBytes16_length leBytes32_length leBytes64_length leBytes128_length
  word128OfBytesLE_leBytes128)
open ProofLib.V4 (AllocaId BlockId SymId VarId MemW Op CorePureOp Val envGet envGetList
  evalCorePureOp wpOps wpBlockTerm)
open ProofLib.Core.V5 (MidProg MidBlockCtx progArch wpProgCall wpOps_store_uninit_exact_pulled_erased
  wpOps_load_slice_u32_pulled_erased wpOps_load_slice_u64_pulled_erased wpOps_load_slice_u128_pulled_erased
  instElimBupdWpOpsStore instElimBupdWpOpsLoad instElimBupdWpOpsProgCall)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg FrameChunksAbLayout aapcs64CallConv arm64V4Arch
  arm64RawSimdEval SimdRawKey)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked abiCallOk_of_wpProgCall_gpr arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty
  arm64ProgLinked_add wpProgOps_call_ext_gpr1_bupd wpOps_isaRaw_arm64_simd_eval1 bic8hMask)
open GeneratedLean.VDec.MlKemV5ValidatePkDecomp (mlkemV5ValidatePk_cc mlkemV5ValidatePk_ccTable
  mlkemV5ValidatePk_hints mlkemV5ValidatePk_l2 mlkemV5ValidatePk_lowerSoundWith)

export LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (
  validatePkBytesSym validatePkAtom ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec
)

/-! ## 1. Pure Byte-Slice, Polynomial & AdvSIMD Bridges -/

private abbrev vpkMask : BitVec 128 := 0xfffc0000fffc0000fffc0000fffc0000#128
private abbrev vpkQVec : BitVec 128 := dup8x16 0x0d01#16
private abbrev serPoly (ek : List (BitVec 8)) : List (BitVec 8) := CryptoGames.MLKEM.byteEncode 12 (reducePolyModQ ek)
private theorem serPoly_length (ek : List (BitVec 8)) : (serPoly ek).length = 384 := by simp [serPoly, byteEncode_length]
private def vpkSimdRegs (v0 v1 v2 : BitVec 128) (x0 : BitVec 64 := 0#64) : MachineRegs :=
  { (default : MachineRegs) with x0, simd := { (default : MachineRegs).simd with v0, v1, v2 } }
private theorem vpk_extract_v2 {instr : Arm64.Instr} (rb : MachineRegs) {a b : BitVec 128}
    (h1 : AtomSep.evalPureInstr? 0#64 instr rb = some (4#64, rb.writeVReg128 2#5 a))
    (h2 : AtomSep.evalPureInstr? 0#64 instr rb = some (4#64, rb.writeVReg128 2#5 b)) : a = b := by
  have heq := congrArg (fun o => o.map fun p => p.2.readVReg128 2#5) (h1.symm.trans h2)
  dsimp only [Option.map, MachineRegs.readVReg128, MachineRegs.writeVReg128] at heq; exact Option.some.inj heq
local macro "raw_v2" n:term "," k:term "," rb:term "," hp:term : tactic => `(tactic| (
  rw [show ($n : Nat) = ($k : SimdRawKey).toRawId from rfl]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; change some [Val.v128 _] = some [Val.v128 _]
  exact congrArg (fun v => some [Val.v128 v]) (vpk_extract_v2 $rb rfl $hp)))
private theorem rawEval_dup8h_0d01 : arm64RawSimdEval 5153 [.int .w64 3329#64] = some [.v128 vpkQVec] := by
  raw_v2 5153, .insDup true false 2#5 1#4, vpkSimdRegs 0#128 0#128 0#128 3329#64, evalPure_dup8h 0#64 0#5 2#5 _
private theorem rawEval_ins_s2 (vn : BitVec 128) (w32 : BitVec 32) :
    arm64RawSimdEval 2594 [.v128 vn, .int .w32 w32] = some [.v128 (Arm64.setSimdLane vn 32 2 (w32.zeroExtend 128))] := by
  rw [show (2594 : Nat) = (SimdRawKey.simdLaneInsert .w32 2#4).toRawId from rfl]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; rfl
private theorem rawEval_tbl16b (vn vm : BitVec 128) : arm64RawSimdEval 2184 [.v128 vn, .v128 vm] = some [.v128 (simdTbl16b vn vm)] := by
  raw_v2 2184, .tbl true 0#2 false, vpkSimdRegs vn vm 0#128, evalPure_simdTbl16b 0#64 1#5 0#5 2#5 _
private theorem rawEval_ushl8h (vn vm : BitVec 128) : arm64RawSimdEval 936 [.v128 vn, .v128 vm] = some [.v128 (simdUshl8h vn vm)] := by
  raw_v2 936, .threeSame true true 1#2 8#5, vpkSimdRegs vn vm 0#128, evalPure_simdUshl8h 0#64 1#5 0#5 2#5 _
private theorem rawEval_cmhs8h (vn vm : BitVec 128) : arm64RawSimdEval 935 [.v128 vn, .v128 vm] = some [.v128 (simdCmhs8h vn vm)] := by
  raw_v2 935, .threeSame true true 1#2 7#5, vpkSimdRegs vn vm 0#128, evalPure_simdCmhs8h 0#64 1#5 0#5 2#5 _
private theorem rawEval_add8h (vn vm : BitVec 128) : arm64RawSimdEval 816 [.v128 vn, .v128 vm] = some [.v128 (simdAdd8h vn vm)] := by
  raw_v2 816, .threeSame true false 1#2 16#5, vpkSimdRegs vn vm 0#128, evalPure_simdAdd8h 0#64 1#5 0#5 2#5 _
private theorem bic8hMask_f0 : bic8hMask true 0xf0#8 = dup8x16 0x0fff#16 := by decide
private theorem bic8hMask_0d : bic8hMask true 0x0d#8 = dup8x16 0xf2ff#16 := by decide
private theorem rawEval_cmlt0_8h (vn : BitVec 128) : arm64RawSimdEval 1322 [.v128 vn] = some [.v128 (simdCmltZero8h vn)] := by
  raw_v2 1322, .twoRegMisc true false 1#2 10#5, vpkSimdRegs vn 0#128 0#128, evalPure_simdCmltZero8h 0#64 0#5 2#5 _
private theorem rawEval_trn1_8h (vn vm : BitVec 128) : arm64RawSimdEval 2090 [.v128 vn, .v128 vm] = some [.v128 (simdTrn1_8h vn vm)] := by
  raw_v2 2090, .permute true 1#2 2#3, vpkSimdRegs vn vm 0#128, evalPure_simdTrn1_8h 0#64 1#5 0#5 2#5 _
private theorem rawEval_trn2_8h (vn vm : BitVec 128) : arm64RawSimdEval 2094 [.v128 vn, .v128 vm] = some [.v128 (simdTrn2_8h vn vm)] := by
  raw_v2 2094, .permute true 1#2 6#3, vpkSimdRegs vn vm 0#128, evalPure_simdTrn2_8h 0#64 1#5 0#5 2#5 _
private theorem rawEval_sli4s_12 (vd vn : BitVec 128) : arm64RawSimdEval 30090 [.v128 vd, .v128 vn] = some [.v128 (simdSli4s vd vn 12)] := by
  raw_v2 30090, .immShift true true 5#4 4#3 10#5, vpkSimdRegs vn 0#128 vd, evalPure_simdSli4s 0#64 5#4 4#3 0#5 2#5 _ 12 (by decide) rfl
private theorem rawEval_trn1_4s (vn vm : BitVec 128) : arm64RawSimdEval 2098 [.v128 vn, .v128 vm] = some [.v128 (simdTrn1_4s vn vm)] := by
  raw_v2 2098, .permute true 2#2 2#3, vpkSimdRegs vn vm 0#128, evalPure_simdTrn1_4s 0#64 1#5 0#5 2#5 _
private theorem rawEval_trn2_4s (vn vm : BitVec 128) : arm64RawSimdEval 2102 [.v128 vn, .v128 vm] = some [.v128 (simdTrn2_4s vn vm)] := by
  raw_v2 2102, .permute true 2#2 6#3, vpkSimdRegs vn vm 0#128, evalPure_simdTrn2_4s 0#64 1#5 0#5 2#5 _
private theorem rawEval_sli2d_24 (vd vn : BitVec 128) : arm64RawSimdEval 31498 [.v128 vd, .v128 vn] = some [.v128 (simdSli2d vd vn 24)] := by
  raw_v2 31498, .immShift true true 11#4 0#3 10#5, vpkSimdRegs vn 0#128 vd, evalPure_simdSli2d 0#64 11#4 0#3 0#5 2#5 _ 24 (by decide) rfl
private theorem rawEval_ext16b_8 (vn vm : BitVec 128) : arm64RawSimdEval 2136 [.v128 vn, .v128 vm] = some [.v128 (simdExt16b vn vm 8)] := by
  raw_v2 2136, .ext true 8#4, vpkSimdRegs vn vm 0#128, evalPure_simdExt16b_8 0#64 1#5 0#5 2#5 _
private theorem rawEval_dupScalar_h2 (vn : BitVec 128) : arm64RawSimdEval 2218 [.v128 vn] = some [.v128 ((lane16 vn 2).zeroExtend 128)] := by
  raw_v2 2218, .dupScalar 10#5, vpkSimdRegs vn 0#128 0#128, evalPure_dupScalar_h2 0#64 0#5 2#5 _

private def ptsToChunks (base : BitVec 64) (dq : Dfrac) (off : Nat) : List (List (BitVec 8)) → SepProp
  | [] => emp | [xs] => ptsTo (base + BitVec.ofNat 64 off) dq xs
  | xs :: rest => ptsTo (base + BitVec.ofNat 64 off) dq xs ∗ ptsToChunks base dq (off + xs.length) rest
private theorem ptsTo_eq_chunks (base : BitVec 64) (dq : Dfrac) :
    ∀ (off : Nat) (xss : List (List (BitVec 8))), xss ≠ [] → xss.flatten.length ≤ 2 ^ 64 →
      ptsTo (base + BitVec.ofNat 64 off) dq xss.flatten = ptsToChunks base dq off xss
  | _, [], hne, _ => (hne rfl).elim
  | _, [_], _, _ => by simp [ptsToChunks]
  | off, xs :: y :: rest, _, hle => by
    rw [List.flatten_cons, List.length_append] at hle; rw [List.flatten_cons, ptsTo_append (by omega),
      AtomSep.atomAddr_add_off_add, ptsTo_eq_chunks base dq (off + xs.length) (y :: rest) (by simp) (by omega)]; rfl
private def uninitChunks (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp | [n] => ptsToUninit (base + BitVec.ofNat 64 off) n
  | n :: m :: rest => ptsToUninit (base + BitVec.ofNat 64 off) n ∗ uninitChunks base (off + n) (m :: rest)
private theorem ptsToUninit_eq_chunks (base : BitVec 64) (off : Nat) :
    ∀ (sizes : List Nat), sizes ≠ [] → sizes.sum ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 off) sizes.sum = uninitChunks base off sizes
  | [], hne, _ => (hne rfl).elim
  | [_], _, _ => by simp [uninitChunks]
  | n :: m :: rest, _, hsum => by
    rw [List.sum_cons] at hsum ⊢; rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add,
      ptsToUninit_eq_chunks base (off + n) (m :: rest) (by simp) (by omega)]; rfl
private theorem ptsToUninit_chunks_eq (base : BitVec 64) (off total : Nat) (sizes : List Nat)
    (hne : sizes ≠ []) (hsum : sizes.sum = total) (hle : total ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) total = uninitChunks base off sizes := by
  rw [← hsum]; exact ptsToUninit_eq_chunks base off sizes hne (by omega)
private theorem ptsToUninit_split2 (p : BitVec 64) (off a b : Nat) (hab : a + b ≤ 2 ^ 64) :
    ptsToUninit (p + BitVec.ofNat 64 off) (a + b) =
      (ptsToUninit (p + BitVec.ofNat 64 off) a ∗ ptsToUninit (p + BitVec.ofNat 64 (off + a)) b) := by
  rw [ptsToUninit_add hab, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem vpk_ab_add_bnd {ab0 : BitVec 64} (hab0 : ab0.toNat + 4720 ≤ 2 ^ 64)
    {off len : Nat} (h : off + len ≤ 4720) : (ab0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  by_cases hlt : ab0.toNat + off < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show (ab0.toNat + off) % 2 ^ 64 = 0 by rw [show ab0.toNat + off = 2 ^ 64 by omega]; decide]; omega
private theorem bv64_shift_sub_off (a x c1 c2 c3 d : BitVec 64) :
    a + c1 + (x - c2) + (c3 + d) = a + (c1 - c2 + c3) + x + d := by
  simp only [BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
  rw [BitVec.add_assoc (a + c1) x (-c2), BitVec.add_comm x (-c2), ← BitVec.add_assoc (a + c1),
      BitVec.add_assoc (a + c1 + -c2) x c3, BitVec.add_comm x c3, ← BitVec.add_assoc]
private theorem bv64_ofNat_step (base : BitVec 64) (s c : Nat) :
    base + BitVec.ofNat 64 (s * c) + BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * (c + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show s * c + s = s * (c + 1) by rw [Nat.mul_succ]]
private theorem bv64_ofNat_add (s c : Nat) : BitVec.ofNat 64 (s * c) + BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (c + 1)) := by
  rw [← BitVec.ofNat_add, show s * c + s = s * (c + 1) by rw [Nat.mul_succ]]
private theorem bv64_neg_step (s c : Nat) (k : BitVec 64) :
    BitVec.ofNat 64 (s * c) - k + BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (c + 1)) - k := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-k), ← BitVec.add_assoc, bv64_ofNat_add]
private theorem roData_cst3bc0 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3bc0Atom pl ⊢ ptsTo (pl.atomAddr cst16_off3bc0Atom.id) .discarded (leBytes128 cst3bc0Vec) := by
  rw [show leBytes128 cst3bc0Vec = cst16_off3bc0Atom.bytes by decide]; exact roDataAtomLoaded_noRelocs (atom := cst16_off3bc0Atom) (pl := pl)

private def polyChunk32 (ekSlice : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  if hc : c < 16 then
    leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩) ++
    leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)
  else []
private theorem polyChunk32_length (ekSlice : List (BitVec 8)) {c : Nat} (hc : c < 16) : (polyChunk32 ekSlice c).length = 32 := by
  simp [polyChunk32, hc, leBytes128_length]
private def polyModQBytes (ekSlice : List (BitVec 8)) : List (BitVec 8) := ((List.range 16).map (polyChunk32 ekSlice)).flatten
private theorem polyModQBytes_length (ekSlice : List (BitVec 8)) : (polyModQBytes ekSlice).length = 512 := by
  have hr16 : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := rfl
  unfold polyModQBytes; rw [hr16]; simp [polyChunk32_length]
private theorem take_drop_flatten_fixed {α : Type} (w : Nat) :
    ∀ (xs : List (List α)) (i : Nat), (∀ l ∈ xs, l.length = w) → (hi : i < xs.length) → (xs.flatten.drop (w * i)).take w = xs[i]
  | [], _, _, hi => by simp at hi
  | x :: _, 0, hw, _ => by have hx := hw x (by simp); simp [List.take_append_of_le_length (le_of_eq hx.symm), List.take_of_length_le (le_of_eq hx)]
  | x :: rest, i + 1, hw, hi => by
    have hx := hw x (by simp)
    rw [List.flatten_cons, show w * (i + 1) = w + w * i by rw [Nat.mul_succ, Nat.add_comm],
        List.drop_append, hx, Nat.add_sub_cancel_left, List.drop_of_length_le (by omega), List.nil_append]
    exact take_drop_flatten_fixed w rest i (fun l hl => hw l (by simp [hl])) (by simpa using hi)
private theorem polyModQBytes_take_chunk (ekSlice : List (BitVec 8)) {c : Nat} (hc : c < 16) :
    ((polyModQBytes ekSlice).drop (32 * c)).take 32 = polyChunk32 ekSlice c := by
  unfold polyModQBytes
  simpa [hc] using take_drop_flatten_fixed 32 ((List.range 16).map (polyChunk32 ekSlice)) c
    (by intro l hl; simp only [List.mem_map, List.mem_range] at hl; rcases hl with ⟨k, hk, rfl⟩; exact polyChunk32_length ekSlice hk) (by simp [hc])
private theorem polyModQ_merge_chunk (base : BitVec 64) (ekSlice : List (BitVec 8)) {c : Nat} (hc16 : c < 16) :
    (ptsTo base .full ((polyModQBytes ekSlice).take (32 * c)) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c)) .full (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c) + 16#64) .full (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩))) ⊢
    ptsTo base .full ((polyModQBytes ekSlice).take (32 * (c + 1))) := by
  have hstep : (polyModQBytes ekSlice).take (32 * (c + 1)) = (polyModQBytes ekSlice).take (32 * c) ++ polyChunk32 ekSlice c := by
    rw [← polyModQBytes_take_chunk ekSlice hc16, show 32 * (c + 1) = 32 * c + 32 by omega, List.take_add]
  rw [hstep, ptsTo_append (by rw [List.length_take_of_le (by rw [polyModQBytes_length]; omega), polyChunk32_length ekSlice hc16]; omega),
      List.length_take_of_le (by rw [polyModQBytes_length]; omega)]
  dsimp only [polyChunk32]; simp only [hc16, ↓reduceDIte]; rw [ptsTo_append (by simp [leBytes128_length]), leBytes128_length]; sep_perm
private theorem ptsTo_pair16_take32 (p : BitVec 64) {xs : List (BitVec 8)} (hxs : 32 ≤ xs.length) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE xs 0)) ∗ ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE xs 16))) =
    ptsTo p .full (xs.take 32) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, show xs.take 32 = xs.take 16 ++ (xs.drop 16).take 16 by rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add],
      ptsTo_append (by simp; omega), List.length_take_of_le (by omega)]
private theorem vpk_ek_msg_split (p : BitVec 64) {ek hdr : List (BitVec 8)} (hek1152 : ek.length = 1152) (hhdr64 : hdr.length = 64) :
    ptsTo (p + 16#64) .full (ek ++ hdr.take 32) =
      (ptsTo (p + 16#64) .full ((ek.drop 0).take 384) ∗ ptsTo (p + 400#64) .full ((ek.drop 384).take 384) ∗
       ptsTo (p + 784#64) .full ((ek.drop 768).take 384) ∗ ptsTo (p + 1168#64) .full (hdr.take 32)) := by
  have hek3 : ek = (ek.drop 0).take 384 ++ (ek.drop 384).take 384 ++ (ek.drop 768).take 384 := by
    rw [List.take_of_length_le (show (ek.drop 768).length ≤ 384 by simp [hek1152]), List.drop_zero, List.append_assoc,
        show ek.drop 768 = (ek.drop 384).drop 384 by simp [List.drop_drop], List.take_append_drop, List.take_append_drop]
  rw [ptsTo_append (by simp [hek1152, hhdr64]), hek1152, BitVec.add_assoc, show (16#64 : BitVec 64) + 1152#64 = 1168#64 from rfl]
  conv_lhs => rw [hek3]
  rw [ptsTo_append (by simp [hek1152]), ptsTo_append (by simp [hek1152])]
  simp only [List.length_append, List.length_take, List.length_drop, hek1152, BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl

/-! ## 2. ProofLib V5 `MidProg` & External Call Linking -/

private def symMemcpy : SymId := 0
private def symKeccak : SymId := 1
private def symMemset : SymId := 3
private def symBcmp : SymId := 4
private def symValidatePk : SymId := 5
private def vpkStackOf : SymId → Nat | 1 => 1040 | 5 => 5824 | _ => 0
private def vpkProg : MidProg :=
  MidProg.add MidProg.empty symValidatePk
    { fn := mlkemV5ValidatePk_l2, cc := 0, abPred := FrameChunksAbLayout mlkemV5ValidatePk_hints.frameSize mlkemV5ValidatePk_hints.chunks }
private def vpkSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memcpy" | 1 => pl.atomAddr keccak2_136_06Atom.id | 2 => pl.atomAddr cst16_off3bc0Atom.id
  | 3 => pl.symAddr "memset" | 4 => pl.symAddr "bcmp" | _ => pl.atomAddr validatePkAtom.id
private abbrev MemcpyParam := Dfrac × List (BitVec 8)
private abbrev KeccakParam := Dfrac × Dfrac × BitVec 64 × List (BitVec 8)
private abbrev BcmpParam := BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8)
private def memcpyPre (p : MemcpyParam) : List (BitVec 64) → SepProp
  | [dst, src, n] => ⌜p.2.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat ∗ ptsTo src p.1 p.2
  | _ => ⌜False⌝
private def memcpyPost (p : MemcpyParam) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r0] => ptsTo dst .full p.2 ∗ ptsTo src p.1 p.2 ∗ ⌜r0 = dst⌝ | _, _ => ⌜False⌝
private def keccakPre (p : KeccakParam) : List (BitVec 64) → SepProp
  | [desc, out1, out2] => ⌜p.2.2.2.length < 2 ^ 32 ∧ p.2.2.1.toNat + p.2.2.2.length ≤ 2 ^ 64⌝ ∗
      ptsTo desc p.1 (keccakSlicePairBytes p.2.2.1 p.2.2.2.length p.2.2.1 p.2.2.2.length) ∗
      ptsTo p.2.2.1 p.2.1 p.2.2.2 ∗ ptsToUninit out1 32 ∗ ptsToUninit out2 32
  | _ => ⌜False⌝
private def keccakPost (p : KeccakParam) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [desc, out1, out2], _ => ptsTo desc p.1 (keccakSlicePairBytes p.2.2.1 p.2.2.2.length p.2.2.1 p.2.2.2.length) ∗
      ptsTo p.2.2.1 p.2.1 p.2.2.2 ∗ ptsTo out1 .full (sha3_256List p.2.2.2) ∗ ptsTo out2 .full (sha3_256List p.2.2.2)
  | _, _ => ⌜False⌝
private def memsetPre : List (BitVec 64) → SepProp
  | [dst, _, n] => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat | _ => ⌜False⌝
private def memsetPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, c, n], [r0] => ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜r0 = dst⌝ | _, _ => ⌜False⌝
private def bcmpPre (p : BcmpParam) : List (BitVec 64) → SepProp
  | [a0, a1, a2] => ⌜a0 = p.1 ∧ a1 = p.2.1 ∧ a2.toNat = p.2.2.2.2.1.length ∧ p.2.2.2.2.1.length = p.2.2.2.2.2.length ∧
      p.1.toNat + p.2.2.2.2.1.length ≤ 2 ^ 64 ∧ p.2.1.toNat + p.2.2.2.2.2.length ≤ 2 ^ 64⌝ ∗
      ptsTo p.1 p.2.2.1 p.2.2.2.2.1 ∗ ptsTo p.2.1 p.2.2.2.1 p.2.2.2.2.2
  | _ => ⌜False⌝
private def bcmpPost (p : BcmpParam) (_xs : List (BitVec 64)) : List (BitVec 64) → SepProp
  | [r0] => ⌜r0.truncate 32 = 0#32 ↔ p.2.2.2.2.1 = p.2.2.2.2.2⌝ ∗ ptsTo p.1 p.2.2.1 p.2.2.2.2.1 ∗ ptsTo p.2.1 p.2.2.2.1 p.2.2.2.2.2
  | _ => ⌜False⌝
private def vpkExt (pl : LinkPlacement) : Arm64EnvCtx :=
  (((((Arm64EnvCtx.empty (vpkSymAddr pl) mlkemV5ValidatePk_ccTable)
    |>.withCallFam symMemcpy 1 (fun p => mkV4GprSpec 1 3 1 (memcpyPre p) (memcpyPost p)))
    |>.withCallFam symKeccak 1 (fun p => mkV4GprSpec 1 3 1 (keccakPre p) (keccakPost p)))
    |>.withCall symMemset 1 (mkV4GprSpec 1 3 1 memsetPre memsetPost))
    |>.withCallFam symBcmp 1 (fun p => mkV4GprSpec 1 3 1 (bcmpPre p) (bcmpPost p)))

private theorem vpk_bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") (ValidatePkLoadedCtx pl) (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_bcmp]; apply AbiCallOk.of_exact_stack; intro rb hsp
  have hbcmp : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded bcmpAtom pl := by unfold ValidatePkLoadedCtx; sep_frame
  have hmemcmp : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded memcmpAtom pl := by unfold ValidatePkLoadedCtx; sep_frame
  have htgt : pl.callTarget bcmpAtom.id 0 (.sym "memcmp" false) = pl.atomAddr memcmpAtom.id := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_bcmp]; exact hpl.sym_memcmp
  rw [show pl.atomAddr bcmpAtom.id = pl.atomAddr bcmpAtom.id + BitVec.ofNat 64 0 by simp]
  refine step_atom_tail_jump26 hbcmp rfl rfl rfl rfl (by decide) (by decide) hsp (Nat.le_refl _) ?_
  rw [htgt]; exact memcmp_atom_ok hmemcmp p1 p2 dq1 dq2 bs1 bs2

private theorem vpkExt_sound (onExit : ProcessOutcome → Prop) {pl : LinkPlacement} (hpl : ValidatePkPlacement pl) :
    Arm64ExtSound onExit (ValidatePkLoadedCtx pl) (vpkExt pl) vpkStackOf .sysv := by
  have hCc1 : mlkemV5ValidatePk_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have h0 : Arm64ExtSound onExit (ValidatePkLoadedCtx pl) (Arm64EnvCtx.empty (vpkSymAddr pl) mlkemV5ValidatePk_ccTable) vpkStackOf .sysv :=
    arm64ExtSound_empty (vpkSymAddr pl) mlkemV5ValidatePk_ccTable vpkStackOf
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := MemcpyParam) (sym := symMemcpy) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => memcpyUninitSpec p.1 p.2) (preFn := memcpyPre) (postFn := memcpyPost)
    h0 hCc1 (fun _ => Nat.le_refl 0) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => AbiCallOk.mono_ctx (by unfold ValidatePkLoadedCtx KeccakNeonLoadedCtx; sep_frame) (memcpy_uninit_sym_ok p.1 p.2 hpl.sym_memcpy))
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := KeccakParam) (sym := symKeccak) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => keccak2_136_06SingleSpec p.1 p.2.1 p.2.2.1 p.2.2.2) (preFn := keccakPre) (postFn := keccakPost)
    h1 hCc1 (fun _ => Nat.le_refl 1040) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => AbiCallOk.mono_ctx (by unfold ValidatePkLoadedCtx; sep_frame)
      ((keccak_neon_holds hpl.toKeccakNeonPlacement).keccak2_136_06_single_ok onExit p.1 p.2.1 p.2.2.1 p.2.2.2))
  have h3 := arm64ExtSound_withCall_abiCallOk_gpr (sym := symMemset) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := memsetUninitSpec) (preFn := memsetPre) (postFn := memsetPost) h2 hCc1 (Nat.le_refl 0)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx (by unfold ValidatePkLoadedCtx; sep_frame) (memset_uninit_sym_ok hpl.sym_memset))
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (α := BcmpParam) (sym := symBcmp) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => bcmpSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) (preFn := bcmpPre) (postFn := bcmpPost)
    h3 hCc1 (fun _ => Nat.le_refl 0) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => vpk_bcmp_sym_ok hpl p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)

private theorem ctx_vpk_veneers {pl : LinkPlacement} (hpl : ValidatePkPlacement pl) :
    ValidatePkLoadedCtx pl ⊢ AtomVeneersLoaded validatePkAtom pl := by
  refine Entails.trans (by sep_frame : ValidatePkLoadedCtx pl ⊢ emp) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
  have hoff : r.offset ∈ [0x048, 0x088, 0x24c, 0x360, 0x434, 0x448, 0x578, 0x588, 0x6b4, 0x6c4, 0x7e8, 0x7fc, 0x818] := by
    have hall : validatePkAtom.relocs.all (fun x => if x.kind == .call26 || x.kind == .jump26 then
        x.offset ∈ [0x048, 0x088, 0x24c, 0x360, 0x434, 0x448, 0x578, 0x588, 0x6b4, 0x6c4, 0x7e8, 0x7fc, 0x818] else true) = true := by decide
    have hx := List.all_eq_true.mp hall r hr; rcases hkind with hk | hk <;> simpa [hk] using hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h]; first | exact hpl.ven_048 | exact hpl.ven_088 | exact hpl.ven_24c | exact hpl.ven_360 |
      exact hpl.ven_434 | exact hpl.ven_448 | exact hpl.ven_578 | exact hpl.ven_588 | exact hpl.ven_6b4 |
      exact hpl.ven_6c4 | exact hpl.ven_7e8 | exact hpl.ven_7fc | exact hpl.ven_818)

private theorem vpkProg_linked (onExit : ProcessOutcome → Prop) {pl : LinkPlacement} (hpl : ValidatePkPlacement pl) :
    Arm64ProgLinked onExit (ValidatePkLoadedCtx pl) vpkProg (vpkExt pl) vpkStackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (vpkExt_sound onExit hpl)) (cc := mlkemV5ValidatePk_cc) rfl ?_
  intro envCtx hSym _ _ hCalls
  refine mlkemV5ValidatePk_lowerSoundWith onExit pl (ValidatePkLoadedCtx pl) envCtx 1040 (fun d => vpkStackOf d.sym)
    (by unfold ValidatePkLoadedCtx; exact sepConj_elim_left _ _) (ctx_vpk_veneers hpl)
    (fun d hd => by simp only [mlkemV5ValidatePk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> decide) ?_ ?_
  · intro desc calleeCc sig spec hMem hCc hSig hCall
    simp only [mlkemV5ValidatePk_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl <;>
    · refine ⟨rfl, ?_⟩; dsimp only at hCc hSig hCall ⊢
      have h : ValidatePkLoadedCtx pl ⊢ FnSpecAt onExit (vpkSymAddr pl _) _ := hCalls _ 1 calleeCc sig spec hCc hSig hCall
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h
  · intro desc hMem
    simp only [mlkemV5ValidatePk_hints, List.mem_singleton] at hMem; subst hMem
    rw [hSym]; simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, vpkExt, Arm64EnvCtx.empty, vpkSymAddr]; rfl

/-! ## 3. Generic V5 Dead-Store Uninit Eater & `MidBlockCtx` -/

private abbrev vpkArch (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop) :=
  progArch arm64V4Arch .erased P ext cfg onExit

private theorem wpOps_discard_store_w128 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {a v : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {base : BitVec 64} {len off : Nat} {F : SepProp}
    (hAddr : (envGet env a).as64 = base + BitVec.ofNat 64 off) (hle : off + 16 ≤ len) (hlen : len ≤ 2 ^ 64)
    (hCont : (|==> (ptsToUninit base len ∗ F)) ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit rest env k) :
    (ptsToUninit base len ∗ F) ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit (.store .w128 a v :: rest) env k := by
  have hsp : ptsToUninit base len =
      (ptsToUninit base off ∗ ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) (len - off - 16)) := by
    have h1 : ptsToUninit base len = ptsToUninit base off ∗ ptsToUninit (base + BitVec.ofNat 64 off) (16 + (len - off - 16)) := by
      conv_lhs => rw [show len = off + (16 + (len - off - 16)) by omega]; exact ptsToUninit_add (by omega)
    rw [h1, ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  refine wpOps_store_uninit_exact_pulled_erased (A := vpkArch P ext cfg onExit) (w := .w128)
    (F := ptsToUninit base off ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) (len - off - 16) ∗ F)
    (a := base + BitVec.ofNat 64 off) (v := envGet env v)
    (by change (ptsToUninit base len ∗ F) = (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
          (ptsToUninit base off ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) (len - off - 16) ∗ F)); rw [hsp]; sep_perm) hAddr rfl ?_
  change (ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE .w128 (envGet env v)) ∗ _) ⊢ _
  have hlen16 : (Val.encodeLE .w128 (envGet env v)).length = 16 := Val.encodeLE_length .w128 _
  have hdrop : ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE .w128 (envGet env v)) ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) 16 := by
    rw [← hlen16]; exact ptsTo_uninit_of_full _ _
  exact Entails.trans (sepConj_mono_left _ hdrop) (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (by rw [hsp]; sep_perm)) hCont))

private inductive OffVal | abOff (n : Nat) | const64 (n : Nat) | other
private def offValOk (ab0 : BitVec 64) : OffVal → Val → Prop
  | .abOff n, v => v = .int .w64 (ab0 + BitVec.ofNat 64 n) | .const64 n, v => v = .int .w64 (BitVec.ofNat 64 n) | .other, _ => True
private abbrev SenvMatches (ab0 : BitVec 64) (senv : List OffVal) (env : List Val) : Prop :=
  ∀ i ov, senv[i]? = some ov → offValOk ab0 ov (envGet env i)
private theorem senvMatches_cons {ab0 : BitVec 64} {senv : List OffVal} {env : List Val} {ov : OffVal} {v : Val}
    (h : SenvMatches ab0 senv env) (hv : offValOk ab0 ov v) : SenvMatches ab0 (ov :: senv) (v :: env) := by
  intro i ov' hi; cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simpa [envGet] using hv
  | succ j => simp only [List.getElem?_cons_succ] at hi; simpa [envGet] using h j ov' hi
private def stepOff (senv : List OffVal) : CorePureOp → List VarId → OffVal
  | .allocaAddr 0 off, [] => if 0 ≤ off then .abOff off.toNat else .other
  | .const .w64 c, [] => .const64 c.toNat
  | .bin .add .w64, [a, b] => match senv[a]?, senv[b]? with
      | some (.abOff x), some (.const64 y) | some (.const64 y), some (.abOff x) => .abOff (x + y) | _, _ => .other
  | _, _ => .other
private theorem stepOff_matches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {senv : List OffVal} {env : List Val} (h : SenvMatches (ab 0) senv env) (pop : CorePureOp) (args : List VarId) :
    offValOk (ab 0) (stepOff senv pop args) (evalCorePureOp symAddr ab tls pop (envGetList env args)) := by
  cases pop with
  | allocaAddr aid off => cases aid <;> cases args <;> try trivial
                          cases off with | ofNat _ => rfl | negSucc _ => simp [stepOff, offValOk]
  | const w c => cases w <;> cases args <;> try trivial
                 dsimp only [stepOff, offValOk, evalCorePureOp, envGetList]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | bin op w =>
      cases op <;> cases w <;> try trivial
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try trivial
      dsimp only [stepOff]
      cases ha : senv[a]? with | none => trivial | some ova =>
      cases hb : senv[b]? with | none => cases ova <;> trivial | some ovb =>
      have hva := h a ova ha; have hvb := h b ovb hb; cases ova <;> cases ovb <;> try trivial
      · dsimp only [offValOk] at hva hvb ⊢
        rw [show envGetList env [a, b] = [envGet env a, envGet env b] from rfl, hva, hvb, ProofLib.Core.V5.evalCorePureOp_bin_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      · dsimp only [offValOk] at hva hvb ⊢
        rw [show envGetList env [a, b] = [envGet env a, envGet env b] from rfl, hva, hvb, ProofLib.Core.V5.evalCorePureOp_bin_add, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  | _ => trivial
private def checkDiscardRun (baseOff len : Nat) : Nat → List OffVal → List Op → Bool
  | 0, _, _ => true
  | n + 1, senv, .pure pop args :: rest => checkDiscardRun baseOff len n (stepOff senv pop args :: senv) rest
  | n + 1, senv, .store .w128 a _ :: rest => match senv[a]? with
      | some (.abOff off) => decide (baseOff ≤ off) && decide (off + 16 ≤ baseOff + len) && checkDiscardRun baseOff len n senv rest | _ => false
  | _ + 1, _, _ => false
private def dropDiscardOps : Nat → List Op → List Op | 0, ops => ops | n + 1, _ :: rest => dropDiscardOps n rest | _ + 1, [] => []
private def envDiscardOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) : Nat → List Op → List Val → List Val
  | 0, _, env => env
  | n + 1, .pure pop args :: rest, env => envDiscardOps symAddr ab tls n rest (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env)
  | n + 1, _ :: rest, env => envDiscardOps symAddr ab tls n rest env | _ + 1, [], env => env

private theorem wpOps_discard_uninit_run {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {baseOff len : Nat} (hlen : len ≤ 2 ^ 64) {F : SepProp} {k : List Val → SepProp} :
    ∀ (n : Nat) (senv : List OffVal) (ops : List Op) (env : List Val),
      SenvMatches (ab 0) senv env → checkDiscardRun baseOff len n senv ops = true →
      ((|==> (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗ F)) ⊢
        wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit (dropDiscardOps n ops) (envDiscardOps ext.symAddr ab cfg.tlsBase n ops env) k) →
      (|==> (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗ F)) ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit ops env k := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ hCont; exact hCont
  | succ n ih =>
      intro senv ops env hSenv hChk hCont; rcases ops with _ | ⟨op, rest⟩; · cases hChk
      cases op with
      | pure pop args =>
          dsimp only [checkDiscardRun] at hChk; dsimp only [dropDiscardOps, envDiscardOps] at hCont
          have hStep := ih (stepOff senv pop args :: senv) rest _ (senvMatches_cons hSenv (stepOff_matches hSenv pop args)) hChk hCont
          dsimp only [wpOps, ProofLib.V4.wpOp]; cases pop with
          | bin bop _ => dsimp only [vpkArch, progArch, arm64V4Arch]; cases bop.isDiv
                         · exact hStep
                         · change _ ⊢ emp ∗ _; rw [AtomSep.emp_sepConj]; exact hStep
          | _ => exact hStep
      | store w a v =>
          cases w <;> try cases hChk
          dsimp only [checkDiscardRun] at hChk
          cases ha : senv[a]? with | none => rw [ha] at hChk; cases hChk | some ov =>
          rw [ha] at hChk; cases ov with | const64 _ | other => cases hChk | abOff off =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk; obtain ⟨⟨hlo, hhi⟩, hRest⟩ := hChk
          dsimp only [dropDiscardOps, envDiscardOps] at hCont
          have hAddr : (envGet env a).as64 = (ab 0 + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 (off - baseOff) := by
            have hv := hSenv a (.abOff off) ha; dsimp only [offValOk] at hv
            rw [hv, Val.as64, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hlo]
          refine Entails.trans (bupd_mono ?_) (instElimBupdWpOpsStore (vpkArch P ext cfg onExit) ext cfg ab onExit .w128 a v rest env k).elim_bupd
          exact wpOps_discard_store_w128 hAddr (by omega) hlen (ih senv rest env hSenv hRest hCont)
      | _ => cases hChk

private abbrev vpkPost (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) (ret : BitVec 64) : SepProp :=
  ⌜(if mlkem768Incremental.validPkBytes hdr ek then ret = 0xff#64 else (ret = 0#64 ∨ ret = 2#64)) ∧
    (ret.truncate 8 == 0xff#8) = mlkem768Incremental.validPkBytes hdr ek⌝ ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek
private abbrev vpkRetPost (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) (rets : List Val) : SepProp :=
  ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun rs => match rs with | [r0] => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek r0 | _ => ⌜False⌝
private abbrev vpkBlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased where
  prog := vpkProg; ext := vpkExt pl; cfg := { tlsBase := 0#64 }; onExit := fun o _ => onExit o
  fn := mlkemV5ValidatePk_l2; ab := ab; post := post

private theorem vpk_load_u64 {P ext cfg ab onExit a rest env k Pre F base dq bs off}
    (hPull : Pre = (ptsTo base dq bs ∗ F)) (hAddr : (envGet env a).as64 = base + BitVec.ofNat 64 off) (hBound : off + 8 ≤ bs.length)
    (hCont : Pre ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit rest (.int .w64 (word64OfBytesLE bs off) :: env) k) :
    Pre ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit (.load .w64 a :: rest) env k :=
  wpOps_load_slice_u64_pulled_erased (A := vpkArch P ext cfg onExit) hPull hAddr hBound hCont
private theorem vpk_load_u32 {P ext cfg ab onExit a rest env k Pre F base dq bs off}
    (hPull : Pre = (ptsTo base dq bs ∗ F)) (hAddr : (envGet env a).as64 = base + BitVec.ofNat 64 off) (hBound : off + 4 ≤ bs.length)
    (hCont : Pre ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit rest (.int .w32 (word32OfBytesLE bs off) :: env) k) :
    Pre ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit (.load .w32 a :: rest) env k :=
  wpOps_load_slice_u32_pulled_erased (A := vpkArch P ext cfg onExit) hPull hAddr hBound hCont
private theorem vpk_load_u128 {P ext cfg ab onExit a rest env k Pre F base dq bs off}
    (hPull : Pre = (ptsTo base dq bs ∗ F)) (hAddr : (envGet env a).as64 = base + BitVec.ofNat 64 off) (hBound : off + 16 ≤ bs.length)
    (hCont : Pre ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit rest (.v128 (word128OfBytesLE bs off) :: env) k) :
    Pre ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit (.load .w128 a :: rest) env k :=
  wpOps_load_slice_u128_pulled_erased (A := vpkArch P ext cfg onExit) hPull hAddr hBound hCont

/-! ## 4. NEON Deserialization (B5/B7/B9) & Serialization (B11/B13/B15) Loops -/

local macro "simd_step" e:term : tactic => `(tactic| (
  apply wpOps_isaRaw_arm64_simd_eval1
  case hGe => decide
  case hNe => decide
  case hTab => rfl
  case hIns => rfl
  case hEv => exact $e))
private theorem word64OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (readSlice bs off 8) 0 = word64OfBytesLE bs off :=
  word64OfBytesLE_congr fun j hj => by simp [readSlice, List.getD_eq_getElem?_getD, hj]
private theorem word32OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE (readSlice bs off 4) 0 = word32OfBytesLE bs off := by
  unfold word32OfBytesLE; have h : ∀ j < 4, (readSlice bs off 4).getD j 0#8 = bs.getD (off + j) 0#8 := fun j hj => by
    simp [readSlice, List.getD_eq_getElem?_getD, hj]
  simp only [Nat.zero_add, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), Nat.add_zero]
private theorem deser_uninit_split (p : BitVec 64) {c : Nat} (hc : c < 16) :
    ptsToUninit (p + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) =
      (ptsToUninit (p + BitVec.ofNat 64 (32 * c)) 16 ∗ ptsToUninit (p + BitVec.ofNat 64 (32 * c) + 16#64) 16 ∗
       ptsToUninit (p + BitVec.ofNat 64 (32 * (c + 1))) (512 - 32 * (c + 1))) := by
  rw [show 512 - 32 * c = 32 + (512 - 32 * (c + 1)) by omega, ptsToUninit_add (by omega),
      show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide), bv64_ofNat_step p 32 c, sepConj_assoc]
local macro "step_deser_neon12" : tactic => `(tactic| (
  simd_step (rawEval_tbl16b _ _); simd_step (rawEval_tbl16b _ _); simd_step (rawEval_ushl8h _ _); simd_step (rawEval_ushl8h _ _)
  prog_isa_raw; prog_isa_raw; simd_step (rawEval_cmhs8h _ _); simd_step (rawEval_cmhs8h _ _)
  prog_isa_raw; prog_isa_raw; simd_step (rawEval_add8h _ _); simd_step (rawEval_add8h _ _)))
private theorem deserModQ_bic_eq (w64 : BitVec 64) (w32 : BitVec 32) :
    let v := simdUshl8h (simdTbl16b (Arm64.setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)) cst3bc0Vec) vpkMask &&& bic8hMask true 0xf0#8
    simdAdd8h (simdCmhs8h v vpkQVec &&& bic8hMask true 0x0d#8) v = deserModQHalfVec w64 w32 := by
  dsimp only; rw [bic8hMask_f0, bic8hMask_0d]; rfl
private theorem bv64_deser_neg_addr (a : BitVec 64) (c baseOff addK d : Nat) (h : 16 + addK = baseOff + 384) :
    (a + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64)) + BitVec.ofNat 64 (addK + d) =
      a + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 (24 * c + d) := by
  rw [BitVec.ofNat_add, bv64_shift_sub_off, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-384#64), ← BitVec.add_assoc,
    ← BitVec.ofNat_add, h, BitVec.ofNat_add, BitVec.add_assoc, show (384#64 : BitVec 64) + -384#64 = 0#64 from rfl, BitVec.add_zero]
private theorem bv64_sub16_step (a : BitVec 64) (off : Nat) (x d : BitVec 64) (hd : 16#64 + d = 0#64) :
    a + BitVec.ofNat 64 (off + 16) + x + d = a + BitVec.ofNat 64 off + x := by
  rw [BitVec.ofNat_add, BitVec.add_assoc (a + _), BitVec.add_comm x, ← BitVec.add_assoc, BitVec.add_assoc a, BitVec.add_assoc (BitVec.ofNat 64 off), hd, BitVec.add_zero]
private theorem bv64_neg24_ne_zero {c : Nat} (hc : c < 15) : (BitVec.ofNat 64 (24 * (c + 1)) - 384#64 == 0#64) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have := congrArg (fun x => (x + 384#64).toNat) h; simp [BitVec.sub_add_cancel, BitVec.toNat_ofNat] at this; omega

private theorem vpk_deser_b5_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} (p0 p1 p5 : BitVec 64) (ek0 : List (BitVec 8)) (hek0 : ek0.length = 384) :
    let ctx := vpkBlkCtx onExit pl ab post
    (ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsToUninit (ab 0 + 2736#64) 512 ∗
     ((ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0)) -∗
       ctx.wpBlk 6 [.int .w64 p0, .int .w64 p1, .int .w64 p5, .v128 cst3bc0Vec])) ⊢
    ctx.wpBlk 5 [.int .w64 p0, .int .w64 p1, .int .w64 (ab 0 + 2736#64), .int .w64 0#64,
      .int .w64 (ab 0 + 16#64), .int .w64 p5, .v128 vpkMask, .v128 vpkQVec, .v128 cst3bc0Vec] := by
  intro ctx
  have hloop : ∀ n c, c + n = 16 → c < 16 →
      (ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 2736#64) .full ((polyModQBytes ek0).take (32 * c)) ∗
       ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) ∗
       ((ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0)) -∗
         ctx.wpBlk 6 [.int .w64 p0, .int .w64 p1, .int .w64 p5, .v128 cst3bc0Vec])) ⊢
      ctx.wpBlk 5 [.int .w64 p0, .int .w64 p1, .int .w64 (ab 0 + 2736#64), .int .w64 (BitVec.ofNat 64 (32 * c)),
        .int .w64 (ab 0 + 16#64 + BitVec.ofNat 64 (24 * c)), .int .w64 p5, .v128 vpkMask, .v128 vpkQVec, .v128 cst3bc0Vec] := by
    intro n; induction n with
    | zero => intros; omega
    | succ k ih =>
        intro c hc hc16
        have hch := deserModQ_chunk_eq_polyVec128 ek0 c hc16 hek0; dsimp only at hch
        rw [word64OfBytesLE_readSlice, word32OfBytesLE_readSlice, word64OfBytesLE_readSlice, word32OfBytesLE_readSlice] at hch
        rw [deser_uninit_split (ab 0 + 2736#64) hc16]; prog_enter
        refine vpk_load_u64 (base := ab 0 + 16#64) (bs := ek0) (off := 24 * c) rfl rfl (by omega) ?_; repeat (first | prog_pure | prog_isa_raw)
        refine vpk_load_u64 (base := ab 0 + 16#64) (bs := ek0) (off := 24 * c + 12) rfl (by change _ + 12#64 = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]) (by omega) ?_; repeat (first | prog_pure | prog_isa_raw)
        refine vpk_load_u32 (base := ab 0 + 16#64) (bs := ek0) (off := 24 * c + 8) rfl (by change _ + 8#64 = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]) (by omega) ?_; simd_step (rawEval_ins_s2 _ _)
        refine vpk_load_u32 (base := ab 0 + 16#64) (bs := ek0) (off := 24 * c + 20) rfl (by change _ + 20#64 = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]) (by omega) ?_
        simd_step (rawEval_ins_s2 _ _); prog_pure_n 20; step_deser_neon12; prog_steps_block
        dsimp only [Val.encodeLE]; rw [deserModQ_bic_eq, deserModQ_bic_eq, hch.1, hch.2]
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (polyModQ_merge_chunk (ab 0 + 2736#64) ek0 hc16)) ?_)
        rw [bv64_ofNat_add 32 c]; rcases k with _ | k'
        · obtain rfl : c = 15 := by omega
          simp only [show (BitVec.ofNat 64 (32 * (15 + 1)) == 512#64) = true from rfl, ↓reduceIte, show 32 * (15 + 1) = 512 from rfl,
            show List.take 512 (polyModQBytes ek0) = polyModQBytes ek0 from List.take_of_length_le (by rw [polyModQBytes_length]), show 512 - 512 = 0 from rfl, AtomSep.ptsToUninit_zero]
          exact Entails.trans (by sep_perm) (AtomSep.sepImp_elim (Q := ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0)) Entails.rfl)
        · have hne : (BitVec.ofNat 64 (32 * (c + 1)) == 512#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; intro h512; have := congrArg BitVec.toNat h512; simp [BitVec.toNat_ofNat] at this; omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; rw [bv64_ofNat_step (ab 0 + 16#64) 24 c]
          exact Entails.trans (by sep_perm) (ih (c + 1) (by omega) (by omega))
  exact Entails.trans (by sep_perm) (by
    simpa [show ab 0 + 16#64 + BitVec.ofNat 64 (24 * 0) = ab 0 + 16#64 by simp,
           show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl] using hloop 16 0 rfl (by decide))

local macro "step_deser_neg_body" ab:ident "," baseOff:term "," addK:term "," ek:ident "," hek:ident "," ih:ident "," c:ident "," hc16:ident : tactic => `(tactic| (
  have hch := deserModQ_chunk_eq_polyVec128 $ek $c $hc16 $hek; dsimp only at hch
  rw [word64OfBytesLE_readSlice, word32OfBytesLE_readSlice, word64OfBytesLE_readSlice, word32OfBytesLE_readSlice] at hch
  rw [deser_uninit_split ($ab 0 + 2736#64) $hc16]; prog_enter; prog_pure_n 20
  refine vpk_load_u64 (base := $ab 0 + BitVec.ofNat 64 $baseOff) (bs := $ek) (off := 24 * $c) rfl (by exact bv64_deser_neg_addr ($ab 0) $c $baseOff $addK 0 rfl) (by omega) ?_; prog_isa_raw
  refine vpk_load_u64 (base := $ab 0 + BitVec.ofNat 64 $baseOff) (bs := $ek) (off := 24 * $c + 12) rfl (by exact bv64_deser_neg_addr ($ab 0) $c $baseOff $addK 12 rfl) (by omega) ?_; prog_isa_raw; prog_pure_n 10
  refine vpk_load_u32 (base := $ab 0 + BitVec.ofNat 64 $baseOff) (bs := $ek) (off := 24 * $c + 8) rfl (by exact bv64_deser_neg_addr ($ab 0) $c $baseOff $addK 8 rfl) (by omega) ?_; simd_step (rawEval_ins_s2 _ _)
  refine vpk_load_u32 (base := $ab 0 + BitVec.ofNat 64 $baseOff) (bs := $ek) (off := 24 * $c + 20) rfl (by exact bv64_deser_neg_addr ($ab 0) $c $baseOff $addK 20 rfl) (by omega) ?_
  simd_step (rawEval_ins_s2 _ _); step_deser_neon12; prog_pure_n 5
  rw [bv64_sub16_step ($ab 0) 2736 (BitVec.ofNat 64 (32 * $c)) _ rfl]; prog_steps_block
  dsimp only [Val.encodeLE]; rw [deserModQ_bic_eq, deserModQ_bic_eq, hch.1, hch.2]
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (polyModQ_merge_chunk ($ab 0 + 2736#64) $ek $hc16)) ?_)
  rw [bv64_neg_step 24 $c 384#64]
  by_cases hc15 : $c = 15
  · subst hc15
    simp only [show (BitVec.ofNat 64 (24 * (15 + 1)) - 384#64 == 0#64) = true from rfl, ↓reduceIte, show 32 * (15 + 1) = 512 from rfl,
      show List.take 512 (polyModQBytes $ek) = polyModQBytes $ek from List.take_of_length_le (by rw [polyModQBytes_length]), show 512 - 512 = 0 from rfl, AtomSep.ptsToUninit_zero]
    exact Entails.trans (by sep_perm) (AtomSep.sepImp_elim (Q := ptsTo ($ab 0 + BitVec.ofNat 64 $baseOff) .full $ek ∗ ptsTo ($ab 0 + 2736#64) .full (polyModQBytes $ek)) Entails.rfl)
  · simp only [bv64_neg24_ne_zero (by omega : $c < 15), Bool.false_eq_true, ↓reduceIte]
    rw [bv64_ofNat_step ($ab 0 + 2752#64) 32 $c]; exact Entails.trans (by sep_perm) ($ih ($c + 1) (by omega) (by omega))))

local macro "prove_deser_neg" ctx:ident "," ab:ident "," blk:term "," nextBlk:term "," nextArgs:term "," baseOff:term "," addK:term "," ek:ident "," hek:ident "," mkArgs:term : tactic => `(tactic| (
  have hloop : ∀ n c, c + n = 16 → c < 16 →
      (ptsTo ($ab 0 + BitVec.ofNat 64 $baseOff) .full $ek ∗ ptsTo ($ab 0 + 2736#64) .full ((polyModQBytes $ek).take (32 * c)) ∗
       ptsToUninit ($ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) ∗
       ((ptsTo ($ab 0 + BitVec.ofNat 64 $baseOff) .full $ek ∗ ptsTo ($ab 0 + 2736#64) .full (polyModQBytes $ek)) -∗ ($ctx).wpBlk $nextBlk $nextArgs)) ⊢
      ($ctx).wpBlk $blk ($mkArgs c) := by
    intro n; induction n with | zero => intros; omega | succ _ ih => intro c hc hc16; step_deser_neg_body $ab, $baseOff, $addK, $ek, $hek, ih, c, hc16
  exact Entails.trans (by sep_perm) (by
    simpa [show $ab 0 + 2752#64 + BitVec.ofNat 64 (32 * 0) = $ab 0 + 2752#64 by simp,
           show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl] using hloop 16 0 rfl (by decide))))

private theorem vpk_deser_b7_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} (p0 p1 p4 : BitVec 64) (ek1 : List (BitVec 8)) (hek1 : ek1.length = 384) :
    let ctx := vpkBlkCtx onExit pl ab post
    (ptsTo (ab 0 + 400#64) .full ek1 ∗ ptsToUninit (ab 0 + 2736#64) 512 ∗
     ((ptsTo (ab 0 + 400#64) .full ek1 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek1)) -∗ ctx.wpBlk 8 [.int .w64 p0, .int .w64 p1, .int .w64 p4])) ⊢
    ctx.wpBlk 7 [.int .w64 p0, .int .w64 p1, .int .w64 (ab 0 + 2752#64), .int .w64 (0#64 - 384#64), .int .w64 p4, .v128 vpkMask, .v128 vpkQVec, .v128 cst3bc0Vec, .int .w64 (ab 0 + 16#64)] := by
  intro ctx; prove_deser_neg ctx, ab, 7, 8, [.int .w64 p0, .int .w64 p1, .int .w64 p4], 400, 768, ek1, hek1,
    (fun c => [.int .w64 p0, .int .w64 p1, .int .w64 (ab 0 + 2752#64 + BitVec.ofNat 64 (32 * c)), .int .w64 (BitVec.ofNat 64 (24 * c) - 384#64), .int .w64 p4, .v128 vpkMask, .v128 vpkQVec, .v128 cst3bc0Vec, .int .w64 (ab 0 + 16#64)])

private theorem vpk_deser_b9_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} (p0 : BitVec 64) (ek2 : List (BitVec 8)) (hek2 : ek2.length = 384) :
    let ctx := vpkBlkCtx onExit pl ab post
    (ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsToUninit (ab 0 + 2736#64) 512 ∗
     ((ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek2)) -∗ ctx.wpBlk 10 [.int .w64 p0])) ⊢
    ctx.wpBlk 9 [.int .w64 p0, .int .w64 (ab 0 + 2752#64), .int .w64 (0#64 - 384#64), .v128 vpkMask, .v128 vpkQVec, .v128 cst3bc0Vec, .int .w64 (ab 0 + 16#64)] := by
  intro ctx; prove_deser_neg ctx, ab, 9, 10, [.int .w64 p0], 784, 1152, ek2, hek2,
    (fun c => [.int .w64 p0, .int .w64 (ab 0 + 2752#64 + BitVec.ofNat 64 (32 * c)), .int .w64 (BitVec.ofNat 64 (24 * c) - 384#64), .v128 vpkMask, .v128 vpkQVec, .v128 cst3bc0Vec, .int .w64 (ab 0 + 16#64)])

private theorem word128OfBytesLE_eq_of_take16 {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hb : off + 16 ≤ bs.length) (h : (bs.drop off).take 16 = leBytes128 v) : word128OfBytesLE bs off = v := by
  simpa [word128OfBytesLE_leBytes128] using congrArg (fun l => word128OfBytesLE l 0) ((AtomSep.Pure.leBytes128_word128OfBytesLE hb).trans h)
private theorem word128OfBytesLE_polyModQ (ek : List (BitVec 8)) {c : Nat} (hc : c < 16) :
    word128OfBytesLE (polyModQBytes ek) (32 * c) = PolyVec128 (reducePoly16ModQ ek) ⟨2 * c, by omega⟩ ∧
    word128OfBytesLE (polyModQBytes ek) (32 * c + 16) = PolyVec128 (reducePoly16ModQ ek) ⟨2 * c + 1, by omega⟩ := by
  have hchk := polyModQBytes_take_chunk ek hc; dsimp only [polyChunk32] at hchk; simp only [hc, ↓reduceDIte] at hchk
  have h16 : (leBytes128 (PolyVec128 (reducePoly16ModQ ek) ⟨2 * c, by omega⟩)).length = 16 := leBytes128_length _
  refine ⟨word128OfBytesLE_eq_of_take16 (by rw [polyModQBytes_length]; omega) ?_, word128OfBytesLE_eq_of_take16 (by rw [polyModQBytes_length]; omega) ?_⟩
  · simpa [List.take_take, List.take_append_of_le_length (le_of_eq h16.symm), List.take_of_length_le (le_of_eq h16)] using congrArg (List.take 16) hchk
  · have := congrArg (List.drop 16) hchk
    rwa [List.drop_append_of_le_length (le_of_eq h16.symm), List.drop_of_length_le (le_of_eq h16), List.nil_append, List.drop_take, List.drop_drop] at this
private theorem ser_uninit_split (p : BitVec 64) {c : Nat} (hc : c < 16) :
    ptsToUninit (p + BitVec.ofNat 64 (24 * c)) (384 - 24 * c) =
      (uninitChunks (p + BitVec.ofNat 64 (24 * c)) 0 [4, 2, 4, 2, 4, 2, 4, 2] ∗ ptsToUninit (p + BitVec.ofNat 64 (24 * (c + 1))) (384 - 24 * (c + 1))) := by
  rw [show 384 - 24 * c = 24 + (384 - 24 * (c + 1)) by omega, ptsToUninit_add (by omega), bv64_ofNat_step p 24 c]
  have h24 := ptsToUninit_chunks_eq (p + BitVec.ofNat 64 (24 * c)) 0 24 [4, 2, 4, 2, 4, 2, 4, 2] (by decide) rfl (by decide)
  rw [BitVec.add_zero] at h24; rw [h24]
private theorem ser_merge_chunk (p : BitVec 64) (ek : List (BitVec 8)) (hek : ek.length = 384) {c : Nat} (hc : c < 16) :
    let m0 := ser12VecPipe (PolyVec128 (reducePoly16ModQ ek) ⟨2 * c, by omega⟩)
    let m0Hi := simdExt16b m0 m0 8
    let m1 := ser12VecPipe (PolyVec128 (reducePoly16ModQ ek) ⟨2 * c + 1, by omega⟩)
    let m1Hi := simdExt16b m1 m1 8
    let dst := p + BitVec.ofNat 64 (24 * c)
    (ptsTo p .full ((serPoly ek).take (24 * c)) ∗
     ptsTo dst .full (leBytes32 (m0.truncate 32)) ∗ ptsTo (dst + 4#64) .full (leBytes16 (lane16 m0 2)) ∗
     ptsTo (dst + 6#64) .full (leBytes32 (m0Hi.truncate 32)) ∗ ptsTo (dst + 10#64) .full (leBytes16 (lane16 m0Hi 2)) ∗
     ptsTo (dst + 12#64) .full (leBytes32 (m1.truncate 32)) ∗ ptsTo (dst + 16#64) .full (leBytes16 (lane16 m1 2)) ∗
     ptsTo (dst + 18#64) .full (leBytes32 (m1Hi.truncate 32)) ∗ ptsTo (dst + 22#64) .full (leBytes16 (lane16 m1Hi 2))) ⊢
    ptsTo p .full ((serPoly ek).take (24 * (c + 1))) := by
  intro m0 m0Hi m1 m1Hi dst
  have hser := ser12StoreBytes_eq_slice ek c hc hek; dsimp only at hser
  have hlen384 : (serPoly ek).length = 384 := by simp [serPoly, byteEncode_length]
  let chunks := [leBytes32 (m0.truncate 32), leBytes16 (lane16 m0 2), leBytes32 (m0Hi.truncate 32), leBytes16 (lane16 m0Hi 2),
    leBytes32 (m1.truncate 32), leBytes16 (lane16 m1 2), leBytes32 (m1Hi.truncate 32), leBytes16 (lane16 m1Hi 2)]
  have hfl : chunks.flatten = readSlice (serPoly ek) (24 * c) 24 := by
    simp only [chunks, List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc]; exact hser
  have hchk := ptsTo_eq_chunks dst .full 0 chunks (by simp [chunks]) (by rw [hfl]; simp [readSlice, hlen384])
  rw [hfl, BitVec.add_zero] at hchk; dsimp only [chunks, ptsToChunks] at hchk; simp only [BitVec.add_zero, leBytes32_length, leBytes16_length] at hchk
  have hstep : (serPoly ek).take (24 * (c + 1)) = (serPoly ek).take (24 * c) ++ readSlice (serPoly ek) (24 * c) 24 := by
    rw [show 24 * (c + 1) = 24 * c + 24 by omega, List.take_add]; rfl
  rw [hstep, ptsTo_append (by rw [List.length_take_of_le (by omega)]; simp [readSlice, hlen384]; omega),
      List.length_take_of_le (by omega), show p + BitVec.ofNat 64 (24 * c) = dst from rfl, hchk]; sep_perm
private theorem trunc16_zext128 (x : BitVec 16) : (x.zeroExtend 128).truncate 16 = x := by bv_solve

local macro "step_ser_loop_body" ab:ident "," polyOff:term "," ek:ident "," hek:ident "," ih:ident "," c:ident "," hc16:ident : tactic => `(tactic| (
  have hv := word128OfBytesLE_polyModQ $ek $hc16
  rw [ser_uninit_split ($ab 0 + 4304#64) $hc16]; dsimp only [uninitChunks]; simp only [BitVec.add_zero, Nat.zero_add, Nat.reduceAdd]
  prog_enter; prog_pure_n 4
  refine vpk_load_u128 (base := $ab 0 + BitVec.ofNat 64 $polyOff) (bs := polyModQBytes $ek) (off := 32 * $c)
    rfl (by exact bv64_sub16_step ($ab 0) $polyOff (BitVec.ofNat 64 (32 * $c)) _ rfl) (by rw [polyModQBytes_length]; omega) ?_
  prog_pure_n 4
  refine vpk_load_u128 (base := $ab 0 + BitVec.ofNat 64 $polyOff) (bs := polyModQBytes $ek) (off := 32 * $c + 16)
    rfl (by change _ + 16#64 = _; rw [bv64_sub16_step ($ab 0) $polyOff (BitVec.ofNat 64 (32 * $c)) _ rfl, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by rw [polyModQBytes_length]; omega) ?_
  prog_pure_n 20
  simd_step (rawEval_cmlt0_8h _); simd_step (rawEval_cmlt0_8h _); prog_isa_raw; prog_isa_raw
  simd_step (rawEval_add8h _ _); simd_step (rawEval_add8h _ _)
  simd_step (rawEval_trn1_8h _ _); simd_step (rawEval_trn2_8h _ _); simd_step (rawEval_trn1_8h _ _); simd_step (rawEval_trn2_8h _ _)
  simd_step (rawEval_sli4s_12 _ _); simd_step (rawEval_sli4s_12 _ _)
  simd_step (rawEval_trn1_4s _ _); simd_step (rawEval_trn2_4s _ _); simd_step (rawEval_trn1_4s _ _); simd_step (rawEval_trn2_4s _ _)
  simd_step (rawEval_sli2d_24 _ _); simd_step (rawEval_sli2d_24 _ _)
  simd_step (rawEval_ext16b_8 _ _); simd_step (rawEval_dupScalar_h2 _); prog_isa_raw; prog_store
  simd_step (rawEval_ext16b_8 _ _); simd_step (rawEval_dupScalar_h2 _); prog_pure_n 4; prog_isa_raw; prog_store
  simd_step (rawEval_dupScalar_h2 _); prog_pure_n 4; prog_isa_raw; prog_store
  simd_step (rawEval_dupScalar_h2 _); prog_steps_block
  dsimp only [Val.encodeLE]; rw [hv.1, hv.2, trunc16_zext128, trunc16_zext128, trunc16_zext128, trunc16_zext128]
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (ser_merge_chunk ($ab 0 + 4304#64) $ek $hek $hc16)) ?_)
  rw [bv64_ofNat_add 24 $c]
  by_cases hc15 : $c = 15
  · subst hc15
    simp only [show (BitVec.ofNat 64 (24 * (15 + 1)) == 384#64) = true from rfl, ↓reduceIte, show 24 * (15 + 1) = 384 from rfl,
      show List.take 384 (serPoly $ek) = serPoly $ek from List.take_of_length_le (by rw [serPoly_length]), show 384 - 384 = 0 from rfl, AtomSep.ptsToUninit_zero]
    exact Entails.trans (by sep_perm) (AtomSep.sepImp_elim (Q := ptsTo ($ab 0 + BitVec.ofNat 64 $polyOff) .full (polyModQBytes $ek) ∗ ptsTo ($ab 0 + 4304#64) .full (serPoly $ek)) Entails.rfl)
  · have hne : (BitVec.ofNat 64 (24 * ($c + 1)) == 384#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h384; have := congrArg BitVec.toNat h384; simp [BitVec.toNat_ofNat] at this; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]; rw [bv64_ofNat_step ($ab 0 + BitVec.ofNat 64 ($polyOff + 16)) 32 $c]
    exact Entails.trans (by sep_perm) ($ih ($c + 1) (by omega) (by omega))))

local macro "prove_ser_loop" ctx:ident "," ab:ident "," blk:term "," nextBlk:term "," nextArgs:term "," polyOff:term "," ek:ident "," hek:ident "," mkArgs:term : tactic => `(tactic| (
  have hloop : ∀ n c, c + n = 16 → c < 16 →
      (ptsTo ($ab 0 + BitVec.ofNat 64 $polyOff) .full (polyModQBytes $ek) ∗ ptsTo ($ab 0 + 4304#64) .full ((serPoly $ek).take (24 * c)) ∗
       ptsToUninit ($ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) (384 - 24 * c) ∗
       ((ptsTo ($ab 0 + BitVec.ofNat 64 $polyOff) .full (polyModQBytes $ek) ∗ ptsTo ($ab 0 + 4304#64) .full (serPoly $ek)) -∗ ($ctx).wpBlk $nextBlk $nextArgs)) ⊢
      ($ctx).wpBlk $blk ($mkArgs c) := by
    intro n; induction n with | zero => intros; omega | succ _ ih => intro c hc hc16; step_ser_loop_body $ab, $polyOff, $ek, $hek, ih, c, hc16
  exact Entails.trans (by sep_perm) (by
    simpa [show $ab 0 + BitVec.ofNat 64 ($polyOff + 16) + BitVec.ofNat 64 (32 * 0) = $ab 0 + BitVec.ofNat 64 ($polyOff + 16) by simp,
           show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl] using hloop 16 0 rfl (by decide))))

private theorem vpk_ser_b11_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} (p0 p1 : BitVec 64) (ek0 : List (BitVec 8)) (hek0 : ek0.length = 384) :
    let ctx := vpkBlkCtx onExit pl ab post
    (ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsToUninit (ab 0 + 4304#64) 384 ∗
     ((ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsTo (ab 0 + 4304#64) .full (serPoly ek0)) -∗ ctx.wpBlk 12 [.int .w64 p0, .int .w64 p1])) ⊢
    ctx.wpBlk 11 [.int .w64 p0, .int .w64 p1, .int .w64 0#64, .int .w64 (ab 0 + 1216#64), .v128 vpkQVec, .int .w64 (ab 0 + 4304#64)] := by
  intro ctx; prove_ser_loop ctx, ab, 11, 12, [.int .w64 p0, .int .w64 p1], 1200, ek0, hek0,
    (fun c => [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 (24 * c)), .int .w64 (ab 0 + 1216#64 + BitVec.ofNat 64 (32 * c)), .v128 vpkQVec, .int .w64 (ab 0 + 4304#64)])

private theorem vpk_ser_b13_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} (p0 p1 : BitVec 64) (ek1 : List (BitVec 8)) (hek1 : ek1.length = 384) :
    let ctx := vpkBlkCtx onExit pl ab post
    (ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗ ptsToUninit (ab 0 + 4304#64) 384 ∗
     ((ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗ ptsTo (ab 0 + 4304#64) .full (serPoly ek1)) -∗ ctx.wpBlk 14 [.int .w64 p0, .int .w64 p1])) ⊢
    ctx.wpBlk 13 [.int .w64 p0, .int .w64 p1, .int .w64 0#64, .int .w64 (ab 0 + 1728#64), .int .w64 (ab 0 + 4304#64), .v128 vpkQVec] := by
  intro ctx; prove_ser_loop ctx, ab, 13, 14, [.int .w64 p0, .int .w64 p1], 1712, ek1, hek1,
    (fun c => [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 (24 * c)), .int .w64 (ab 0 + 1728#64 + BitVec.ofNat 64 (32 * c)), .int .w64 (ab 0 + 4304#64), .v128 vpkQVec])

private theorem vpk_ser_b15_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} (p0 : BitVec 64) (ek2 : List (BitVec 8)) (hek2 : ek2.length = 384) :
    let ctx := vpkBlkCtx onExit pl ab post
    (ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗ ptsToUninit (ab 0 + 4304#64) 384 ∗
     ((ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗ ptsTo (ab 0 + 4304#64) .full (serPoly ek2)) -∗ ctx.wpBlk 16 [.int .w64 p0])) ⊢
    ctx.wpBlk 15 [.int .w64 p0, .int .w64 0#64, .int .w64 (ab 0 + 2240#64), .int .w64 (ab 0 + 4304#64), .v128 vpkQVec] := by
  intro ctx; prove_ser_loop ctx, ab, 15, 16, [.int .w64 p0], 2224, ek2, hek2,
    (fun c => [.int .w64 p0, .int .w64 (BitVec.ofNat 64 (24 * c)), .int .w64 (ab 0 + 2240#64 + BitVec.ofNat 64 (32 * c)), .int .w64 (ab 0 + 4304#64), .v128 vpkQVec])

/-! ## 5. External Call Helpers & Full CFG Phases (B0–B19) -/

private def opsAbsorbsBupd : List Op → Bool
  | .pure (.bin bop _) _ :: rest => !bop.isDiv && opsAbsorbsBupd rest
  | .pure _ _ :: rest => opsAbsorbsBupd rest
  | .load _ _ :: _ | .store _ _ _ :: _ => true
  | _ => false
private theorem wpOps_bupd_of_absorbs {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab onExit k} :
    ∀ ops env, opsAbsorbsBupd ops = true →
      (|==> wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit ops env k) ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit ops env k
  | [], _, h => by cases h
  | op :: rest, env, h => by
      cases op with
      | pure pop args =>
          dsimp only [wpOps, ProofLib.V4.wpOp]; cases pop with
          | bin bop _ => simp only [opsAbsorbsBupd, Bool.and_eq_true, Bool.not_eq_true'] at h; simp only [h.1, Bool.false_eq_true, ↓reduceIte]; exact wpOps_bupd_of_absorbs rest _ h.2
          | _ => exact wpOps_bupd_of_absorbs rest _ h
      | load w a => exact (instElimBupdWpOpsLoad (vpkArch P ext cfg onExit) ext cfg ab onExit w a rest env k).elim_bupd
      | store w a v => exact (instElimBupdWpOpsStore (vpkArch P ext cfg onExit) ext cfg ab onExit w a v rest env k).elim_bupd
      | _ => cases h
private theorem wpBlk_bupd_elim {P : MidProg} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {blkId : BlockId} {args : List Val}
    (hOk : (mlkemV5ValidatePk_l2.blocks[blkId]?.map (fun b => opsAbsorbsBupd b.ops)) = some true) {Pre : SepProp}
    (h : Pre ⊢ wpBlockTerm (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } mlkemV5ValidatePk_l2 ab post post (fun o _ => onExit o) blkId args) :
    (|==> Pre) ⊢ wpBlockTerm (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } mlkemV5ValidatePk_l2 ab post post (fun o _ => onExit o) blkId args := by
  cases hBlk : mlkemV5ValidatePk_l2.blocks[blkId]? with
  | none => rw [hBlk] at hOk; cases hOk
  | some blk =>
      rw [hBlk] at hOk; simp only [Option.map_some, Option.some.injEq] at hOk
      let A := vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)
      refine Entails.trans (bupd_mono h) (Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A .erased (vpkExt pl) { tlsBase := 0#64 } mlkemV5ValidatePk_l2 ab post post (fun o _ => onExit o) blkId args))
      unfold ProofLib.V4.wpBlockStep; rw [hBlk]; dsimp only; rw [A.emitLeak_erased]; change _ ⊢ emp ∗ _; rw [AtomSep.emp_sepConj]
      refine Entails.trans (bupd_mono ?_) (wpOps_bupd_of_absorbs blk.ops args.reverse hOk)
      have he := ProofLib.V4.wpBlockTerm_elim A .erased (vpkExt pl) { tlsBase := 0#64 } mlkemV5ValidatePk_l2 ab post post (fun o _ => onExit o) blkId args
      unfold ProofLib.V4.wpBlockStep at he; rw [hBlk] at he; dsimp only at he; rw [A.emitLeak_erased] at he; change _ ⊢ emp ∗ _ at he; rwa [AtomSep.emp_sepConj] at he
private theorem vpk_blk_absorbs (id : BlockId) (hid : id ∈ ([4, 5, 7, 9, 11, 13, 15] : List BlockId)) :
    mlkemV5ValidatePk_l2.blocks[id]?.map (fun b => opsAbsorbsBupd b.ops) = some true := by
  have hall : ([4, 5, 7, 9, 11, 13, 15] : List BlockId).all (fun i => mlkemV5ValidatePk_l2.blocks[i]?.map (fun b => opsAbsorbsBupd b.ops) == some true) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall id hid)
private theorem ptsTo_keccak_desc (p dataPtr : BitVec 64) (len : Nat) :
    (ptsTo p .full (leBytes64 dataPtr) ∗ ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 len)) ∗
     ptsTo (p + 16#64) .full (leBytes64 dataPtr) ∗ ptsTo (p + 24#64) .full (leBytes64 (BitVec.ofNat 64 len))) =
    ptsTo p .full (keccakSlicePairBytes dataPtr len dataPtr len) := by
  unfold keccakSlicePairBytes; rw [ptsTo_append (by simp [leBytes64_length]), ptsTo_append (by simp [leBytes64_length]), ptsTo_append (by simp [leBytes64_length])]
  simp only [List.length_append, leBytes64_length, AtomSep.sepConj_assoc]

private theorem vpk_call_memcpy {P : MidProg} {onExit : ProcessOutcome → Prop} {pl ab argVars rest env k Pre F dst src n dq bs}
    (hNone : P.fns symMemcpy = none) (hArgs : envGetList env argVars = ([dst, src, n] : List (BitVec 64)).map (Val.int .w64))
    (hLen : bs.length = n.toNat) (hdst : dst.toNat + n.toNat ≤ 2 ^ 64) (hsrc : src.toNat + n.toNat ≤ 2 ^ 64)
    (hPre : Pre ⊢ |==> (ptsToUninit dst n.toNat ∗ ptsTo src dq bs ∗ F))
    (hCont : ∀ r0, (ptsTo dst .full bs ∗ ptsTo src dq bs ∗ F) ⊢ wpOps (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call symMemcpy 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr1_bupd (P := P) (ext := vpkExt pl) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
    (sym := symMemcpy) (cc := 1) (nArgs := 3) (preFn := memcpyPre (dq, bs)) (postFn := memcpyPost (dq, bs)) (xs := [dst, src, n]) (F := F)
    hNone (by simp [vpkExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, symMemcpy, symKeccak, symMemset, symBcmp]; exact Or.inl ⟨dq, bs, rfl⟩)
    hArgs rfl (Entails.trans hPre (bupd_mono (by dsimp only [memcpyPre]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hLen, hdst, hsrc⟩ Entails.rfl)))))
    (fun r0 => by dsimp only [memcpyPost]; exact Entails.trans (Q := ⌜r0 = dst⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun _ => hCont r0))
private theorem vpk_call_memset {P : MidProg} {onExit : ProcessOutcome → Prop} {pl ab argVars rest env k Pre F dst c n}
    (hNone : P.fns symMemset = none) (hArgs : envGetList env argVars = ([dst, c, n] : List (BitVec 64)).map (Val.int .w64))
    (hdst : dst.toNat + n.toNat ≤ 2 ^ 64) (hPre : Pre ⊢ |==> (ptsToUninit dst n.toNat ∗ F))
    (hCont : ∀ r0, (ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ F) ⊢ wpOps (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call symMemset 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr1_bupd (P := P) (ext := vpkExt pl) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
    (sym := symMemset) (cc := 1) (nArgs := 3) (preFn := memsetPre) (postFn := memsetPost) (xs := [dst, c, n]) (F := F)
    hNone (by simp [vpkExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, symMemcpy, symKeccak, symMemset, symBcmp])
    hArgs rfl (Entails.trans hPre (bupd_mono (by dsimp only [memsetPre]; exact sepConj_mono_left _ (pure_sepConj_intro_left hdst Entails.rfl))))
    (fun r0 => by dsimp only [memsetPost]; exact Entails.trans (Q := ⌜r0 = dst⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun _ => hCont r0))
private theorem vpk_call_keccak {P : MidProg} {onExit : ProcessOutcome → Prop} {pl ab argVars rest env k Pre F desc out1 out2 dataPtr dqD dqM msg}
    (hNone : P.fns symKeccak = none) (hArgs : envGetList env argVars = ([desc, out1, out2] : List (BitVec 64)).map (Val.int .w64))
    (hLt : msg.length < 2 ^ 32) (hBnd : dataPtr.toNat + msg.length ≤ 2 ^ 64)
    (hPre : Pre ⊢ |==> (ptsTo desc dqD (keccakSlicePairBytes dataPtr msg.length dataPtr msg.length) ∗ ptsTo dataPtr dqM msg ∗ ptsToUninit out1 32 ∗ ptsToUninit out2 32 ∗ F))
    (hCont : ∀ r0, (ptsTo desc dqD (keccakSlicePairBytes dataPtr msg.length dataPtr msg.length) ∗ ptsTo dataPtr dqM msg ∗ ptsTo out1 .full (sha3_256List msg) ∗ ptsTo out2 .full (sha3_256List msg) ∗ F) ⊢ wpOps (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call symKeccak 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr1_bupd (P := P) (ext := vpkExt pl) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
    (sym := symKeccak) (cc := 1) (nArgs := 3) (preFn := keccakPre (dqD, dqM, dataPtr, msg)) (postFn := keccakPost (dqD, dqM, dataPtr, msg)) (xs := [desc, out1, out2]) (F := F)
    hNone (by simp [vpkExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, symMemcpy, symKeccak, symMemset, symBcmp]; exact Or.inl ⟨dqD, dqM, dataPtr, msg, rfl⟩)
    hArgs rfl (Entails.trans hPre (bupd_mono (by dsimp only [keccakPre]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hLt, hBnd⟩ Entails.rfl)))))
    (fun r0 => by dsimp only [keccakPost]; exact Entails.trans (by sep_perm) (hCont r0))
private theorem vpk_call_bcmp {P : MidProg} {onExit : ProcessOutcome → Prop} {pl ab argVars rest env k Pre F p1 p2 n dq1 dq2 bs1 bs2}
    (hNone : P.fns symBcmp = none) (hArgs : envGetList env argVars = ([p1, p2, n] : List (BitVec 64)).map (Val.int .w64))
    (h1 : n.toNat = bs1.length) (h2 : bs1.length = bs2.length) (hb1 : p1.toNat + bs1.length ≤ 2 ^ 64) (hb2 : p2.toNat + bs2.length ≤ 2 ^ 64)
    (hPre : Pre ⊢ |==> (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 ∗ F))
    (hCont : ∀ r0 : BitVec 64, (r0.truncate 32 = 0#32 ↔ bs1 = bs2) → (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 ∗ F) ⊢ wpOps (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (vpkArch P (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (vpkExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call symBcmp 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr1_bupd (P := P) (ext := vpkExt pl) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
    (sym := symBcmp) (cc := 1) (nArgs := 3) (preFn := bcmpPre (p1, p2, dq1, dq2, bs1, bs2)) (postFn := bcmpPost (p1, p2, dq1, dq2, bs1, bs2)) (xs := [p1, p2, n]) (F := F)
    hNone (by simp [vpkExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, symMemcpy, symKeccak, symMemset, symBcmp]; exact Or.inl ⟨p1, p2, dq1, dq2, bs1, bs2, rfl⟩)
    hArgs rfl (Entails.trans hPre (bupd_mono (by dsimp only [bcmpPre]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, h1, h2, hb1, hb2⟩ Entails.rfl)))))
    (fun r0 => by dsimp only [bcmpPost]; exact Entails.trans (Q := ⌜r0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hiff => hCont r0 hiff))

private abbrev vpkInlinePost (ab : AllocaId → BitVec 64) (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) (rets : List Val) : SepProp :=
  |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep mlkemV5ValidatePk_l2.allocas ab ∗ vpkRetPost hdrPtr ekPtr dqHdr dqEk hdr ek rets)
private theorem ptsTo_drop_len (a : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) : ptsTo a .full bs ⊢ |==> ptsToUninit a n := by
  rw [← h]; exact ptsTo_uninit_of_full a bs
private theorem vpk_drop_bupd {base : BitVec 64} {bs : List (BitVec 8)} {n : Nat} {Pre F Q : SepProp}
    (hLen : bs.length = n) (hElim : (|==> Q) ⊢ Q) (hPre : Pre ⊢ ptsTo base .full bs ∗ F) (hCont : (ptsToUninit base n ∗ F) ⊢ Q) : Pre ⊢ Q :=
  Entails.trans hPre (Entails.trans (sepConj_mono_left _ (ptsTo_drop_len base hLen)) (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono hCont) hElim)))
private theorem vpk_discard_run {P : MidProg} {ext cfg ab onExit baseOff len n senv ops env k Pre F}
    (hlen : len ≤ 2 ^ 64) (hPre : Pre ⊢ |==> (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗ F))
    (hSenv : SenvMatches (ab 0) senv env) (hChk : checkDiscardRun baseOff len n senv ops = true)
    (hCont : (|==> (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗ F)) ⊢
      wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit (dropDiscardOps n ops) (envDiscardOps ext.symAddr ab cfg.tlsBase n ops env) k) :
    Pre ⊢ wpOps (vpkArch P ext cfg onExit) .erased ext cfg ab onExit ops env k :=
  Entails.trans hPre (wpOps_discard_uninit_run hlen n senv ops env hSenv hChk hCont)

local macro "drop_pts" a:term "," h:term : tactic => `(tactic| sep_apply (ptsTo_drop_len $a $h))
local macro "drop_call" a:term "," bs:term "," n:term "," h:term : tactic => `(tactic| (
  apply vpk_drop_bupd (base := $a) (bs := $bs) (n := $n) $h (instElimBupdWpOpsProgCall arm64V4Arch _ _ _ _ _ _ _ _ _ _ _).elim_bupd
  case hPre => sep_cancel; exact Entails.rfl))
local macro "drop_load" a:term "," bs:term "," n:term "," h:term : tactic => `(tactic| (
  apply vpk_drop_bupd (base := $a) (bs := $bs) (n := $n) $h (instElimBupdWpOpsLoad (vpkArch _ _ _ _) _ _ _ _ _ _ _ _ _).elim_bupd
  case hPre => sep_cancel; exact Entails.rfl))
local macro "vpk_memcpy_step" dst:term "," src:term "," n:term "," dq:term "," bs:term "," hLen:term "," hdst:term "," hsrc:term : tactic => `(tactic|
  refine vpk_call_memcpy (dst := $dst) (src := $src) (n := $n) (dq := $dq) (bs := $bs)
    rfl rfl $hLen $hdst $hsrc (by refine Entails.trans ?_ (AtomSep.bupd_intro _); sep_cancel; exact Entails.rfl) ?_)
local macro "vpk_discard_to_blk" baseOff:term "," len:term "," n:term : tactic => `(tactic| (
  refine vpk_discard_run (baseOff := $baseOff) (len := $len) (n := $n) (senv := []) (by decide)
    (by refine Entails.trans ?_ (AtomSep.bupd_intro _); sep_cancel; exact Entails.rfl) (by intro _ _ hi; simp at hi) (by decide) ?_
  dsimp only [dropDiscardOps, envDiscardOps, evalCorePureOp, envGetList, envGet]; prog_term; apply wpBlk_bupd_elim (vpk_blk_absorbs _ (by decide))))
local macro "vpk_discard_drop" baseOff:term "," len:term "," n:term "," a:term "," h:term : tactic => `(tactic| (
  refine vpk_discard_run (baseOff := $baseOff) (len := $len) (n := $n) (senv := []) (by decide)
    (by drop_pts $a, $h; refine Entails.trans ?_ (AtomSep.bupd_intro _); sep_cancel; exact Entails.rfl) (by intro _ _ hi; simp at hi) (by decide) ?_
  dsimp only [dropDiscardOps, envDiscardOps, evalCorePureOp, envGetList, envGet]; prog_term; apply wpBlk_bupd_elim (vpk_blk_absorbs _ (by decide))))
local macro "pull_load_u128" base:term "," dq:term "," bs:term "," off:term "," hAddr:term "," hBnd:term : tactic => `(tactic| (
  refine Entails.trans (Q := ptsTo $base $dq $bs ∗ _) (by sep_cancel; exact Entails.rfl) ?_
  refine vpk_load_u128 (base := $base) (dq := $dq) (bs := $bs) (off := $off) rfl $hAddr $hBnd ?_))
local macro "pull_load_u64" base:term "," dq:term "," bs:term "," off:term "," hAddr:term "," hBnd:term : tactic => `(tactic| (
  refine Entails.trans (Q := ptsTo $base $dq $bs ∗ _) (by sep_cancel; exact Entails.rfl) ?_
  refine vpk_load_u64 (base := $base) (dq := $dq) (bs := $bs) (off := $off) rfl $hAddr $hBnd ?_))

private theorem vpk_b16_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64) {hdrPtr ekPtr : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek : List (BitVec 8)}
    (hhdr : hdr.length = 64) (hek : ek.length = 1152) (hhash : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384; let ek1 := (ek.drop 384).take 384; let ek2 := (ek.drop 768).take 384
    let ctx := vpkBlkCtx onExit pl ab (vpkInlinePost ab hdrPtr ekPtr dqHdr dqEk hdr ek)
    (ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗ ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗ ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗ ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗
     ptsTo (ab 0 + 2736#64) .full (serPoly ek0) ∗ ptsTo (ab 0 + 3120#64) .full (serPoly ek1) ∗
     ptsToUninit (ab 0 + 3504#64) 384 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗ ptsToUninit (ab 0 + 3904#64) 16 ∗
     ptsTo (ab 0 + 3920#64) .full (serPoly ek1) ∗ ptsTo (ab 0 + 4304#64) .full (serPoly ek2) ∗ ptsTo (ab 0 + 4688#64) .full (sha3_256List (ek ++ hdr.take 32))) ⊢
    ctx.wpBlk 16 [.int .w64 (ab 0 + 1168#64)] := by
  intro ek0 ek1 ek2 ctx
  have hh32 : (hdr.take 32).length = 32 := by simp [hhdr]
  prog_enter; prog_pure_n 10; dsimp only [ctx, vpkBlkCtx]
  drop_call ab 0 + 3920#64, serPoly ek1, 384, serPoly_length ek1
  vpk_memcpy_step ab 0 + 3920#64, ab 0 + 4304#64, 384#64, .full, serPoly ek2, serPoly_length ek2, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; prog_pure_n 10
  vpk_memcpy_step ab 0 + 3504#64, ab 0 + 3920#64, 384#64, .full, serPoly ek2, serPoly_length ek2, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; pull_load_u128 ab 0 + 1168#64, .full, hdr.take 32, 0, (by simp [envGet, Val.as64]), (by omega)
  prog_pure_n 4; refine vpk_load_u128 (base := ab 0 + 1168#64) (bs := hdr.take 32) (off := 16) rfl (by simp [envGet, Val.as64]) (by omega) ?_
  prog_steps_block; dsimp only [Val.encodeLE]
  have hreenc : (ptsTo (ab 0 + 2736#64) .full (serPoly ek0) ∗ ptsTo (ab 0 + 3120#64) .full (serPoly ek1) ∗ ptsTo (ab 0 + 3504#64) .full (serPoly ek2) ∗
      ptsTo (ab 0 + 3888#64) .full (leBytes128 (word128OfBytesLE (hdr.take 32) 0)) ∗ ptsTo (ab 0 + 3904#64) .full (leBytes128 (word128OfBytesLE (hdr.take 32) 16))) ⊢
      ptsTo (ab 0 + 2736#64) .full (serPoly ek0 ++ serPoly ek1 ++ serPoly ek2 ++ hdr.take 32) := by
    have h16 := ptsTo_pair16_take32 (ab 0 + 3888#64) (xs := hdr.take 32) (by omega); rw [List.take_take, show min 32 32 = 32 from rfl] at h16
    rw [ptsTo_append (by simp [hh32]), ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [List.length_append, serPoly_length, BitVec.add_assoc]
    rw [show (2736#64 : BitVec 64) + 384#64 = 3120#64 from rfl, show (2736#64 : BitVec 64) + 768#64 = 3504#64 from rfl,
        show (2736#64 : BitVec 64) + 1152#64 = 3888#64 from rfl, ← h16, BitVec.add_assoc, show (3888#64 : BitVec 64) + 16#64 = 3904#64 from rfl]; sep_perm
  sep_apply hreenc; sep_apply (AtomSep.Entails.of_eq (vpk_ek_msg_split (ab 0) hek hhdr).symm)
  refine vpk_call_bcmp (p1 := ab 0 + 16#64) (p2 := ab 0 + 2736#64) (n := 1184#64) (dq1 := .full) (dq2 := .full)
    (bs1 := ek ++ hdr.take 32) (bs2 := serPoly ek0 ++ serPoly ek1 ++ serPoly ek2 ++ hdr.take 32)
    rfl rfl (by simp [hek, hh32]) (by simp [hek, hh32])
    (vpk_ab_add_bnd hab0 (by simp [hek, hh32])) (vpk_ab_add_bnd hab0 (by simp [hh32]))
    (by refine Entails.trans ?_ (AtomSep.bupd_intro _); sep_cancel; exact Entails.rfl) ?_
  intro r0 hiff; prog_steps_block
  have hval := validPkBytes_eq_reencoded_decide hhdr hek hhash; dsimp only at hval
  have hfinish : ∀ ret : BitVec 64, ((if mlkem768Incremental.validPkBytes hdr ek then ret = 0xff#64 else (ret = 0#64 ∨ ret = 2#64)) ∧
        (ret.truncate 8 == 0xff#8) = mlkem768Incremental.validPkBytes hdr ek) →
      (ptsTo (ab 0 + 16#64) .full (ek ++ hdr.take 32) ∗ ptsTo (ab 0 + 2736#64) .full (serPoly ek0 ++ serPoly ek1 ++ serPoly ek2 ++ hdr.take 32) ∗
       ptsTo (ab 0 + 3920#64) .full (serPoly ek2) ∗ ptsTo (ab 0 + 4304#64) .full (serPoly ek2) ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗
       ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗ ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
       ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗ ptsTo (ab 0 + 4688#64) .full (sha3_256List (ek ++ hdr.take 32))) ⊢
      vpkInlinePost ab hdrPtr ekPtr dqHdr dqEk hdr ek [.int .w64 ret] := by
    intro ret hret; dsimp only [vpkInlinePost]
    drop_pts ab 0, leBytes128_length cst3bc0Vec; drop_pts ab 0 + 16#64, (show (ek ++ hdr.take 32).length = 1184 by simp [hek, hh32])
    drop_pts ab 0 + 1200#64, polyModQBytes_length ek0; drop_pts ab 0 + 1712#64, polyModQBytes_length ek1; drop_pts ab 0 + 2224#64, polyModQBytes_length ek2
    drop_pts ab 0 + 2736#64, (show (serPoly ek0 ++ serPoly ek1 ++ serPoly ek2 ++ hdr.take 32).length = 1184 by simp [hh32])
    drop_pts ab 0 + 3920#64, serPoly_length ek2; drop_pts ab 0 + 4304#64, serPoly_length ek2; drop_pts ab 0 + 4688#64, sha3_256List_length (ek ++ hdr.take 32)
    refine Entails.trans (pure_sepConj_intro_left hab0 Entails.rfl) ?_; prog_reclaim
    dsimp only [vpkRetPost, vpkPost, ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_intro_left hret (by sep_perm)
  by_cases h0 : r0.truncate 32 = 0#32
  · simp only [h0, beq_self_eq_true, ↓reduceIte]; prog_steps_block; prog_enter; prog_steps_block
    have htrue : mlkem768Incremental.validPkBytes hdr ek = true := by
      have heq := hiff.mp h0; rw [hval]; simp [ek0, ek1, ek2, serPoly, List.append_assoc] at heq ⊢; exact heq
    exact Entails.trans (by sep_perm) (hfinish _ (by simp [htrue]))
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_enter; prog_steps_block
    have hfalse : mlkem768Incremental.validPkBytes hdr ek = false := by
      rw [hval]; simp only [decide_eq_false_iff_not]; intro heq; exact h0 (hiff.mpr (by simpa [ek0, ek1, ek2, serPoly, List.append_assoc] using heq))
    exact Entails.trans (by sep_perm) (hfinish _ (by simp [hfalse]))

private theorem vpk_b3_to_b10 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64) {post : List Val → SepProp} {ek0 ek1 ek2 : List (BitVec 8)}
    (hek0 : ek0.length = 384) (hek1 : ek1.length = 384) (hek2 : ek2.length = 384) :
    let ctx := vpkBlkCtx onExit pl ab post
    (RODataAtomLoaded cst16_off3bc0Atom pl ∗ ptsToUninit (ab 0) 16 ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗ ptsTo (ab 0 + 784#64) .full ek2 ∗
     ptsToUninit (ab 0 + 1200#64) 512 ∗ ptsToUninit (ab 0 + 1712#64) 512 ∗ ptsToUninit (ab 0 + 2224#64) 1024 ∗
     ((ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗ ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗ ptsTo (ab 0 + 784#64) .full ek2 ∗
       ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
       ptsToUninit (ab 0 + 2224#64) 512 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek2)) -∗ ctx.wpBlk 10 [.int .w64 (ab 0 + 1168#64)])) ⊢
    ctx.wpBlk 3 [.int .w64 (ab 0 + 1200#64), .int .w64 (ab 0 + 2736#64), .int .w64 (ab 0 + 16#64)] := by
  intro ctx
  sep_apply (roData_cst3bc0 pl); prog_enter; prog_pure_n 10; dsimp only [ctx, vpkBlkCtx]; simd_step rawEval_dup8h_0d01; prog_pure_n 10
  pull_load_u128 pl.atomAddr cst16_off3bc0Atom.id, .discarded, leBytes128 cst3bc0Vec, 0,
    (by change pl.atomAddr cst16_off3bc0Atom.id = _ + 0#64; rw [BitVec.add_zero]), (by simp [leBytes128_length])
  rw [word128OfBytesLE_leBytes128]; prog_pure_n 5; vpk_discard_to_blk 2224, 1024, 108
  prog_enter; vpk_discard_to_blk 2224, 1024, 20
  sep_apply (AtomSep.Entails.of_eq (ptsToUninit_split2 (ab 0) 2224 512 512 (by decide)))
  refine Entails.trans ?_ (vpk_deser_b5_loop (onExit := onExit) (pl := pl) (ab := ab) (post := post) (ab 0 + 1168#64) (ab 0 + 1200#64) (ab 0 + 2736#64) ek0 hek0)
  sep_cancel; apply AtomSep.sepImp_intro
  prog_enter; prog_steps_block; dsimp only [ctx, vpkBlkCtx, Val.encodeLE]
  vpk_memcpy_step ab 0 + 1200#64, ab 0 + 2736#64, 512#64, .full, polyModQBytes ek0, polyModQBytes_length ek0, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; prog_pure_n 10; simd_step rawEval_dup8h_0d01; prog_pure_n 4
  pull_load_u128 ab 0, .full, leBytes128 cst3bc0Vec, 0, (by simp [envGet, Val.as64]), (by simp [leBytes128_length])
  rw [word128OfBytesLE_leBytes128]; prog_pure_n 4; vpk_discard_drop 2736, 512, 64, ab 0 + 2736#64, polyModQBytes_length ek0
  refine Entails.trans ?_ (vpk_deser_b7_loop (onExit := onExit) (pl := pl) (ab := ab) (post := post) (ab 0 + 1168#64) (ab 0 + 1200#64) (ab 0 + 2736#64) ek1 hek1)
  sep_cancel; apply AtomSep.sepImp_intro
  prog_enter; prog_pure_n 10; dsimp only [ctx, vpkBlkCtx]
  vpk_memcpy_step ab 0 + 1712#64, ab 0 + 2736#64, 512#64, .full, polyModQBytes ek1, polyModQBytes_length ek1, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; prog_pure_n 10; simd_step rawEval_dup8h_0d01; prog_pure_n 4
  pull_load_u128 ab 0, .full, leBytes128 cst3bc0Vec, 0, (by simp [envGet, Val.as64]), (by simp [leBytes128_length])
  rw [word128OfBytesLE_leBytes128]; prog_pure_n 4
  refine vpk_discard_run (baseOff := 2736) (len := 512) (n := 94) (senv := List.replicate 18 .other ++ [.abOff 2736]) (by decide)
    (by drop_pts ab 0 + 2736#64, polyModQBytes_length ek1; refine Entails.trans ?_ (AtomSep.bupd_intro _); sep_cancel; exact Entails.rfl)
    (by intro i _ hi; rcases Nat.lt_trichotomy i 18 with hlt | rfl | hgt
        · rw [List.getElem?_append_left (by simp; exact hlt), List.getElem?_replicate] at hi; simp [hlt] at hi; subst hi; trivial
        · simp at hi; subst hi; rfl
        · rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_none (by simp; omega)] at hi; cases hi) (by decide) ?_
  dsimp only [dropDiscardOps, envDiscardOps, evalCorePureOp, envGetList, envGet]; prog_term; apply wpBlk_bupd_elim (vpk_blk_absorbs _ (by decide))
  refine Entails.trans ?_ (vpk_deser_b9_loop (onExit := onExit) (pl := pl) (ab := ab) (post := post) (ab 0 + 1168#64) ek2 hek2)
  sep_cancel; apply AtomSep.sepImp_intro
  refine Entails.trans ?_ (AtomSep.sepImp_elim (Q := ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗
    ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗ ptsTo (ab 0 + 784#64) .full ek2 ∗
    ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
    ptsToUninit (ab 0 + 2224#64) 512 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek2)) Entails.rfl)
  sep_cancel

private theorem vpk_b10_to_b16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64) {post : List Val → SepProp} {ek0 ek1 ek2 : List (BitVec 8)}
    (hek0 : ek0.length = 384) (hek1 : ek1.length = 384) (hek2 : ek2.length = 384) :
    let ctx := vpkBlkCtx onExit pl ab post
    (ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
     ptsToUninit (ab 0 + 2224#64) 512 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek2) ∗
     ptsToUninit (ab 0 + 3248#64) 672 ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗ ptsToUninit (ab 0 + 4304#64) 384 ∗
     ((ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
       ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗ ptsTo (ab 0 + 2736#64) .full (serPoly ek0) ∗
       ptsTo (ab 0 + 3120#64) .full (serPoly ek1) ∗ ptsToUninit (ab 0 + 3504#64) 384 ∗
       ptsToUninit (ab 0 + 3888#64) 16 ∗ ptsToUninit (ab 0 + 3904#64) 16 ∗
       ptsTo (ab 0 + 3920#64) .full (serPoly ek1) ∗ ptsTo (ab 0 + 4304#64) .full (serPoly ek2)) -∗ ctx.wpBlk 16 [.int .w64 (ab 0 + 1168#64)])) ⊢
    ctx.wpBlk 10 [.int .w64 (ab 0 + 1168#64)] := by
  intro ctx; prog_enter; prog_pure_n 10; dsimp only [ctx, vpkBlkCtx]
  vpk_memcpy_step ab 0 + 2224#64, ab 0 + 2736#64, 512#64, .full, polyModQBytes ek2, polyModQBytes_length ek2, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; prog_pure_n 12; drop_call ab 0 + 2736#64, polyModQBytes ek2, 512, polyModQBytes_length ek2
  sep_apply (AtomSep.Entails.of_eq (ptsToUninit_split2 (ab 0) 2736 384 128 (by decide)))
  sep_apply (AtomSep.Entails.of_eq (ptsToUninit_split2 (ab 0) 3120 128 672 (by decide)).symm)
  refine vpk_call_memset (dst := ab 0 + 3120#64) (c := 0#64) (n := 800#64) rfl rfl (vpk_ab_add_bnd hab0 (by decide))
    (by refine Entails.trans ?_ (AtomSep.bupd_intro _); sep_cancel; exact Entails.rfl) ?_
  intro _; prog_pure_n 10; simd_step rawEval_dup8h_0d01; prog_pure_n 5
  vpk_discard_drop 4304, 384, 48, ab 0 + 3120#64, (show (List.replicate (800#64 : BitVec 64).toNat ((0#64 : BitVec 64).truncate 8)).length = 800 by rw [List.length_replicate]; rfl)
  sep_apply (AtomSep.Entails.of_eq (show ptsToUninit (ab 0 + 3120#64) 800 =
    (ptsToUninit (ab 0 + 3120#64) 384 ∗ ptsToUninit (ab 0 + 3504#64) 384 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗ ptsToUninit (ab 0 + 3904#64) 16) by
    have h := ptsToUninit_chunks_eq (ab 0) 3120 800 [384, 384, 16, 16] (by decide) rfl (by decide); dsimp only [uninitChunks] at h; simp only [Nat.reduceAdd] at h; exact h))
  refine Entails.trans ?_ (vpk_ser_b11_loop (onExit := onExit) (pl := pl) (ab := ab) (post := post) (ab 0 + 1168#64) (ab 0 + 2736#64) ek0 hek0)
  sep_cancel; apply AtomSep.sepImp_intro
  prog_enter; prog_pure_n 12; dsimp only [ctx, vpkBlkCtx]
  vpk_memcpy_step ab 0 + 3920#64, ab 0 + 4304#64, 384#64, .full, serPoly ek0, serPoly_length ek0, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; prog_pure_n 10
  vpk_memcpy_step ab 0 + 2736#64, ab 0 + 3920#64, 384#64, .full, serPoly ek0, serPoly_length ek0, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; prog_pure_n 10; simd_step rawEval_dup8h_0d01; prog_pure_n 3; vpk_discard_drop 4304, 384, 48, ab 0 + 4304#64, serPoly_length ek0
  refine Entails.trans ?_ (vpk_ser_b13_loop (onExit := onExit) (pl := pl) (ab := ab) (post := post) (ab 0 + 1168#64) (ab 0 + 2736#64) ek1 hek1)
  sep_cancel; apply AtomSep.sepImp_intro
  prog_enter; prog_pure_n 12; dsimp only [ctx, vpkBlkCtx]; drop_call ab 0 + 3920#64, serPoly ek0, 384, serPoly_length ek0
  vpk_memcpy_step ab 0 + 3920#64, ab 0 + 4304#64, 384#64, .full, serPoly ek1, serPoly_length ek1, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; prog_pure_n 10
  vpk_memcpy_step ab 0 + 3120#64, ab 0 + 3920#64, 384#64, .full, serPoly ek1, serPoly_length ek1, vpk_ab_add_bnd hab0 (by decide), vpk_ab_add_bnd hab0 (by decide)
  intro _; prog_pure_n 10; simd_step rawEval_dup8h_0d01; prog_pure_n 3; vpk_discard_drop 4304, 384, 48, ab 0 + 4304#64, serPoly_length ek1
  refine Entails.trans ?_ (vpk_ser_b15_loop (onExit := onExit) (pl := pl) (ab := ab) (post := post) (ab 0 + 1168#64) ek2 hek2)
  sep_cancel; apply AtomSep.sepImp_intro
  exact Entails.trans (by sep_perm) (AtomSep.sepImp_elim (Q :=
    ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗ ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
    ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗ ptsTo (ab 0 + 2736#64) .full (serPoly ek0) ∗
    ptsTo (ab 0 + 3120#64) .full (serPoly ek1) ∗ ptsToUninit (ab 0 + 3504#64) 384 ∗
    ptsToUninit (ab 0 + 3888#64) 16 ∗ ptsToUninit (ab 0 + 3904#64) 16 ∗
    ptsTo (ab 0 + 3920#64) .full (serPoly ek1) ∗ ptsTo (ab 0 + 4304#64) .full (serPoly ek2)) Entails.rfl)

private theorem vpk_wp_body (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr_bnd : hdrPtr.toNat + hdr.length ≤ 2 ^ 64) (hek_bnd : ekPtr.toNat + ek.length ≤ 2 ^ 64) :
    (ValidatePkLoadedCtx pl ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
      wpProgCall arm64V4Arch .erased vpkProg (vpkExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)
        symValidatePk 0 ([hdrPtr, BitVec.ofNat 64 hdr.length, ekPtr, BitVec.ofNat 64 ek.length].map (Val.int .w64))
        (vpkRetPost hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  prog_inline; intro ab _; dsimp only [List.map]; prog_alloca_split (ab 0) into [624, 8, 4088]; prog_steps_block
  by_cases hhdr64 : hdr.length = 64
  · simp only [show (BitVec.ofNat 64 hdr.length != 64#64) = false by rw [hhdr64]; rfl, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
    by_cases hek1152 : ek.length = 1152
    · simp only [show (BitVec.ofNat 64 ek.length != 1152#64) = false by rw [hek1152]; rfl, Bool.false_eq_true, ↓reduceIte]; prog_enter
      refine Entails.trans (Q := ⌜(ab 0).toNat + 4720 ≤ 2 ^ 64⌝ ∗ _) (by sep_cancel; exact Entails.rfl) (pure_sepConj_elim_left fun hab0 => ?_)
      have hh32 : (hdr.take 32).length = 32 := by simp [hhdr64]
      have hmsgLen : (ek ++ hdr.take 32).length = 1184 := by simp [hek1152, hh32]
      prog_pure_n 10; drop_call ab 0 + 624#64, Val.encodeLE .w64 (.int .w64 0#64), 8, Val.encodeLE_length .w64 _
      sep_apply (AtomSep.Entails.of_eq (show (ptsToUninit (ab 0) 624 ∗ ptsToUninit (ab 0 + 624#64) 8 ∗ ptsToUninit (ab 0 + 632#64) 4088) = ptsToUninit (ab 0) 4720 by
        have h := ptsToUninit_chunks_eq (ab 0) 0 4720 [624, 8, 4088] (by decide) rfl (by decide)
        rw [BitVec.add_zero] at h; dsimp only [uninitChunks] at h; simp only [BitVec.add_zero, Nat.zero_add, Nat.reduceAdd] at h; exact h.symm))
      sep_apply (AtomSep.Entails.of_eq (show ptsToUninit (ab 0) 4720 =
        uninitChunks (ab 0) 0 [16, 1152, 16, 16, 8, 8, 8, 8, 480, 512, 512, 32, 480, 672, 384, 384, 16, 16] by
        have h := ptsToUninit_chunks_eq (ab 0) 0 4720 [16, 1152, 16, 16, 8, 8, 8, 8, 480, 512, 512, 32, 480, 672, 384, 384, 16, 16] (by decide) rfl (by decide)
        rwa [BitVec.add_zero] at h))
      dsimp only [uninitChunks]; simp only [BitVec.add_zero, Nat.zero_add, Nat.reduceAdd]
      vpk_memcpy_step ab 0 + 16#64, ekPtr, 1152#64, dqEk, ek, hek1152, vpk_ab_add_bnd hab0 (by decide), (by simpa [hek1152] using hek_bnd)
      intro _; prog_pure_n 4; pull_load_u128 hdrPtr, dqHdr, hdr, 0, (by simp [envGet, Val.as64]), (by omega)
      prog_pure_n 4; refine vpk_load_u128 (base := hdrPtr) (dq := dqHdr) (bs := hdr) (off := 16) rfl (by simp [envGet, Val.as64]) (by omega) ?_
      prog_steps_block; dsimp only [Val.encodeLE]
      drop_call ab 0 + 4688#64, leBytes128 0#128, 16, leBytes128_length 0#128
      drop_call ab 0 + 4704#64, leBytes128 0#128, 16, leBytes128_length 0#128
      sep_apply (AtomSep.Entails.of_eq (ptsToUninit_split2 (ab 0) 4688 16 16 (by decide)).symm)
      sep_apply (AtomSep.Entails.of_eq (ptsTo_pair16_take32 (ab 0 + 1168#64) (xs := hdr) (by omega)))
      sep_apply (AtomSep.Entails.of_eq (show (ptsTo (ab 0 + 16#64) .full ek ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32)) =
        ptsTo (ab 0 + 16#64) .full (ek ++ hdr.take 32) by rw [ptsTo_append (by omega), hek1152, BitVec.add_assoc]; rfl))
      sep_apply (AtomSep.Entails.of_eq (ptsTo_keccak_desc (ab 0 + 1200#64) (ab 0 + 16#64) 1184))
      refine vpk_call_keccak (desc := ab 0 + 1200#64) (out1 := ab 0 + 4688#64) (out2 := ab 0 + 2736#64) (dataPtr := ab 0 + 16#64) (dqD := .full) (dqM := .full) (msg := ek ++ hdr.take 32)
        rfl rfl (by omega) (vpk_ab_add_bnd hab0 (by omega)) (by rw [hmsgLen]; refine Entails.trans ?_ (AtomSep.bupd_intro _); sep_cancel; exact Entails.rfl) ?_
      intro _; rw [hmsgLen]; prog_pure_n 4
      drop_load ab 0 + 1200#64, keccakSlicePairBytes (ab 0 + 16#64) 1184 (ab 0 + 16#64) 1184, 32, (by simp)
      drop_load ab 0 + 2736#64, sha3_256List (ek ++ hdr.take 32), 32, sha3_256List_length _
      have hshLen : (sha3_256List (ek ++ hdr.take 32)).length = 32 := sha3_256List_length _
      pull_load_u64 hdrPtr, dqHdr, hdr, 32, rfl, (by omega); prog_pure_n 4; refine vpk_load_u64 (base := hdrPtr) (dq := dqHdr) (bs := hdr) (off := 40) rfl rfl (by omega) ?_; prog_pure_n 4
      pull_load_u64 ab 0 + 4688#64, .full, sha3_256List (ek ++ hdr.take 32), 0, (by change ab 0 + 4688#64 = _; rw [BitVec.add_zero]), (by omega)
      prog_pure_n 4; refine vpk_load_u64 (base := ab 0 + 4688#64) (bs := sha3_256List (ek ++ hdr.take 32)) (off := 8) rfl (by change ab 0 + 4696#64 = _; rw [BitVec.add_assoc]; rfl) (by omega) ?_; prog_pure_n 4
      pull_load_u64 hdrPtr, dqHdr, hdr, 48, rfl, (by omega); prog_pure_n 4; refine vpk_load_u64 (base := hdrPtr) (dq := dqHdr) (bs := hdr) (off := 56) rfl rfl (by omega) ?_; prog_pure_n 10
      pull_load_u64 ab 0 + 4688#64, .full, sha3_256List (ek ++ hdr.take 32), 16, (by change ab 0 + 4704#64 = _; rw [BitVec.add_assoc]; rfl), (by omega)
      prog_pure_n 4; refine vpk_load_u64 (base := ab 0 + 4688#64) (bs := sha3_256List (ek ++ hdr.take 32)) (off := 24) rfl (by change ab 0 + 4712#64 = _; rw [BitVec.add_assoc]; rfl) (by omega) ?_
      prog_steps_block
      have hhdrTail : ∀ k, k + 8 ≤ 32 → word64OfBytesLE hdr (32 + k) = word64OfBytesLE ((hdr.drop 32).take 32) k := fun k hk =>
        word64OfBytesLE_congr fun j hj => by simp [List.getD_eq_getElem?_getD, show k + j < 32 by omega, Nat.add_assoc]
      have hhashIff : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32 ↔
          word64OfBytesLE (sha3_256List (ek ++ hdr.take 32)) 0 = word64OfBytesLE hdr 32 ∧
          word64OfBytesLE (sha3_256List (ek ++ hdr.take 32)) 8 = word64OfBytesLE hdr 40 ∧
          word64OfBytesLE (sha3_256List (ek ++ hdr.take 32)) 16 = word64OfBytesLE hdr 48 ∧
          word64OfBytesLE (sha3_256List (ek ++ hdr.take 32)) 24 = word64OfBytesLE hdr 56 := by
        rw [hhdrTail 0 (by decide), hhdrTail 8 (by decide), hhdrTail 16 (by decide), hhdrTail 24 (by decide)]
        exact eq32_iff_four_word64 hshLen (by simp [hhdr64])
      by_cases hhash : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32
      · obtain ⟨he0, he1, he2, he3⟩ := hhashIff.mp hhash; simp only [he0, he1, he2, he3, beq_self_eq_true, ↓reduceIte]
        sep_apply (AtomSep.Entails.of_eq (ptsToUninit_split2 (ab 0) 1200 32 480 (by decide)).symm)
        sep_apply (AtomSep.Entails.of_eq (show (ptsToUninit (ab 0 + 2224#64) 512 ∗ ptsToUninit (ab 0 + 2736#64) 32 ∗ ptsToUninit (ab 0 + 2768#64) 480) = ptsToUninit (ab 0 + 2224#64) 1024 by
          have h := ptsToUninit_chunks_eq (ab 0) 2224 1024 [512, 32, 480] (by decide) rfl (by decide); dsimp only [uninitChunks] at h; simp only [Nat.reduceAdd] at h; exact h.symm))
        sep_apply (AtomSep.Entails.of_eq (vpk_ek_msg_split (ab 0) hek1152 hhdr64))
        sep_apply (by unfold ValidatePkLoadedCtx; sep_frame : ValidatePkLoadedCtx pl ⊢ RODataAtomLoaded cst16_off3bc0Atom pl)
        have hek0 : ((ek.drop 0).take 384).length = 384 := by simp [hek1152]
        have hek1 : ((ek.drop 384).take 384).length = 384 := by simp [hek1152]
        have hek2 : ((ek.drop 768).take 384).length = 384 := by simp [hek1152]
        refine Entails.trans ?_ (vpk_b3_to_b10 (onExit := onExit) (pl := pl) (ab := ab) hab0 (post := vpkInlinePost ab hdrPtr ekPtr dqHdr dqEk hdr ek) hek0 hek1 hek2)
        sep_cancel; apply AtomSep.sepImp_intro
        refine Entails.trans ?_ (vpk_b10_to_b16 (onExit := onExit) (pl := pl) (ab := ab) hab0 (post := vpkInlinePost ab hdrPtr ekPtr dqHdr dqEk hdr ek) hek0 hek1 hek2)
        sep_cancel; apply AtomSep.sepImp_intro
        refine Entails.trans ?_ (vpk_b16_to_end (onExit := onExit) (pl := pl) (ab := ab) hab0 hhdr64 hek1152 hhash); sep_frame
      · have hneCond : (if (if (if (word64OfBytesLE (sha3_256List (ek ++ hdr.take 32)) 0 == word64OfBytesLE hdr 32) = true then
            word64OfBytesLE (sha3_256List (ek ++ hdr.take 32)) 8 == word64OfBytesLE hdr 40 else false) = true then
            word64OfBytesLE (sha3_256List (ek ++ hdr.take 32)) 16 == word64OfBytesLE hdr 48 else false) = true then
            word64OfBytesLE (sha3_256List (ek ++ hdr.take 32)) 24 == word64OfBytesLE hdr 56 else false) = false := by split_ifs <;> simp_all [beq_iff_eq]
        simp only [hneCond, Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_enter; prog_steps_block
        drop_pts ab 0 + 16#64, hmsgLen; drop_pts ab 0 + 4688#64, hshLen
        refine Entails.trans (pure_sepConj_intro_left hab0 Entails.rfl) ?_; prog_reclaim
        dsimp only [vpkRetPost, vpkPost, ProofLib.Arm64.V4.Bridges.matchGprList]
        exact pure_sepConj_intro_left (by simp [validPkBytes_false_of_hash_ne hhash]) (by sep_frame)
    · have hne2 : (BitVec.ofNat 64 ek.length != 1152#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq; exact hek1152 ((@ofNat64_eq_iff ek.length 1152 (by decide) (by decide) (by omega)).mp heq)
      simp only [hne2, ↓reduceIte]; prog_steps_block; prog_reclaim; dsimp only [vpkRetPost, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_intro_left (by simp [validPkBytes_false_of_ek_ne hek1152]) (by sep_perm)
  · have hne : (BitVec.ofNat 64 hdr.length != 64#64) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq; exact hhdr64 ((@ofNat64_eq_iff hdr.length 64 (by decide) (by decide) (by omega)).mp heq)
    simp only [hne, ↓reduceIte]; prog_steps_block; prog_reclaim; dsimp only [vpkRetPost, ProofLib.Arm64.V4.Bridges.matchGprList]
    exact pure_sepConj_intro_left (by simp [validPkBytes_false_of_hdr_ne hhdr64]) (by sep_perm)

/-! ## 6. Exported AAPCS64 `AbiCallOk` Contracts -/

/-- Unconditional atom-level `+0x0` `AbiCallOk` contract for `validate_pk_bytes`. -/
theorem validate_pk_bytes_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr validatePkAtom.id) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symValidatePk) (ccId := 0)
    (nArgs := 4) (nRets := 1) (vpkProg_linked onExit hpl) rfl (Nat.le_refl 5824)
    (preFn := fun xs => match xs with
      | [x0, x1, x2, x3] => ⌜x0 = hdrPtr ∧ x1 = BitVec.ofNat 64 hdr.length ∧ x2 = ekPtr ∧
          x3 = BitVec.ofNat 64 ek.length ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64⌝ ∗
          ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with | [r0] => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek r0 | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_ (by decide) (by decide)
  intro xs hlen
  match xs, hlen with
  | [x0, x1, x2, x3], _ =>
      dsimp only [List.map]
      refine Entails.trans (by rw [AtomSep.sepConj_comm]; exact Entails.rfl) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hhdr_bnd, hek_bnd⟩ => ?_
      rw [hx0, hx1, hx2, hx3]
      exact Entails.trans (by sep_perm : _ ⊢ ValidatePkLoadedCtx pl ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek)
        (vpk_wp_body onExit pl hdrPtr ekPtr dqHdr dqEk hdr ek hhdr_bnd hek_bnd)

/-- Unconditional symbol-level `+0x0` `AbiCallOk` contract for `validate_pk_bytes`. -/
theorem validate_pk_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr validatePkBytesSym) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  rw [hpl.sym_validate_pk_bytes]
  exact validate_pk_bytes_atom_ok hpl hdrPtr ekPtr dqHdr dqEk hdr ek

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk
