/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5KyberEncDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Sample
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Noise
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencU
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencV

/-!
# End-to-End ProofLib V5 Assembly for `mlkem1024::kyber::encapsulate` (`KyberEncapsTop`)

Composes the five ProofLib V5 phase modules (`KyberEncV5Prologue`, `KyberEncV5Sample`,
`KyberEncV5Noise`, `KyberEncV5ReencU`, `KyberEncV5ReencV`) over `mlkemV5KyberEnc_l1`
(`keptAllocaPlan 32992`) together with `KyberEncapsPure.kyber1024Encaps_pipeline_eq` and
`KyberEncapsGlue0.kyber_encapsulate_wrapper_ok` to establish `kyber_encapsulate_neon_ok`
and `kyber_encapsulate_ok` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsTop

open Arm64 (USER_VA_LIMIT leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiFlavor AbiSpec Dfrac MachineRegs Reaches SepPersistent SepProp
  assert_pure_left emp ptsTo ptsToUninit pure_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.ObjLink (
  CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_realizes_bytes
)
open ProofLib.V4 (AllocaId CallConv CallConvId SymId V4CallSpec Val)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64EnvCtx Arm64Loc AtomLiveVeneersLoaded FrameChunksAbLayout
  abiCallOk_of_abiLowerSoundTermNoTpidrWith atomLiveVeneersLoaded_of_relocs
  callConvToCallSig? isLiveAtomOffset readCallConvArgs readCallConvRets
)
open ProofLib.Core.V5 (wpFnTerm_of_wpPromotedBlock)
open ProofLib.Arm64.V5 (
  abiCallOk_bupd_pre abiCallOk_seam_fnSpecAt boundedAllocas_eq_allocaRes
)
open GeneratedLean.VDec.MlKemV5KyberEncDecomp (
  mlkemV5KyberEnc_cc mlkemV5KyberEnc_ccTable mlkemV5KyberEnc_hints mlkemV5KyberEnc_l1
  mlkemV5KyberEnc_lowerSoundWith_liveVeneers
)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Poly Poly16
  byteDecodeMod compressAndEncode decodeAndDecompress
  polyAdd polyInvNtt polyNtt sampleMatrixWith sampleNtt samplePolyCbd2
  sampleVecCbd2 vecDotNtt zeroPoly
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  compressAndEncode_length sha3_256List_length sha3_512List_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  byteDecodeMod_canonical
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  Kyber1024EncapsTerminates_matrix
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccak2_136_06SingleSpec keccak2_136_1fSingleSpec
  keccak2_136_1fSpec keccak2_72_06SingleSpec keccakSlicePairBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsAtom kyberEncapsNeonAtom zetaAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx keccakRcAtom_bytes_len zetaAtom_bytes_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3b70Vec poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (keptAllocaPlan)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer (memcpyUninitV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024LoadedCtx Kyber1024Placement encapsNeonCallOffs
  kyberCtx_keccak2_136_06_single_ok kyberCtx_keccak2_136_1f_ok
  kyberCtx_keccak2_136_1f_single_ok kyberCtx_keccak2_72_06_single_ok
  kyberCtx_memcpy_ok kyberCtx_memcpy_uninit_ok kyberCtx_memset_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  kyberEncapsNeonSpec kyberEncapsSpec kyber_encapsulate_wrapper_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (
  kyber1024Encaps_pipeline_eq sampleVecCbd2_4_0_map_ntt sampleVecCbd2_4_4_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Prologue (
  KyberEncKeccak136_06Ok KyberEncKeccak72_06Ok KyberEncMemcpyOk KyberEncMemsetOk
  kyberEncMWordOffs kyberEncV5_keptPlan_valid kyberEncV5_phase1_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Sample (
  KyberEncSampleMemcpyOk KyberEncSampleMemsetOk kyberEncSampleRoSep kyberEncV5_sample_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Noise (
  KyberEncKeccak136_1fOk KyberEncMemcpy10272Ok KyberEncMemset1568Ok KyberEncMemset2048Ok
  kyberEncE1 kyberEncE2 kyberEncNoiseRoSep kyberEncNoiseWritten
  kyberEncNoise_pure_spec kyberEncRHat kyberEncV5_noise_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencU (
  KyberEncReencUCallsOk kyberEncCt1_eq_compressAndEncode kyberEncMemsetFullV4Spec
  kyberEncReencURoSep kyberEncReencUWritten kyberEncSer11PolyBytes kyberEncUPoly
  kyberEncV5_reencU_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencV (
  KyberEncKeccak136_1f32Ok KyberEncReencVCallsOk kyberEncReencVRoSep kyberEncV5_reencV_ok
)

/-! ## 1. Pure & List-Preservation Helpers -/

private theorem bv64_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem polyBounded16_mono {b1 b2 : Int} {p : Poly16} (hle : b1 ≤ b2)
    (h : PolyBounded16 b1 p) : PolyBounded16 b2 p :=
  ⟨h.1, fun i hi => ⟨by have := (h.2 i hi).1; omega, by have := (h.2 i hi).2; omega⟩⟩

private theorem bv16_ofNat_toInt_of_lt {n : Nat} (h : n < 3329) :
    (BitVec.ofNat 16 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hmod : (BitVec.ofNat 16 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  split_ifs with hlt
  · rfl
  · omega

private theorem byteDecodeMod12_poly16_ok (bs : List (BitVec 8)) :
    let f := byteDecodeMod 12 bs
    let p : Poly16 := f.map (fun x => BitVec.ofNat 16 x)
    PolyBounded16 4095 p ∧ PolyRepresents p f := by
  dsimp only
  have hcan := byteDecodeMod_canonical 12 bs
  have hsz : (byteDecodeMod 12 bs).size = 256 := hcan.1
  have hmap_sz : ((byteDecodeMod 12 bs).map (fun x => BitVec.ofNat 16 x)).size = 256 := by
    simp [hsz]
  refine ⟨⟨hmap_sz, fun i hi => ?_⟩, ⟨hmap_sz, fun i hi => ?_⟩⟩
  · have hlt : (byteDecodeMod 12 bs).getD i 0 < 3329 := hcan.2 i hi
    have hi_sz : i < (byteDecodeMod 12 bs).size := by omega
    have hget : ((byteDecodeMod 12 bs).map (fun x => BitVec.ofNat 16 x)).getD i 0#16 =
        BitVec.ofNat 16 ((byteDecodeMod 12 bs).getD i 0) := by
      simp [Array.getD, hi_sz]
    rw [hget, bv16_ofNat_toInt_of_lt hlt]
    omega
  · have hlt : (byteDecodeMod 12 bs).getD i 0 < 3329 := hcan.2 i hi
    have hi_sz : i < (byteDecodeMod 12 bs).size := by omega
    have hget : ((byteDecodeMod 12 bs).map (fun x => BitVec.ofNat 16 x)).getD i 0#16 =
        BitVec.ofNat 16 ((byteDecodeMod 12 bs).getD i 0) := by
      simp [Array.getD, hi_sz]
    rw [hget, bv16_ofNat_toInt_of_lt hlt]

private theorem vecDotNtt_4_array_eq (a b : Array Poly) :
    vecDotNtt 4 #[a.getD 0 zeroPoly, a.getD 1 zeroPoly, a.getD 2 zeroPoly, a.getD 3 zeroPoly] b =
      vecDotNtt 4 a b := by
  unfold vecDotNtt
  simp [List.range, List.range.loop, List.foldl]

private theorem slice_preserved {s1 s2 : List (BitVec 8)} {off len : Nat}
    (hEq : ∀ idx, off ≤ idx → idx < off + len → s2[idx]? = s1[idx]?) :
    (s2.drop off).take len = (s1.drop off).take len := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < len
  · simp [List.getElem?_take_of_lt hi, List.getElem?_drop]
    exact hEq (off + i) (by omega) (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem slice_of_copy {s1 s2 : List (BitVec 8)} {dstOff srcOff totalLen subOff subLen : Nat}
    (hCopy : (s2.drop dstOff).take totalLen = (s1.drop srcOff).take totalLen)
    (hSub : subOff + subLen ≤ totalLen) :
    (s2.drop (dstOff + subOff)).take subLen = (s1.drop (srcOff + subOff)).take subLen := by
  have h1 : (((s2.drop dstOff).take totalLen).drop subOff).take subLen =
      (s2.drop (dstOff + subOff)).take subLen := by
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (((s1.drop srcOff).take totalLen).drop subOff).take subLen =
      (s1.drop (srcOff + subOff)).take subLen := by
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  rw [← h1, ← h2, hCopy]

private theorem kyberEncMWordOffs_range :
    ∀ p ∈ kyberEncMWordOffs, p.1 + 4 ≤ 144 := by
  decide

private theorem ptsTo_extract_u64_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  by_cases hne : bs = []
  · subst hne
    exact pure_sepConj_intro_left (by have := addr.isLt; simp; omega) .rfl
  · have huser : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    refine assert_pure_left ?_
    exact (AtomSep.ptsTo_va_bound hne).trans
      (pure_elim fun h => AtomSep.pure_intro (Nat.le_trans h huser))

private theorem ptsToUninit_extract_u64_bound {addr : BitVec 64} {n : Nat} (hpos : 0 < n) :
    ptsToUninit addr n ⊢ ⌜addr.toNat + n ≤ 2 ^ 64⌝ ∗ ptsToUninit addr n := by
  have huser : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  refine assert_pure_left ?_
  exact (AtomSep.ptsToUninit_va_bound hpos).trans
    (pure_elim fun h => AtomSep.pure_intro (Nat.le_trans h huser))

/-! ## 2. V5 Symbol Table, Rodata, Live Veneers, & Callee Discharge -/

private def kyberEncSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 3  => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2540Atom.id
  | 5  => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2550Atom.id
  | 6  => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2560Atom.id
  | 7  => pl.atomAddr keccakRcAtom.id
  | 8  => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2570Atom.id
  | 9  => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2590Atom.id
  | 10 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2580Atom.id
  | 12 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off25e0Atom.id
  | 13 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2630Atom.id
  | 14 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2650Atom.id
  | 15 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2660Atom.id
  | 16 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2670Atom.id
  | 17 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2680Atom.id
  | 18 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2690Atom.id
  | 19 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off26a0Atom.id
  | 20 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off26b0Atom.id
  | 21 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off26c0Atom.id
  | 22 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off26d0Atom.id
  | 23 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off26e0Atom.id
  | 24 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off25a0Atom.id
  | 25 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off26f0Atom.id
  | 26 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2700Atom.id
  | 27 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off25b0Atom.id
  | 28 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off25c0Atom.id
  | 29 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off25d0Atom.id
  | 30 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off25f0Atom.id
  | 31 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2600Atom.id
  | 32 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2610Atom.id
  | 33 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2620Atom.id
  | 34 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2640Atom.id
  | 35 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2710Atom.id
  | 36 => pl.atomAddr zetaAtom.id
  | 37 => pl.atomAddr zetaAtom.id + 134#64
  | 38 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2720Atom.id
  | 39 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2730Atom.id
  | 40 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst8_off148Atom.id
  | 41 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst8_off140Atom.id
  | 42 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst8_off138Atom.id
  | 43 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst16_off2740Atom.id
  | 44 => pl.atomAddr zetaAtom.id + 248#64
  | 45 => pl.atomAddr zetaAtom.id + 124#64
  | 46 => pl.atomAddr LibsignalBinary.Generated.Crypto.cst8_off150Atom.id
  | _  => 0#64

private def kyberEncCalleeStack (d : Arm64AtomCalleeDesc) : Nat :=
  if d.sym == 0 then 1040
  else if d.sym == 1 then 720
  else if d.sym == 11 then 1136
  else 0

private def kyberEncEnvCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := kyberEncSymAddr pl
  callConvs := mlkemV5KyberEnc_ccTable
  calls := fun sym ccId spec =>
    ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig),
      desc ∈ mlkemV5KyberEnc_hints.callees →
      desc.sym = sym →
      desc.ccId = ccId →
      mlkemV5KyberEnc_ccTable.lookup ccId = some calleeCc →
      callConvToCallSig? calleeCc (kyberEncCalleeStack desc) desc.flavor = some sig →
      pl.isUndefWeakTarget desc.target = false ∧
      Kyber1024LoadedCtx pl ⊢
        FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)
  callsInd := fun _ _ _ => False

private theorem kyberEnc_syms_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberEnc_hints.syms,
      (kyberEncEnvCtx onExit pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hmem
  change desc ∈ [
    { sym := 7, target := .atom { unit := "libcrux_ml_kem", idx := 309 } 0, addend := 0 },
    { sym := 36, target := .atom { unit := "libcrux_ml_kem", idx := 288 } 0, addend := 0 },
    { sym := 37, target := .atom { unit := "libcrux_ml_kem", idx := 288 } 0, addend := 134 },
    { sym := 44, target := .atom { unit := "libcrux_ml_kem", idx := 288 } 0, addend := 248 },
    { sym := 45, target := .atom { unit := "libcrux_ml_kem", idx := 288 } 0, addend := 124 }] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    simp [kyberEncEnvCtx, kyberEncSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] <;>
    rfl

private def kyberEncDataRefAtomId : SymId → Option AtomSep.ObjLink.AtomId
  | 3  => some LibsignalBinary.Generated.Crypto.cst16_off2540Atom.id
  | 5  => some LibsignalBinary.Generated.Crypto.cst16_off2550Atom.id
  | 6  => some LibsignalBinary.Generated.Crypto.cst16_off2560Atom.id
  | 8  => some LibsignalBinary.Generated.Crypto.cst16_off2570Atom.id
  | 9  => some LibsignalBinary.Generated.Crypto.cst16_off2590Atom.id
  | 10 => some LibsignalBinary.Generated.Crypto.cst16_off2580Atom.id
  | 12 => some LibsignalBinary.Generated.Crypto.cst16_off25e0Atom.id
  | 13 => some LibsignalBinary.Generated.Crypto.cst16_off2630Atom.id
  | 14 => some LibsignalBinary.Generated.Crypto.cst16_off2650Atom.id
  | 15 => some LibsignalBinary.Generated.Crypto.cst16_off2660Atom.id
  | 16 => some LibsignalBinary.Generated.Crypto.cst16_off2670Atom.id
  | 17 => some LibsignalBinary.Generated.Crypto.cst16_off2680Atom.id
  | 18 => some LibsignalBinary.Generated.Crypto.cst16_off2690Atom.id
  | 19 => some LibsignalBinary.Generated.Crypto.cst16_off26a0Atom.id
  | 20 => some LibsignalBinary.Generated.Crypto.cst16_off26b0Atom.id
  | 21 => some LibsignalBinary.Generated.Crypto.cst16_off26c0Atom.id
  | 22 => some LibsignalBinary.Generated.Crypto.cst16_off26d0Atom.id
  | 23 => some LibsignalBinary.Generated.Crypto.cst16_off26e0Atom.id
  | 24 => some LibsignalBinary.Generated.Crypto.cst16_off25a0Atom.id
  | 25 => some LibsignalBinary.Generated.Crypto.cst16_off26f0Atom.id
  | 26 => some LibsignalBinary.Generated.Crypto.cst16_off2700Atom.id
  | 27 => some LibsignalBinary.Generated.Crypto.cst16_off25b0Atom.id
  | 28 => some LibsignalBinary.Generated.Crypto.cst16_off25c0Atom.id
  | 29 => some LibsignalBinary.Generated.Crypto.cst16_off25d0Atom.id
  | 30 => some LibsignalBinary.Generated.Crypto.cst16_off25f0Atom.id
  | 31 => some LibsignalBinary.Generated.Crypto.cst16_off2600Atom.id
  | 32 => some LibsignalBinary.Generated.Crypto.cst16_off2610Atom.id
  | 33 => some LibsignalBinary.Generated.Crypto.cst16_off2620Atom.id
  | 34 => some LibsignalBinary.Generated.Crypto.cst16_off2640Atom.id
  | 35 => some LibsignalBinary.Generated.Crypto.cst16_off2710Atom.id
  | 38 => some LibsignalBinary.Generated.Crypto.cst16_off2720Atom.id
  | 39 => some LibsignalBinary.Generated.Crypto.cst16_off2730Atom.id
  | 40 => some LibsignalBinary.Generated.Crypto.cst8_off148Atom.id
  | 41 => some LibsignalBinary.Generated.Crypto.cst8_off140Atom.id
  | 42 => some LibsignalBinary.Generated.Crypto.cst8_off138Atom.id
  | 43 => some LibsignalBinary.Generated.Crypto.cst16_off2740Atom.id
  | 46 => some LibsignalBinary.Generated.Crypto.cst8_off150Atom.id
  | _  => none

private theorem kyberEncSymAddr_eq_dataRef (pl : LinkPlacement) (s : SymId) (aid : AtomSep.ObjLink.AtomId)
    (h : kyberEncDataRefAtomId s = some aid) :
    kyberEncSymAddr pl s = pl.atomAddr aid := by
  match s with
  | 3 | 5 | 6 | 8 | 9 | 10 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24
  | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 38 | 39 | 40 | 41 | 42 | 43 | 46 =>
    simp only [kyberEncDataRefAtomId, Option.some.injEq] at h
    subst h; rfl
  | 0 | 1 | 2 | 4 | 7 | 11 | 36 | 37 | 44 | 45 | n + 47 =>
    simp [kyberEncDataRefAtomId] at h

private theorem kyberEnc_dataRefs_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberEnc_hints.dataRefs,
      (kyberEncEnvCtx onExit pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  have hall : (mlkemV5KyberEnc_hints.dataRefs.all fun desc =>
      match kyberEncDataRefAtomId desc.sym with
      | some aid =>
        (desc.target == .atom aid 0) && (desc.addend == 0) && (desc.symAddend == 0)
      | none => false) = true := by
    decide
  intro desc hmem
  have h1 := List.all_eq_true.mp hall desc hmem
  cases hfind : kyberEncDataRefAtomId desc.sym with
  | none => simp [hfind] at h1
  | some aid =>
    simp only [hfind, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨htgt, hadd⟩, hsymAdd⟩
    dsimp only [kyberEncEnvCtx]
    rw [kyberEncSymAddr_eq_dataRef pl desc.sym aid hfind, htgt, hadd, hsymAdd]
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem kyberEnc_calleeStack_le :
    ∀ d ∈ mlkemV5KyberEnc_hints.callees, kyberEncCalleeStack d ≤ 1136 := by
  decide

set_option maxRecDepth 2048 in
private theorem kyberEnc_live_blocks_lt_44288 :
    ∀ b ∈ mlkemV5KyberEnc_hints.blocks, b.dead = false → b.off + b.insnsLen * 4 ≤ 44288 := by
  have hmax : (mlkemV5KyberEnc_hints.blocks.all fun b =>
      b.dead || decide (b.off + b.insnsLen * 4 ≤ 44288)) = true := by
    decide
  intro b hb hdead
  have h1 := List.all_eq_true.mp hmax b hb
  simp only [hdead, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

private theorem kyberEnc_liveVeneers_ok {pl : LinkPlacement} (hpl : Kyber1024Placement pl) :
    Kyber1024LoadedCtx pl ⊢
      AtomLiveVeneersLoaded kyberEncapsNeonAtom mlkemV5KyberEnc_hints pl := by
  refine (by sep_cancel : Kyber1024LoadedCtx pl ⊢ emp).trans (atomLiveVeneersLoaded_of_relocs ?_)
  have hall : (kyberEncapsNeonAtom.relocs.all fun r =>
      if r.kind == .call26 || r.kind == .jump26
      then encapsNeonCallOffs.contains r.offset || decide (44288 ≤ r.offset) else true) = true := by
    decide
  intro r hmem hkind hlive
  have h1 := List.all_eq_true.mp hall r hmem
  have hkb : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hkb, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
  rcases h1 with hIn | hGe
  · exact hpl.veneer_encaps r.offset hIn
  · rcases hlive with ⟨b, hb, hdead, _, hlt⟩
    have hle := kyberEnc_live_blocks_lt_44288 b hb hdead
    omega

private theorem kyberEnc_sym37 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) :
    (kyberEncEnvCtx onExit pl).symAddr 37 = (kyberEncEnvCtx onExit pl).symAddr 36 + 134#64 := rfl

private theorem kyberEnc_sym44 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) :
    (kyberEncEnvCtx onExit pl).symAddr 44 = (kyberEncEnvCtx onExit pl).symAddr 36 + 248#64 := rfl

private theorem kyberEnc_sym45 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) :
    (kyberEncEnvCtx onExit pl).symAddr 45 = (kyberEncEnvCtx onExit pl).symAddr 36 + 124#64 := rfl

private theorem rodata_to_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) (hpos : 0 < atom.size) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have hok : AtomSep.ObjLink.checkRODataRelocs atom = true := by
    simp [AtomSep.ObjLink.checkRODataRelocs, AtomSep.ObjLink.checkRODataRelocsFor,
      AtomSep.ObjLink.checkSortedAbsRelocsFor, hrel, hlen]
  have heq : AtomSep.ObjLink.realizeRODataBytes atom pl = atom.bytes := by
    simp only [AtomSep.ObjLink.realizeRODataBytes, AtomSep.ObjLink.roDataChunks, hrel, ← hlen]
    have hpos' : 0 < atom.bytes.length := by omega
    simp [hpos', AtomSep.ObjLink.concatByteChunks]
  rw [← heq]
  exact roDataAtomLoaded_realizes_bytes atom pl hok

private theorem cst2540_bytes_eq :
    LibsignalBinary.Generated.Crypto.cst16_off2540Atom.bytes = leBytes128 cst3b70Vec := by
  decide

private theorem kyberEnc_allRoSep_of_ctx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢
      ptsTo ((kyberEncEnvCtx onExit pl).symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗
      kyberEncSampleRoSep (kyberEncEnvCtx onExit pl) ∗
      kyberEncNoiseRoSep (kyberEncEnvCtx onExit pl) ∗
      kyberEncReencURoSep (kyberEncEnvCtx onExit pl) ((kyberEncEnvCtx onExit pl).symAddr 36) .discarded ∗
      kyberEncReencVRoSep (kyberEncEnvCtx onExit pl) ((kyberEncEnvCtx onExit pl).symAddr 36) .discarded .discarded .discarded := by
  have hro : Kyber1024LoadedCtx pl ⊢ KyberEncapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  refine hro.trans ?_
  have hdupZ : RODataAtomLoaded zetaAtom pl ⊢
      RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded zetaAtom pl := by
    have h1 := AtomSep.pers_dup (RODataAtomLoaded zetaAtom pl)
    conv_lhs => rw [h1]; arg 2; rw [h1]
    exact .rfl
  dsimp only [KyberEncapsRodataCtx, kyberEncSampleRoSep, kyberEncNoiseRoSep,
    kyberEncReencURoSep, kyberEncReencVRoSep, kyberEncEnvCtx, kyberEncSymAddr]
  rw [← cst2540_bytes_eq]
  have hZ : RODataAtomLoaded zetaAtom pl ⊢
      ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaAtom.bytes ∗
      ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaAtom.bytes ∗
      ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaAtom.bytes :=
    hdupZ.trans (AtomSep.sepConj_mono (rodata_to_ptsTo rfl zetaAtom_bytes_len (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl zetaAtom_bytes_len (by decide))
        (rodata_to_ptsTo rfl zetaAtom_bytes_len (by decide))))
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono hZ (
      AtomSep.sepConj_mono (rodata_to_ptsTo rfl keccakRcAtom_bytes_len (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (AtomSep.sepConj_mono (rodata_to_ptsTo rfl rfl (by decide))
      (rodata_to_ptsTo rfl rfl (by decide)))))))))))))))))))))))))))))))))))))))) ?_
  sep_perm

/-! ## 3. Callee Contract Discharges (`memset`, `memcpy`, `keccak2_*`) -/

private theorem kyberEnc_callees_mem_iff (desc : Arm64AtomCalleeDesc) :
    desc ∈ mlkemV5KyberEnc_hints.callees →
      (desc.sym = 0 ∧ desc.ccId = 1 ∧ desc.target = .atom { unit := "libcrux_ml_kem", idx := 6 } 0 ∧ desc.addend = 0 ∧ desc.flavor = .sysv) ∨
      (desc.sym = 1 ∧ desc.ccId = 1 ∧ desc.target = .atom { unit := "libcrux_ml_kem", idx := 4 } 0 ∧ desc.addend = 0 ∧ desc.flavor = .sysv) ∨
      (desc.sym = 2 ∧ desc.ccId = 1 ∧ desc.target = .sym "memset" false ∧ desc.addend = 0 ∧ desc.flavor = .sysv) ∨
      (desc.sym = 4 ∧ desc.ccId = 1 ∧ desc.target = .sym "memcpy" false ∧ desc.addend = 0 ∧ desc.flavor = .sysv) ∨
      (desc.sym = 11 ∧ desc.ccId = 2 ∧ desc.target = .atom { unit := "libcrux_ml_kem", idx := 5 } 0 ∧ desc.addend = 0 ∧ desc.flavor = .sysv) := by
  have hall : (mlkemV5KyberEnc_hints.callees.all fun d =>
      (d.sym == 0 && d.ccId == 1 && d.target == .atom { unit := "libcrux_ml_kem", idx := 6 } 0 && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 1 && d.ccId == 1 && d.target == .atom { unit := "libcrux_ml_kem", idx := 4 } 0 && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 2 && d.ccId == 1 && d.target == .sym "memset" false && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 4 && d.ccId == 1 && d.target == .sym "memcpy" false && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 11 && d.ccId == 2 && d.target == .atom { unit := "libcrux_ml_kem", idx := 5 } 0 && d.addend == 0 && d.flavor == .sysv)) = true := by
    decide
  intro hmem
  have h1 := List.all_eq_true.mp hall desc hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  have hflv : ∀ f : AbiFlavor, (f == .sysv) = true → f = .sysv := by
    intro f hf; cases f
    · rfl
    · exact absurd hf (by decide)
    · exact absurd hf (by decide)
  rcases h1 with ((((⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩) | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩) | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩) | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩)
  · left; exact ⟨a, b, c, d, hflv _ e⟩
  · right; left; exact ⟨a, b, c, d, hflv _ e⟩
  · right; right; left; exact ⟨a, b, c, d, hflv _ e⟩
  · right; right; right; left; exact ⟨a, b, c, d, hflv _ e⟩
  · right; right; right; right; exact ⟨a, b, c, d, hflv _ e⟩

private theorem ccTable_lookup_1 {cc : CallConv Arm64Loc}
    (h : mlkemV5KyberEnc_ccTable.lookup 1 = some cc) :
    cc = CallConv.mk [.x0, .x1, .x2] [.x0] Arm64Loc.aapcs64Preserved
      [.int .w64, .int .w64, .int .w64] [.int .w64] 16 false := by
  change some _ = some cc at h
  exact (Option.some.inj h).symm

private theorem ccTable_lookup_2 {cc : CallConv Arm64Loc}
    (h : mlkemV5KyberEnc_ccTable.lookup 2 = some cc) :
    cc = CallConv.mk [.x0, .x1, .x2, .x3, .x4] [.x0] Arm64Loc.aapcs64Preserved
      [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64] [.int .w64] 16 false := by
  change some _ = some cc at h
  exact (Option.some.inj h).symm

private theorem kyberEnc_memset_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dstBs : List (BitVec 8)) :
    (kyberEncEnvCtx onExit pl).calls 2 1 (kyberEncMemsetFullV4Spec 1 dstBs) := by
  intro desc calleeCc sig hmem hsym hcc hlook hsig
  rcases kyberEnc_callees_mem_iff desc hmem with
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, htgt, hadd, hflav⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · exact absurd (hsym.symm.trans h0) (by decide)
  · exact absurd (hsym.symm.trans h0) (by decide)
  · rw [hflav] at hsig
    rw [htgt, hadd]
    refine ⟨rfl, ?_⟩
    simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_ofInt_zero,
      BitVec.add_zero]
    have hccEq := ccTable_lookup_1 hlook
    subst hccEq
    refine abiCallOk_seam_fnSpecAt hsig (Nat.zero_le _) ?_ ?_ (kyberCtx_memset_ok hpl dstBs)
    · intro rb
      simp [kyberEncMemsetFullV4Spec, readCallConvArgs, Arm64Loc.readMachineRegs,
        MachineRegs.readGpr, VerifiedLibraries.MuslRust.memsetSpec]
      exact .rfl
    · intro rb rb'
      simp [kyberEncMemsetFullV4Spec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs,
        MachineRegs.readGpr, VerifiedLibraries.MuslRust.memsetSpec]
      exact AtomSep.sepConj_mono_right _ (pure_elim fun h => AtomSep.pure_intro (by simp [h]))
  · exact absurd (hsym.symm.trans h0) (by decide)
  · exact absurd (hsym.symm.trans h0) (by decide)

private theorem kyberEnc_memcpy_full_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dstBs srcBs : List (BitVec 8)) :
    (kyberEncEnvCtx onExit pl).calls 4 1 (memcpyFullV4Spec 1 .full dstBs srcBs) := by
  intro desc calleeCc sig hmem hsym hcc hlook hsig
  rcases kyberEnc_callees_mem_iff desc hmem with
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, htgt, hadd, hflav⟩ | ⟨h0, _⟩
  · exact absurd (hsym.symm.trans h0) (by decide)
  · exact absurd (hsym.symm.trans h0) (by decide)
  · exact absurd (hsym.symm.trans h0) (by decide)
  · rw [hflav] at hsig
    rw [htgt, hadd]
    refine ⟨rfl, ?_⟩
    simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_ofInt_zero,
      BitVec.add_zero]
    have hccEq := ccTable_lookup_1 hlook
    subst hccEq
    refine abiCallOk_seam_fnSpecAt hsig (Nat.zero_le _) ?_ ?_ (kyberCtx_memcpy_ok hpl .full dstBs srcBs)
    · intro rb
      simp [memcpyFullV4Spec, readCallConvArgs, Arm64Loc.readMachineRegs,
        MachineRegs.readGpr, VerifiedLibraries.MuslRust.memcpySpec]
      exact .rfl
    · intro rb rb'
      simp [memcpyFullV4Spec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs,
        MachineRegs.readGpr, VerifiedLibraries.MuslRust.memcpySpec]
      exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        (pure_elim fun h => AtomSep.pure_intro (by simp [h])))
  · exact absurd (hsym.symm.trans h0) (by decide)

private theorem kyberEnc_memcpy_uninit_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (srcBs : List (BitVec 8)) :
    (kyberEncEnvCtx onExit pl).calls 4 1 (memcpyUninitV4Spec 1 .full srcBs) := by
  intro desc calleeCc sig hmem hsym hcc hlook hsig
  rcases kyberEnc_callees_mem_iff desc hmem with
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, htgt, hadd, hflav⟩ | ⟨h0, _⟩
  · exact absurd (hsym.symm.trans h0) (by decide)
  · exact absurd (hsym.symm.trans h0) (by decide)
  · exact absurd (hsym.symm.trans h0) (by decide)
  · rw [hflav] at hsig
    rw [htgt, hadd]
    refine ⟨rfl, ?_⟩
    simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_ofInt_zero,
      BitVec.add_zero]
    have hccEq := ccTable_lookup_1 hlook
    subst hccEq
    refine abiCallOk_seam_fnSpecAt hsig (Nat.zero_le _) ?_ ?_ (kyberCtx_memcpy_uninit_ok hpl .full srcBs)
    · intro rb
      simp [memcpyUninitV4Spec, readCallConvArgs, Arm64Loc.readMachineRegs,
        MachineRegs.readGpr, VerifiedLibraries.MuslRust.memcpyUninitSpec]
      exact .rfl
    · intro rb rb'
      simp [memcpyUninitV4Spec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs,
        MachineRegs.readGpr, VerifiedLibraries.MuslRust.memcpyUninitSpec]
      exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        (pure_elim fun h => AtomSep.pure_intro (by simp [h])))
  · exact absurd (hsym.symm.trans h0) (by decide)

private theorem kyberEnc_keccak136_06_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) :
    KyberEncKeccak136_06Ok (kyberEncEnvCtx onExit pl) := by
  intro dq msgPtr msg hlen
  let spec : V4CallSpec SepProp := {
    cc := 1
    pre := fun args =>
      let descPtr := (args.getD 0 (.int .w64 0#64)).as64
      let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
      let out1Ptr := (args.getD 2 (.int .w64 0#64)).as64
      ptsTo descPtr .full (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
        ptsTo msgPtr dq msg ∗ |==> ptsToUninit out0Ptr 32 ∗ |==> ptsToUninit out1Ptr 32
    post := fun args rets =>
      let descPtr := (args.getD 0 (.int .w64 0#64)).as64
      let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
      let out1Ptr := (args.getD 2 (.int .w64 0#64)).as64
      ptsTo descPtr .full (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
        ptsTo msgPtr dq msg ∗
        ptsTo out0Ptr .full (sha3_256List msg) ∗
        ptsTo out1Ptr .full (sha3_256List msg) ∗
        ⌜∃ r0, rets = [.int .w64 r0]⌝
  }
  refine ⟨spec, ?_, ?_, ?_⟩
  · intro desc calleeCc sig hmem hsym hcc hlook hsig
    rcases kyberEnc_callees_mem_iff desc hmem with
      ⟨_, _, htgt, hadd, hflav⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · have hstk : kyberEncCalleeStack desc = 1040 := by simp [kyberEncCalleeStack, hsym]
      rw [hflav, hstk] at hsig
      rw [htgt, hadd]
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_ofInt_zero,
        BitVec.add_zero]
      have hccEq := ccTable_lookup_1 hlook
      subst hccEq
      have hbase := abiCallOk_bupd_pre (kyberCtx_keccak2_136_06_single_ok (onExit := onExit) hk .full dq msgPtr msg)
      refine abiCallOk_seam_fnSpecAt hsig (Nat.le_refl _) ?_ ?_ hbase
      · intro rb
        dsimp only [spec, readCallConvArgs, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
          keccak2_136_06SingleSpec]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]
        refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ ptsTo_extract_u64_bound)).trans ?_
        refine (by sep_perm : _ ⊢
          ⌜msgPtr.toNat + msg.length ≤ 2 ^ 64⌝ ∗
            (ptsTo rb.x0 .full (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
              ptsTo msgPtr dq msg ∗ (|==> ptsToUninit rb.x1 32 ∗ |==> ptsToUninit rb.x2 32))).trans ?_
        refine pure_sepConj_elim_left fun hva => ?_
        refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.bupd_sepConj _ _))).trans ?_
        refine (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)).trans ?_
        refine (AtomSep.bupd_frame_l _ _).trans ?_
        refine AtomSep.bupd_mono ?_
        exact pure_sepConj_intro_left ⟨hlen, hva⟩ (by sep_perm)
      · intro rb rb'
        dsimp only [spec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs,
          MachineRegs.readGpr, keccak2_136_06SingleSpec]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]
        refine (pure_sepConj_intro_left (φ := ∃ r0, [Val.int .w64 rb'.x0] = [Val.int .w64 r0])
          ⟨rb'.x0, rfl⟩ .rfl).trans ?_
        sep_perm
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
  · intro descPtr out0Ptr out1Ptr
    simp only [spec, List.getD, keccakSlicePairBytes]
    sep_frame
  · intro descPtr out0Ptr out1Ptr rets
    simp only [spec, List.getD, keccakSlicePairBytes]
    sep_frame

private theorem kyberEnc_keccak72_06_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) :
    KyberEncKeccak72_06Ok (kyberEncEnvCtx onExit pl) := by
  intro msgPtr msg oldOut0 oldOut1 hmsg h0 h1
  let spec : V4CallSpec SepProp := {
    cc := 1
    pre := fun args =>
      let descPtr := (args.getD 0 (.int .w64 0#64)).as64
      let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
      let out1Ptr := (args.getD 2 (.int .w64 0#64)).as64
      ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
        ptsTo msgPtr .full msg ∗ ptsTo out0Ptr .full oldOut0 ∗ ptsTo out1Ptr .full oldOut1
    post := fun args rets =>
      let descPtr := (args.getD 0 (.int .w64 0#64)).as64
      let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
      let out1Ptr := (args.getD 2 (.int .w64 0#64)).as64
      ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
        ptsTo msgPtr .full msg ∗
        ptsTo out0Ptr .full (sha3_512List msg) ∗
        ptsTo out1Ptr .full (sha3_512List msg) ∗
        ⌜∃ r0, rets = [.int .w64 r0]⌝
  }
  refine ⟨spec, ?_, fun _ _ _ => .rfl, fun _ _ _ _ => .rfl⟩
  intro desc calleeCc sig hmem hsym hcc hlook hsig
  rcases kyberEnc_callees_mem_iff desc hmem with
    ⟨h0, _⟩ | ⟨_, _, htgt, hadd, hflav⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · exact absurd (hsym.symm.trans h0) (by decide)
  · have hstk : kyberEncCalleeStack desc = 720 := by simp [kyberEncCalleeStack, hsym]
    rw [hflav, hstk] at hsig
    rw [htgt, hadd]
    refine ⟨rfl, ?_⟩
    simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_ofInt_zero,
      BitVec.add_zero]
    have hccEq := ccTable_lookup_1 hlook
    subst hccEq
    have hbase := abiCallOk_bupd_pre (kyberCtx_keccak2_72_06_single_ok (onExit := onExit) hk .full .full msgPtr msg)
    refine abiCallOk_seam_fnSpecAt hsig (Nat.le_refl _) ?_ ?_ hbase
    · intro rb
      dsimp only [spec, readCallConvArgs, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
        keccak2_72_06SingleSpec, keccakSlicePairBytes]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, hmsg]
      refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ ptsTo_extract_u64_bound)).trans ?_
      refine (by sep_perm : _ ⊢
        ⌜msgPtr.toNat + msg.length ≤ 2 ^ 64⌝ ∗
          (ptsTo rb.x0 .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
            ptsTo msgPtr .full msg ∗ (ptsTo rb.x1 .full oldOut0 ∗ ptsTo rb.x2 .full oldOut1))).trans ?_
      refine pure_sepConj_elim_left fun hva => ?_
      have hu0 : ptsTo rb.x1 .full oldOut0 ⊢ |==> ptsToUninit rb.x1 64 := by
        rw [← h0]; exact AtomSep.ptsTo_uninit_of_full rb.x1 oldOut0
      have hu1 : ptsTo rb.x2 .full oldOut1 ⊢ |==> ptsToUninit rb.x2 64 := by
        rw [← h1]; exact AtomSep.ptsTo_uninit_of_full rb.x2 oldOut1
      refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        ((AtomSep.sepConj_mono hu0 hu1).trans (AtomSep.bupd_sepConj _ _)))).trans ?_
      refine (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)).trans ?_
      refine (AtomSep.bupd_frame_l _ _).trans ?_
      refine AtomSep.bupd_mono ?_
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
    · intro rb rb'
      dsimp only [spec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs,
        MachineRegs.readGpr, keccak2_72_06SingleSpec, keccakSlicePairBytes]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, hmsg]
      refine (pure_sepConj_intro_left (φ := ∃ r0, [Val.int .w64 rb'.x0] = [Val.int .w64 r0])
        ⟨rb'.x0, rfl⟩ .rfl).trans ?_
      sep_perm
  · exact absurd (hsym.symm.trans h0) (by decide)
  · exact absurd (hsym.symm.trans h0) (by decide)
  · exact absurd (hsym.symm.trans h0) (by decide)

private theorem kyberEnc_keccak136_1f_128_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) :
    KyberEncKeccak136_1fOk (kyberEncEnvCtx onExit pl) := by
  intro dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1 hm0 hm1 ho0 ho1 hp0 hp1
  let spec : V4CallSpec SepProp := {
    cc := 2
    pre := fun args =>
      let descPtr := (args.getD 0 (.int .w64 0#64)).as64
      let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
      let out0Len := (args.getD 2 (.int .w64 0#64)).as64
      let out1Ptr := (args.getD 3 (.int .w64 0#64)).as64
      let out1Len := (args.getD 4 (.int .w64 0#64)).as64
      ⌜out0Len = 128#64 ∧ out1Len = 128#64⌝ ∗
        ptsTo descPtr .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
        ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
        ptsTo out0Ptr .full oldOut0 ∗ ptsTo out1Ptr .full oldOut1
    post := fun args rets =>
      let descPtr := (args.getD 0 (.int .w64 0#64)).as64
      let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
      let out1Ptr := (args.getD 3 (.int .w64 0#64)).as64
      ptsTo descPtr .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
        ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
        ptsTo out0Ptr .full (shake256List 128 msg0) ∗
        ptsTo out1Ptr .full (shake256List 128 msg1) ∗
        ⌜∃ rv, rets = [rv]⌝
  }
  refine ⟨spec, ?_, ?_, ?_⟩
  · intro desc calleeCc sig hmem hsym hcc hlook hsig
    rcases kyberEnc_callees_mem_iff desc hmem with
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, htgt, hadd, hflav⟩
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
    · have hstk : kyberEncCalleeStack desc = 1136 := by simp [kyberEncCalleeStack, hsym]
      rw [hflav, hstk] at hsig
      rw [htgt, hadd]
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_ofInt_zero,
        BitVec.add_zero]
      have hccEq := ccTable_lookup_2 hlook
      subst hccEq
      have hbase := abiCallOk_bupd_pre (kyberCtx_keccak2_136_1f_ok (onExit := onExit) hk 128 .full dq0 dq1 p0 p1 msg0 msg1)
      refine abiCallOk_seam_fnSpecAt hsig (Nat.le_refl _) ?_ ?_ hbase
      · intro rb
        dsimp only [spec, readCallConvArgs, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
          keccak2_136_1fSpec, keccakSlicePairBytes]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, hm0, hm1]
        refine pure_sepConj_elim_left fun ⟨hx2, hx4⟩ => ?_
        have hu0 : ptsTo rb.x1 .full oldOut0 ⊢ |==> ptsToUninit rb.x1 128 := by
          rw [← ho0]; exact AtomSep.ptsTo_uninit_of_full rb.x1 oldOut0
        have hu1 : ptsTo rb.x3 .full oldOut1 ⊢ |==> ptsToUninit rb.x3 128 := by
          rw [← ho1]; exact AtomSep.ptsTo_uninit_of_full rb.x3 oldOut1
        refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_right _
            ((AtomSep.sepConj_mono hu0 hu1).trans (AtomSep.bupd_sepConj _ _))))).trans ?_
        refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.bupd_frame_l _ _))).trans ?_
        refine (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)).trans ?_
        refine (AtomSep.bupd_frame_l _ _).trans ?_
        refine AtomSep.bupd_mono ?_
        exact pure_sepConj_intro_left ⟨Or.inr trivial, hx2, hx4, trivial, by omega, hp0, hp1⟩ (by sep_perm)
      · intro rb rb'
        dsimp only [spec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs,
          MachineRegs.readGpr, keccak2_136_1fSpec, keccakSlicePairBytes]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, hm0, hm1]
        refine (pure_sepConj_intro_left (φ := ∃ rv, [Val.int .w64 rb'.x0] = [rv])
          ⟨.int .w64 rb'.x0, rfl⟩ .rfl).trans ?_
        sep_perm
  · intro descPtr out0Ptr out1Ptr _ _ _
    simp only [spec, List.getD]
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ .rfl
  · intro descPtr out0Ptr out1Ptr rets
    simp only [spec, List.getD]
    exact .rfl

private theorem kyberEnc_keccak136_1f_32_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) :
    KyberEncKeccak136_1f32Ok (kyberEncEnvCtx onExit pl) := by
  intro msgPtr msg oldOut0 oldOut1 hmsg ho0 ho1 hmp
  let spec : V4CallSpec SepProp := {
    cc := 2
    pre := fun args =>
      let descPtr := (args.getD 0 (.int .w64 0#64)).as64
      let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
      let out0Len := (args.getD 2 (.int .w64 0#64)).as64
      let out1Ptr := (args.getD 3 (.int .w64 0#64)).as64
      let out1Len := (args.getD 4 (.int .w64 0#64)).as64
      ⌜out0Len = 32#64 ∧ out1Len = 32#64⌝ ∗
        ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
        ptsTo msgPtr .full msg ∗ ptsTo out0Ptr .full oldOut0 ∗ ptsTo out1Ptr .full oldOut1
    post := fun args rets =>
      let descPtr := (args.getD 0 (.int .w64 0#64)).as64
      let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
      let out1Ptr := (args.getD 3 (.int .w64 0#64)).as64
      ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
        ptsTo msgPtr .full msg ∗
        ptsTo out0Ptr .full (shake256List 32 msg) ∗
        ptsTo out1Ptr .full (shake256List 32 msg) ∗
        ⌜∃ r0, rets = [.int .w64 r0]⌝
  }
  refine ⟨spec, ?_, ?_, ?_⟩
  · intro desc calleeCc sig hmem hsym hcc hlook hsig
    rcases kyberEnc_callees_mem_iff desc hmem with
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, htgt, hadd, hflav⟩
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
    · exact absurd (hsym.symm.trans h0) (by decide)
    · have hstk : kyberEncCalleeStack desc = 1136 := by simp [kyberEncCalleeStack, hsym]
      rw [hflav, hstk] at hsig
      rw [htgt, hadd]
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_ofInt_zero,
        BitVec.add_zero]
      have hccEq := ccTable_lookup_2 hlook
      subst hccEq
      have hbase := abiCallOk_bupd_pre (kyberCtx_keccak2_136_1f_single_ok (onExit := onExit) hk 32 .full .full msgPtr msg)
      refine abiCallOk_seam_fnSpecAt hsig (Nat.le_refl _) ?_ ?_ hbase
      · intro rb
        dsimp only [spec, readCallConvArgs, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
          keccak2_136_1fSingleSpec, keccakSlicePairBytes]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, hmsg]
        refine pure_sepConj_elim_left fun ⟨hx2, hx4⟩ => ?_
        have hu0 : ptsTo rb.x1 .full oldOut0 ⊢ |==> ptsToUninit rb.x1 32 := by
          rw [← ho0]; exact AtomSep.ptsTo_uninit_of_full rb.x1 oldOut0
        have hu1 : ptsTo rb.x3 .full oldOut1 ⊢ |==> ptsToUninit rb.x3 32 := by
          rw [← ho1]; exact AtomSep.ptsTo_uninit_of_full rb.x3 oldOut1
        refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          ((AtomSep.sepConj_mono hu0 hu1).trans (AtomSep.bupd_sepConj _ _)))).trans ?_
        refine (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)).trans ?_
        refine (AtomSep.bupd_frame_l _ _).trans ?_
        refine AtomSep.bupd_mono ?_
        exact pure_sepConj_intro_left ⟨Or.inl trivial, hx2, hx4, by omega, hmp⟩ (by sep_perm)
      · intro rb rb'
        dsimp only [spec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs,
          MachineRegs.readGpr, keccak2_136_1fSingleSpec, keccakSlicePairBytes]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, hmsg]
        refine (pure_sepConj_intro_left (φ := ∃ r0, [Val.int .w64 rb'.x0] = [Val.int .w64 r0])
          ⟨rb'.x0, rfl⟩ .rfl).trans ?_
        sep_perm
  · intro descPtr out0Ptr out1Ptr _ _ _
    simp only [spec, List.getD]
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ .rfl
  · intro descPtr out0Ptr out1Ptr rets
    simp only [spec, List.getD]
    exact .rfl

private theorem kyberEnc_memset_ok_from_full {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberEncMemsetOk (kyberEncEnvCtx onExit pl) := by
  intro oldBs hlen
  refine ⟨kyberEncMemsetFullV4Spec 1 oldBs, kyberEnc_memset_call_ok hpl oldBs, ?_, ?_⟩
  · intro dst hdst
    simp only [kyberEncMemsetFullV4Spec, List.getD]
    exact pure_sepConj_intro_left ⟨hlen, hdst⟩ .rfl
  · intro dst rets
    simp only [kyberEncMemsetFullV4Spec, List.getD]
    exact .rfl

private theorem kyberEnc_memcpy_ok_from_full {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberEncMemcpyOk (kyberEncEnvCtx onExit pl) := by
  intro dstBs srcBs hdst hsrc
  refine ⟨memcpyFullV4Spec 1 .full dstBs srcBs, kyberEnc_memcpy_full_call_ok hpl dstBs srcBs, ?_, ?_⟩
  · intro dst src hd hs
    simp only [memcpyFullV4Spec, List.getD]
    exact pure_sepConj_intro_left ⟨hdst, hsrc, hd, hs⟩ .rfl
  · intro dst src rets
    simp only [memcpyFullV4Spec, List.getD]
    exact .rfl

private theorem kyberEnc_sample_memset_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberEncSampleMemsetOk (kyberEncEnvCtx onExit pl) := by
  intro n oldBs hlen hn
  refine ⟨kyberEncMemsetFullV4Spec 1 oldBs, kyberEnc_memset_call_ok hpl oldBs, ?_, ?_⟩
  · intro dst hdst
    rcases hn with rfl | rfl <;> (
      simp only [kyberEncMemsetFullV4Spec, List.getD]
      exact pure_sepConj_intro_left ⟨hlen, hdst⟩ .rfl)
  · intro dst rets
    rcases hn with rfl | rfl <;> (
      simp only [kyberEncMemsetFullV4Spec, List.getD]
      exact .rfl)

private theorem kyberEnc_sample_memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberEncSampleMemcpyOk (kyberEncEnvCtx onExit pl) := by
  intro n dstBs srcBs hdst hsrc hn
  refine ⟨memcpyFullV4Spec 1 .full dstBs srcBs, kyberEnc_memcpy_full_call_ok hpl dstBs srcBs, ?_, ?_⟩
  · intro dst src hd hs
    rcases hn with rfl | rfl <;> (
      simp only [memcpyFullV4Spec, List.getD]
      exact pure_sepConj_intro_left ⟨hdst, hsrc, hd, hs⟩ .rfl)
  · intro dst src rets
    simp only [memcpyFullV4Spec, List.getD]
    exact .rfl

private theorem kyberEnc_memcpy10272_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberEncMemcpy10272Ok (kyberEncEnvCtx onExit pl) := by
  intro dstBs srcBs hdst hsrc
  refine ⟨memcpyFullV4Spec 1 .full dstBs srcBs, kyberEnc_memcpy_full_call_ok hpl dstBs srcBs, ?_, ?_⟩
  · intro dst src hd hs
    simp only [memcpyFullV4Spec, List.getD]
    exact pure_sepConj_intro_left ⟨hdst, hsrc, hd, hs⟩ .rfl
  · intro dst src rets
    simp only [memcpyFullV4Spec, List.getD]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (pure_elim fun h => AtomSep.pure_intro ⟨.int .w64 dst, h⟩))

private theorem kyberEnc_memset1568_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberEncMemset1568Ok (kyberEncEnvCtx onExit pl) := by
  intro oldBs hlen
  refine ⟨kyberEncMemsetFullV4Spec 1 oldBs, kyberEnc_memset_call_ok hpl oldBs, ?_, ?_⟩
  · intro dst hdst
    simp only [kyberEncMemsetFullV4Spec, List.getD]
    exact pure_sepConj_intro_left ⟨hlen, hdst⟩ .rfl
  · intro dst rets
    simp only [kyberEncMemsetFullV4Spec, List.getD]
    exact AtomSep.sepConj_mono_right _
      (pure_elim fun h => AtomSep.pure_intro ⟨.int .w64 dst, h⟩)

private theorem kyberEnc_memset2048_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberEncMemset2048Ok (kyberEncEnvCtx onExit pl) := by
  intro oldBs hlen
  refine ⟨kyberEncMemsetFullV4Spec 1 oldBs, kyberEnc_memset_call_ok hpl oldBs, ?_, ?_⟩
  · intro dst hdst
    simp only [kyberEncMemsetFullV4Spec, List.getD]
    exact pure_sepConj_intro_left ⟨hlen, hdst⟩ .rfl
  · intro dst rets
    simp only [kyberEncMemsetFullV4Spec, List.getD]
    exact AtomSep.sepConj_mono_right _
      (pure_elim fun h => AtomSep.pure_intro ⟨.int .w64 dst, h⟩)

private theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx
      { spec with pre := fun rb => ctx ∗ spec.pre rb } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hok rb cap hsp hcap)
  dsimp only
  conv_lhs => rw [AtomSep.pers_dup ctx]
  sep_perm

private theorem ab0_mod16_of_layout {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout mlkemV5KyberEnc_hints.frameSize mlkemV5KyberEnc_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hLay with ⟨sp0, hsp0, rfl⟩
  change (sp0 + (-33152#64)).toNat % 16 = 0
  have h1 : ((-33152#64 : BitVec 64)).toNat % 16 = 0 := by decide
  rw [BitVec.toNat_add]
  omega

private theorem planKeptRes_kyberEnc_eq (ab : AllocaId → BitVec 64) :
    ProofLib.Core.V5.planKeptRes ProofLib.Arm64.V4.arm64V4Arch.logic
      mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab =
      (ptsToUninit (ab 0) 32992 ∗ emp) ∗ emp := by
  have hallocas : mlkemV5KyberEnc_l1.allocas = [{ size := 32992, align := 16 }] := rfl
  have hpart : (ProofLib.Core.V5.fillGaps 0 32992
      (ProofLib.Core.V5.collectSlotPieces 0 (keptAllocaPlan 32992))).getD [] =
      [.kept 0 0 32992] := rfl
  rw [hallocas]
  simp only [ProofLib.Core.V5.planKeptRes, ProofLib.Core.V5.allSlotPartitions,
    ProofLib.Core.V5.buildSlotPartition, List.zipIdx, List.map, List.foldr,
    ProofLib.Arm64.V4.arm64V4Arch, keptAllocaPlan]
  change ProofLib.Core.V5.slotKeptRes AtomSep.IPM.instIpmLogicAtomSep (ab 0)
      ((ProofLib.Core.V5.fillGaps 0 32992
        (ProofLib.Core.V5.collectSlotPieces 0 (keptAllocaPlan 32992))).getD []) ∗ emp =
    (ptsToUninit (ab 0) 32992 ∗ emp) ∗ emp
  rw [hpart]
  simp [ProofLib.Core.V5.slotKeptRes]

private theorem kyberEnc_l1_entry : mlkemV5KyberEnc_l1.entry = 0 := rfl

private theorem initRegs_keptPlan : ProofLib.Core.V5.initRegs (keptAllocaPlan 32992) = [] := rfl

private theorem kyberEnc_stackNeed_le : mlkemV5KyberEnc_hints.frameSize + 1136 ≤ 34288 := by
  decide

private theorem kyberEnc_ct_ss_eq
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    let m := sha3_256List rand.toList
    let hPk := sha3_256List pk.toList
    let kr := sha3_512List (m ++ hPk)
    let kBar := kr.take 32
    let coins := kr.drop 32
    let ft0 := byteDecodeMod 12 ((pk.toList.drop 0).take 384)
    let ft1 := byteDecodeMod 12 ((pk.toList.drop 384).take 384)
    let ft2 := byteDecodeMod 12 ((pk.toList.drop 768).take 384)
    let ft3 := byteDecodeMod 12 ((pk.toList.drop 1152).take 384)
    let fr0 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [0#8])))
    let fr1 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [1#8])))
    let fr2 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [2#8])))
    let fr3 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [3#8])))
    let aTrans := sampleMatrixWith sampleNtt 4 ((pk.toList.drop 1536).take 32) false
    let ct1 :=
      compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) #[fr0, fr1, fr2, fr3]))
        (samplePolyCbd2 (shake256List 128 (coins ++ [4#8])))) ++
      compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) #[fr0, fr1, fr2, fr3]))
        (samplePolyCbd2 (shake256List 128 (coins ++ [5#8])))) ++
      compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) #[fr0, fr1, fr2, fr3]))
        (samplePolyCbd2 (shake256List 128 (coins ++ [6#8])))) ++
      compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) #[fr0, fr1, fr2, fr3]))
        (samplePolyCbd2 (shake256List 128 (coins ++ [7#8]))))
    let ct2 := compressAndEncode 5
      (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3]))
        (samplePolyCbd2 (shake256List 128 (coins ++ [8#8])))) (decodeAndDecompress 1 m))
    let ct := ct1 ++ ct2
    let ss := shake256List 32 (kBar ++ sha3_256List ct)
    ct ++ ss = (CryptoGames.MLKEM.kyber1024EncapsVec pk rand).1.toList ++
      (CryptoGames.MLKEM.kyber1024EncapsVec pk rand).2.toList := by
  intro m hPk kr kBar coins ft0 ft1 ft2 ft3 fr0 fr1 fr2 fr3 aTrans ct1 ct2 ct ss
  have hkrLen : kr.length = 64 := sha3_512List_length (m ++ hPk)
  have hCoinsLen : coins.length = 32 := by simp [coins, hkrLen]
  have hCoinsTake : coins.take 32 = coins := List.take_of_length_le (by omega)
  have hpure := (kyber1024Encaps_pipeline_eq pk rand).2.2.1
  simpa [m, hPk, kr, kBar, coins, hCoinsTake, ft0, ft1, ft2, ft3, fr0, fr1, fr2, fr3,
    aTrans, ct1, ct2, ct, ss] using hpure

private theorem array4_getD_0 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 0 z = a := rfl
private theorem array4_getD_1 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 1 z = b := rfl
private theorem array4_getD_2 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 2 z = c := rfl
private theorem array4_getD_3 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 3 z = d := rfl

private theorem kyberEnc_ct1_eq
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32)
    (aMat16 : Fin 4 → Fin 4 → Poly16)
    (haMat_rep : ∀ i j : Fin 4,
      PolyBounded16 3328 (aMat16 i j) ∧
      PolyRepresents (aMat16 i j)
        (((sampleMatrixWith sampleNtt 4 ((pk.toList.drop 1536).take 32) false).getD i.val #[]).getD
          j.val zeroPoly)) :
    let m := sha3_256List rand.toList
    let hPk := sha3_256List pk.toList
    let kr := sha3_512List (m ++ hPk)
    let coins := kr.drop 32
    let fr0 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [0#8])))
    let fr1 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [1#8])))
    let fr2 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [2#8])))
    let fr3 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [3#8])))
    let aTrans := sampleMatrixWith sampleNtt 4 ((pk.toList.drop 1536).take 32) false
    kyberEncSer11PolyBytes
      (kyberEncUPoly (aMat16 0 0) (aMat16 0 1) (aMat16 0 2) (aMat16 0 3)
        (kyberEncRHat coins 0) (kyberEncRHat coins 1)
        (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins 0)) ++
    kyberEncSer11PolyBytes
      (kyberEncUPoly (aMat16 1 0) (aMat16 1 1) (aMat16 1 2) (aMat16 1 3)
        (kyberEncRHat coins 0) (kyberEncRHat coins 1)
        (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins 1)) ++
    kyberEncSer11PolyBytes
      (kyberEncUPoly (aMat16 2 0) (aMat16 2 1) (aMat16 2 2) (aMat16 2 3)
        (kyberEncRHat coins 0) (kyberEncRHat coins 1)
        (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins 2)) ++
    kyberEncSer11PolyBytes
      (kyberEncUPoly (aMat16 3 0) (aMat16 3 1) (aMat16 3 2) (aMat16 3 3)
        (kyberEncRHat coins 0) (kyberEncRHat coins 1)
        (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins 3)) =
    compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) #[fr0, fr1, fr2, fr3]))
      (samplePolyCbd2 (shake256List 128 (coins ++ [4#8])))) ++
    compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) #[fr0, fr1, fr2, fr3]))
      (samplePolyCbd2 (shake256List 128 (coins ++ [5#8])))) ++
    compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) #[fr0, fr1, fr2, fr3]))
      (samplePolyCbd2 (shake256List 128 (coins ++ [6#8])))) ++
    compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) #[fr0, fr1, fr2, fr3]))
      (samplePolyCbd2 (shake256List 128 (coins ++ [7#8])))) := by
  intro m hPk kr coins fr0 fr1 fr2 fr3 aTrans
  have hkrLen : kr.length = 64 := sha3_512List_length (m ++ hPk)
  have hCoinsLen : coins.length = 32 := by simp [coins, hkrLen]
  have ⟨hrSpec, he1Spec, _⟩ := kyberEncNoise_pure_spec hCoinsLen
  have hr0_b : PolyBounded16 4095 (kyberEncRHat coins 0) :=
    polyBounded16_mono (by omega) (hrSpec 0).2.1
  have hr1_b : PolyBounded16 4095 (kyberEncRHat coins 1) :=
    polyBounded16_mono (by omega) (hrSpec 1).2.1
  have hr2_b : PolyBounded16 4095 (kyberEncRHat coins 2) :=
    polyBounded16_mono (by omega) (hrSpec 2).2.1
  have hr3_b : PolyBounded16 4095 (kyberEncRHat coins 3) :=
    polyBounded16_mono (by omega) (hrSpec 3).2.1
  have hRmap := sampleVecCbd2_4_0_map_ntt hCoinsLen
  have hE1arr := sampleVecCbd2_4_4_eq hCoinsLen
  have hr0_r : PolyRepresents (kyberEncRHat coins 0) fr0 := by
    have h := (hrSpec 0).2.2
    rw [show (0 : Fin 4).val = 0 from rfl, hRmap, array4_getD_0] at h; exact h
  have hr1_r : PolyRepresents (kyberEncRHat coins 1) fr1 := by
    have h := (hrSpec 1).2.2
    rw [show (1 : Fin 4).val = 1 from rfl, hRmap, array4_getD_1] at h; exact h
  have hr2_r : PolyRepresents (kyberEncRHat coins 2) fr2 := by
    have h := (hrSpec 2).2.2
    rw [show (2 : Fin 4).val = 2 from rfl, hRmap, array4_getD_2] at h; exact h
  have hr3_r : PolyRepresents (kyberEncRHat coins 3) fr3 := by
    have h := (hrSpec 3).2.2
    rw [show (3 : Fin 4).val = 3 from rfl, hRmap, array4_getD_3] at h; exact h
  have hCt1Row : ∀ i : Fin 4,
      kyberEncSer11PolyBytes
        (kyberEncUPoly (aMat16 i 0) (aMat16 i 1) (aMat16 i 2) (aMat16 i 3)
          (kyberEncRHat coins 0) (kyberEncRHat coins 1)
          (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins i)) =
      compressAndEncode 11
        (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD i.val #[]) #[fr0, fr1, fr2, fr3]))
          ((sampleVecCbd2 4 coins 4).getD i.val zeroPoly)) := by
    intro i
    have hrow := kyberEncCt1_eq_compressAndEncode
      (polyBounded16_mono (by omega) (haMat_rep i 0).1)
      (polyBounded16_mono (by omega) (haMat_rep i 1).1)
      (polyBounded16_mono (by omega) (haMat_rep i 2).1)
      (polyBounded16_mono (by omega) (haMat_rep i 3).1)
      hr0_b hr1_b hr2_b hr3_b
      (haMat_rep i 0).2 (haMat_rep i 1).2 (haMat_rep i 2).2 (haMat_rep i 3).2
      hr0_r hr1_r hr2_r hr3_r
      (he1Spec i).2.1 (he1Spec i).2.2
    dsimp only at hrow
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hrow
    change kyberEncSer11PolyBytes _ = compressAndEncode 11
      (polyAdd (polyInvNtt (vecDotNtt 4
        #[(aTrans.getD i.val #[]).getD 0 zeroPoly, (aTrans.getD i.val #[]).getD 1 zeroPoly,
          (aTrans.getD i.val #[]).getD 2 zeroPoly, (aTrans.getD i.val #[]).getD 3 zeroPoly]
        #[fr0, fr1, fr2, fr3])) _) at hrow
    rw [vecDotNtt_4_array_eq] at hrow
    exact hrow
  rw [hCt1Row 0, hCt1Row 1, hCt1Row 2, hCt1Row 3, hE1arr]
  rw [show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
      array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3]

private theorem kyberEnc_v5_phase5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32)
    (ab : AllocaId → BitVec 64) (hab : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (sretPtr pkPtr randPtr : BitVec 64)
    (stack256 : List (BitVec 8)) (hLen256 : stack256.length = 32992)
    (aMat16 : Fin 4 → Fin 4 → Poly16)
    (haMat_rep : ∀ i j : Fin 4,
      PolyBounded16 3328 (aMat16 i j) ∧
      PolyRepresents (aMat16 i j)
        (((sampleMatrixWith sampleNtt 4 ((pk.toList.drop 1536).take 32) false).getD i.val #[]).getD
          j.val zeroPoly))
    (hSret256 : (stack256.drop 8).take 8 = leBytes64 sretPtr)
    (hM256 : ∀ p ∈ kyberEncMWordOffs,
      (stack256.drop p.1).take 4 =
        Arm64.leBytes32 (((sha3_256List rand.toList).getD p.2 0#8).zeroExtend 32))
    (hE2_256 : (stack256.drop 1488).take 512 =
      poly16ToBytes (kyberEncE2 ((sha3_512List (sha3_256List rand.toList ++ sha3_256List pk.toList)).drop 32)))
    (hOff2720 : (stack256.drop 2000).take 16 = Generated.Crypto.cst16_off2720Atom.bytes)
    (hOff2730 : (stack256.drop 2032).take 16 = Generated.Crypto.cst16_off2730Atom.bytes)
    (hKBar256 : (stack256.drop 2544).take 32 =
      (sha3_512List (sha3_256List rand.toList ++ sha3_256List pk.toList)).take 32)
    (hT0_256 : (stack256.drop 10800).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((pk.toList.drop 0).take 384)).map (fun x => BitVec.ofNat 16 x)))
    (hT1_256 : (stack256.drop 11312).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((pk.toList.drop 384).take 384)).map (fun x => BitVec.ofNat 16 x)))
    (hT2_256 : (stack256.drop 11824).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((pk.toList.drop 768).take 384)).map (fun x => BitVec.ofNat 16 x)))
    (hT3_256 : (stack256.drop 12336).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((pk.toList.drop 1152).take 384)).map (fun x => BitVec.ofNat 16 x)))
    (hCt1_256 :
      let coins := (sha3_512List (sha3_256List rand.toList ++ sha3_256List pk.toList)).drop 32
      (stack256.drop 23152).take 1408 =
        kyberEncSer11PolyBytes
          (kyberEncUPoly (aMat16 0 0) (aMat16 0 1) (aMat16 0 2) (aMat16 0 3)
            (kyberEncRHat coins 0) (kyberEncRHat coins 1)
            (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins 0)) ++
        kyberEncSer11PolyBytes
          (kyberEncUPoly (aMat16 1 0) (aMat16 1 1) (aMat16 1 2) (aMat16 1 3)
            (kyberEncRHat coins 0) (kyberEncRHat coins 1)
            (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins 1)) ++
        kyberEncSer11PolyBytes
          (kyberEncUPoly (aMat16 2 0) (aMat16 2 1) (aMat16 2 2) (aMat16 2 3)
            (kyberEncRHat coins 0) (kyberEncRHat coins 1)
            (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins 2)) ++
        kyberEncSer11PolyBytes
          (kyberEncUPoly (aMat16 3 0) (aMat16 3 1) (aMat16 3 2) (aMat16 3 3)
            (kyberEncRHat coins 0) (kyberEncRHat coins 1)
            (kyberEncRHat coins 2) (kyberEncRHat coins 3) (kyberEncE1 coins 3)))
    (hR_256 : ∀ i : Fin 4,
      (stack256.drop (24768 + 512 * i.val)).take 512 =
        poly16ToBytes (kyberEncRHat
          ((sha3_512List (sha3_256List rand.toList ++ sha3_256List pk.toList)).drop 32) i)) :
    (ptsTo (ab 0) .full stack256 ∗ ptsToUninit sretPtr 1600 ∗
      kyberEncReencVRoSep (kyberEncEnvCtx onExit pl)
        ((kyberEncEnvCtx onExit pl).symAddr 36) .discarded .discarded .discarded ∗
      (ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        kyberEncReencURoSep (kyberEncEnvCtx onExit pl)
          ((kyberEncEnvCtx onExit pl).symAddr 36) .discarded)) ⊢
      ProofLib.Arm64.V5.arm64WpPromotedBlock (kyberEncEnvCtx onExit pl) {} ab onExit mlkemV5KyberEnc_l1
        (keptAllocaPlan 32992)
        (fun _ => ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo sretPtr .full
            ((CryptoGames.MLKEM.kyber1024EncapsVec pk rand).1.toList ++
              (CryptoGames.MLKEM.kyber1024EncapsVec pk rand).2.toList))
        (fun _ => ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo sretPtr .full
            ((CryptoGames.MLKEM.kyber1024EncapsVec pk rand).1.toList ++
              (CryptoGames.MLKEM.kyber1024EncapsVec pk rand).2.toList))
        256 [.int .w64 (ab 0 + 10800#64), .int .w64 (ab 0 + 33056#64)] [] := by
  let envCtx := kyberEncEnvCtx onExit pl
  let m := sha3_256List rand.toList
  let hPk := sha3_256List pk.toList
  let kr := sha3_512List (m ++ hPk)
  let kBar := kr.take 32
  let coins := kr.drop 32
  have hmLen : m.length = 32 := sha3_256List_length rand.toList
  have hkrLen : kr.length = 64 := sha3_512List_length (m ++ hPk)
  have hkBarLen : kBar.length = 32 := by simp [kBar, hkrLen]
  have hCoinsLen : coins.length = 32 := by simp [coins, hkrLen]
  have ⟨ht0_b, ht0_r⟩ := byteDecodeMod12_poly16_ok ((pk.toList.drop 0).take 384)
  have ⟨ht1_b, ht1_r⟩ := byteDecodeMod12_poly16_ok ((pk.toList.drop 384).take 384)
  have ⟨ht2_b, ht2_r⟩ := byteDecodeMod12_poly16_ok ((pk.toList.drop 768).take 384)
  have ⟨ht3_b, ht3_r⟩ := byteDecodeMod12_poly16_ok ((pk.toList.drop 1152).take 384)
  have ⟨hrSpec, _, he2Spec⟩ := kyberEncNoise_pure_spec hCoinsLen
  have hr0_b : PolyBounded16 4095 (kyberEncRHat coins 0) :=
    polyBounded16_mono (by omega) (hrSpec 0).2.1
  have hr1_b : PolyBounded16 4095 (kyberEncRHat coins 1) :=
    polyBounded16_mono (by omega) (hrSpec 1).2.1
  have hr2_b : PolyBounded16 4095 (kyberEncRHat coins 2) :=
    polyBounded16_mono (by omega) (hrSpec 2).2.1
  have hr3_b : PolyBounded16 4095 (kyberEncRHat coins 3) :=
    polyBounded16_mono (by omega) (hrSpec 3).2.1
  have hRmap := sampleVecCbd2_4_0_map_ntt hCoinsLen
  let fr0 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [0#8])))
  let fr1 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [1#8])))
  let fr2 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [2#8])))
  let fr3 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [3#8])))
  have hr0_r : PolyRepresents (kyberEncRHat coins 0) fr0 := by
    have h := (hrSpec 0).2.2
    rw [show (0 : Fin 4).val = 0 from rfl, hRmap, array4_getD_0] at h; exact h
  have hr1_r : PolyRepresents (kyberEncRHat coins 1) fr1 := by
    have h := (hrSpec 1).2.2
    rw [show (1 : Fin 4).val = 1 from rfl, hRmap, array4_getD_1] at h; exact h
  have hr2_r : PolyRepresents (kyberEncRHat coins 2) fr2 := by
    have h := (hrSpec 2).2.2
    rw [show (2 : Fin 4).val = 2 from rfl, hRmap, array4_getD_2] at h; exact h
  have hr3_r : PolyRepresents (kyberEncRHat coins 3) fr3 := by
    have h := (hrSpec 3).2.2
    rw [show (3 : Fin 4).val = 3 from rfl, hRmap, array4_getD_3] at h; exact h
  let aTrans := sampleMatrixWith sampleNtt 4 ((pk.toList.drop 1536).take 32) false
  let ct1Pure :=
    compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) #[fr0, fr1, fr2, fr3]))
      (samplePolyCbd2 (shake256List 128 (coins ++ [4#8])))) ++
    compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) #[fr0, fr1, fr2, fr3]))
      (samplePolyCbd2 (shake256List 128 (coins ++ [5#8])))) ++
    compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) #[fr0, fr1, fr2, fr3]))
      (samplePolyCbd2 (shake256List 128 (coins ++ [6#8])))) ++
    compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) #[fr0, fr1, fr2, fr3]))
      (samplePolyCbd2 (shake256List 128 (coins ++ [7#8]))))
  have hCt1Eq : (stack256.drop 23152).take 1408 = ct1Pure :=
    hCt1_256.trans (kyberEnc_ct1_eq pk rand aMat16 haMat_rep)
  have hCt1Len : ct1Pure.length = 1408 := by
    simp [ct1Pure, compressAndEncode_length]
  have hReencVCalls : KyberEncReencVCallsOk envCtx :=
    ⟨kyberEnc_memcpy_full_call_ok hpl, kyberEnc_memcpy_uninit_call_ok hpl,
      kyberEnc_keccak136_06_ok hk, kyberEnc_keccak136_1f_32_ok hk⟩
  refine kyberEncV5_reencV_ok hReencVCalls
    (kyberEnc_sym37 pl) (kyberEnc_sym44 pl) (kyberEnc_sym45 pl)
    hab hLen256 hmLen hkBarLen hCt1Len
    hSret256 hM256 hE2_256 hOff2720 hOff2730 hKBar256
    hT0_256 hT1_256 hT2_256 hT3_256 hCt1Eq
    (hR_256 0) (hR_256 1) (hR_256 2) (hR_256 3)
    ht0_b ht1_b ht2_b ht3_b hr0_b hr1_b hr2_b hr3_b he2Spec.2.1
    ht0_r ht1_r ht2_r ht3_r hr0_r hr1_r hr2_r hr3_r he2Spec.2.2
    (fun r0 => ?_)
  have hEqOut := kyberEnc_ct_ss_eq pk rand
  dsimp only at hEqOut ⊢
  rw [hEqOut]
  sep_cancel

private theorem kyberEnc_v5_body_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32)
    (ab : AllocaId → BitVec 64) (habMod : (ab 0).toNat % 16 = 0)
    (sretPtr pkPtr randPtr : BitVec 64) :
    ((Kyber1024LoadedCtx pl ∗ ⌜Kyber1024EncapsTerminates pk.toList⌝ ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsToUninit sretPtr 1600) ∗
      ((ptsToUninit (ab 0) 32992 ∗ emp) ∗ emp)) ⊢
      ProofLib.Arm64.V5.arm64WpPromotedBlock (kyberEncEnvCtx onExit pl) {} ab onExit mlkemV5KyberEnc_l1
        (keptAllocaPlan 32992)
        (fun _ => ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo sretPtr .full
            ((CryptoGames.MLKEM.kyber1024EncapsVec pk rand).1.toList ++
              (CryptoGames.MLKEM.kyber1024EncapsVec pk rand).2.toList))
        (fun _ => ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo sretPtr .full
            ((CryptoGames.MLKEM.kyber1024EncapsVec pk rand).1.toList ++
              (CryptoGames.MLKEM.kyber1024EncapsVec pk rand).2.toList))
        0 [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 randPtr] [] := by
  let envCtx := kyberEncEnvCtx onExit pl
  have hRoAll : Kyber1024LoadedCtx pl ⊢
      ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗
      kyberEncSampleRoSep envCtx ∗
      kyberEncNoiseRoSep envCtx ∗
      kyberEncReencURoSep envCtx (envCtx.symAddr 36) .discarded ∗
      kyberEncReencVRoSep envCtx (envCtx.symAddr 36) .discarded .discarded .discarded :=
    kyberEnc_allRoSep_of_ctx (onExit := onExit) pl
  refine (AtomSep.sepConj_mono
    (AtomSep.sepConj_mono_left _ hRoAll)
    (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _
      (ptsToUninit_extract_u64_bound (by decide))))).trans ?_
  refine (by sep_perm : _ ⊢
    ⌜Kyber1024EncapsTerminates pk.toList⌝ ∗ ⌜(ab 0).toNat + 32992 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 32992 ∗ ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗
        (ptsToUninit sretPtr 1600 ∗
          kyberEncSampleRoSep envCtx ∗
          kyberEncNoiseRoSep envCtx ∗
          kyberEncReencURoSep envCtx (envCtx.symAddr 36) .discarded ∗
          kyberEncReencVRoSep envCtx (envCtx.symAddr 36) .discarded .discarded .discarded))).trans ?_
  refine pure_sepConj_elim_left fun hterm => ?_
  refine pure_sepConj_elim_left fun hab => ?_
  have hPkLen : pk.toList.length = 1568 := pk.toList_length
  have hRandLen : rand.toList.length = 32 := rand.toList_length
  -- Phase 1: b0 -> b11 (`kyberEncV5_phase1_ok`)
  refine kyberEncV5_phase1_ok hab hPkLen hRandLen
    (kyberEnc_keccak136_06_ok hk) (kyberEnc_keccak72_06_ok hk)
    (kyberEnc_memset_ok_from_full hpl) (kyberEnc_memcpy_ok_from_full hpl)
    (fun stack11 hS1 => ?_)
  -- Phase 2: b11 -> b161 (`kyberEncV5_sample_ok`)
  refine (by sep_perm : _ ⊢
    ptsTo (ab 0) .full stack11 ∗ ptsTo pkPtr dqPk pk.toList ∗ kyberEncSampleRoSep envCtx ∗
      (ptsTo randPtr dqRand rand.toList ∗ ptsToUninit sretPtr 1600 ∗
        kyberEncNoiseRoSep envCtx ∗
        kyberEncReencURoSep envCtx (envCtx.symAddr 36) .discarded ∗
        kyberEncReencVRoSep envCtx (envCtx.symAddr 36) .discarded .discarded .discarded)).trans ?_
  refine kyberEncV5_sample_ok (kyberEnc_sample_memset_ok hpl) (kyberEnc_sample_memcpy_ok hpl)
    habMod hab hPkLen (Kyber1024EncapsTerminates_matrix hterm) hS1
    (fun stack161 aMat16 hS2 => ?_)
  -- Phase 3: b161 -> b211 (`kyberEncV5_noise_ok`)
  let m := sha3_256List rand.toList
  let hPk := sha3_256List pk.toList
  let kr := sha3_512List (m ++ hPk)
  let kBar := kr.take 32
  let coins := kr.drop 32
  have hkrLen : kr.length = 64 := sha3_512List_length (m ++ hPk)
  have hCoinsLen : coins.length = 32 := by simp [coins, hkrLen]
  let atSlice := (stack161.drop 12880).take 10272
  have hAtLen : atSlice.length = 10272 := by
    simp [atSlice, hS2.len]
  refine (by sep_perm : _ ⊢
    ptsTo (ab 0) .full stack161 ∗ kyberEncNoiseRoSep envCtx ∗
      (ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsToUninit sretPtr 1600 ∗
        kyberEncReencURoSep envCtx (envCtx.symAddr 36) .discarded ∗
        kyberEncReencVRoSep envCtx (envCtx.symAddr 36) .discarded .discarded .discarded)).trans ?_
  refine kyberEncV5_noise_ok
    (kyberEnc_memcpy10272_ok hpl) (kyberEnc_memset1568_ok hpl)
    (kyberEnc_memset2048_ok hpl) (kyberEnc_keccak136_1f_128_ok hk)
    hab hS2.len hCoinsLen hS2.coins_eq hAtLen rfl
    (fun stack211 hLen211 hAt211 _hCtZero hR211 hE1_211 hE2_211 hPres211 => ?_)
  -- Phase 4: b211 -> b256 (`kyberEncV5_reencU_ok`)
  have hA211 : ∀ i j : Fin 4,
      (stack211.drop (2608 + 2048 * i.val + 512 * j.val)).take 512 =
        poly16ToBytes (aMat16 i j) := by
    intro i j
    have hsub := slice_of_copy hAt211 (subOff := 2048 * i.val + 512 * j.val) (subLen := 512)
      (by omega)
    have hoff1 : 2608 + (2048 * i.val + 512 * j.val) = 2608 + 2048 * i.val + 512 * j.val := by omega
    have hoff2 : 12880 + (2048 * i.val + 512 * j.val) = 12880 + 2048 * i.val + 512 * j.val := by omega
    rw [← hoff1, hsub, hoff2]
    exact hS2.aMat_eq i j
  have hZvaEnt : kyberEncReencURoSep envCtx (envCtx.symAddr 36) .discarded ⊢
      ⌜(envCtx.symAddr 36).toNat + 256 ≤ 2 ^ 64⌝ ∗
        kyberEncReencURoSep envCtx (envCtx.symAddr 36) .discarded := by
    dsimp only [kyberEncReencURoSep]
    refine (AtomSep.sepConj_mono_left _ ptsTo_extract_u64_bound).trans ?_
    rw [zetaAtom_bytes_len]
    sep_perm
  refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hZvaEnt)))))).trans ?_
  refine (by sep_perm : _ ⊢
    ⌜(envCtx.symAddr 36).toNat + 256 ≤ 2 ^ 64⌝ ∗
      (ptsTo (ab 0) .full stack211 ∗
        kyberEncReencURoSep envCtx (envCtx.symAddr 36) .discarded ∗
        (ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsToUninit sretPtr 1600 ∗
          kyberEncReencVRoSep envCtx (envCtx.symAddr 36) .discarded .discarded .discarded))).trans ?_
  refine pure_sepConj_elim_left fun hZva => ?_
  have hReencUCalls : KyberEncReencUCallsOk envCtx :=
    ⟨kyberEnc_memset_call_ok hpl, kyberEnc_memcpy_full_call_ok hpl⟩
  refine kyberEncV5_reencU_ok hReencUCalls (kyberEnc_sym37 pl) hab hZva hLen211
    (poly16ToBytes_length _) hA211 hR211 hE1_211 hE2_211
    (fun stack256 hLen256 hE2_256 hOff2720 hOff2730 _hU256 _hSer11 hCt1_256 hPres256 => ?_)
  -- Phase 5: b256 -> ret (`kyberEnc_v5_phase5_ok`)
  have hSret256 : (stack256.drop 8).take 8 = leBytes64 sretPtr := by
    rw [slice_preserved (s1 := stack211) (fun idx hlo hhi =>
          hPres256 idx (by omega) (by dsimp [kyberEncReencUWritten]; omega)),
        slice_preserved (s1 := stack161) (fun idx hlo hhi =>
          hPres211 idx (by omega) (by dsimp [kyberEncNoiseWritten]; omega))]
    exact hS2.sretPtr_eq
  have hM256 : ∀ p ∈ kyberEncMWordOffs,
      (stack256.drop p.1).take 4 = Arm64.leBytes32 ((m.getD p.2 0#8).zeroExtend 32) := by
    intro p hp
    have hr := kyberEncMWordOffs_range p hp
    rw [slice_preserved (s1 := stack211) (fun idx hlo hhi =>
          hPres256 idx (by omega) (by dsimp [kyberEncReencUWritten]; omega)),
        slice_preserved (s1 := stack161) (fun idx hlo hhi =>
          hPres211 idx (by omega) (by dsimp [kyberEncNoiseWritten]; omega))]
    exact hS2.mWords_eq p hp
  have hKBar256 : (stack256.drop 2544).take 32 = kBar := by
    rw [slice_preserved (s1 := stack211) (fun idx hlo hhi =>
          hPres256 idx (by omega) (by dsimp [kyberEncReencUWritten]; omega)),
        slice_preserved (s1 := stack161) (fun idx hlo hhi =>
          hPres211 idx (by omega) (by dsimp [kyberEncNoiseWritten]; omega))]
    exact hS2.kBar_eq
  have hT0_256 : (stack256.drop 10800).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((pk.toList.drop 0).take 384)).map (fun x => BitVec.ofNat 16 x)) := by
    rw [slice_preserved (s1 := stack211) (fun idx hlo hhi =>
          hPres256 idx (by omega) (by dsimp [kyberEncReencUWritten]; omega))]
    exact (slice_of_copy hAt211 (subOff := 8192) (subLen := 512) (by omega)).trans hS2.tHat0_eq
  have hT1_256 : (stack256.drop 11312).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((pk.toList.drop 384).take 384)).map (fun x => BitVec.ofNat 16 x)) := by
    rw [slice_preserved (s1 := stack211) (fun idx hlo hhi =>
          hPres256 idx (by omega) (by dsimp [kyberEncReencUWritten]; omega))]
    exact (slice_of_copy hAt211 (subOff := 8704) (subLen := 512) (by omega)).trans hS2.tHat1_eq
  have hT2_256 : (stack256.drop 11824).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((pk.toList.drop 768).take 384)).map (fun x => BitVec.ofNat 16 x)) := by
    rw [slice_preserved (s1 := stack211) (fun idx hlo hhi =>
          hPres256 idx (by omega) (by dsimp [kyberEncReencUWritten]; omega))]
    exact (slice_of_copy hAt211 (subOff := 9216) (subLen := 512) (by omega)).trans hS2.tHat2_eq
  have hT3_256 : (stack256.drop 12336).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((pk.toList.drop 1152).take 384)).map (fun x => BitVec.ofNat 16 x)) := by
    rw [slice_preserved (s1 := stack211) (fun idx hlo hhi =>
          hPres256 idx (by omega) (by dsimp [kyberEncReencUWritten]; omega))]
    exact (slice_of_copy hAt211 (subOff := 9728) (subLen := 512) (by omega)).trans hS2.tHat3_eq
  have hR_256 : ∀ i : Fin 4,
      (stack256.drop (24768 + 512 * i.val)).take 512 = poly16ToBytes (kyberEncRHat coins i) := by
    intro i
    rw [slice_preserved (s1 := stack211) (fun idx hlo hhi =>
          hPres256 idx (by omega) (by dsimp [kyberEncReencUWritten]; omega))]
    exact hR211 i
  refine (by sep_perm : _ ⊢
    ptsTo (ab 0) .full stack256 ∗ ptsToUninit sretPtr 1600 ∗
      kyberEncReencVRoSep envCtx (envCtx.symAddr 36) .discarded .discarded .discarded ∗
      (ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        kyberEncReencURoSep envCtx (envCtx.symAddr 36) .discarded)).trans ?_
  exact kyberEnc_v5_phase5_ok hpl hk dqPk dqRand pk rand ab hab sretPtr pkPtr randPtr
    stack256 hLen256 aMat16 hS2.aMat_rep hSret256 hM256 hE2_256 hOff2720 hOff2730 hKBar256
    hT0_256 hT1_256 hT2_256 hT3_256 hCt1_256 hR_256

/-! ## 4. `neon::kyber_encapsulate` & `kyber::encapsulate` `AbiCallOk` Proofs -/

/-- Full `AbiCallOk` contract for `neon::kyber_encapsulate` (`kyberEncapsNeonAtom`,
    `+0x0000 .. +0xacf8`) under `Kyber1024EncapsTerminates pk.toList`. -/
theorem kyber_encapsulate_neon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.atomAddr kyberEncapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberEncapsNeonSpec dqPk dqRand pk rand) := by
  refine abiCallOk_absorb_ctx ?_
  let envCtx := kyberEncEnvCtx onExit pl
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hLower := mlkemV5KyberEnc_lowerSoundWith_liveVeneers
    onExit pl (Kyber1024LoadedCtx pl) envCtx 1136 kyberEncCalleeStack
    hcode (kyberEnc_liveVeneers_ok hpl) kyberEnc_calleeStack_le
    (fun desc calleeCc sig spec hmem hcc hsig hcall => hcall desc calleeCc sig hmem rfl rfl hcc hsig)
    (kyberEnc_syms_ok pl) (kyberEnc_dataRefs_ok pl)
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      match args with
      | [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 randPtr] =>
        Kyber1024LoadedCtx pl ∗
          ⌜Kyber1024EncapsTerminates pk.toList⌝ ∗
          ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsToUninit sretPtr 1600
      | _ => ⌜False⌝
    post := fun args _ =>
      match args with
      | [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 randPtr] =>
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo sretPtr .full
            ((CryptoGames.MLKEM.kyber1024EncapsVec pk rand).1.toList ++
              (CryptoGames.MLKEM.kyber1024EncapsVec pk rand).2.toList)
      | _ => emp
  }
  have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWith (spec := v4Spec) hLower ?_
  · refine AbiCallOk.conseq kyberEnc_stackNeed_le ?_ ?_ hAbi
    · intro rb
      simp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, kyberEncapsNeonSpec,
        readCallConvArgs, Arm64Loc.readMachineRegs, MachineRegs.readGpr, mlkemV5KyberEnc_cc]
      exact .rfl
    · intro rb rb'
      simp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, kyberEncapsNeonSpec,
        readCallConvArgs, Arm64Loc.readMachineRegs, MachineRegs.readGpr, mlkemV5KyberEnc_cc]
      exact .rfl
  · intro args ab hLay
    have habMod : (ab 0).toNat % 16 = 0 := ab0_mod16_of_layout hLay
    dsimp only [v4Spec]
    split
    · rename_i sretPtr pkPtr randPtr
      rw [← boundedAllocas_eq_allocaRes]
      refine wpFnTerm_of_wpPromotedBlock ProofLib.Arm64.V4.arm64V4Arch envCtx {} ab
        (fun out _ => onExit out) mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        kyberEncV5_keptPlan_valid _ _ _ _ ?_
      rw [kyberEnc_l1_entry, initRegs_keptPlan, planKeptRes_kyberEnc_eq]
      exact kyberEnc_v5_body_ok hpl hk dqPk dqRand pk rand ab habMod sretPtr pkPtr randPtr
    · exact pure_sepConj_elim_left False.elim

/-- Full `AbiCallOk` contract for `mlkem1024::kyber::encapsulate` (`kyberEncapsAtom`)
    under `Kyber1024EncapsTerminates pk.toList`. -/
theorem kyber_encapsulate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.atomAddr kyberEncapsAtom.id)
      (Kyber1024LoadedCtx pl) (kyberEncapsSpec dqPk dqRand pk rand) :=
  kyber_encapsulate_wrapper_ok hpl dqPk dqRand pk rand
    (kyber_encapsulate_neon_ok hpl hk dqPk dqRand pk rand)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsTop
