/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.Arm64Bridge
public import GeneratedLean.VDec.MlKemV5Decaps768DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import Lean

/-!
# ProofLib V5 Phase 8 (`b317..b363 → ret`) for `mlkem768::incremental::decapsulate_compressed_key`

Proves re-encryption `v' = InvNTT(tHat · rHat) + e2 + decompress_1(m')`,
Compress4/Serialize4 (`ct2'`), `memcpy` of `ct1' ++ ct2'` into `ab 0 + 22528`,
`compare_ciphertexts_select_shared_secret_in_constant_time` (`sym 48`, `ccId 4`),
and stack alloca reclamation at `Term.ret []` (`b363`) over `keptAllocaPlan 25792`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 4096

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencV

open _root_.Arm64 _root_.Arm64.Process
open AtomSep (Dfrac Entails SepProp emp ptsTo ptsToUninit sepConj_emp)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.MlKemV5Decaps768Decomp (mlkemV5Decaps768_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (SymBuf SymBufsMatch SymVal arm64WpFuncM_of_stepMlKemOpsFast
   bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
   bufReaches_keptAllocaPlan envGetList_map_symVal envGet_map_symVal
   keptAllocaPlan lookupNat stepMlKemOp stepMlKemOps stepMlKemOpsFast
   stepMlKemOpsFast_append stepMlKemOpsFast_eq strictHead symBases symBases_agree
   symBufLoad symBufStore symBufsMatch_cons symBufsMatch_cons_elim
   symBufsMatch_nil symBufsMatch_nil_elim symEnvGet)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (poly16ToBytes vec32ToBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
  (Vec32 hwBarrett8h hwInvNttFull_polyVec128 hwInvNttLayer2Pair hwInvNttLayer4Pair
   hwInvNttTailVecs hwMontMulTwisted8h hwMontMulVec8h hwStage3 hwStage4 hwStage5
   hwStage6 hwStage7 hwStage8Barrett hwZetaTblLayer2 hwZetaTblLayer4
   neonInvNttStage16_size polyVec128_invNttStage2 polyVec128_invNttStage4)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
  (hwCompress4Vec hwDecompress1ByteVec hwDecompress1ByteVec_eq_polyVec128
   hwReencVAddVecL_eq hwReencVAddVecR_eq reencVPoly16 reencV_compress4_eq_polyAdd
   serialize4_gpr_pack_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
  (nttMulChunkVecs nttMulChunkVecs_eq_polyVec128 unshufflePair)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (dup4x32 simdAdd4s simdShl4s simdUshr4s simdZip1_2d simdZip2_2d simdIns16)
open CryptoGames.MLKEM
  (Poly Poly16 compressAndEncode decodeAndDecompress neonInvNttMontgomery16
   neonInvNttStage16 neonPolyNttMul16 polyAdd polyInvNtt vecDotNtt
   zetasTimesMontgomeryR)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
  (PolyVec128 dup8x16 lane64 pack2x64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
  (simdAdd8h simdCmeqZero8h simdCmltZero8h simdExt16b simdMla8h simdMul8h
   simdSmlal4s simdSmull4s simdSqdmulh4s simdSqdmulh8h simdSshl8h simdSshr8h
   simdSub8h simdTbl16b simdTrn1_4s simdTrn1_8h simdTrn2_4s simdTrn2_8h
   simdUshl8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
  (PolyBounded16 PolyRepresents PolyRepresentsMontInv neonVecDotNtt3_spec polyAdd16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
  (PolyCanonical vecDotNtt_canonical)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
  (decodeAndDecompress_poly16_spec neonDecompress1_8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv4h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow
  (neonSerialize4Bytes unpack64)
open LibsignalBinary.Generated.Crypto
  (libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
   libcrux_ml_kem_cst16_off5c0Atom libcrux_ml_kem_cst16_off5d0Atom)

/-! ## Section 1: Public Contracts, Constants & `m'` Spill Layout -/

public section

/-- V5 `V4CallSpec` for `compare_ciphertexts_select_shared_secret_in_constant_time`
    (`sym 48`, `ccId 4`, `[x0..x6] → []`), matching
    `ConstantTimeOps.compareCiphertextsSelectSharedSecretSpec`. -/
@[expose] def decaps768CtSelectV4Spec (ccId : CallConvId) (n : Nat)
    (dqCtL dqCtR dqSsL dqSsR : Dfrac)
    (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let sret := (args.getD 0 (.int .w64 0#64)).as64
    let lhsCtPtr := (args.getD 1 (.int .w64 0#64)).as64
    let lhsLen := (args.getD 2 (.int .w64 0#64)).as64
    let rhsCtPtr := (args.getD 3 (.int .w64 0#64)).as64
    let rhsLen := (args.getD 4 (.int .w64 0#64)).as64
    let lhsSsPtr := (args.getD 5 (.int .w64 0#64)).as64
    let rhsSsPtr := (args.getD 6 (.int .w64 0#64)).as64
    ⌜1 ≤ n ∧ n ≤ 63 ∧ lhsCt.length = 32 * n ∧ rhsCt.length = 32 * n ∧
      lhsSs.length = 32 ∧ rhsSs.length = 32 ∧
      lhsLen = BitVec.ofNat 64 (32 * n) ∧ rhsLen = BitVec.ofNat 64 (32 * n)⌝ ∗
    ptsTo lhsCtPtr dqCtL lhsCt ∗
    ptsTo rhsCtPtr dqCtR rhsCt ∗
    ptsTo lhsSsPtr dqSsL lhsSs ∗
    ptsTo rhsSsPtr dqSsR rhsSs ∗
    ptsToUninit sret 32
  post := fun args rets =>
    let sret := (args.getD 0 (.int .w64 0#64)).as64
    let lhsCtPtr := (args.getD 1 (.int .w64 0#64)).as64
    let rhsCtPtr := (args.getD 3 (.int .w64 0#64)).as64
    let lhsSsPtr := (args.getD 5 (.int .w64 0#64)).as64
    let rhsSsPtr := (args.getD 6 (.int .w64 0#64)).as64
    ptsTo lhsCtPtr dqCtL lhsCt ∗
    ptsTo rhsCtPtr dqCtR rhsCt ∗
    ptsTo lhsSsPtr dqSsL lhsSs ∗
    ptsTo rhsSsPtr dqSsR rhsSs ∗
    ptsTo sret .full (if lhsCt == rhsCt then lhsSs else rhsSs) ∗
    ⌜rets = []⌝

/-- Call environment assumptions needed by Phase 8 (`b317..b363 → ret`):
    `sym 0` = `memcpy` (`ccId 1`) and
    `sym 48` = `compare_ciphertexts_select_shared_secret_in_constant_time` (`ccId 4`). -/
structure Decaps768ReencVCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memcpy_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  ctSelect_ok : ∀ lhsCt rhsCt lhsSs rhsSs : List (BitVec 8),
    envCtx.calls 48 4 (decaps768CtSelectV4Spec 4 34 .full .full .full .full lhsCt rhsCt lhsSs rhsSs)

/-- Exact 128-byte spilled layout of `m'` at `ab 0 + 8 .. ab 0 + 136`, matching
    `Decaps768ReencVPrep.mSpillSlots`. -/
@[expose] def decaps768MSpillBytes (m' : List (BitVec 8)) : List (BitVec 8) :=
  let w := fun i => AsmCore.leBytes32 ((m'.getD i 0#8).zeroExtend 32)
  w 1 ++ w 0 ++ w 3 ++ w 2 ++ w 4 ++ w 5 ++ w 7 ++ w 6 ++
  w 8 ++ w 9 ++ w 11 ++ w 10 ++ w 12 ++ w 13 ++ w 14 ++ w 15 ++
  w 17 ++ w 16 ++ w 18 ++ w 19 ++ w 21 ++ w 20 ++ w 22 ++ w 23 ++
  w 25 ++ w 24 ++ w 29 ++ w 26 ++ w 27 ++ w 31 ++ w 30 ++ w 28

end

/-! ## Section 2: `checkMem2Reg` & Generic Stack / Slice / Call Helpers -/

private theorem sep_pure_intro {φ : Prop} {P Q : SepProp} (hφ : φ) (hPQ : P ⊢ Q) : P ⊢ (⌜φ⌝ ∗ Q) := by
  rw [← AtomSep.emp_sepConj P]
  exact AtomSep.sepConj_mono (AtomSep.pure_intro hφ) hPQ
private theorem checkMem2Reg_decaps768 :
    checkMem2Reg mlkemV5Decaps768_l1 (keptAllocaPlan 25792) = true := by
  decide +kernel

private def updateSlice (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    List (BitVec 8) :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

private theorem updateSlice_length {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    (updateSlice bs off patch).length = bs.length := by
  simp only [updateSlice, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateSlice_slice_eq {bs patch : List (BitVec 8)} {off n : Nat}
    (hn : patch.length = n) (h : off + n ≤ bs.length) :
    ((updateSlice bs off patch).drop off).take n = patch := by
  have h1 : (bs.take off).length = off := by simp; omega
  unfold updateSlice
  rw [List.append_assoc, List.drop_append, h1, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem updateSlice_slice_disjoint_left {bs patch : List (BitVec 8)} {off q n : Nat}
    (hoff : off ≤ bs.length) (h : q + n ≤ off) :
    ((updateSlice bs off patch).drop q).take n = (bs.drop q).take n := by
  unfold updateSlice
  have hlen : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append,
      List.take_append_of_le_length (by rw [List.length_drop, hlen]; omega),
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem updateSlice_slice_disjoint_right {bs patch : List (BitVec 8)} {off q n : Nat}
    (hoff : off + patch.length ≤ bs.length) (h : off + patch.length ≤ q) :
    ((updateSlice bs off patch).drop q).take n = (bs.drop q).take n := by
  unfold updateSlice
  have hlen : (bs.take off ++ patch).length = off + patch.length := by
    simp only [List.length_append, List.length_take]; omega
  rw [List.drop_append, hlen, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_drop, show off + patch.length + (q - (off + patch.length)) = q by omega]

private theorem ptsTo_split_disjoint2 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)) := by
  have hDecomp :
      bs = bs.take o1 ++ ((bs.drop o1).take l1 ++
        ((bs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++
          ((bs.drop o2).take l2 ++ bs.drop (o2 + l2)))) := by
    have ha : (bs.drop o2).take l2 ++ bs.drop (o2 + l2) = bs.drop o2 := by
      have : bs.drop (o2 + l2) = (bs.drop o2).drop l2 := by rw [List.drop_drop]
      rw [this, List.take_append_drop]
    have hb : (bs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++ bs.drop o2 = bs.drop (o1 + l1) := by
      have : bs.drop o2 = (bs.drop (o1 + l1)).drop (o2 - (o1 + l1)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [this, List.take_append_drop]
    have hc : (bs.drop o1).take l1 ++ bs.drop (o1 + l1) = bs.drop o1 := by
      have : bs.drop (o1 + l1) = (bs.drop o1).drop l1 := by rw [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [ha, hb, hc, List.take_append_drop]
  have hl0 : (bs.take o1).length = o1 := by simp; omega
  have hl1 : ((bs.drop o1).take l1).length = l1 := by simp; omega
  have hl2 : ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))).length = o2 - (o1 + l1) := by simp; omega
  have hl3 : ((bs.drop o2).take l2).length = l2 := by simp; omega
  have hl4 : (bs.drop (o2 + l2)).length = bs.length - (o2 + l2) := List.length_drop
  conv => lhs; rw [hDecomp]
  rw [AtomSep.ptsTo_append (by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; omega), hl0,
      AtomSep.ptsTo_append (by simp only [List.length_append, hl1, hl2, hl3, hl4]; omega), hl1,
      AtomSep.ptsTo_append (by simp only [List.length_append, hl2, hl3, hl4]; omega), hl2,
      AtomSep.ptsTo_append (by simp only [hl3, hl4]; omega), hl3]
  have ha1 : base + BitVec.ofNat 64 o1 + BitVec.ofNat 64 l1 = base + BitVec.ofNat 64 (o1 + l1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      base + BitVec.ofNat 64 o2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  have ha3 : base + BitVec.ofNat 64 o2 + BitVec.ofNat 64 l2 = base + BitVec.ofNat 64 (o2 + l2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3]

/-- Helper to split a contiguous stack buffer into 4 non-overlapping slices `o1 < o2 < o3 < o4`. -/
private theorem ptsTo_split_disjoint4 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 o4 l4 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ o4)
    (h4 : o4 + l4 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
        ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗ R := by
  have h12 := ptsTo_split_disjoint2 base bs o1 l1 o2 l2 h1 (by omega) hbnd
  have hTail : (bs.drop (o2 + l2)).length = bs.length - (o2 + l2) := List.length_drop
  have h34 := ptsTo_split_disjoint2 (base + BitVec.ofNat 64 (o2 + l2)) (bs.drop (o2 + l2))
    (o3 - (o2 + l2)) l3 (o4 - (o2 + l2)) l4 (by omega) (by omega) (by omega)
  have hAdd3 : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o3 - (o2 + l2)) =
      base + BitVec.ofNat 64 o3 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o2 + l2 + (o3 - (o2 + l2)) = o3 by omega]
  have hAdd4 : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o4 - (o2 + l2)) =
      base + BitVec.ofNat 64 o4 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o2 + l2 + (o4 - (o2 + l2)) = o4 by omega]
  have hDrop3 : ((bs.drop (o2 + l2)).drop (o3 - (o2 + l2))).take l3 = (bs.drop o3).take l3 := by
    rw [List.drop_drop, show o2 + l2 + (o3 - (o2 + l2)) = o3 by omega]
  have hDrop4 : ((bs.drop (o2 + l2)).drop (o4 - (o2 + l2))).take l4 = (bs.drop o4).take l4 := by
    rw [List.drop_drop, show o2 + l2 + (o4 - (o2 + l2)) = o4 by omega]
  rw [hAdd3, hAdd4, hDrop3, hDrop4] at h34
  rw [h34] at h12
  refine ⟨ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o3 - (o2 + l2) + l3)) .full
        (((bs.drop (o2 + l2)).drop (o3 - (o2 + l2) + l3)).take (o4 - (o2 + l2) - (o3 - (o2 + l2) + l3))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o4 - (o2 + l2) + l4)) .full
        ((bs.drop (o2 + l2)).drop (o4 - (o2 + l2) + l4)), ?_⟩
  rw [h12]
  sep_perm

private theorem updateSlice_take_left {bs patch : List (BitVec 8)} {off n : Nat}
    (hoff : off ≤ bs.length) (hn : n ≤ off) :
    (updateSlice bs off patch).take n = bs.take n := by
  unfold updateSlice
  have hl : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left hn]

private theorem updateSlice_drop_right {bs patch : List (BitVec 8)} {off q : Nat}
    (hoff : off + patch.length ≤ bs.length) (hq : off + patch.length ≤ q) :
    (updateSlice bs off patch).drop q = bs.drop q := by
  unfold updateSlice
  have hl : (bs.take off ++ patch).length = off + patch.length := by
    simp only [List.length_append, List.length_take]; omega
  rw [List.drop_append, hl, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_drop, show off + patch.length + (q - (off + patch.length)) = q by omega]

/-- Step an intra-stack `memcpy(ab 0 + dstOff, ab 0 + srcOff, len)` (`sym 0, ccId 1`) inside
    `arm64WpFuncM` when `dstOff + len ≤ srcOff` or `srcOff + len ≤ dstOff`. -/
private theorem arm64WpFuncM_memcpy_stack
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {stack : List (BitVec 8)} {F : SepProp}
    {dstOff srcOff len : Nat} {k : List Val → FuncM α}
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8), envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hAb : (ab 0).toNat + stack.length ≤ 2 ^ 64)
    (hStackLt : stack.length < 2 ^ 64)
    (hDst : dstOff + len ≤ stack.length) (hSrc : srcOff + len ≤ stack.length)
    (hDisj : dstOff + len ≤ srcOff ∨ srcOff + len ≤ dstOff)
    (hCont :
      let srcBs := (stack.drop srcOff).take len
      let stack' := updateSlice stack dstOff srcBs
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 0 1 [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
                    .int .w64 (ab 0 + BitVec.ofNat 64 srcOff),
                    .int .w64 (BitVec.ofNat 64 len)] k) := by
  dsimp only at hCont
  let dstBs := (stack.drop dstOff).take len
  let srcBs := (stack.drop srcOff).take len
  have hDstLen : dstBs.length = len := by simp [dstBs]; omega
  have hSrcLen : srcBs.length = len := by simp [srcBs]; omega
  have hStackBnd : stack.length ≤ 2 ^ 64 := by omega
  have hLenMod : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  have hDstBnd : (ab 0 + BitVec.ofNat 64 dstOff).toNat + len ≤ 2 ^ 64 := by
    have hDlt : dstOff < 2 ^ 64 := by omega
    by_cases hSum2 : (ab 0).toNat + dstOff < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDlt,
          Nat.mod_eq_of_lt hSum2]; omega
    · have hlen0 : len = 0 := by omega
      subst hlen0
      have := (ab 0 + BitVec.ofNat 64 dstOff).isLt; omega
  have hSrcBnd : (ab 0 + BitVec.ofNat 64 srcOff).toNat + len ≤ 2 ^ 64 := by
    have hSlt : srcOff < 2 ^ 64 := by omega
    by_cases hSum2 : (ab 0).toNat + srcOff < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlt,
          Nat.mod_eq_of_lt hSum2]; omega
    · have hlen0 : len = 0 := by omega
      subst hlen0
      have := (ab 0 + BitVec.ofNat 64 srcOff).isLt; omega
  have hL' : (updateSlice stack dstOff srcBs).length = stack.length :=
    updateSlice_length (by rw [hSrcLen]; omega)
  rcases hDisj with h | h
  · have hSplit := ptsTo_split_disjoint2 (ab 0) stack dstOff len srcOff len h (by omega) hStackBnd
    have hSplit' : ptsTo (ab 0) .full (updateSlice stack dstOff srcBs) =
        ptsTo (ab 0) .full (stack.take dstOff) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + len)) .full ((stack.drop (dstOff + len)).take (srcOff - (dstOff + len))) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (srcOff + len)) .full (stack.drop (srcOff + len)) := by
      rw [ptsTo_split_disjoint2 (ab 0) (updateSlice stack dstOff srcBs) dstOff len srcOff len h (by omega) (by omega)]
      rw [updateSlice_take_left (by omega) (Nat.le_refl _),
          updateSlice_slice_eq hSrcLen (by omega),
          updateSlice_slice_disjoint_right (q := dstOff + len) (by omega) (by omega),
          updateSlice_slice_disjoint_right (q := srcOff) (by omega) (by omega),
          updateSlice_drop_right (by omega) (by omega)]
    let R := ptsTo (ab 0) .full (stack.take dstOff) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + len)) .full ((stack.drop (dstOff + len)).take (srcOff - (dstOff + len))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (srcOff + len)) .full (stack.drop (srcOff + len)) ∗ F
    refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dstBs srcBs) (F := R)
      (hMemcpy dstBs srcBs) ?_ ?_
    · rw [hSplit]
      simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      refine Entails.trans ?_ (AtomSep.sepConj_mono (sep_pure_intro ⟨by omega, by omega, by omega, by omega⟩ (Entails.refl _)) (Entails.refl _))
      dsimp only [dstBs, srcBs, R]; sep_perm
    · intro rets
      simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝ ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
           ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗ R)) ?_
      refine AtomSep.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      refine Entails.trans ?_ hCont
      rw [hSplit']; dsimp only [srcBs, R]; sep_perm
  · have hSplit := ptsTo_split_disjoint2 (ab 0) stack srcOff len dstOff len h (by omega) hStackBnd
    have hSplit' : ptsTo (ab 0) .full (updateSlice stack dstOff srcBs) =
        ptsTo (ab 0) .full (stack.take srcOff) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (srcOff + len)) .full ((stack.drop (srcOff + len)).take (dstOff - (srcOff + len))) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)) := by
      rw [ptsTo_split_disjoint2 (ab 0) (updateSlice stack dstOff srcBs) srcOff len dstOff len h (by omega) (by omega)]
      rw [updateSlice_take_left (by omega) (by omega),
          updateSlice_slice_disjoint_left (q := srcOff) (by omega) (by omega),
          updateSlice_slice_disjoint_left (q := srcOff + len) (by omega) (by omega),
          updateSlice_slice_eq hSrcLen (by omega),
          updateSlice_drop_right (by omega) (by omega)]
    let R := ptsTo (ab 0) .full (stack.take srcOff) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (srcOff + len)) .full ((stack.drop (srcOff + len)).take (dstOff - (srcOff + len))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)) ∗ F
    refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dstBs srcBs) (F := R)
      (hMemcpy dstBs srcBs) ?_ ?_
    · rw [hSplit]
      simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      refine Entails.trans ?_ (AtomSep.sepConj_mono (sep_pure_intro ⟨by omega, by omega, by omega, by omega⟩ (Entails.refl _)) (Entails.refl _))
      dsimp only [dstBs, srcBs, R]; sep_perm
    · intro rets
      simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝ ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
           ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗ R)) ?_
      refine AtomSep.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      refine Entails.trans ?_ hCont
      rw [hSplit']; dsimp only [srcBs, R]; sep_perm

private theorem planKeptRes_decaps768 (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) ab =
      ptsToUninit (ab 0) 25792 := by
  have hAlloc : mlkemV5Decaps768_l1.allocas = [{ size := 25792, align := 16 }] := rfl
  rw [hAlloc]
  have hPart : allSlotPartitions [{ size := 25792, align := 16 }] (keptAllocaPlan 25792) =
      [(0, [.kept 0 0 25792])] := rfl
  unfold planKeptRes
  rw [hPart]
  show (ptsToUninit (ab 0 + 0#64) 25792 ∗ emp) ∗ emp = ptsToUninit (ab 0) 25792
  rw [BitVec.add_zero, AtomSep.sepConj_emp, AtomSep.sepConj_emp]

private theorem decaps768_blocks_len : mlkemV5Decaps768_l1.blocks.length = 369 := rfl

private def decaps768Blk (i : Nat) (hi : i < 369 := by decide) : V4Block :=
  mlkemV5Decaps768_l1.blocks[i]'(by rw [decaps768_blocks_len]; exact hi)

private theorem evalPromotedBlockStep_decaps768
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (bid : BlockId) (hi : bid < 369) (vs : List Val) (rs : RegEnv) :
    evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 (keptAllocaPlan 25792))
      symAddr ab tls bid vs rs =
    evalPromotedOps symAddr ab tls ((decaps768Blk bid hi).ops.map .orig) vs.reverse rs
      (fun env' regs' => evalPromotedTerm (decaps768Blk bid hi).term env' regs') := by
  have hBlk : mlkemV5Decaps768_l1.blocks[bid]? = some (decaps768Blk bid hi) := by
    simp only [decaps768Blk, List.getElem?_eq_getElem (by rw [decaps768_blocks_len]; exact hi)]
  rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) symAddr ab tls bid hBlk]
  have hOps : (promoteBlock (keptAllocaPlan 25792) bid (decaps768Blk bid hi)).ops =
      (decaps768Blk bid hi).ops.map .orig := by
    simp only [promoteBlock, keptAllocaPlan, entryAbsAt]
    exact promoteOps_empty _ _
  rw [hOps]

/-! ## Section 3: Segment E (`b363 → ret`) -/

private theorem step_b363_to_ret
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack : List (BitVec 8)} {sretPtr : BitVec 64}
    {ctBs ctReenc kGood kRej : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768ReencVCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stack.length = 25792)
    (hSretP : (stack.drop 136).take 8 = AsmCore.leBytes64 sretPtr)
    (hCt : (stack.drop 3472).take 1088 = ctBs)
    (hCtReenc : (stack.drop 18160).take 1088 = ctReenc)
    (hKGood : (stack.drop 4624).take 32 = kGood)
    (hKRej : (stack.drop 25744).take 32 = kRej)
    (hCtLen : ctBs.length = 1088)
    (hCtReencLen : ctReenc.length = 1088)
    (hKGoodLen : kGood.length = 32)
    (hKRejLen : kRej.length = 32)
    (hPost : (ptsTo sretPtr .full (if ctBs == ctReenc then kGood else kRej) ∗ F) ⊢ post []) :
    (ptsTo (ab 0) .full stack ∗ ptsToUninit sretPtr 32 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 363 [.int .w64 (ab 0 + 25856#64)] [] := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  have hStepEq := evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 363 (by decide)
    [.int .w64 (ab 0 + 25856#64)] []
  rw [hStepEq]
  have hSplit1 : (decaps768Blk 363).ops.map PromotedOp.orig =
      ((decaps768Blk 363).ops.take 8).map .orig ++
        (.orig (Op.call 0 1 [2, 0, 4]) ::
          ((((decaps768Blk 363).ops.drop 9).take 15).map .orig ++
            [.orig (Op.call 48 4 [11, 10, 2, 8, 0, 6, 4])])) :=
    rfl
  rw [hSplit1]
  -- Step ops 0..7 via `arm64WpFuncM_of_stepMlKemOpsFast`
  let sb0 : SymBuf := { base := ab 0, len := 25792, constBytes := some stack }
  have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] := by
    refine symBufsMatch_cons ?_ symBufsMatch_nil
    simpa [sb0, hLen] using SymBuf.Matches.init_constBytes (base := ab 0) (dq := .full) (bs := stack) (by omega)
  have hPreBuf :
      (ptsTo (ab 0) .full stack ∗ ptsToUninit sretPtr 32 ∗ F) ⊢
        (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ (ptsToUninit sretPtr 32 ∗ F)) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine hPreBuf.trans ?_
  have hStep0 :
      stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        ((decaps768Blk 363).ops.take 8) [.ptr 0 25856] [sb0] =
      some (
        [.ptr 0 18160, .val (.int .w64 1776#64), .ptr 0 22528, .val (.int .w64 2048#64),
         .val (.int .w64 1088#64), .val (.int .w32 1088#32), .ptr 0 16384, .ptr 0 20480,
         .ptr 0 25856],
        [sb0]) :=
    rfl
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sb0])
    (symBases_agree [sb0]) (fun _ _ h => by cases h)
    (fun s sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; rfl) hStep0 hM0 ?_
  intro m1 hM1
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, r1, hm1, hc1, hr1⟩
  have hr1' := symBufsMatch_nil_elim hr1; subst hr1'; subst hm1
  rcases hc1 with ⟨st1, hEq1, _, _, hConst1, _, _, _⟩; subst hEq1
  have hSt1 : st1 = stack := hConst1 stack rfl; subst st1
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp,
    List.map_cons, List.map_nil, SymVal.eval, symBases, List.getElem?_cons_zero]
  -- Op 8: `memcpy(ab 0 + 22528, ab 0 + 18160, 1088)`
  simp only [evalPromotedOps, envGetList, envGet, List.getD, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine arm64WpFuncM_memcpy_stack (dstOff := 22528) (srcOff := 18160) (len := 1088)
    hCalls.memcpy_ok (by rw [hLen]; exact hAb) (by omega) (by omega) (by omega) (Or.inr (by omega)) ?_
  dsimp only
  rw [hCtReenc]
  let stack1 := updateSlice stack 22528 ctReenc
  have hLen1 : stack1.length = 25792 := by
    rw [updateSlice_length (by rw [hCtReencLen, hLen]; omega), hLen]
  have hSretP1 : (stack1.drop 136).take 8 = AsmCore.leBytes64 sretPtr := by
    rw [updateSlice_slice_disjoint_left (by omega) (by omega), hSretP]
  have hCt1 : (stack1.drop 3472).take 1088 = ctBs := by
    rw [updateSlice_slice_disjoint_left (by omega) (by omega), hCt]
  have hKGood1 : (stack1.drop 4624).take 32 = kGood := by
    rw [updateSlice_slice_disjoint_left (by omega) (by omega), hKGood]
  have hCtReenc1 : (stack1.drop 22528).take 1088 = ctReenc :=
    updateSlice_slice_eq hCtReencLen (by omega)
  have hKRej1 : (stack1.drop 25744).take 32 = kRej := by
    rw [updateSlice_slice_disjoint_right (by rw [hCtReencLen, hLen]; omega) (by rw [hCtReencLen]; omega), hKRej]
  -- Step ops 9..23 via `arm64WpFuncM_of_stepMlKemOpsFast`
  let sb1 : SymBuf := { base := ab 0, len := 25792, constBytes := some stack1, cache8 := [(136, sretPtr)] }
  have hM1' : SymBufsMatch [sb1] [.init (ab 0) .full stack1] := by
    refine symBufsMatch_cons ?_ symBufsMatch_nil
    refine ⟨stack1, rfl, hLen1, by dsimp only [sb1]; omega, ?_, ?_, ?_, ?_⟩
    · intro cb h; cases h; rfl
    · intro off v h; cases h
    · intro off v hLk
      simp only [sb1, lookupNat] at hLk
      split at hLk
      · rename_i hEq; cases hLk
        have hOff : off = 136 := (Nat.eq_of_beq_eq_true hEq).symm
        subst hOff
        exact ⟨by decide, by dsimp only [sb1]; omega, by rw [hSretP1]; rfl⟩
      · cases hLk
    · intro f k h; cases h
  have hPreBuf1 :
      (ptsTo (ab 0) .full stack1 ∗ (ptsToUninit sretPtr 32 ∗ F)) ⊢
        (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack1] ∗ (ptsToUninit sretPtr 32 ∗ F)) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPreBuf1.trans ?_
  have hStep1 :
      stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        (((decaps768Blk 363).ops.drop 9).take 15)
        [.ptr 0 22528, .ptr 0 18160, .val (.int .w64 1776#64), .ptr 0 22528, .val (.int .w64 2048#64),
         .val (.int .w64 1088#64), .val (.int .w32 1088#32), .ptr 0 16384, .ptr 0 20480,
         .ptr 0 25856] [sb1] =
      some (
        [.val (.int .w64 1088#64), .val (.int .w32 1088#32), .val (.int .w64 1088#64),
         .val (.int .w32 1088#32), .ptr 0 25744, .val (.int .w64 112#64), .ptr 0 4624,
         .val (.int .w64 528#64), .ptr 0 22528, .val (.int .w64 2048#64), .ptr 0 3472,
         .val (.int .w64 sretPtr), .ptr 0 136, .ptr 0 4096, .ptr 0 20480,
         .ptr 0 22528, .ptr 0 18160, .val (.int .w64 1776#64), .ptr 0 22528, .val (.int .w64 2048#64),
         .val (.int .w64 1088#64), .val (.int .w32 1088#32), .ptr 0 16384, .ptr 0 20480,
         .ptr 0 25856],
        [sb1]) :=
    rfl
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sb1])
    (symBases_agree [sb1]) (fun _ _ h => by cases h)
    (fun s sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; rfl) hStep1 hM1' ?_
  intro m2 hM2
  rcases symBufsMatch_cons_elim hM2 with ⟨c2, r2, hm2, hc2, hr2⟩
  have hr2' := symBufsMatch_nil_elim hr2; subst hr2'; subst hm2
  rcases hc2 with ⟨st2, hEq2, _, _, hConst2, _, _, _⟩; subst hEq2
  have hSt2 : st2 = stack1 := hConst2 stack1 rfl; subst st2
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp,
    List.map_cons, List.map_nil, SymVal.eval, symBases, List.getElem?_cons_zero]
  -- Op 24: `compare_ciphertexts_select_shared_secret_in_constant_time` (`sym 48, ccId 4`)
  simp only [evalPromotedOps, envGetList, envGet, List.getD, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have ⟨Rst, hSplit4⟩ := ptsTo_split_disjoint4 (ab 0) stack1 3472 1088 4624 32 22528 1088 25744 32
    (by decide) (by decide) (by decide) (by omega) (by omega)
  rw [hCt1, hKGood1, hCtReenc1, hKRej1] at hSplit4
  refine arm64WpFuncM_call (decaps768CtSelectV4Spec 4 34 .full .full .full .full ctBs ctReenc kGood kRej)
    (F := Rst ∗ F) (hCalls.ctSelect_ok ctBs ctReenc kGood kRej) ?_ ?_
  · rw [hSplit4]
    simp only [decaps768CtSelectV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    refine Entails.trans ?_
      (AtomSep.sepConj_mono (sep_pure_intro ⟨by decide, by decide, hCtLen, hCtReencLen, hKGoodLen, hKRejLen, trivial, trivial⟩ (Entails.refl _)) (Entails.refl _))
    sep_perm
  · intro rets
    simp only [decaps768CtSelectV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets = []⌝ ∗
        (ptsTo (ab 0 + 3472#64) .full ctBs ∗
         ptsTo (ab 0 + 22528#64) .full ctReenc ∗
         ptsTo (ab 0 + 4624#64) .full kGood ∗
         ptsTo (ab 0 + 25744#64) .full kRej ∗
         ptsTo sretPtr .full (if ctBs == ctReenc then kGood else kRej) ∗ (Rst ∗ F))) ?_
    refine AtomSep.pure_sepConj_elim_left fun hRets => ?_; subst hRets
    have hTerm363 : (decaps768Blk 363).term = Term.ret [] := rfl
    simp only [hTerm363, evalPromotedTerm, envGetList]
    dsimp only [arm64WpFuncM, wpFuncM]
    rw [planKeptRes_decaps768]
    have hRejoin :
        (ptsTo (ab 0 + 3472#64) .full ctBs ∗
         ptsTo (ab 0 + 22528#64) .full ctReenc ∗
         ptsTo (ab 0 + 4624#64) .full kGood ∗
         ptsTo (ab 0 + 25744#64) .full kRej ∗
         ptsTo sretPtr .full (if ctBs == ctReenc then kGood else kRej) ∗ (Rst ∗ F)) ⊢
        (ptsTo (ab 0) .full stack1 ∗ (ptsTo sretPtr .full (if ctBs == ctReenc then kGood else kRej) ∗ F)) := by
      rw [hSplit4]; sep_perm
    refine hRejoin.trans ?_
    refine Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full (ab 0) stack1) hPost) ?_
    rw [hLen1]
    exact AtomSep.bupd_frame_r _ _

/-! ## Section 4: Window Framing & Segment D (`b360 → b361 → b362 → b363`) -/

private theorem ptsTo_split_window (base : BitVec 64) (bs : List (BitVec 8))
    (off len : Nat) (h : off + len ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)) := by
  have hDecomp : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have ha : (bs.drop off).take len ++ bs.drop (off + len) = bs.drop off := by
      have : bs.drop (off + len) = (bs.drop off).drop len := by rw [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [ha, List.take_append_drop]
  have hl0 : (bs.take off).length = off := by simp; omega
  have hl1 : ((bs.drop off).take len).length = len := by simp; omega
  have hl2 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  conv => lhs; rw [hDecomp]
  rw [AtomSep.ptsTo_append (by simp only [List.length_append, hl0, hl1, hl2]; omega), hl0,
      AtomSep.ptsTo_append (by simp only [hl1, hl2]; omega), hl1]
  have ha : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha]

private theorem ptsTo_updateSlice_window (base : BitVec 64) (bs patch : List (BitVec 8))
    (off len : Nat) (hp : patch.length = len) (h : off + len ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full (updateSlice bs off patch) =
      ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)) := by
  have hL : (updateSlice bs off patch).length = bs.length := updateSlice_length (by omega)
  rw [ptsTo_split_window base (updateSlice bs off patch) off len (by omega) (by omega),
      updateSlice_take_left (by omega) (Nat.le_refl _),
      updateSlice_slice_eq hp h,
      updateSlice_drop_right (by omega) (by omega)]

private theorem ptsTo_split_window_dq (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (h : off + len ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      ptsTo base dq (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)) := by
  have hDecomp : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have ha : (bs.drop off).take len ++ bs.drop (off + len) = bs.drop off := by
      have : bs.drop (off + len) = (bs.drop off).drop len := by rw [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [ha, List.take_append_drop]
  have hl0 : (bs.take off).length = off := by simp; omega
  have hl1 : ((bs.drop off).take len).length = len := by simp; omega
  have hl2 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  conv => lhs; rw [hDecomp]
  rw [AtomSep.ptsTo_append (by simp only [List.length_append, hl0, hl1, hl2]; omega), hl0,
      AtomSep.ptsTo_append (by simp only [hl1, hl2]; omega), hl1]
  have ha : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha]

private theorem symBuf_matches_pair16 {base : BitVec 64} {dq : Dfrac} {vL vR : BitVec 128} :
    SymBuf.Matches { base := base, len := 32, dq := dq, cache16 := [(0, vL), (16, vR)] }
      (.init base dq (AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR)) := by
  have hL : (AsmCore.leBytes128 vL).length = 16 := AtomSep.length_leBytes128 vL
  have hR : (AsmCore.leBytes128 vR).length = 16 := AtomSep.length_leBytes128 vR
  refine ⟨AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR, rfl, by simp [hL, hR],
    by dsimp only; decide, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro off v hLk
    simp only [lookupNat] at hLk
    split at hLk
    · rename_i hEq; cases hLk
      have hOff : off = 0 := (Nat.eq_of_beq_eq_true hEq).symm
      subst hOff
      refine ⟨by decide, by dsimp only; decide, ?_⟩
      rw [List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; rfl
    · split at hLk
      · rename_i hEq; cases hLk
        have hOff : off = 16 := (Nat.eq_of_beq_eq_true hEq).symm
        subst hOff
        refine ⟨by decide, by dsimp only; decide, ?_⟩
        rw [List.drop_append, hL, Nat.sub_self, List.drop_zero,
            List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]; rfl
      · cases hLk
  · intro _ _ h; cases h
  · intro _ _ h; cases h

private theorem symBuf_matches_one16 {base : BitVec 64} {dq : Dfrac} {v : BitVec 128} :
    SymBuf.Matches { base := base, len := 16, dq := dq, cache16 := [(0, v)] }
      (.init base dq (AsmCore.leBytes128 v)) := by
  have hL : (AsmCore.leBytes128 v).length = 16 := AtomSep.length_leBytes128 v
  refine ⟨AsmCore.leBytes128 v, rfl, hL, by dsimp only; decide, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro off v' hLk
    simp only [lookupNat] at hLk
    split at hLk
    · rename_i hEq; cases hLk
      have hOff : off = 0 := (Nat.eq_of_beq_eq_true hEq).symm
      subst hOff
      exact ⟨by decide, by dsimp only; decide, by rw [List.drop_zero, List.take_of_length_le (by omega)]; rfl⟩
    · cases hLk
  · intro _ _ h; cases h
  · intro _ _ h; cases h

private theorem updateSlice_getElem {xs p : List (BitVec 8)} {o k : Nat}
    (hop : o + p.length ≤ xs.length) (hk : k < xs.length) :
    (updateSlice xs o p)[k]'(by rw [updateSlice_length hop]; exact hk) =
      if h1 : k < o then xs[k]'(by omega)
      else if h2 : k < o + p.length then p[k - o]'(by omega)
      else xs[k]'(by omega) := by
  unfold updateSlice
  have ht : (xs.take o).length = o := by simp; omega
  have htp : (xs.take o ++ p).length = o + p.length := by simp [ht]
  by_cases h1 : k < o
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k < o + p.length
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      congr 1; omega
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega

private theorem updateSlice_nested {bs inner patch : List (BitVec 8)} {baseOff innerOff : Nat}
    (hBase : baseOff + inner.length ≤ bs.length)
    (hInner : innerOff + patch.length ≤ inner.length) :
    updateSlice (updateSlice bs baseOff inner) (baseOff + innerOff) patch =
      updateSlice bs baseOff (updateSlice inner innerOff patch) := by
  have hIL : (updateSlice inner innerOff patch).length = inner.length := updateSlice_length hInner
  have hSL : (updateSlice bs baseOff inner).length = bs.length := updateSlice_length hBase
  apply List.ext_getElem
  · rw [updateSlice_length (by omega), hSL, updateSlice_length (by omega)]
  · intro i hi1 hi2
    have hi : i < bs.length := by rw [updateSlice_length (by omega)] at hi2; exact hi2
    rw [updateSlice_getElem (xs := updateSlice bs baseOff inner) (p := patch) (by omega) (by omega),
        updateSlice_getElem (xs := bs) (p := updateSlice inner innerOff patch) (by omega) hi]
    by_cases ha : i < baseOff
    · have hb : i < baseOff + innerOff := by omega
      simp only [ha, hb, ↓reduceDIte]
      rw [updateSlice_getElem (xs := bs) (p := inner) hBase hi]
      simp [ha]
    · by_cases hc : i < baseOff + innerOff
      · have hd : i < baseOff + inner.length := by omega
        have he : i - baseOff < innerOff := by omega
        simp only [ha, hc, hd, hIL, ↓reduceDIte]
        rw [updateSlice_getElem (xs := bs) (p := inner) hBase hi,
            updateSlice_getElem (xs := inner) (p := patch) hInner (by omega)]
        simp [ha, hd, he]
      · by_cases hd : i < baseOff + innerOff + patch.length
        · have he : i < baseOff + inner.length := by omega
          have hf : ¬ (i - baseOff < innerOff) := by omega
          have hg : i - baseOff < innerOff + patch.length := by omega
          simp only [ha, hc, hd, he, hIL, ↓reduceDIte]
          rw [updateSlice_getElem (xs := inner) (p := patch) hInner (by omega)]
          simp only [hf, hg, ↓reduceDIte]
          congr 1; omega
        · by_cases he : i < baseOff + inner.length
          · have hf : ¬ (i - baseOff < innerOff) := by omega
            have hg : ¬ (i - baseOff < innerOff + patch.length) := by omega
            simp only [ha, hc, hd, he, hIL, ↓reduceDIte]
            rw [updateSlice_getElem (xs := bs) (p := inner) hBase hi,
                updateSlice_getElem (xs := inner) (p := patch) hInner (by omega)]
            simp [ha, he, hf, hg]
          · simp only [ha, hc, hd, he, hIL, ↓reduceDIte]
            rw [updateSlice_getElem (xs := bs) (p := inner) hBase hi]
            simp [ha, he]

private theorem bytes32_of_cache16 {bs : List (BitVec 8)} {vL vR : BitVec 128}
    (hLen : bs.length = 32)
    (h0 : (bs.drop 0).take 16 = Val.encodeLE .w128 (.v128 vL))
    (h16 : (bs.drop 16).take 16 = Val.encodeLE .w128 (.v128 vR)) :
    bs = AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR := by
  have heL : Val.encodeLE .w128 (.v128 vL) = AsmCore.leBytes128 vL := rfl
  have heR : Val.encodeLE .w128 (.v128 vR) = AsmCore.leBytes128 vR := rfl
  rw [heL] at h0; rw [heR] at h16
  rw [← List.take_append_drop 16 bs]
  have ha : bs.take 16 = AsmCore.leBytes128 vL := by simpa using h0
  have hb : bs.drop 16 = AsmCore.leBytes128 vR := by
    have hD : (bs.drop 16).length = 16 := by simp [hLen]
    simpa [List.take_of_length_le (Nat.le_of_eq hD)] using h16
  rw [ha, hb]

private theorem poly16ToBytes_pair32 (p : Poly16) {c : Nat} (hc : c < 16) :
    ((poly16ToBytes p).drop (32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 p ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 p ⟨2 * c + 1, by omega⟩) := by
  have hLen : (poly16ToBytes p).length = 512 := Decaps768Defs.poly16ToBytes_length p
  have h1 : ((poly16ToBytes p).drop (32 * c)).take 16 =
      AsmCore.leBytes128 (PolyVec128 p ⟨2 * c, by omega⟩) := by
    simpa [poly16ToBytes, show 16 * (2 * c) = 32 * c by omega] using
      Decaps768Defs.vec32ToBytes_slice16 (PolyVec128 p) ⟨2 * c, by omega⟩
  have h2 : ((poly16ToBytes p).drop (32 * c + 16)).take 16 =
      AsmCore.leBytes128 (PolyVec128 p ⟨2 * c + 1, by omega⟩) := by
    simpa [poly16ToBytes, show 16 * (2 * c + 1) = 32 * c + 16 by omega] using
      Decaps768Defs.vec32ToBytes_slice16 (PolyVec128 p) ⟨2 * c + 1, by omega⟩
  have h32 : (((poly16ToBytes p).drop (32 * c)).take 32).length = 32 := by simp [hLen]; omega
  rw [← List.take_append_drop 16 (((poly16ToBytes p).drop (32 * c)).take 32)]
  rw [List.take_take, Nat.min_eq_left (by omega), h1, List.drop_take, List.drop_drop,
      show 32 - 16 = 16 by rfl, h2]

private theorem poly16ToBytes_eq_of_pairs32 {bs : List (BitVec 8)} {p : Poly16}
    (hLen : bs.length = 512)
    (hPairs : ∀ c (hc : c < 16), (bs.drop (32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 p ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 p ⟨2 * c + 1, by omega⟩)) :
    bs = poly16ToBytes p := by
  have hLenP : (poly16ToBytes p).length = 512 := Decaps768Defs.poly16ToBytes_length p
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hc : i / 32 < 16 := by omega
  have hPair := hPairs (i / 32) hc
  have hPairP := poly16ToBytes_pair32 p hc
  have hEq : (bs.drop (32 * (i / 32))).take 32 = ((poly16ToBytes p).drop (32 * (i / 32))).take 32 :=
    hPair.trans hPairP.symm
  have hMod : i % 32 < 32 := Nat.mod_lt i (by decide)
  have hGet := congrArg (fun l => l[i % 32]?) hEq
  have hL1 : ((bs.drop (32 * (i / 32))).take 32)[i % 32]? = bs[i]? := by
    rw [List.getElem?_take_of_lt hMod, List.getElem?_drop, show 32 * (i / 32) + i % 32 = i by omega]
  have hL2 : (((poly16ToBytes p).drop (32 * (i / 32))).take 32)[i % 32]? = (poly16ToBytes p)[i]? := by
    rw [List.getElem?_take_of_lt hMod, List.getElem?_drop, show 32 * (i / 32) + i % 32 = i by omega]
  rw [hL1, hL2, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hGet
  exact Option.some.inj hGet

private theorem b360_ops_step (bInv bMsg bE2 x29 rem : BitVec 64)
    (invL invR msgL msgR e2L e2R c3329 c20159 c1024 cM3329 : BitVec 128) :
    let sbInv : SymBuf := { base := bInv, len := 32, cache16 := [(0, invL), (16, invR)] }
    let sbMsg : SymBuf := { base := bMsg, len := 32, cache16 := [(0, msgL), (16, msgR)] }
    let sbE2 : SymBuf := { base := bE2, len := 32, cache16 := [(0, e2L), (16, e2R)] }
    let sbufs0 : List SymBuf := [sbInv, sbMsg, sbE2]
    let sargs0 : List SymVal :=
      [ .ptr 0 16, .ptr 1 16, .val (.int .w64 x29), .ptr 2 16, .val (.int .w64 rem),
        .val (.v128 c3329), .val (.v128 c20159), .val (.v128 c1024), .val (.v128 cM3329),
        .val (.int .w64 1441#64), .val (.int .w64 55457#64) ]
    let outL :=
      simdMla8h
        (simdAdd8h (simdAdd8h e2L msgL)
          (simdSub8h (simdSshr8h (simdSqdmulh8h invL (dup8x16 1441#16)) 1)
            (simdSshr8h (simdSqdmulh8h (simdMul8h invL (dup8x16 55457#16)) c3329) 1)))
        (simdSshr8h (simdAdd8h (simdSqdmulh8h
          (simdAdd8h (simdAdd8h e2L msgL)
            (simdSub8h (simdSshr8h (simdSqdmulh8h invL (dup8x16 1441#16)) 1)
              (simdSshr8h (simdSqdmulh8h (simdMul8h invL (dup8x16 55457#16)) c3329) 1)))
          c20159) c1024) 11)
        cM3329
    let outR :=
      simdMla8h
        (simdAdd8h
          (simdSub8h (simdSshr8h (simdSqdmulh8h invR (dup8x16 1441#16)) 1)
            (simdSshr8h (simdSqdmulh8h (simdMul8h invR (dup8x16 55457#16)) c3329) 1))
          (simdAdd8h e2R msgR))
        (simdSshr8h (simdAdd8h (simdSqdmulh8h
          (simdAdd8h
            (simdSub8h (simdSshr8h (simdSqdmulh8h invR (dup8x16 1441#16)) 1)
              (simdSshr8h (simdSqdmulh8h (simdMul8h invR (dup8x16 55457#16)) c3329) 1))
            (simdAdd8h e2R msgR))
          c20159) c1024) 11)
        cM3329
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (decaps768Blk 360).ops sargs0.reverse sbufs0 =
        some (senv', [{ sbInv with cache16 := [(16, outR), (0, outL)] }, sbMsg, sbE2]) ∧
      symEnvGet senv' 0 = .val (.bool (!(rem - 1#64 == 0#64))) ∧
      [1, 27, 70, 39, 46, 67, 66, 65, 64, 63, 62].map (symEnvGet senv') =
        [ .ptr 0 48, .ptr 1 48, .val (.int .w64 x29), .ptr 2 48, .val (.int .w64 (rem - 1#64)),
          .val (.v128 c3329), .val (.v128 c20159), .val (.v128 c1024), .val (.v128 cM3329),
          .val (.int .w64 1441#64), .val (.int .w64 55457#64) ] ∧
      [70].map (symEnvGet senv') = [.val (.int .w64 x29)] := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem b360_one_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {inv16 e2 msg16 : Poly16} {stack : List (BitVec 8)} {F : SepProp}
    {c : Nat} (hc : c < 16)
    (hLen : stack.length = 25792)
    (hInvC : (stack.drop (24064 + 32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 inv16 ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 inv16 ⟨2 * c + 1, by omega⟩))
    (hMsgC : (stack.drop (19296 + 32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 msg16 ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 msg16 ⟨2 * c + 1, by omega⟩))
    (hE2C : (stack.drop (24576 + 32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 e2 ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 e2 ⟨2 * c + 1, by omega⟩))
    (hCont :
      let v16 := reencVPoly16 inv16 e2 msg16
      let patch := AsmCore.leBytes128 (PolyVec128 v16 ⟨2 * c, by omega⟩) ++
        AsmCore.leBytes128 (PolyVec128 v16 ⟨2 * c + 1, by omega⟩)
      let stack' := updateSlice stack (24064 + 32 * c) patch
      if c + 1 < 16 then
        (ptsTo (ab 0) .full stack' ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 360
            [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * (c + 1))),
              .int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 32 * (c + 1))),
              .int .w64 (ab 0 + 25856#64),
              .int .w64 (ab 0 + BitVec.ofNat 64 (24592 + 32 * (c + 1))),
              .int .w64 (BitVec.ofNat 64 (16 - (c + 1))),
              .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
              .v128 5316993114016037027336470557871834112#128,
              .v128 323002139300386343124531078118684750591#128,
              .int .w64 1441#64, .int .w64 55457#64 ] []
      else
        (ptsTo (ab 0) .full stack' ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 361 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 360
        [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * c)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 32 * c)),
          .int .w64 (ab 0 + 25856#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (24592 + 32 * c)),
          .int .w64 (BitVec.ofNat 64 (16 - c)),
          .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
          .v128 5316993114016037027336470557871834112#128,
          .v128 323002139300386343124531078118684750591#128,
          .int .w64 1441#64, .int .w64 55457#64 ] [] := by
  let invL := PolyVec128 inv16 ⟨2 * c, by omega⟩
  let invR := PolyVec128 inv16 ⟨2 * c + 1, by omega⟩
  let msgL := PolyVec128 msg16 ⟨2 * c, by omega⟩
  let msgR := PolyVec128 msg16 ⟨2 * c + 1, by omega⟩
  let e2L := PolyVec128 e2 ⟨2 * c, by omega⟩
  let e2R := PolyVec128 e2 ⟨2 * c + 1, by omega⟩
  let v16 := reencVPoly16 inv16 e2 msg16
  let vL := PolyVec128 v16 ⟨2 * c, by omega⟩
  let vR := PolyVec128 v16 ⟨2 * c + 1, by omega⟩
  -- Split `stack` into the 3 active 32-byte windows (`msg`, `inv`, `e2`) + frame `R`
  have ⟨Rst, hSplit3⟩ : ∃ Rst : SepProp,
      ptsTo (ab 0) .full stack =
        ptsTo (ab 0 + BitVec.ofNat 64 (24064 + 32 * c)) .full (AsmCore.leBytes128 invL ++ AsmCore.leBytes128 invR) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (19296 + 32 * c)) .full (AsmCore.leBytes128 msgL ++ AsmCore.leBytes128 msgR) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (24576 + 32 * c)) .full (AsmCore.leBytes128 e2L ++ AsmCore.leBytes128 e2R) ∗ Rst ∧
      ∀ patch : List (BitVec 8), patch.length = 32 →
        ptsTo (ab 0) .full (updateSlice stack (24064 + 32 * c) patch) =
          ptsTo (ab 0 + BitVec.ofNat 64 (24064 + 32 * c)) .full patch ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (19296 + 32 * c)) .full (AsmCore.leBytes128 msgL ++ AsmCore.leBytes128 msgR) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (24576 + 32 * c)) .full (AsmCore.leBytes128 e2L ++ AsmCore.leBytes128 e2R) ∗ Rst := by
    have hW := ptsTo_split_window (ab 0) stack (24064 + 32 * c) 32 (by omega) (by omega)
    have hPre := ptsTo_split_window (ab 0) (stack.take (24064 + 32 * c)) (19296 + 32 * c) 32 (by simp [hLen]; omega) (by simp [hLen])
    have hPost := ptsTo_split_window (ab 0 + BitVec.ofNat 64 (24064 + 32 * c + 32))
      (stack.drop (24064 + 32 * c + 32)) (24576 + 32 * c - (24064 + 32 * c + 32)) 32
      (by simp [hLen]; omega) (by simp [hLen]; omega)
    have hMsgEq : ((stack.take (24064 + 32 * c)).drop (19296 + 32 * c)).take 32 =
        AsmCore.leBytes128 msgL ++ AsmCore.leBytes128 msgR := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hMsgC
    have hE2Eq : ((stack.drop (24064 + 32 * c + 32)).drop (24576 + 32 * c - (24064 + 32 * c + 32))).take 32 =
        AsmCore.leBytes128 e2L ++ AsmCore.leBytes128 e2R := by
      rw [List.drop_drop, show 24064 + 32 * c + 32 + (24576 + 32 * c - (24064 + 32 * c + 32)) = 24576 + 32 * c by omega]
      exact hE2C
    have hE2Addr : ab 0 + BitVec.ofNat 64 (24064 + 32 * c + 32) +
        BitVec.ofNat 64 (24576 + 32 * c - (24064 + 32 * c + 32)) =
        ab 0 + BitVec.ofNat 64 (24576 + 32 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 24064 + 32 * c + 32 + (24576 + 32 * c - (24064 + 32 * c + 32)) = 24576 + 32 * c by omega]
    rw [hMsgEq] at hPre; rw [hE2Eq, hE2Addr] at hPost
    refine ⟨ptsTo (ab 0) .full ((stack.take (24064 + 32 * c)).take (19296 + 32 * c)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (19296 + 32 * c + 32)) .full ((stack.take (24064 + 32 * c)).drop (19296 + 32 * c + 32)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (24064 + 32 * c + 32)) .full ((stack.drop (24064 + 32 * c + 32)).take (24576 + 32 * c - (24064 + 32 * c + 32))) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (24064 + 32 * c + 32) + BitVec.ofNat 64 (24576 + 32 * c - (24064 + 32 * c + 32) + 32)) .full
          ((stack.drop (24064 + 32 * c + 32)).drop (24576 + 32 * c - (24064 + 32 * c + 32) + 32)), ?_, ?_⟩
    · rw [hW, hInvC, hPre, hPost]; sep_perm
    · intro patch hPLen
      rw [ptsTo_updateSlice_window (ab 0) stack patch (24064 + 32 * c) 32 hPLen (by omega) (by omega),
          hPre, hPost]; sep_perm
  -- Instantiate abstract step lemma!
  let bInv := ab 0 + BitVec.ofNat 64 (24064 + 32 * c)
  let bMsg := ab 0 + BitVec.ofNat 64 (19296 + 32 * c)
  let bE2 := ab 0 + BitVec.ofNat 64 (24576 + 32 * c)
  have ⟨senv', hStepOps, hCondRaw, hTArgsRaw, hEArgsRaw⟩ :=
    b360_ops_step bInv bMsg bE2 (ab 0 + 25856#64) (BitVec.ofNat 64 (16 - c))
      invL invR msgL msgR e2L e2R
      (dup8x16 3329#16) (dup8x16 20159#16)
      5316993114016037027336470557871834112#128
      323002139300386343124531078118684750591#128
  let sbInv : SymBuf := { base := bInv, len := 32, cache16 := [(0, invL), (16, invR)] }
  let sbMsg : SymBuf := { base := bMsg, len := 32, cache16 := [(0, msgL), (16, msgR)] }
  let sbE2 : SymBuf := { base := bE2, len := 32, cache16 := [(0, e2L), (16, e2R)] }
  let sbufs0 : List SymBuf := [sbInv, sbMsg, sbE2]
  let m0 : BufMem :=
    [ .init bInv .full (AsmCore.leBytes128 invL ++ AsmCore.leBytes128 invR),
      .init bMsg .full (AsmCore.leBytes128 msgL ++ AsmCore.leBytes128 msgR),
      .init bE2 .full (AsmCore.leBytes128 e2L ++ AsmCore.leBytes128 e2R) ]
  have hM0 : SymBufsMatch sbufs0 m0 :=
    symBufsMatch_cons symBuf_matches_pair16
      (symBufsMatch_cons symBuf_matches_pair16
        (symBufsMatch_cons symBuf_matches_pair16 symBufsMatch_nil))
  have hc1024 : (5316993114016037027336470557871834112#128 : BitVec 128) = dup8x16 1024#16 := by decide
  have hcM3329 : (323002139300386343124531078118684750591#128 : BitVec 128) = dup8x16 (-3329#16) := by decide
  have hOutL :
      simdMla8h
        (simdAdd8h (simdAdd8h e2L msgL)
          (simdSub8h (simdSshr8h (simdSqdmulh8h invL (dup8x16 1441#16)) 1)
            (simdSshr8h (simdSqdmulh8h (simdMul8h invL (dup8x16 55457#16)) (dup8x16 3329#16)) 1)))
        (simdSshr8h (simdAdd8h (simdSqdmulh8h
          (simdAdd8h (simdAdd8h e2L msgL)
            (simdSub8h (simdSshr8h (simdSqdmulh8h invL (dup8x16 1441#16)) 1)
              (simdSshr8h (simdSqdmulh8h (simdMul8h invL (dup8x16 55457#16)) (dup8x16 3329#16)) 1)))
          (dup8x16 20159#16)) 5316993114016037027336470557871834112#128) 11)
        323002139300386343124531078118684750591#128 = vL := by
    rw [hc1024, hcM3329]
    exact hwReencVAddVecL_eq inv16 e2 msg16 hc
  have hOutR :
      simdMla8h
        (simdAdd8h
          (simdSub8h (simdSshr8h (simdSqdmulh8h invR (dup8x16 1441#16)) 1)
            (simdSshr8h (simdSqdmulh8h (simdMul8h invR (dup8x16 55457#16)) (dup8x16 3329#16)) 1))
          (simdAdd8h e2R msgR))
        (simdSshr8h (simdAdd8h (simdSqdmulh8h
          (simdAdd8h
            (simdSub8h (simdSshr8h (simdSqdmulh8h invR (dup8x16 1441#16)) 1)
              (simdSshr8h (simdSqdmulh8h (simdMul8h invR (dup8x16 55457#16)) (dup8x16 3329#16)) 1))
            (simdAdd8h e2R msgR))
          (dup8x16 20159#16)) 5316993114016037027336470557871834112#128) 11)
        323002139300386343124531078118684750591#128 = vR := by
    rw [hc1024, hcM3329]
    exact hwReencVAddVecR_eq inv16 e2 msg16 hc
  rw [hOutL, hOutR] at hStepOps
  have hCond : (symEnvGet senv' 0).eval (symBases sbufs0) = .bool (decide (c + 1 < 16)) := by
    rw [hCondRaw]; dsimp only [SymVal.eval]; congr 1
    have hSub : BitVec.ofNat 64 (16 - c) - 1#64 = BitVec.ofNat 64 (15 - c) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hSub]
    by_cases hlt : c + 1 < 16
    · have hne : BitVec.ofNat 64 (15 - c) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      simp [hlt, beq_eq_false_iff_ne.mpr hne]
    · have h15 : 15 - c = 0 := by omega
      simp [hlt, h15]
  have hTArgs : ([1, 27, 70, 39, 46, 67, 66, 65, 64, 63, 62].map (symEnvGet senv')).map (SymVal.eval (symBases sbufs0)) =
      [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * (c + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 32 * (c + 1))),
        .int .w64 (ab 0 + 25856#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (24592 + 32 * (c + 1))),
        .int .w64 (BitVec.ofNat 64 (16 - (c + 1))),
        .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
        .v128 5316993114016037027336470557871834112#128,
        .v128 323002139300386343124531078118684750591#128,
        .int .w64 1441#64, .int .w64 55457#64 ] := by
    rw [hTArgsRaw]
    simp only [List.map_cons, List.map_nil, SymVal.eval, symBases, sbufs0,
      List.getElem?_cons_zero, List.getElem?_cons_succ, sbInv, sbMsg, sbE2, bInv, bMsg, bE2]
    have ha1 : ab 0 + BitVec.ofNat 64 (24064 + 32 * c) + 48#64 = ab 0 + BitVec.ofNat 64 (24080 + 32 * (c + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have ha2 : ab 0 + BitVec.ofNat 64 (19296 + 32 * c) + 48#64 = ab 0 + BitVec.ofNat 64 (19312 + 32 * (c + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have ha3 : ab 0 + BitVec.ofNat 64 (24576 + 32 * c) + 48#64 = ab 0 + BitVec.ofNat 64 (24592 + 32 * (c + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have ha4 : BitVec.ofNat 64 (16 - c) - 1#64 = BitVec.ofNat 64 (16 - (c + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    simp [ha1, ha2, ha3, ha4]
  have hEArgs : ([70].map (symEnvGet senv')).map (SymVal.eval (symBases sbufs0)) =
      [.int .w64 (ab 0 + 25856#64)] := by
    rw [hEArgsRaw]; rfl
  let sargs0 : List SymVal :=
    [ .ptr 0 16, .ptr 1 16, .val (.int .w64 (ab 0 + 25856#64)), .ptr 2 16,
      .val (.int .w64 (BitVec.ofNat 64 (16 - c))),
      .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 20159#16)),
      .val (.v128 5316993114016037027336470557871834112#128),
      .val (.v128 323002139300386343124531078118684750591#128),
      .val (.int .w64 1441#64), .val (.int .w64 55457#64) ]
  have hArgsEq : sargs0.map (SymVal.eval (symBases sbufs0)) =
      [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * c)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 32 * c)),
        .int .w64 (ab 0 + 25856#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (24592 + 32 * c)),
        .int .w64 (BitVec.ofNat 64 (16 - c)),
        .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
        .v128 5316993114016037027336470557871834112#128,
        .v128 323002139300386343124531078118684750591#128,
        .int .w64 1441#64, .int .w64 55457#64 ] := by
    simp only [sargs0, List.map_cons, List.map_nil, SymVal.eval, symBases, sbufs0,
      List.getElem?_cons_zero, List.getElem?_cons_succ, sbInv, sbMsg, sbE2, bInv, bMsg, bE2]
    have h1 : ab 0 + BitVec.ofNat 64 (24064 + 32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (24080 + 32 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have h2 : ab 0 + BitVec.ofNat 64 (19296 + 32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (19312 + 32 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have h3 : ab 0 + BitVec.ofNat 64 (24576 + 32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (24592 + 32 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    simp [h1, h2, h3]
  let sbufs' : List SymBuf := [{ sbInv with cache16 := [(16, vR), (0, vL)] }, sbMsg, sbE2]
  have hReach : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        SymBufsMatch sbufs' m' ∧
        if decide (c + 1 < 16) then
          out = .jump 360
            [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * (c + 1))),
              .int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 32 * (c + 1))),
              .int .w64 (ab 0 + 25856#64),
              .int .w64 (ab 0 + BitVec.ofNat 64 (24592 + 32 * (c + 1))),
              .int .w64 (BitVec.ofNat 64 (16 - (c + 1))),
              .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
              .v128 5316993114016037027336470557871834112#128,
              .v128 323002139300386343124531078118684750591#128,
              .int .w64 1441#64, .int .w64 55457#64 ] []
        else
          out = .jump 361 [.int .w64 (ab 0 + 25856#64)] [])
      360 (sargs0.map (SymVal.eval (symBases sbufs0))) [] m0 arm64BufRawSem := by
    have hBlk360 : mlkemV5Decaps768_l1.blocks[360]? = some (decaps768Blk 360) := rfl
    have hTerm360 : (decaps768Blk 360).term =
        Term.condBr 0 360 [1, 27, 70, 39, 46, 67, 66, 65, 64, 63, 62] 361 [70] := rfl
    refine bufReaches_condBr_of_stepMlKemOpsFast hBlk360 hTerm360
      (symBases_agree sbufs0) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      hStepOps hCond hM0 fun m' hM' => ?_
    split
    · rename_i hT
      rw [hTArgs]
      exact BufReaches.done _ _ _ _ ⟨hM', by simp []⟩
    · rename_i hF
      rw [hEArgs]
      exact BufReaches.done _ _ _ _ ⟨hM', by simp []⟩
  rw [hArgsEq] at hReach
  have hPre : (ptsTo (ab 0) .full stack ∗ F) ⊢ (interpBufMem arm64V4Arch.logic m0 ∗ (Rst ∗ F)) := by
    rw [hSplit3.1]
    simp only [m0, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    sep_perm
  refine hPre.trans (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768
    (bufReaches_keptAllocaPlan hReach) ?_ ?_)
  · intro nb nvs nrs m' ⟨hM', hOut⟩
    rcases symBufsMatch_cons_elim hM' with ⟨c0', r0', hm', hc0', hr0'⟩
    rcases symBufsMatch_cons_elim hr0' with ⟨c1', r1', hr0Eq, hc1', hr1'⟩
    rcases symBufsMatch_cons_elim hr1' with ⟨c2', r2', hr1Eq, hc2', hr2'⟩
    have hr2Eq := symBufsMatch_nil_elim hr2'; subst hr2Eq; subst hr1Eq; subst hr0Eq; subst hm'
    rcases hc0' with ⟨bs0', hEq0', hLen0', _, _, hC16_0', _, _⟩; subst hEq0'
    have hBs0' : bs0' = AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR := by
      have h0 := hC16_0' 0 vL rfl
      have h16 := hC16_0' 16 vR rfl
      exact bytes32_of_cache16 hLen0' h0.2.2 h16.2.2
    rcases hc1' with ⟨bs1', hEq1', hLen1', _, _, hC16_1', _, _⟩; subst hEq1'
    have hBs1' : bs1' = AsmCore.leBytes128 msgL ++ AsmCore.leBytes128 msgR := by
      have h0 := hC16_1' 0 msgL rfl
      have h16 := hC16_1' 16 msgR rfl
      exact bytes32_of_cache16 hLen1' h0.2.2 h16.2.2
    rcases hc2' with ⟨bs2', hEq2', hLen2', _, _, hC16_2', _, _⟩; subst hEq2'
    have hBs2' : bs2' = AsmCore.leBytes128 e2L ++ AsmCore.leBytes128 e2R := by
      have h0 := hC16_2' 0 e2L rfl
      have h16 := hC16_2' 16 e2R rfl
      exact bytes32_of_cache16 hLen2' h0.2.2 h16.2.2
    subst hBs0'; subst hBs1'; subst hBs2'
    have hRejoin :
        (interpBufMem arm64V4Arch.logic
          [.init sbInv.base .full (AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR),
           .init sbMsg.base .full (AsmCore.leBytes128 msgL ++ AsmCore.leBytes128 msgR),
           .init sbE2.base .full (AsmCore.leBytes128 e2L ++ AsmCore.leBytes128 e2R)] ∗ (Rst ∗ F)) ⊢
        (ptsTo (ab 0) .full (updateSlice stack (24064 + 32 * c) (AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR)) ∗ F) := by
      have hPLen : (AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR).length = 32 := by
        simp []
      rw [hSplit3.2 _ hPLen]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, sbInv, sbMsg, sbE2]
      sep_perm
    dsimp only at hCont
    by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true, ↓reduceIte] at hOut hCont
      cases hOut
      exact hRejoin.trans hCont
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hOut hCont
      cases hOut
      exact hRejoin.trans hCont
  · intro _ _ _ ⟨_, hOut⟩
    by_cases hlt : c + 1 < 16 <;> simp [hlt] at hOut

private theorem step_b360_to_b361
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {inv16 e2 msg16 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hLen0 : stack0.length = 25792)
    (hInv0 : (stack0.drop 24064).take 512 = poly16ToBytes inv16)
    (hMsg0 : (stack0.drop 19296).take 512 = poly16ToBytes msg16)
    (hE20 : (stack0.drop 24576).take 512 = poly16ToBytes e2)
    (hCont :
      let v16 := reencVPoly16 inv16 e2 msg16
      let stack1 := updateSlice stack0 24064 (poly16ToBytes v16)
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 361 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 360
        [ .int .w64 (ab 0 + 24080#64), .int .w64 (ab 0 + 19312#64),
          .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 24592#64),
          .int .w64 16#64, .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
          .v128 5316993114016037027336470557871834112#128,
          .v128 323002139300386343124531078118684750591#128,
          .int .w64 1441#64, .int .w64 55457#64 ] [] := by
  let v16 := reencVPoly16 inv16 e2 msg16
  let vBytes := poly16ToBytes v16
  let invBytes := poly16ToBytes inv16
  have hVLen : vBytes.length = 512 := Decaps768Defs.poly16ToBytes_length v16
  have hInvLen : invBytes.length = 512 := Decaps768Defs.poly16ToBytes_length inv16
  have hLoop : ∀ (rem : Nat), rem ≤ 16 → rem > 0 →
      let c := 16 - rem
      let pref := vBytes.take (32 * c) ++ invBytes.drop (32 * c)
      let st := updateSlice stack0 24064 pref
      (ptsTo (ab 0) .full st ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 360
          [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * c)),
            .int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 32 * c)),
            .int .w64 (ab 0 + 25856#64),
            .int .w64 (ab 0 + BitVec.ofNat 64 (24592 + 32 * c)),
            .int .w64 (BitVec.ofNat 64 (16 - c)),
            .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
            .v128 5316993114016037027336470557871834112#128,
            .v128 323002139300386343124531078118684750591#128,
            .int .w64 1441#64, .int .w64 55457#64 ] [] := by
    intro rem
    induction rem with
    | zero => intro _ hPos; omega
    | succ r ih =>
        intro hLe _
        dsimp only
        let c := 16 - (r + 1)
        have hc : c < 16 := by omega
        let pref := vBytes.take (32 * c) ++ invBytes.drop (32 * c)
        have hPrefLen : pref.length = 512 := by simp [pref, hVLen, hInvLen]; omega
        let st := updateSlice stack0 24064 pref
        have hStLen : st.length = 25792 := by
          rw [updateSlice_length (by rw [hPrefLen, hLen0]; omega), hLen0]
        have hInvC : (st.drop (24064 + 32 * c)).take 32 =
            AsmCore.leBytes128 (PolyVec128 inv16 ⟨2 * c, by omega⟩) ++
            AsmCore.leBytes128 (PolyVec128 inv16 ⟨2 * c + 1, by omega⟩) := by
          have h512 : (st.drop 24064).take 512 = pref := updateSlice_slice_eq hPrefLen (by omega)
          have hSub : (st.drop (24064 + 32 * c)).take 32 = (pref.drop (32 * c)).take 32 := by
            rw [← h512, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
          rw [hSub]
          have hDrop : pref.drop (32 * c) = invBytes.drop (32 * c) := by
            simp [pref, hVLen, show min (32 * c) 512 = 32 * c by omega]
          rw [hDrop]; exact poly16ToBytes_pair32 inv16 hc
        have hMsgC : (st.drop (19296 + 32 * c)).take 32 =
            AsmCore.leBytes128 (PolyVec128 msg16 ⟨2 * c, by omega⟩) ++
            AsmCore.leBytes128 (PolyVec128 msg16 ⟨2 * c + 1, by omega⟩) := by
          rw [updateSlice_slice_disjoint_left (by omega) (by omega)]
          have hSub : (stack0.drop (19296 + 32 * c)).take 32 = ((stack0.drop 19296).take 512 |>.drop (32 * c)).take 32 := by
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
          rw [hSub, hMsg0]; exact poly16ToBytes_pair32 msg16 hc
        have hE2C : (st.drop (24576 + 32 * c)).take 32 =
            AsmCore.leBytes128 (PolyVec128 e2 ⟨2 * c, by omega⟩) ++
            AsmCore.leBytes128 (PolyVec128 e2 ⟨2 * c + 1, by omega⟩) := by
          rw [updateSlice_slice_disjoint_right (by rw [hPrefLen, hLen0]; omega) (by rw [hPrefLen]; omega)]
          have hSub : (stack0.drop (24576 + 32 * c)).take 32 = ((stack0.drop 24576).take 512 |>.drop (32 * c)).take 32 := by
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
          rw [hSub, hE20]; exact poly16ToBytes_pair32 e2 hc
        refine b360_one_iter hc hStLen hInvC hMsgC hE2C ?_
        dsimp only
        let patch := AsmCore.leBytes128 (PolyVec128 v16 ⟨2 * c, by omega⟩) ++
          AsmCore.leBytes128 (PolyVec128 v16 ⟨2 * c + 1, by omega⟩)
        have hPatchEq : patch = (vBytes.drop (32 * c)).take 32 := (poly16ToBytes_pair32 v16 hc).symm
        have hPatchLen : patch.length = 32 := by simp [patch]
        let pref' := vBytes.take (32 * (c + 1)) ++ invBytes.drop (32 * (c + 1))
        have hPref'Eq : updateSlice pref (32 * c) patch = pref' := by
          unfold updateSlice
          have hT : pref.take (32 * c) = vBytes.take (32 * c) := by
            simp [pref, hVLen, show min (32 * c) 512 = 32 * c by omega]
          have hD : pref.drop (32 * c + patch.length) = invBytes.drop (32 * (c + 1)) := by
            rw [hPatchLen]
            simp only [pref, List.drop_append, List.length_take, hVLen,
              show min (32 * c) 512 = 32 * c by omega,
              List.drop_eq_nil_of_le (show (vBytes.take (32 * c)).length ≤ 32 * c + 32 by simp),
              List.nil_append, List.drop_drop]
            congr 1; omega
          have hVT : vBytes.take (32 * c) ++ patch = vBytes.take (32 * (c + 1)) := by
            rw [hPatchEq, show 32 * (c + 1) = 32 * c + 32 by omega, List.take_add]
          rw [hT, hD, hVT]
        have hStEq : updateSlice st (24064 + 32 * c) patch = updateSlice stack0 24064 pref' := by
          rw [updateSlice_nested (by omega) (by omega), hPref'Eq]
        rw [hStEq]
        by_cases hr : r = 0
        · subst hr
          have hc15 : c = 15 := rfl
          simp only [show ¬ (15 + 1 < 16) by decide, ↓reduceIte]
          have hFinal : pref' = vBytes := by
            simp only [pref', hc15, show 32 * (15 + 1) = 512 by rfl,
              List.take_of_length_le (Nat.le_of_eq hVLen),
              List.drop_eq_nil_of_le (Nat.le_of_eq hInvLen), List.append_nil]
          rw [hFinal]; exact hCont
        · have hlt : 16 - (r + 1) + 1 < 16 := by omega
          have hEq : 16 - (r + 1) + 1 = 16 - r := by omega
          simp only [hlt, ↓reduceIte]
          have hIH := ih (by omega) (by omega)
          dsimp only at hIH
          simpa only [pref', c, hEq] using hIH
  have h0 := hLoop 16 (Nat.le_refl _) (by decide)
  have hInit : updateSlice stack0 24064 invBytes = stack0 := by
    have hL : invBytes.length = 512 := hInvLen
    have hEq : invBytes = (stack0.drop 24064).take 512 := hInv0.symm
    unfold updateSlice
    rw [hL, hEq]
    have hD : (stack0.drop 24064).take 512 ++ stack0.drop 24576 = stack0.drop 24064 := by
      have : stack0.drop 24576 = (stack0.drop 24064).drop 512 := by rw [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [List.append_assoc, hD, List.take_append_drop]
  simpa [hInit] using h0

private theorem b361_ops_step (ab0 x29 ro5d0Ptr : BitVec 64) (dq5d0 : Dfrac) (c5d0 : BitVec 128) :
    let sbRo : SymBuf := { base := ro5d0Ptr, len := 16, dq := dq5d0, cache16 := [(0, c5d0)] }
    ∃ senv',
      stepMlKemOpsFast (fun s => if s == 47 then some (.ptr 0 0) else none)
        (fun s => if s == 0 then some (.val (.int .w64 ab0)) else none)
        (decaps768Blk 361).ops [.val (.int .w64 x29)] [sbRo] = some (senv', [sbRo]) ∧
      [4, 2, 37, 34, 29, 19, 0, 20, 7, 18].map (symEnvGet senv') =
        [ .val (.int .w64 ((ab0 + 20480#64 + 3584#64) + 16#64)),
          .val (.int .w64 960#64),
          .val (.int .w64 x29),
          .val (.v128 77885641318594292392624080437575695#128),
          .val (.v128 (dup8x16 3329#16)),
          .val (.v128 (dup4x32 1664#32)),
          .val (.int .w64 (ab0 + 16384#64 + 1776#64)),
          .val (.v128 (dup4x32 1048560#32)),
          .val (.v128 c5d0),
          .val (.v128 (dup4x32 10321340#32)) ] := by
  exact ⟨_, rfl, rfl⟩

private theorem step_b361_to_b362
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {ro5d0Ptr : BitVec 64} {dq5d0 : Dfrac} {F : SepProp}
    (hSym47 : envCtx.symAddr 47 = ro5d0Ptr)
    (hCont :
      (ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 362
          [ .int .w64 (ab 0 + 24080#64), .int .w64 960#64, .int .w64 (ab 0 + 25856#64),
            .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
            .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
            .v128 (dup4x32 1048560#32), .v128 0x000c000800040000000c000800040000#128,
            .v128 (dup4x32 10321340#32) ] []) :
    (ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 361 [.int .w64 (ab 0 + 25856#64)] [] := by
  let c5d0 : BitVec 128 := 0x000c000800040000000c000800040000#128
  let sbRo : SymBuf := { base := ro5d0Ptr, len := 16, dq := dq5d0, cache16 := [(0, c5d0)] }
  have ⟨senv', hStep, hOut⟩ := b361_ops_step (ab 0) (ab 0 + 25856#64) ro5d0Ptr dq5d0 c5d0
  let m0 : BufMem := [.init ro5d0Ptr dq5d0 (AsmCore.leBytes128 c5d0)]
  have hM0 : SymBufsMatch [sbRo] m0 := symBufsMatch_cons symBuf_matches_one16 symBufsMatch_nil
  have hBlk361 : mlkemV5Decaps768_l1.blocks[361]? = some (decaps768Blk 361) := rfl
  have hTerm361 : (decaps768Blk 361).term = Term.br 362 [4, 2, 37, 34, 29, 19, 0, 20, 7, 18] := rfl
  have hNextArgs : ([4, 2, 37, 34, 29, 19, 0, 20, 7, 18].map (symEnvGet senv')).map (SymVal.eval (symBases [sbRo])) =
      [ .int .w64 (ab 0 + 24080#64), .int .w64 960#64, .int .w64 (ab 0 + 25856#64),
        .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
        .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
        .v128 (dup4x32 1048560#32), .v128 c5d0, .v128 (dup4x32 10321340#32) ] := by
    rw [hOut]
    simp only [List.map_cons, List.map_nil, SymVal.eval]
    have ha1 : ab 0 + 20480#64 + 3584#64 + 16#64 = ab 0 + 24080#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have ha2 : ab 0 + 16384#64 + 1776#64 = ab 0 + 18160#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha1, ha2]
  have hReach : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => SymBufsMatch [sbRo] m' ∧
        out = .jump 362
          [ .int .w64 (ab 0 + 24080#64), .int .w64 960#64, .int .w64 (ab 0 + 25856#64),
            .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
            .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
            .v128 (dup4x32 1048560#32), .v128 c5d0, .v128 (dup4x32 10321340#32) ] [])
      361 [.int .w64 (ab 0 + 25856#64)] [] m0 arm64BufRawSem := by
    refine bufReaches_br_of_stepMlKemOpsFast (sargs := [.val (.int .w64 (ab 0 + 25856#64))])
      hBlk361 hTerm361 (symBases_agree [sbRo])
      (fun s sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; simp [SymVal.eval, symBases, sbRo, hSym47])
      (fun s sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; rfl)
      hStep hM0 fun m' hM' => by
        rw [hNextArgs]
        exact BufReaches.done _ _ _ _ ⟨hM', rfl⟩
  have hPre : (ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 c5d0) ∗ F) ⊢ (interpBufMem arm64V4Arch.logic m0 ∗ F) := by
    simp only [m0, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPre.trans (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768
    (bufReaches_keptAllocaPlan hReach) ?_ (fun _ _ _ ⟨_, h⟩ => by cases h))
  intro nb nvs nrs m' ⟨hM', hOut⟩
  cases hOut
  rcases symBufsMatch_cons_elim hM' with ⟨c0', r0', hm', hc0', hr0'⟩
  have hr0Eq := symBufsMatch_nil_elim hr0'; subst hr0Eq; subst hm'
  rcases hc0' with ⟨bs0', hEq0', hLen0', _, _, hC16_0', _, _⟩; subst hEq0'
  have h0 := hC16_0' 0 c5d0 rfl
  have hBs0' : bs0' = AsmCore.leBytes128 c5d0 := by
    have hD : bs0'.length = 16 := hLen0'
    have hE : Val.encodeLE .w128 (.v128 c5d0) = AsmCore.leBytes128 c5d0 := rfl
    simpa [List.take_of_length_le (Nat.le_of_eq hD), hE] using h0.2.2
  subst hBs0'
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, sbRo]
  exact hCont

private def b362PackWord (vL vR cMaskF c3329 c1664 cFff0 c5d0 cMul : BitVec 128) : BitVec 64 :=
  let uL := simdAdd8h (simdCmltZero8h vL &&& c3329) vL
  let uR := simdAdd8h (simdCmltZero8h vR &&& c3329) vR
  let evL := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s uL 4 &&& cFff0) c1664) cMul) 4
  let odL := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s uL 12 &&& dup4x32 0xfffffff0#32) c1664) cMul) 4
  let evR := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s uR 4 &&& cFff0) c1664) cMul) 4
  let odR := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s uR 12 &&& dup4x32 0xfffffff0#32) c1664) cMul) 4
  let compL := simdTrn1_8h evL odL &&& cMaskF
  let compR := simdTrn1_8h evR odR &&& cMaskF
  let lowL := simdUshl8h compL c5d0
  let lowR := simdUshl8h compR c5d0
  let s0_lo : BitVec 64 := (((simdAddv4h lowL).zeroExtend 128).truncate 32).zeroExtend 64
  let s0_hi : BitVec 64 := (((simdAddv4h (simdExt16b lowL lowL 8)).zeroExtend 128).truncate 32).zeroExtend 64
  let s1_lo : BitVec 64 := (((simdAddv4h lowR).zeroExtend 128).truncate 32).zeroExtend 64
  let s1_hi : BitVec 64 := (((simdAddv4h (simdExt16b lowR lowR 8)).zeroExtend 128).truncate 32).zeroExtend 64
  let w11_a : BitVec 64 := ((s0_hi.truncate 32) <<< (16 : Nat)).zeroExtend 64
  let w11_b : BitVec 64 := bvInsertBits 0 16 w11_a s0_lo
  let w11_c : BitVec 64 := w11_b ||| (s1_lo <<< (32 : Nat))
  w11_c ||| (s1_hi <<< (48 : Nat))

private theorem b362PackWord_leBytes64 (vL vR : BitVec 128) :
    AsmCore.leBytes64
      (b362PackWord vL vR
        77885641318594292392624080437575695#128 (dup8x16 3329#16)
        (dup4x32 1664#32) (dup4x32 1048560#32)
        0x000c000800040000000c000800040000#128 (dup4x32 10321340#32)) =
      neonSerialize4Bytes (hwCompress4Vec vL) (hwCompress4Vec vR) := by
  have hcF : (77885641318594292392624080437575695#128 : BitVec 128) = dup8x16 0x000f#16 := by decide
  have hcFff0 : dup4x32 1048560#32 = dup4x32 0x000ffff0#32 := rfl
  have hcMask32 : dup4x32 0xfffffff0#32 = 0xfffffff0fffffff0fffffff0fffffff0#128 := by decide
  have hAndF : ∀ x : BitVec 128, (x &&& dup8x16 0x000f#16) &&& dup8x16 0x000f#16 = x &&& dup8x16 0x000f#16 := by
    intro x; rw [BitVec.and_assoc, BitVec.and_self]
  have hIns0 : ∀ a b : BitVec 64,
      bvInsertBits 0 16 a b = (a &&& 0xffffffffffff0000#64) ||| (b &&& 0x000000000000ffff#64) := by
    intro a b
    unfold bvInsertBits
    dsimp only
    rw [show ~~~((BitVec.ofNat 64 (2 ^ 16 - 1)) <<< 0) = 0xffffffffffff0000#64 by decide,
        show BitVec.ofNat 64 (2 ^ 16 - 1) = 0x000000000000ffff#64 by decide,
        BitVec.shiftLeft_zero]
  unfold b362PackWord
  dsimp only
  rw [hcF, hcFff0, hcMask32]
  have hL : simdTrn1_8h
      (simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s (simdAdd8h (simdCmltZero8h vL &&& dup8x16 3329#16) vL) 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32)) (dup4x32 10321340#32)) 4)
      (simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s (simdAdd8h (simdCmltZero8h vL &&& dup8x16 3329#16) vL) 12 &&& 0xfffffff0fffffff0fffffff0fffffff0#128) (dup4x32 1664#32)) (dup4x32 10321340#32)) 4) &&& dup8x16 0x000f#16 =
      hwCompress4Vec vL := rfl
  have hR : simdTrn1_8h
      (simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s (simdAdd8h (simdCmltZero8h vR &&& dup8x16 3329#16) vR) 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32)) (dup4x32 10321340#32)) 4)
      (simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s (simdAdd8h (simdCmltZero8h vR &&& dup8x16 3329#16) vR) 12 &&& 0xfffffff0fffffff0fffffff0fffffff0#128) (dup4x32 1664#32)) (dup4x32 10321340#32)) 4) &&& dup8x16 0x000f#16 =
      hwCompress4Vec vR := rfl
  rw [hL, hR, hIns0]
  have hIdemL : hwCompress4Vec vL &&& dup8x16 0x000f#16 = hwCompress4Vec vL := by
    unfold hwCompress4Vec; dsimp only; exact hAndF _
  have hIdemR : hwCompress4Vec vR &&& dup8x16 0x000f#16 = hwCompress4Vec vR := by
    unfold hwCompress4Vec; dsimp only; exact hAndF _
  have hSer := serialize4_gpr_pack_eq (hwCompress4Vec vL) (hwCompress4Vec vR)
  dsimp only at hSer
  rw [hIdemL, hIdemR] at hSer
  exact hSer

private theorem b362_ops_step (bV bCt1 x29 idx : BitVec 64)
    (vL vR cMaskF c3329 c1664 cFff0 c5d0 cMul : BitVec 128) :
    let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vL), (16, vR)] }
    let sargs0 : List SymVal :=
      [ .ptr 0 16, .val (.int .w64 idx), .val (.int .w64 x29),
        .val (.v128 cMaskF), .val (.v128 c3329), .val (.v128 c1664),
        .val (.int .w64 bCt1), .val (.v128 cFff0), .val (.v128 c5d0), .val (.v128 cMul) ]
    let wOut := b362PackWord vL vR cMaskF c3329 c1664 cFff0 c5d0 cMul
    ∃ senv1 senv2,
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        ((decaps768Blk 362).ops.take 62) sargs0.reverse [sbV] = some (senv1, [sbV]) ∧
      symEnvGet senv1 0 = .val (.int .w64 (bCt1 + idx)) ∧
      symEnvGet senv1 1 = .val (.int .w64 wOut) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        ((decaps768Blk 362).ops.drop 63) senv1 [sbV] = some (senv2, [sbV]) ∧
      symEnvGet senv2 0 = .val (.bool (!(idx + 8#64 - 1088#64 == 0#64))) ∧
      [64, 8, 79, 78, 77, 76, 75, 74, 73, 72].map (symEnvGet senv2) =
        [ .ptr 0 48, .val (.int .w64 (idx + 8#64)), .val (.int .w64 x29),
          .val (.v128 cMaskF), .val (.v128 c3329), .val (.v128 c1664),
          .val (.int .w64 bCt1), .val (.v128 cFff0), .val (.v128 c5d0), .val (.v128 cMul) ] ∧
      [79].map (symEnvGet senv2) = [.val (.int .w64 x29)] := by
  let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vL), (16, vR)] }
  let sargs0 : List SymVal :=
    [ .ptr 0 16, .val (.int .w64 idx), .val (.int .w64 x29),
      .val (.v128 cMaskF), .val (.v128 c3329), .val (.v128 c1664),
      .val (.int .w64 bCt1), .val (.v128 cFff0), .val (.v128 c5d0), .val (.v128 cMul) ]
  have hS : (decaps768Blk 362).ops.take 62 =
      (decaps768Blk 362).ops.take 31 ++ ((decaps768Blk 362).ops.drop 31).take 31 := rfl
  have h1a : ∃ senvMid,
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        ((decaps768Blk 362).ops.take 31) sargs0.reverse [sbV] = some (senvMid, [sbV]) ∧
      ∃ senv1,
        stepMlKemOpsFast (fun _ => none) (fun _ => none)
          (((decaps768Blk 362).ops.drop 31).take 31) senvMid [sbV] = some (senv1, [sbV]) ∧
        symEnvGet senv1 0 = .val (.int .w64 (bCt1 + idx)) ∧
        symEnvGet senv1 1 = .val (.int .w64 (b362PackWord vL vR cMaskF c3329 c1664 cFff0 c5d0 cMul)) ∧
        ∃ senv2,
          stepMlKemOpsFast (fun _ => none) (fun _ => none)
            ((decaps768Blk 362).ops.drop 63) senv1 [sbV] = some (senv2, [sbV]) ∧
          symEnvGet senv2 0 = .val (.bool (!(idx + 8#64 - 1088#64 == 0#64))) ∧
          [64, 8, 79, 78, 77, 76, 75, 74, 73, 72].map (symEnvGet senv2) =
            [ .ptr 0 48, .val (.int .w64 (idx + 8#64)), .val (.int .w64 x29),
              .val (.v128 cMaskF), .val (.v128 c3329), .val (.v128 c1664),
              .val (.int .w64 bCt1), .val (.v128 cFff0), .val (.v128 c5d0), .val (.v128 cMul) ] ∧
          [79].map (symEnvGet senv2) = [.val (.int .w64 x29)] :=
    ⟨_, rfl, _, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩
  rcases h1a with ⟨senvMid, hMid, senv1, h1b, hAddr, hVal, senv2, h2, hCond, hT, hE⟩
  refine ⟨senv1, senv2, ?_, hAddr, hVal, h2, hCond, hT, hE⟩
  rw [hS, stepMlKemOpsFast_append, hMid]
  exact h1b

private theorem b362_one_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {v16 : Poly16} {stack : List (BitVec 8)} {F : SepProp}
    {c : Nat} (hc : c < 16)
    (hLen : stack.length = 25792)
    (hVC : (stack.drop (24064 + 32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 v16 ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
    (hCont :
      let patch := neonSerialize4Bytes
        (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
        (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
      let stack' := updateSlice stack (19120 + 8 * c) patch
      if c + 1 < 16 then
        (ptsTo (ab 0) .full stack' ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 362
            [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * (c + 1))),
              .int .w64 (BitVec.ofNat 64 (960 + 8 * (c + 1))),
              .int .w64 (ab 0 + 25856#64),
              .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
              .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
              .v128 (dup4x32 1048560#32), .v128 0x000c000800040000000c000800040000#128,
              .v128 (dup4x32 10321340#32) ] []
      else
        (ptsTo (ab 0) .full stack' ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 363 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 362
        [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * c)),
          .int .w64 (BitVec.ofNat 64 (960 + 8 * c)),
          .int .w64 (ab 0 + 25856#64),
          .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
          .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
          .v128 (dup4x32 1048560#32), .v128 0x000c000800040000000c000800040000#128,
          .v128 (dup4x32 10321340#32) ] [] := by
  let vL := PolyVec128 v16 ⟨2 * c, by omega⟩
  let vR := PolyVec128 v16 ⟨2 * c + 1, by omega⟩
  let oldCt2 := (stack.drop (19120 + 8 * c)).take 8
  have hOldLen : oldCt2.length = 8 := by simp [oldCt2, hLen]; omega
  have hSplit := ptsTo_split_disjoint2 (ab 0) stack (19120 + 8 * c) 8 (24064 + 32 * c) 32
    (by omega) (by omega) (by omega)
  let Rst := ptsTo (ab 0) .full (stack.take (19120 + 8 * c)) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (19120 + 8 * c + 8)) .full ((stack.drop (19120 + 8 * c + 8)).take (24064 + 32 * c - (19120 + 8 * c + 8))) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24064 + 32 * c + 32)) .full (stack.drop (24064 + 32 * c + 32))
  have hSplitUpd : ∀ patch : List (BitVec 8), patch.length = 8 →
      ptsTo (ab 0) .full (updateSlice stack (19120 + 8 * c) patch) =
        ptsTo (ab 0 + BitVec.ofNat 64 (19120 + 8 * c)) .full patch ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (24064 + 32 * c)) .full (AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR) ∗ Rst := by
    intro patch hPLen
    have hL' : (updateSlice stack (19120 + 8 * c) patch).length = 25792 := by
      rw [updateSlice_length (by omega), hLen]
    rw [ptsTo_split_disjoint2 (ab 0) (updateSlice stack (19120 + 8 * c) patch)
        (19120 + 8 * c) 8 (24064 + 32 * c) 32 (by omega) (by omega) (by omega),
        updateSlice_take_left (by omega) (Nat.le_refl _),
        updateSlice_slice_eq hPLen (by omega),
        updateSlice_slice_disjoint_right (q := 19120 + 8 * c + 8) (by omega) (by omega),
        updateSlice_slice_disjoint_right (q := 24064 + 32 * c) (by omega) (by omega),
        updateSlice_drop_right (by omega) (by omega), hVC]
    dsimp only [Rst]; sep_perm
  let bV := ab 0 + BitVec.ofNat 64 (24064 + 32 * c)
  let bCt2 := ab 0 + BitVec.ofNat 64 (19120 + 8 * c)
  let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vL), (16, vR)] }
  let wOut := b362PackWord vL vR
    77885641318594292392624080437575695#128 (dup8x16 3329#16)
    (dup4x32 1664#32) (dup4x32 1048560#32)
    0x000c000800040000000c000800040000#128 (dup4x32 10321340#32)
  have hWOutBytes : AsmCore.leBytes64 wOut = neonSerialize4Bytes (hwCompress4Vec vL) (hwCompress4Vec vR) :=
    b362PackWord_leBytes64 vL vR
  have ⟨senv1, senv2, hStep1, hAddr1, hVal1, hStep2, hCondRaw, hTArgsRaw, hEArgsRaw⟩ :=
    b362_ops_step bV (ab 0 + 18160#64) (ab 0 + 25856#64) (BitVec.ofNat 64 (960 + 8 * c))
      vL vR 77885641318594292392624080437575695#128 (dup8x16 3329#16)
      (dup4x32 1664#32) (dup4x32 1048560#32)
      0x000c000800040000000c000800040000#128 (dup4x32 10321340#32)
  let m0 : BufMem := [.init bV .full (AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR)]
  have hM0 : SymBufsMatch [sbV] m0 := symBufsMatch_cons symBuf_matches_pair16 symBufsMatch_nil
  have hStepEq := evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 362 (by decide)
    [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * c)),
      .int .w64 (BitVec.ofNat 64 (960 + 8 * c)),
      .int .w64 (ab 0 + 25856#64),
      .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
      .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
      .v128 (dup4x32 1048560#32), .v128 0x000c000800040000000c000800040000#128,
      .v128 (dup4x32 10321340#32) ] []
  have hOpsSplit : (decaps768Blk 362).ops.map PromotedOp.orig =
      ((decaps768Blk 362).ops.take 62).map .orig ++
      (.orig (.store .w64 0 1) :: ((decaps768Blk 362).ops.drop 63).map .orig) := rfl
  have hTerm362 : (decaps768Blk 362).term =
      .condBr 0 362 [64, 8, 79, 78, 77, 76, 75, 74, 73, 72] 363 [79] := rfl
  have hArgs0 :
      ([ .ptr 0 16, .val (.int .w64 (BitVec.ofNat 64 (960 + 8 * c))), .val (.int .w64 (ab 0 + 25856#64)),
         .val (.v128 77885641318594292392624080437575695#128), .val (.v128 (dup8x16 3329#16)),
         .val (.v128 (dup4x32 1664#32)), .val (.int .w64 (ab 0 + 18160#64)),
         .val (.v128 (dup4x32 1048560#32)), .val (.v128 0x000c000800040000000c000800040000#128),
         .val (.v128 (dup4x32 10321340#32)) ] : List SymVal).reverse.map (SymVal.eval (symBases [sbV])) =
      [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * c)),
        .int .w64 (BitVec.ofNat 64 (960 + 8 * c)),
        .int .w64 (ab 0 + 25856#64),
        .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
        .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
        .v128 (dup4x32 1048560#32), .v128 0x000c000800040000000c000800040000#128,
        .v128 (dup4x32 10321340#32) ].reverse := by
    have ha : ab 0 + BitVec.ofNat 64 (24064 + 32 * c) + BitVec.ofNat 64 16 =
        ab 0 + BitVec.ofNat 64 (24080 + 32 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [List.map_reverse]; congr 1
    simp only [List.map_cons, List.map_nil, SymVal.eval, symBases, sbV, bV,
      List.getElem?_cons_zero, ha]
  have hPre : (ptsTo (ab 0) .full stack ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic m0 ∗ (ptsTo bCt2 .full oldCt2 ∗ Rst ∗ F)) := by
    rw [hSplit, hVC]
    simp only [m0, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, bV, bCt2, oldCt2, Rst]
    sep_perm
  refine Entails.trans hPre (Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768))
  rw [hStepEq, hOpsSplit, hTerm362, ← hArgs0]
  refine arm64WpFuncM_of_stepMlKemOpsFast (symBases_agree [sbV])
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep1 hM0 ?_
  intro m1 hM1
  simp only [evalPromotedOps]
  have hAddrEval : (envGet (senv1.map (SymVal.eval (symBases [sbV]))) 0).as64 = bCt2 := by
    have hE := envGet_map_symVal (symBases [sbV]) senv1 0
    rw [hAddr1] at hE
    rw [hE]
    simp only [SymVal.eval, Val.as64, bCt2]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hValEval : envGet (senv1.map (SymVal.eval (symBases [sbV]))) 1 = .int .w64 wOut := by
    have hE := envGet_map_symVal (symBases [sbV]) senv1 1
    rw [hVal1] at hE
    simpa [SymVal.eval] using hE
  rw [hAddrEval, hValEval]
  have hPermStore : (interpBufMem arm64V4Arch.logic m1 ∗ (ptsTo bCt2 .full oldCt2 ∗ Rst ∗ F)) ⊢
      (ptsTo bCt2 .full oldCt2 ∗ (interpBufMem arm64V4Arch.logic m1 ∗ Rst ∗ F)) := by sep_perm
  refine hPermStore.trans (wpFuncM_store_full arm64V4Arch envCtx cfg (fun o _ => onExit o) (w := .w64) (a := bCt2) (v := .int .w64 wOut) hOldLen ?_)
  have hPerm2 : ((interpBufMem arm64V4Arch.logic m1 ∗ Rst ∗ F) ∗ ptsTo bCt2 .full (Val.encodeLE .w64 (.int .w64 wOut))) ⊢
      (interpBufMem arm64V4Arch.logic m1 ∗ (ptsTo bCt2 .full (AsmCore.leBytes64 wOut) ∗ Rst ∗ F)) := by
    change ((interpBufMem arm64V4Arch.logic m1 ∗ Rst ∗ F) ∗ ptsTo bCt2 .full (AsmCore.leBytes64 wOut)) ⊢ _
    sep_perm
  refine hPerm2.trans ?_
  have hNilApp : ((decaps768Blk 362).ops.drop 63).map PromotedOp.orig =
      ((decaps768Blk 362).ops.drop 63).map PromotedOp.orig ++ [] := (List.append_nil _).symm
  rw [hNilApp]
  refine arm64WpFuncM_of_stepMlKemOpsFast (symBases_agree [sbV])
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep2 hM1 ?_
  intro m2 hM2
  simp only [evalPromotedOps, evalPromotedTerm]
  have hCondEval : (envGet (senv2.map (SymVal.eval (symBases [sbV]))) 0).asBool = decide (c + 1 < 16) := by
    have hE := envGet_map_symVal (symBases [sbV]) senv2 0
    rw [hCondRaw] at hE
    rw [hE]
    simp only [SymVal.eval, Val.asBool]
    have hEq : (BitVec.ofNat 64 (960 + 8 * c) + 8#64 - 1088#64 == 0#64) = decide (c = 15) := by
      have h1 : BitVec.ofNat 64 (960 + 8 * c) + 8#64 = BitVec.ofNat 64 (968 + 8 * c) := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [h1]
      by_cases h15 : c = 15
      · subst h15; decide
      · simp only [h15, decide_false, beq_eq_false_iff_ne]
        intro hZero
        have hSub : BitVec.ofNat 64 (968 + 8 * c) = 1088#64 := by
          rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (968 + 8 * c)) 1088#64, hZero, BitVec.zero_add]
        have hNat := congrArg BitVec.toNat hSub
        simp only [BitVec.toNat_ofNat] at hNat
        omega
    rw [hEq]
    by_cases h15 : c = 15
    · simp [h15]
    · simp [h15]; omega
  rcases symBufsMatch_cons_elim hM2 with ⟨c0', r0', hm2', hc0', hr0'⟩
  have hr0Eq := symBufsMatch_nil_elim hr0'; subst hr0Eq; subst hm2'
  rcases hc0' with ⟨bs0', hEq0', hLen0', _, _, hC16_0', _, _⟩; subst hEq0'
  have hBs0' : bs0' = AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR := by
    have h0 := hC16_0' 0 vL rfl
    have h16 := hC16_0' 16 vR rfl
    exact bytes32_of_cache16 hLen0' h0.2.2 h16.2.2
  subst hBs0'
  have hRejoin :
      (interpBufMem arm64V4Arch.logic [.init bV .full (AsmCore.leBytes128 vL ++ AsmCore.leBytes128 vR)] ∗
        (ptsTo bCt2 .full (AsmCore.leBytes64 wOut) ∗ Rst ∗ F)) ⊢
      (ptsTo (ab 0) .full (updateSlice stack (19120 + 8 * c) (neonSerialize4Bytes (hwCompress4Vec vL) (hwCompress4Vec vR))) ∗ F) := by
    rw [← hWOutBytes, hSplitUpd (AsmCore.leBytes64 wOut) (by simp)]
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, bV, bCt2]
    sep_perm
  rw [hCondEval]
  dsimp only at hCont
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true, ↓reduceIte, arm64WpFuncM_ret] at hCont ⊢
    have hTArgs : envGetList (senv2.map (SymVal.eval (symBases [sbV])))
          [64, 8, 79, 78, 77, 76, 75, 74, 73, 72] =
        [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * (c + 1))),
          .int .w64 (BitVec.ofNat 64 (960 + 8 * (c + 1))),
          .int .w64 (ab 0 + 25856#64),
          .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
          .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
          .v128 (dup4x32 1048560#32), .v128 0x000c000800040000000c000800040000#128,
          .v128 (dup4x32 10321340#32) ] := by
      have hMap : envGetList (senv2.map (SymVal.eval (symBases [sbV])))
            [64, 8, 79, 78, 77, 76, 75, 74, 73, 72] =
          ([64, 8, 79, 78, 77, 76, 75, 74, 73, 72].map (symEnvGet senv2)).map (SymVal.eval (symBases [sbV])) := by
        simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
      rw [hMap, hTArgsRaw]
      simp only [List.map_cons, List.map_nil, SymVal.eval, symBases, sbV, bV, List.getElem?_cons_zero]
      have ha1 : ab 0 + BitVec.ofNat 64 (24064 + 32 * c) + BitVec.ofNat 64 48 =
          ab 0 + BitVec.ofNat 64 (24080 + 32 * (c + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      have ha2 : BitVec.ofNat 64 (960 + 8 * c) + 8#64 = BitVec.ofNat 64 (960 + 8 * (c + 1)) := by
        rw [← BitVec.ofNat_add]; congr 1
      rw [ha1, ha2]
    rw [hTArgs]
    exact hRejoin.trans hCont
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret] at hCont ⊢
    have hEArgs : envGetList (senv2.map (SymVal.eval (symBases [sbV]))) [79] =
        [.int .w64 (ab 0 + 25856#64)] := by
      have hMap : envGetList (senv2.map (SymVal.eval (symBases [sbV]))) [79] =
          ([79].map (symEnvGet senv2)).map (SymVal.eval (symBases [sbV])) := by
        simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
      rw [hMap, hEArgsRaw]; rfl
    rw [hEArgs]
    exact hRejoin.trans hCont

private theorem step_b362_to_b363
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {v16 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hLen0 : stack0.length = 25792)
    (hV0 : (stack0.drop 24064).take 512 = poly16ToBytes v16)
    (hCont :
      let ct2Bytes := ((List.range 16).map fun c =>
        if h : c < 16 then
          neonSerialize4Bytes
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
        else []).flatten
      let stack1 := updateSlice stack0 19120 ct2Bytes
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 363 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 362
        [ .int .w64 (ab 0 + 24080#64), .int .w64 960#64, .int .w64 (ab 0 + 25856#64),
          .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
          .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
          .v128 (dup4x32 1048560#32), .v128 0x000c000800040000000c000800040000#128,
          .v128 (dup4x32 10321340#32) ] [] := by
  let chunk : Nat → List (BitVec 8) := fun c =>
    if h : c < 16 then
      neonSerialize4Bytes
        (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
        (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
    else []
  have hChunkLen : ∀ c, c < 16 → (chunk c).length = 8 := by
    intro c hc
    simp only [chunk, hc, ↓reduceDIte, ← b362PackWord_leBytes64]
    exact AtomSep.length_leBytes64 _
  let ct2Bytes := ((List.range 16).map chunk).flatten
  have hCt2Chunk : ∀ c, c < 16 → (ct2Bytes.drop (8 * c)).take 8 = chunk c := by
    intro c hc
    have hPre : ((List.range c).map chunk).flatten.length = 8 * c := by
      have hAll : ∀ k, k ≤ 16 → ((List.range k).map chunk).flatten.length = 8 * k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ m ih =>
            intro hm
            rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_singleton, List.length_append, ih (by omega), hChunkLen m (by omega)]
            omega
      exact hAll c (by omega)
    have hRange : List.range 16 = List.range c ++ [c] ++ (List.range (16 - (c + 1))).map (· + (c + 1)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_range]
        by_cases h1 : i < c
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_range]
        · by_cases h2 : i = c
          · subst h2
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp; omega
    have hFlat : ct2Bytes = ((List.range c).map chunk).flatten ++ chunk c ++
        (((List.range (16 - (c + 1))).map (· + (c + 1))).map chunk).flatten := by
      simp only [ct2Bytes, hRange, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
    rw [hFlat, List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 8 * c - ((List.range c).map chunk).flatten.length = 0 by omega,
      List.drop_zero, List.take_append_of_le_length (by rw [hChunkLen c hc]),
      List.take_of_length_le (by rw [hChunkLen c hc])]
  have hCt2Len : ct2Bytes.length = 128 := by
    have hAll : ∀ k, k ≤ 16 → ((List.range k).map chunk).flatten.length = 8 * k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, List.length_append, ih (by omega), hChunkLen m (by omega)]
          omega
    exact hAll 16 (Nat.le_refl _)
  let oldCt2 := (stack0.drop 19120).take 128
  have hOldCt2Len : oldCt2.length = 128 := by simp [oldCt2, hLen0]
  have hLoop : ∀ (rem : Nat), rem ≤ 16 → rem > 0 →
      let c := 16 - rem
      let pref := ct2Bytes.take (8 * c) ++ oldCt2.drop (8 * c)
      let st := updateSlice stack0 19120 pref
      (ptsTo (ab 0) .full st ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 362
          [ .int .w64 (ab 0 + BitVec.ofNat 64 (24080 + 32 * c)),
            .int .w64 (BitVec.ofNat 64 (960 + 8 * c)),
            .int .w64 (ab 0 + 25856#64),
            .v128 77885641318594292392624080437575695#128, .v128 (dup8x16 3329#16),
            .v128 (dup4x32 1664#32), .int .w64 (ab 0 + 18160#64),
            .v128 (dup4x32 1048560#32), .v128 0x000c000800040000000c000800040000#128,
            .v128 (dup4x32 10321340#32) ] [] := by
    intro rem
    induction rem with
    | zero => intro _ hPos; omega
    | succ r ih =>
        intro hLe _
        dsimp only
        let c := 16 - (r + 1)
        have hc : c < 16 := by omega
        let pref := ct2Bytes.take (8 * c) ++ oldCt2.drop (8 * c)
        have hPrefLen : pref.length = 128 := by simp [pref, hCt2Len, hOldCt2Len]; omega
        let st := updateSlice stack0 19120 pref
        have hStLen : st.length = 25792 := by
          rw [updateSlice_length (by omega), hLen0]
        have hVC : (st.drop (24064 + 32 * c)).take 32 =
            AsmCore.leBytes128 (PolyVec128 v16 ⟨2 * c, by omega⟩) ++
            AsmCore.leBytes128 (PolyVec128 v16 ⟨2 * c + 1, by omega⟩) := by
          rw [updateSlice_slice_disjoint_right (by omega) (by omega)]
          have hSub : (stack0.drop (24064 + 32 * c)).take 32 = ((stack0.drop 24064).take 512 |>.drop (32 * c)).take 32 := by
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
          rw [hSub, hV0]; exact poly16ToBytes_pair32 v16 hc
        refine b362_one_iter hc hStLen hVC ?_
        dsimp only
        have hPatchEq : neonSerialize4Bytes
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩)) = (ct2Bytes.drop (8 * c)).take 8 := by
          rw [hCt2Chunk c hc]; simp [chunk, hc]
        have hPatchLen : (neonSerialize4Bytes
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))).length = 8 := by
          rw [← b362PackWord_leBytes64]; exact AtomSep.length_leBytes64 _
        let pref' := ct2Bytes.take (8 * (c + 1)) ++ oldCt2.drop (8 * (c + 1))
        have hPref'Eq : updateSlice pref (8 * c)
            (neonSerialize4Bytes
              (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
              (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))) = pref' := by
          unfold updateSlice
          have hT : pref.take (8 * c) = ct2Bytes.take (8 * c) := by
            simp [pref, hCt2Len, show min (8 * c) 128 = 8 * c by omega]
          have hD : pref.drop (8 * c + (neonSerialize4Bytes
              (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
              (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))).length) =
              oldCt2.drop (8 * (c + 1)) := by
            rw [hPatchLen]
            simp only [pref, List.drop_append, List.length_take, hCt2Len,
              show min (8 * c) 128 = 8 * c by omega,
              List.drop_eq_nil_of_le (show (ct2Bytes.take (8 * c)).length ≤ 8 * c + 8 by simp),
              List.nil_append, List.drop_drop]
            congr 1; omega
          have hCT : ct2Bytes.take (8 * c) ++ neonSerialize4Bytes
              (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
              (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩)) =
              ct2Bytes.take (8 * (c + 1)) := by
            rw [hPatchEq, show 8 * (c + 1) = 8 * c + 8 by omega, List.take_add]
          rw [hT, hD, hCT]
        have hStEq : updateSlice st (19120 + 8 * c)
            (neonSerialize4Bytes
              (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
              (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))) =
            updateSlice stack0 19120 pref' := by
          rw [updateSlice_nested (by omega) (by omega), hPref'Eq]
        rw [hStEq]
        by_cases hr : r = 0
        · subst hr
          have hc15 : c = 15 := rfl
          simp only [show ¬ (15 + 1 < 16) by decide, ↓reduceIte]
          have hFinal : pref' = ct2Bytes := by
            simp only [pref', hc15, show 8 * (15 + 1) = 128 by rfl,
              List.take_of_length_le (Nat.le_of_eq hCt2Len),
              List.drop_eq_nil_of_le (Nat.le_of_eq hOldCt2Len), List.append_nil]
          rw [hFinal]; exact hCont
        · have hlt : 16 - (r + 1) + 1 < 16 := by omega
          have hEq : 16 - (r + 1) + 1 = 16 - r := by omega
          simp only [hlt, ↓reduceIte]
          have hIH := ih (by omega) (by omega)
          dsimp only at hIH
          simpa only [pref', c, hEq] using hIH
  have h0 := hLoop 16 (Nat.le_refl _) (by decide)
  have hInit : updateSlice stack0 19120 (ct2Bytes.take 0 ++ oldCt2.drop 0) = stack0 := by
    simp only [List.take_zero, List.drop_zero, List.nil_append, oldCt2, updateSlice,
      List.length_take, List.length_drop, hLen0]
    have hMin : min 128 (25792 - 19120) = 128 := by decide
    rw [hMin]
    have hApp : stack0.take 19120 ++ (stack0.drop 19120).take 128 = stack0.take 19248 := by
      rw [show (19248 : Nat) = 19120 + 128 by decide, List.take_add]
    rw [hApp, List.take_append_drop]
  simpa only [hInit] using h0

/-- Segment D (`b360 → b361 → b362 → b363`): computes `v' = reencVPoly16 inv16 e2 msg16`
    at `24064..24576`, compresses & serializes `ct2'` (`128` B) to `19120..19248`, and enters `b363`. -/
private theorem step_b360_to_b363
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {ro5d0Ptr : BitVec 64} {dq5d0 : Dfrac}
    {inv16 e2 msg16 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hSym47 : envCtx.symAddr 47 = ro5d0Ptr)
    (hLen0 : stack0.length = 25792)
    (hInv0 : (stack0.drop 24064).take 512 = poly16ToBytes inv16)
    (hMsg0 : (stack0.drop 19296).take 512 = poly16ToBytes msg16)
    (hE20 : (stack0.drop 24576).take 512 = poly16ToBytes e2)
    (hCont :
      let v16 := reencVPoly16 inv16 e2 msg16
      let ct2Bytes := ((List.range 16).map fun c =>
        if h : c < 16 then
          neonSerialize4Bytes
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
        else []).flatten
      let stack2 := updateSlice (updateSlice stack0 24064 (poly16ToBytes v16)) 19120 ct2Bytes
      (ptsTo (ab 0) .full stack2 ∗
        ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 363 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack0 ∗
      ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 360
        [ .int .w64 (ab 0 + 24080#64), .int .w64 (ab 0 + 19312#64),
          .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 24592#64),
          .int .w64 16#64, .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
          .v128 5316993114016037027336470557871834112#128,
          .v128 323002139300386343124531078118684750591#128,
          .int .w64 1441#64, .int .w64 55457#64 ] [] := by
  refine step_b360_to_b361 hLen0 hInv0 hMsg0 hE20 ?_
  dsimp only
  let v16 := reencVPoly16 inv16 e2 msg16
  let stack1 := updateSlice stack0 24064 (poly16ToBytes v16)
  have hLen1 : stack1.length = 25792 := by
    rw [updateSlice_length (by rw [Decaps768Defs.poly16ToBytes_length, hLen0]; omega), hLen0]
  have hV1 : (stack1.drop 24064).take 512 = poly16ToBytes v16 :=
    updateSlice_slice_eq (Decaps768Defs.poly16ToBytes_length v16) (by omega)
  have hSwap1 :
      (ptsTo (ab 0) .full stack1 ∗
        ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗ F) ⊢
      (ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗
        (ptsTo (ab 0) .full stack1 ∗ F)) := by sep_perm
  refine hSwap1.trans (step_b361_to_b362 hSym47 ?_)
  have hSwap2 :
      (ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗
        (ptsTo (ab 0) .full stack1 ∗ F)) ⊢
      (ptsTo (ab 0) .full stack1 ∗
        (ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗ F)) := by sep_perm
  exact hSwap2.trans (step_b362_to_b363 hLen1 hV1 hCont)

/-! ## Section 5: Segment B3 + B4 (`b331 → b332 → b333 → b334 → b335`, InvNTT Layers 1 & 2) -/

private theorem zetasAtom_len : Decaps768Defs.zetasAtom.bytes.length = 256 := by decide +kernel

private theorem off3f0Atom_leBytes128 :
    AsmCore.leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0) =
      libcrux_ml_kem_cst16_off3f0Atom.bytes := by decide +kernel

private theorem off400Atom_leBytes128 :
    AsmCore.leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) =
      libcrux_ml_kem_cst16_off400Atom.bytes := by decide +kernel

private theorem off5c0Atom_leBytes128 :
    AsmCore.leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5c0Atom.bytes 0) =
      libcrux_ml_kem_cst16_off5c0Atom.bytes := by decide +kernel

private theorem zetas_decodeLE_w64_all :
    ((List.range 16).all fun c =>
      Val.decodeLE .w64 ((Decaps768Defs.zetasAtom.bytes.drop (248 - 8 * c)).take 8) ==
        .int .w64 (word64OfBytesLE (AtomSep.Pure.readSlice Decaps768Defs.zetasAtom.bytes (248 - 8 * c) 8) 0)) = true := by
  decide +kernel

private theorem zetas_decodeLE_w64 {c : Nat} (hc : c < 16) :
    Val.decodeLE .w64 ((Decaps768Defs.zetasAtom.bytes.drop (248 - 8 * c)).take 8) =
      .int .w64 (word64OfBytesLE (AtomSep.Pure.readSlice Decaps768Defs.zetasAtom.bytes (248 - 8 * c) 8) 0) :=
  beq_iff_eq.mp (List.all_eq_true.mp zetas_decodeLE_w64_all c (List.mem_range.mpr hc))

private theorem zetas_decodeLE_w32_all :
    ((List.range 16).all fun c =>
      Val.decodeLE .w32 ((Decaps768Defs.zetasAtom.bytes.drop (124 - 4 * c)).take 4) ==
        .int .w32 (word32OfBytesLE (AtomSep.Pure.readSlice Decaps768Defs.zetasAtom.bytes (124 - 4 * c) 4) 0)) = true := by
  decide +kernel

private theorem zetas_decodeLE_w32 {c : Nat} (hc : c < 16) :
    Val.decodeLE .w32 ((Decaps768Defs.zetasAtom.bytes.drop (124 - 4 * c)).take 4) =
      .int .w32 (word32OfBytesLE (AtomSep.Pure.readSlice Decaps768Defs.zetasAtom.bytes (124 - 4 * c) 4) 0) :=
  beq_iff_eq.mp (List.all_eq_true.mp zetas_decodeLE_w32_all c (List.mem_range.mpr hc))

private theorem zetas_decodeLE_w16_all :
    ((List.range 128).all fun k =>
      Val.decodeLE .w16 ((Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2) ==
        .int .w16 (word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k))) = true := by
  decide +kernel

private theorem zetas_decodeLE_w16 {k : Nat} (hk : k < 128) :
    Val.decodeLE .w16 ((Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2) =
      .int .w16 (word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)) :=
  beq_iff_eq.mp (List.all_eq_true.mp zetas_decodeLE_w16_all k (List.mem_range.mpr hk))

private theorem symBuf_matches_const_cache16 {base : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hLen : bs.length = 25792) (hMod : off % 16 = 0) (hBnd : off + 16 ≤ 25792)
    (hSlice : (bs.drop off).take 16 = AsmCore.leBytes128 v) :
    SymBuf.Matches { base := base, len := 25792, constBytes := some bs, cache16 := [(off, v)] }
      (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, by dsimp only; decide, ?_, ?_, ?_, ?_⟩
  · intro cb hcb; cases hcb; rfl
  · intro o w hLk
    simp only [lookupNat] at hLk
    split at hLk
    · rename_i heq
      cases hLk
      have hOff : off = o := Nat.eq_of_beq_eq_true heq
      subst hOff
      exact ⟨hMod, hBnd, hSlice⟩
    · cases hLk
  · intro _ _ h; cases h
  · intro _ _ h; cases h

private theorem bvInsertBits_64_64_or_self (a b : BitVec 128) :
    bvInsertBits 64 64 (a ||| a) b = simdZip1_2d a b := by
  rw [BitVec.or_self]
  unfold bvInsertBits simdZip1_2d pack2x64 lane64
  dsimp only
  rw [show ~~~((BitVec.ofNat 128 (2 ^ 64 - 1)) <<< 64) = 0x0000000000000000ffffffffffffffff#128 by decide,
      show BitVec.ofNat 128 (2 ^ 64 - 1) = 0x0000000000000000ffffffffffffffff#128 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h64 : i < 64
  · simp [h64, hi]; rw [BitVec.getElem_append]; simp [h64]; exact (BitVec.getLsbD_eq_getElem (by omega)).symm
  · simp [h64, hi, show i - 64 < 64 by omega]; rw [BitVec.getElem_append]; simp [h64]; exact (BitVec.getLsbD_eq_getElem (by omega)).symm

private theorem b331_ops_step (ab0 x29 z248 : BitVec 64) (stack : List (BitVec 8)) (tbl : BitVec 128) :
    let sb0 : SymBuf := { base := ab0, len := 25792, constBytes := some stack, cache16 := [(160, tbl)] }
    ∃ senv',
      stepMlKemOpsFast (fun s => if s == 13 then some (.val (.int .w64 z248)) else none)
        (fun s => if s == 0 then some (.ptr 0 0) else none)
        (decaps768Blk 331).ops [.val (.int .w64 x29)] [sb0] = some (senv', [sb0]) ∧
      [9, 8, 17, 16, 15, 6, 4, 12, 2, 0].map (symEnvGet senv') =
        [ .val (.int .w64 0#64), .val (.int .w64 (z248 + 0#64)), .val (.int .w64 x29),
          .val (.v128 5316993114016037027336470557871834112#128),
          .val (.v128 323002139300386343124531078118684750591#128),
          .ptr 0 20832, .val (.int .w64 20159#64), .val (.v128 tbl),
          .val (.int .w64 62209#64), .val (.int .w64 3329#64) ] :=
  ⟨_, rfl, rfl⟩

private theorem step_b331_to_b332
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {stack : List (BitVec 8)} {F : SepProp}
    (hSym13 : envCtx.symAddr 13 = zetasPtr + 248#64)
    (hLen : stack.length = 25792)
    (hOff3f0 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hCont :
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 332
          [ .int .w64 0#64, .int .w64 (zetasPtr + 248#64), .int .w64 (ab 0 + 25856#64),
            .v128 5316993114016037027336470557871834112#128,
            .v128 323002139300386343124531078118684750591#128,
            .int .w64 (ab 0 + 20832#64), .int .w64 20159#64,
            .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0),
            .int .w64 62209#64, .int .w64 3329#64 ] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 331 [.int .w64 (ab 0 + 25856#64)] [] := by
  let tbl := word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0
  let sb0 : SymBuf := { base := ab 0, len := 25792, constBytes := some stack, cache16 := [(160, tbl)] }
  have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
    symBufsMatch_cons (symBuf_matches_const_cache16 hLen (by decide) (by decide) (by rw [off3f0Atom_leBytes128]; exact hOff3f0))
      symBufsMatch_nil
  have ⟨senv', hStep, hArgs⟩ := b331_ops_step (ab 0) (ab 0 + 25856#64) (zetasPtr + 248#64) stack tbl
  have hBlk : mlkemV5Decaps768_l1.blocks[331]? = some (decaps768Blk 331) := rfl
  have hTerm : (decaps768Blk 331).term = .br 332 [9, 8, 17, 16, 15, 6, 4, 12, 2, 0] := rfl
  have hReach : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => SymBufsMatch [sb0] m' ∧
        out = .jump 332
          [ .int .w64 0#64, .int .w64 (zetasPtr + 248#64), .int .w64 (ab 0 + 25856#64),
            .v128 5316993114016037027336470557871834112#128,
            .v128 323002139300386343124531078118684750591#128,
            .int .w64 (ab 0 + 20832#64), .int .w64 20159#64, .v128 tbl,
            .int .w64 62209#64, .int .w64 3329#64 ] [])
      331 [.int .w64 (ab 0 + 25856#64)] [] [.init (ab 0) .full stack] arm64BufRawSem := by
    refine bufReaches_br_of_stepMlKemOpsFast (sargs := [.val (.int .w64 (ab 0 + 25856#64))])
      hBlk hTerm (symBases_agree [sb0])
      (fun s sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; simp [SymVal.eval, hSym13])
      (fun s sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; rfl)
      hStep hM0 fun m' hM' => by
        rw [hArgs]
        simp only [List.map_cons, List.map_nil, SymVal.eval, symBases, sb0, List.getElem?_cons_zero, BitVec.add_zero]
        exact BufReaches.done _ _ _ _ ⟨hM', rfl⟩
  have hPre : (ptsTo (ab 0) .full stack ∗ F) ⊢ (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPre.trans (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768
    (bufReaches_keptAllocaPlan hReach) ?_ (fun _ _ _ ⟨_, h⟩ => by cases h))
  intro nb nvs nrs m' ⟨hM', hOut⟩
  cases hOut
  rcases symBufsMatch_cons_elim hM' with ⟨c0', r0', hm', hc0', hr0'⟩
  have hr0Eq := symBufsMatch_nil_elim hr0'; subst hr0Eq; subst hm'
  rcases hc0' with ⟨bs0', hEq0', _, _, hConst0', _, _, _⟩; subst hEq0'
  have hBs : bs0' = stack := hConst0' stack rfl
  subst hBs
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, sb0]
  exact hCont

private def b332OutPair (vLo vHi tbl c1024 cM3329 : BitVec 128) (zWord c20159 c62209 c3329 : BitVec 64) :
    BitVec 128 × BitVec 128 :=
  let zTbl := simdTbl16b (zWord.zeroExtend 128) tbl
  let a := simdTrn1_4s vLo vHi
  let b := simdTrn2_4s vLo vHi
  let sum := simdAdd8h b a
  let diff := simdSub8h b a
  let a' := simdMla8h sum (simdSshr8h (simdAdd8h (simdSqdmulh8h sum (dup8x16 (c20159.truncate 16))) c1024) 11) cM3329
  let b' := simdSub8h
    (simdSshr8h (simdSqdmulh8h diff zTbl) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h diff (simdMul8h zTbl (dup8x16 (c62209.truncate 16)))) (dup8x16 (c3329.truncate 16))) 1)
  (simdTrn1_4s a' b', simdTrn2_4s a' b')

private theorem b332OutPair_eq (vLo vHi tbl : BitVec 128) (zWord : BitVec 64) :
    b332OutPair vLo vHi tbl
      5316993114016037027336470557871834112#128
      323002139300386343124531078118684750591#128
      zWord 20159#64 62209#64 3329#64 =
      hwInvNttLayer2Pair vLo vHi (simdTbl16b (zWord.zeroExtend 128) tbl) := by
  have hc1024 : (5316993114016037027336470557871834112#128 : BitVec 128) = dup8x16 1024#16 := by decide
  have hcM3329 : (323002139300386343124531078118684750591#128 : BitVec 128) = dup8x16 62207#16 := by decide
  unfold b332OutPair hwInvNttLayer2Pair hwBarrett8h hwMontMulVec8h
  rw [hc1024, hcM3329]
  rfl

private theorem b332_ops_step (bV off zPtr x29 base c20159 c62209 c3329 zWord : BitVec 64)
    (vLo vHi c1024 cM3329 tbl : BitVec 128) :
    let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vLo), (16, vHi)] }
    let senv4 : List SymVal :=
      [ .val (.int .w64 zWord), .val (.int .w64 (zPtr + 18446744073709551608#64)),
        .val (.int .w64 18446744073709551608#64), .ptr 0 0,
        .val (.int .w64 c3329), .val (.int .w64 c62209), .val (.v128 tbl),
        .val (.int .w64 c20159), .val (.int .w64 base), .val (.v128 cM3329),
        .val (.v128 c1024), .val (.int .w64 x29), .val (.int .w64 zPtr), .val (.int .w64 off) ]
    let out := b332OutPair vLo vHi tbl c1024 cM3329 zWord c20159 c62209 c3329
    let sbV' : SymBuf := { base := bV, len := 32, cache16 := [(16, out.2), (0, out.1)] }
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        ((decaps768Blk 332).ops.drop 4) senv4 [sbV] = some (senv', [sbV']) ∧
      symEnvGet senv' 0 = .val (.bool (!(off + 32#64 - 512#64 == 0#64))) ∧
      [29, 39, 49, 48, 47, 46, 45, 44, 43, 42].map (symEnvGet senv') =
        [ .val (.int .w64 (off + 32#64)), .val (.int .w64 (zPtr + 18446744073709551608#64)),
          .val (.int .w64 x29), .val (.v128 c1024), .val (.v128 cM3329),
          .val (.int .w64 base), .val (.int .w64 c20159), .val (.v128 tbl),
          .val (.int .w64 c62209), .val (.int .w64 c3329) ] ∧
      [49].map (symEnvGet senv') = [.val (.int .w64 x29)] := by
  let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vLo), (16, vHi)] }
  let senv4 : List SymVal :=
    [ .val (.int .w64 zWord), .val (.int .w64 (zPtr + 18446744073709551608#64)),
      .val (.int .w64 18446744073709551608#64), .ptr 0 0,
      .val (.int .w64 c3329), .val (.int .w64 c62209), .val (.v128 tbl),
      .val (.int .w64 c20159), .val (.int .w64 base), .val (.v128 cM3329),
      .val (.v128 c1024), .val (.int .w64 x29), .val (.int .w64 zPtr), .val (.int .w64 off) ]
  have hS : (decaps768Blk 332).ops.drop 4 =
      ((decaps768Blk 332).ops.drop 4).take 20 ++ (decaps768Blk 332).ops.drop 24 := rfl
  have hAll : ∃ senvMid,
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        (((decaps768Blk 332).ops.drop 4).take 20) senv4 [sbV] = some (senvMid, [sbV]) ∧
      ∃ senv',
        stepMlKemOpsFast (fun _ => none) (fun _ => none)
          ((decaps768Blk 332).ops.drop 24) senvMid [sbV] =
            some (senv', [{ base := bV, len := 32, cache16 := [(16, (b332OutPair vLo vHi tbl c1024 cM3329 zWord c20159 c62209 c3329).2), (0, (b332OutPair vLo vHi tbl c1024 cM3329 zWord c20159 c62209 c3329).1)] }]) ∧
        symEnvGet senv' 0 = .val (.bool (!(off + 32#64 - 512#64 == 0#64))) ∧
        [29, 39, 49, 48, 47, 46, 45, 44, 43, 42].map (symEnvGet senv') =
          [ .val (.int .w64 (off + 32#64)), .val (.int .w64 (zPtr + 18446744073709551608#64)),
            .val (.int .w64 x29), .val (.v128 c1024), .val (.v128 cM3329),
            .val (.int .w64 base), .val (.int .w64 c20159), .val (.v128 tbl),
            .val (.int .w64 c62209), .val (.int .w64 c3329) ] ∧
        [49].map (symEnvGet senv') = [.val (.int .w64 x29)] :=
    ⟨_, rfl, _, rfl, rfl, rfl, rfl⟩
  rcases hAll with ⟨senvMid, hMid, senv', h2, hCond, hT, hE⟩
  refine ⟨senv', ?_, hCond, hT, hE⟩
  rw [hS, stepMlKemOpsFast_append, hMid]
  exact h2

private theorem b332_one_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {p0 : Poly16} {stack : List (BitVec 8)} {F : SepProp}
    {c : Nat} (hc : c < 16)
    (hLen : stack.length = 25792)
    (hPC : (stack.drop (20832 + 32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 p0 ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 p0 ⟨2 * c + 1, by omega⟩))
    (hCont :
      let out := hwInvNttLayer2Pair (PolyVec128 p0 ⟨2 * c, by omega⟩)
        (PolyVec128 p0 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c)
      let stack' := updateSlice stack (20832 + 32 * c) (AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2)
      if c + 1 < 16 then
        (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 332
            [ .int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
              .int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1))),
              .int .w64 (ab 0 + 25856#64),
              .v128 5316993114016037027336470557871834112#128,
              .v128 323002139300386343124531078118684750591#128,
              .int .w64 (ab 0 + 20832#64), .int .w64 20159#64,
              .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0),
              .int .w64 62209#64, .int .w64 3329#64 ] []
      else
        (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 333 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 332
        [ .int .w64 (BitVec.ofNat 64 (32 * c)),
          .int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)),
          .int .w64 (ab 0 + 25856#64),
          .v128 5316993114016037027336470557871834112#128,
          .v128 323002139300386343124531078118684750591#128,
          .int .w64 (ab 0 + 20832#64), .int .w64 20159#64,
          .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0),
          .int .w64 62209#64, .int .w64 3329#64 ] [] := by
  let vLo := PolyVec128 p0 ⟨2 * c, by omega⟩
  let vHi := PolyVec128 p0 ⟨2 * c + 1, by omega⟩
  let tbl := word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0
  let bV := ab 0 + BitVec.ofNat 64 (20832 + 32 * c)
  let zPtr := zetasPtr + BitVec.ofNat 64 (248 - 8 * c)
  let zBytes := (Decaps768Defs.zetasAtom.bytes.drop (248 - 8 * c)).take 8
  have hZBytesLen : zBytes.length = 8 := by simp [zBytes, zetasAtom_len]; omega
  let zWord := word64OfBytesLE (AtomSep.Pure.readSlice Decaps768Defs.zetasAtom.bytes (248 - 8 * c) 8) 0
  let out := hwInvNttLayer2Pair vLo vHi (hwZetaTblLayer2 c)
  have hOutEq : b332OutPair vLo vHi tbl
      5316993114016037027336470557871834112#128
      323002139300386343124531078118684750591#128
      zWord 20159#64 62209#64 3329#64 = out :=
    b332OutPair_eq vLo vHi tbl zWord
  have hSplitSt := ptsTo_split_window (ab 0) stack (20832 + 32 * c) 32 (by omega) (by omega)
  have hSplitZ := ptsTo_split_window_dq zetasPtr dqZ Decaps768Defs.zetasAtom.bytes (248 - 8 * c) 8
    (by rw [zetasAtom_len]; omega) (by rw [zetasAtom_len]; decide)
  let Rst := ptsTo (ab 0) .full (stack.take (20832 + 32 * c)) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (20832 + 32 * c + 32)) .full (stack.drop (20832 + 32 * c + 32))
  let Rz := ptsTo zetasPtr dqZ (Decaps768Defs.zetasAtom.bytes.take (248 - 8 * c)) ∗
    ptsTo (zetasPtr + BitVec.ofNat 64 (248 - 8 * c + 8)) dqZ (Decaps768Defs.zetasAtom.bytes.drop (248 - 8 * c + 8))
  let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vLo), (16, vHi)] }
  let m0 : BufMem := [.init bV .full (AsmCore.leBytes128 vLo ++ AsmCore.leBytes128 vHi)]
  have hM0 : SymBufsMatch [sbV] m0 := symBufsMatch_cons symBuf_matches_pair16 symBufsMatch_nil
  have ⟨senv', hStep, hCondRaw, hTArgsRaw, hEArgsRaw⟩ :=
    b332_ops_step bV (BitVec.ofNat 64 (32 * c)) zPtr (ab 0 + 25856#64) (ab 0 + 20832#64)
      20159#64 62209#64 3329#64 zWord vLo vHi
      5316993114016037027336470557871834112#128
      323002139300386343124531078118684750591#128 tbl
  have hStepEq := evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 332 (by decide)
    [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 zPtr, .int .w64 (ab 0 + 25856#64),
      .v128 5316993114016037027336470557871834112#128,
      .v128 323002139300386343124531078118684750591#128,
      .int .w64 (ab 0 + 20832#64), .int .w64 20159#64, .v128 tbl,
      .int .w64 62209#64, .int .w64 3329#64 ] []
  have hOpsSplit : (decaps768Blk 332).ops.map PromotedOp.orig =
      .orig (.pure (.bin .add .w64) [4, 9]) ::
      .orig (.pure (.const .w64 18446744073709551608#64) []) ::
      .orig (.pure (.bin .add .w64) [10, 0]) ::
      .orig (.load .w64 11) ::
      (((decaps768Blk 332).ops.drop 4).map .orig ++ []) := rfl
  have hTerm332 : (decaps768Blk 332).term =
      .condBr 0 332 [29, 39, 49, 48, 47, 46, 45, 44, 43, 42] 333 [49] := rfl
  have hPre :
      (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      (ptsTo zPtr dqZ zBytes ∗ (interpBufMem arm64V4Arch.logic m0 ∗ Rst ∗ Rz ∗ F)) := by
    rw [hSplitSt, hPC, hSplitZ]
    simp only [m0, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, bV, zPtr, zBytes, Rst, Rz]
    sep_perm
  refine Entails.trans hPre (Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768))
  rw [hStepEq, hOpsSplit, hTerm332]
  simp only [evalPromotedOps, evalCorePureOp, envGetList, envGet, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, argAt, Val.asInt, ↓reduceDIte,
    List.getD_cons_zero, List.getD_cons_succ, evalBinOp, Val.as64]
  refine wpFuncM_load_ptsTo arm64V4Arch envCtx cfg (fun o _ => onExit o) (w := .w64) (a := zPtr)
    (dq := dqZ) (bs := zBytes) hZBytesLen ?_
  rw [zetas_decodeLE_w64 hc]
  have hPermAfterLoad :
      ((interpBufMem arm64V4Arch.logic m0 ∗ Rst ∗ Rz ∗ F) ∗ ptsTo zPtr dqZ zBytes) ⊢
      (interpBufMem arm64V4Arch.logic m0 ∗ (ptsTo zPtr dqZ zBytes ∗ Rst ∗ Rz ∗ F)) := by sep_perm
  refine hPermAfterLoad.trans ?_
  have hBvAdd : ab 0 + 20832#64 + BitVec.ofNat 64 (32 * c) = bV := by
    simp only [bV]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEnv4Eq :
      [ .val (.int .w64 zWord), .val (.int .w64 (zPtr + 18446744073709551608#64)),
        .val (.int .w64 18446744073709551608#64), .ptr 0 0,
        .val (.int .w64 3329#64), .val (.int .w64 62209#64), .val (.v128 tbl),
        .val (.int .w64 20159#64), .val (.int .w64 (ab 0 + 20832#64)),
        .val (.v128 323002139300386343124531078118684750591#128),
        .val (.v128 5316993114016037027336470557871834112#128),
        .val (.int .w64 (ab 0 + 25856#64)), .val (.int .w64 zPtr),
        .val (.int .w64 (BitVec.ofNat 64 (32 * c))) ].map (SymVal.eval (symBases [sbV])) =
      [ .int .w64 zWord, .int .w64 (zPtr + 18446744073709551608#64),
        .int .w64 18446744073709551608#64, .int .w64 (ab 0 + 20832#64 + BitVec.ofNat 64 (32 * c)),
        .int .w64 3329#64, .int .w64 62209#64, .v128 tbl,
        .int .w64 20159#64, .int .w64 (ab 0 + 20832#64),
        .v128 323002139300386343124531078118684750591#128,
        .v128 5316993114016037027336470557871834112#128,
        .int .w64 (ab 0 + 25856#64), .int .w64 zPtr,
        .int .w64 (BitVec.ofNat 64 (32 * c)) ] := by
    simp only [List.map_cons, List.map_nil, SymVal.eval, symBases, sbV, List.getElem?_cons_zero, hBvAdd]
  rw [← hEnv4Eq]
  refine arm64WpFuncM_of_stepMlKemOpsFast (symBases_agree [sbV])
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep hM0 ?_
  intro m' hM'
  simp only [evalPromotedOps, evalPromotedTerm]
  rcases symBufsMatch_cons_elim hM' with ⟨c0', r0', hm', hc0', hr0'⟩
  have hr0Eq := symBufsMatch_nil_elim hr0'; subst hr0Eq; subst hm'
  rcases hc0' with ⟨bs0', hEq0', hLen0', _, _, hC16_0', _, _⟩; subst hEq0'
  have hBs0' : bs0' = AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2 := by
    have h0 := hC16_0' 0 (b332OutPair vLo vHi tbl 5316993114016037027336470557871834112#128
      323002139300386343124531078118684750591#128 zWord 20159#64 62209#64 3329#64).1 rfl
    have h16 := hC16_0' 16 (b332OutPair vLo vHi tbl 5316993114016037027336470557871834112#128
      323002139300386343124531078118684750591#128 zWord 20159#64 62209#64 3329#64).2 rfl
    rw [hOutEq] at h0 h16
    exact bytes32_of_cache16 hLen0' h0.2.2 h16.2.2
  subst hBs0'
  have hRejoin :
      (interpBufMem arm64V4Arch.logic [.init bV .full (AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2)] ∗
        (ptsTo zPtr dqZ zBytes ∗ Rst ∗ Rz ∗ F)) ⊢
      (ptsTo (ab 0) .full (updateSlice stack (20832 + 32 * c) (AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2)) ∗
        ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) := by
    have hUpd := ptsTo_updateSlice_window (ab 0) stack (AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2)
      (20832 + 32 * c) 32 (by simp) (by omega) (by omega)
    rw [hUpd, hSplitZ]
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, bV, zPtr, zBytes, Rst, Rz]
    sep_perm
  have hCondEval : (envGet (senv'.map (SymVal.eval (symBases [sbV]))) 0).asBool = decide (c + 1 < 16) := by
    have hE := envGet_map_symVal (symBases [sbV]) senv' 0
    rw [hCondRaw] at hE
    rw [hE]
    simp only [SymVal.eval, Val.asBool]
    have hEq : (BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64) = decide (c = 15) := by
      have h1 : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * c + 32) := (BitVec.ofNat_add _ _).symm
      rw [h1]
      by_cases h15 : c = 15
      · subst h15; decide
      · simp only [h15, decide_false, beq_eq_false_iff_ne]
        intro hZero
        have hSub : BitVec.ofNat 64 (32 * c + 32) = 512#64 := by
          rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (32 * c + 32)) 512#64, hZero, BitVec.zero_add]
        have hNat := congrArg BitVec.toNat hSub
        simp only [BitVec.toNat_ofNat] at hNat
        omega
    rw [hEq]
    by_cases h15 : c = 15
    · simp [h15]
    · simp [h15]; omega
  rw [hCondEval]
  dsimp only at hCont
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true, ↓reduceIte, arm64WpFuncM_ret] at hCont ⊢
    have hTArgs : envGetList (senv'.map (SymVal.eval (symBases [sbV])))
          [29, 39, 49, 48, 47, 46, 45, 44, 43, 42] =
        [ .int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
          .int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1))),
          .int .w64 (ab 0 + 25856#64),
          .v128 5316993114016037027336470557871834112#128,
          .v128 323002139300386343124531078118684750591#128,
          .int .w64 (ab 0 + 20832#64), .int .w64 20159#64, .v128 tbl,
          .int .w64 62209#64, .int .w64 3329#64 ] := by
      have hMap : envGetList (senv'.map (SymVal.eval (symBases [sbV])))
            [29, 39, 49, 48, 47, 46, 45, 44, 43, 42] =
          ([29, 39, 49, 48, 47, 46, 45, 44, 43, 42].map (symEnvGet senv')).map (SymVal.eval (symBases [sbV])) := by
        simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
      rw [hMap, hTArgsRaw]
      simp only [List.map_cons, List.map_nil, SymVal.eval]
      have ha1 : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [← BitVec.ofNat_add]; congr 1
      have ha2 : zPtr + 18446744073709551608#64 = zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
        simp only [zPtr]
        rw [BitVec.add_assoc]
        apply congrArg (zetasPtr + ·)
        have hSub : BitVec.ofNat 64 (248 - 8 * c) + 18446744073709551608#64 =
            BitVec.ofNat 64 (248 - 8 * c) - 8#64 := by bv_omega
        rw [hSub]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [ha1, ha2]
    rw [hTArgs]
    exact hRejoin.trans hCont
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret] at hCont ⊢
    have hEArgs : envGetList (senv'.map (SymVal.eval (symBases [sbV]))) [49] =
        [.int .w64 (ab 0 + 25856#64)] := by
      have hMap : envGetList (senv'.map (SymVal.eval (symBases [sbV]))) [49] =
          ([49].map (symEnvGet senv')).map (SymVal.eval (symBases [sbV])) := by
        simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
      rw [hMap, hEArgsRaw]; rfl
    rw [hEArgs]
    exact hRejoin.trans hCont

private theorem step_b332_to_b333
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {p0 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hp0 : p0.size = 256)
    (hLen0 : stack0.length = 25792)
    (hP0 : (stack0.drop 20832).take 512 = poly16ToBytes p0)
    (hCont :
      let p1 := (neonInvNttStage16 2 127 true p0).1
      let stack1 := updateSlice stack0 20832 (poly16ToBytes p1)
      (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 333 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 332
        [ .int .w64 0#64, .int .w64 (zetasPtr + 248#64), .int .w64 (ab 0 + 25856#64),
          .v128 5316993114016037027336470557871834112#128,
          .v128 323002139300386343124531078118684750591#128,
          .int .w64 (ab 0 + 20832#64), .int .w64 20159#64,
          .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0),
          .int .w64 62209#64, .int .w64 3329#64 ] [] := by
  let p1 := (neonInvNttStage16 2 127 true p0).1
  let b0 := poly16ToBytes p0
  let b1 := poly16ToBytes p1
  have hB0Len : b0.length = 512 := Decaps768Defs.poly16ToBytes_length p0
  have hB1Len : b1.length = 512 := Decaps768Defs.poly16ToBytes_length p1
  have hLoop : ∀ (rem : Nat), rem ≤ 16 → rem > 0 →
      let c := 16 - rem
      let pref := b1.take (32 * c) ++ b0.drop (32 * c)
      let st := updateSlice stack0 20832 pref
      (ptsTo (ab 0) .full st ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 332
          [ .int .w64 (BitVec.ofNat 64 (32 * c)),
            .int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)),
            .int .w64 (ab 0 + 25856#64),
            .v128 5316993114016037027336470557871834112#128,
            .v128 323002139300386343124531078118684750591#128,
            .int .w64 (ab 0 + 20832#64), .int .w64 20159#64,
            .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0),
            .int .w64 62209#64, .int .w64 3329#64 ] [] := by
    intro rem
    induction rem with
    | zero => intro _ hPos; omega
    | succ r ih =>
        intro hLe _
        dsimp only
        let c := 16 - (r + 1)
        have hc : c < 16 := by omega
        let pref := b1.take (32 * c) ++ b0.drop (32 * c)
        have hPrefLen : pref.length = 512 := by simp [pref, hB0Len, hB1Len]; omega
        let st := updateSlice stack0 20832 pref
        have hStLen : st.length = 25792 := by
          rw [updateSlice_length (by omega), hLen0]
        have hPC : (st.drop (20832 + 32 * c)).take 32 =
            AsmCore.leBytes128 (PolyVec128 p0 ⟨2 * c, by omega⟩) ++
            AsmCore.leBytes128 (PolyVec128 p0 ⟨2 * c + 1, by omega⟩) := by
          have h512 : (st.drop 20832).take 512 = pref := updateSlice_slice_eq hPrefLen (by omega)
          have hSub : (st.drop (20832 + 32 * c)).take 32 = (pref.drop (32 * c)).take 32 := by
            rw [← h512, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
          rw [hSub]
          have hDrop : pref.drop (32 * c) = b0.drop (32 * c) := by
            simp [pref, hB1Len, show min (32 * c) 512 = 32 * c by omega]
          rw [hDrop]; exact poly16ToBytes_pair32 p0 hc
        refine b332_one_iter hc hStLen hPC ?_
        dsimp only
        have hPair := polyVec128_invNttStage2 hp0 hc
        let out := hwInvNttLayer2Pair (PolyVec128 p0 ⟨2 * c, by omega⟩)
          (PolyVec128 p0 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c)
        have hPatchEq : AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2 = (b1.drop (32 * c)).take 32 := by
          have h1 : out.1 = PolyVec128 p1 ⟨2 * c, by omega⟩ := (congrArg Prod.fst hPair).symm
          have h2 : out.2 = PolyVec128 p1 ⟨2 * c + 1, by omega⟩ := (congrArg Prod.snd hPair).symm
          rw [h1, h2]; exact (poly16ToBytes_pair32 p1 hc).symm
        let patch := AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2
        have hPatchLen : patch.length = 32 := by simp [patch]
        let pref' := b1.take (32 * (c + 1)) ++ b0.drop (32 * (c + 1))
        have hPref'Eq : updateSlice pref (32 * c) patch = pref' := by
          unfold updateSlice
          have hT : pref.take (32 * c) = b1.take (32 * c) := by
            simp [pref, hB1Len, show min (32 * c) 512 = 32 * c by omega]
          have hD : pref.drop (32 * c + patch.length) = b0.drop (32 * (c + 1)) := by
            rw [hPatchLen]
            simp only [pref, List.drop_append, List.length_take, hB1Len,
              show min (32 * c) 512 = 32 * c by omega,
              List.drop_eq_nil_of_le (show (b1.take (32 * c)).length ≤ 32 * c + 32 by simp),
              List.nil_append, List.drop_drop]
            congr 1; omega
          have hBT : b1.take (32 * c) ++ patch = b1.take (32 * (c + 1)) := by
            dsimp only [patch]
            rw [hPatchEq, show 32 * (c + 1) = 32 * c + 32 by omega, List.take_add]
          rw [hT, hD, hBT]
        have hStEq : updateSlice st (20832 + 32 * c) patch = updateSlice stack0 20832 pref' := by
          rw [updateSlice_nested (by omega) (by omega), hPref'Eq]
        rw [hStEq]
        by_cases hr : r = 0
        · subst hr
          have hc15 : c = 15 := rfl
          simp only [show ¬ (15 + 1 < 16) by decide, ↓reduceIte]
          have hFinal : pref' = b1 := by
            simp only [pref', hc15, show 32 * (15 + 1) = 512 by rfl,
              List.take_of_length_le (Nat.le_of_eq hB1Len),
              List.drop_eq_nil_of_le (Nat.le_of_eq hB0Len), List.append_nil]
          rw [hFinal]; exact hCont
        · have hlt : 16 - (r + 1) + 1 < 16 := by omega
          have hEq : 16 - (r + 1) + 1 = 16 - r := by omega
          simp only [hlt, ↓reduceIte]
          have hIH := ih (by omega) (by omega)
          dsimp only at hIH
          simpa only [pref', c, hEq] using hIH
  have h0 := hLoop 16 (Nat.le_refl _) (by decide)
  have hInit : updateSlice stack0 20832 b0 = stack0 := by
    have hL : b0.length = 512 := hB0Len
    have hEq : b0 = (stack0.drop 20832).take 512 := hP0.symm
    unfold updateSlice
    rw [hL, hEq]
    have hD : (stack0.drop 20832).take 512 ++ stack0.drop 21344 = stack0.drop 20832 := by
      have : stack0.drop 21344 = (stack0.drop 20832).drop 512 := by rw [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [List.append_assoc, hD, List.take_append_drop]
  simpa [hInit] using h0

private theorem b333_ops_step (ab0 x29 z124 : BitVec 64) (stack : List (BitVec 8)) (tbl : BitVec 128) :
    let sb0 : SymBuf := { base := ab0, len := 25792, constBytes := some stack, cache16 := [(144, tbl)] }
    ∃ senv',
      stepMlKemOpsFast (fun s => if s == 15 then some (.val (.int .w64 z124)) else none)
        (fun s => if s == 0 then some (.ptr 0 0) else none)
        (decaps768Blk 333).ops [.val (.int .w64 x29)] [sb0] = some (senv', [sb0]) ∧
      [3, 2, 15, 8, 7, 0, 9].map (symEnvGet senv') =
        [ .val (.int .w64 0#64), .val (.int .w64 (z124 + 0#64)), .val (.int .w64 x29),
          .val (.v128 (dup8x16 62209#16)), .val (.v128 (dup8x16 3329#16)),
          .ptr 0 20832, .val (.v128 tbl) ] :=
  ⟨_, rfl, rfl⟩

private theorem step_b333_to_b334
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {stack : List (BitVec 8)} {F : SepProp}
    (hSym15 : envCtx.symAddr 15 = zetasPtr + 124#64)
    (hLen : stack.length = 25792)
    (hOff400 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hCont :
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 334
          [ .int .w64 0#64, .int .w64 (zetasPtr + 124#64), .int .w64 (ab 0 + 25856#64),
            .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
            .int .w64 (ab 0 + 20832#64),
            .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 333 [.int .w64 (ab 0 + 25856#64)] [] := by
  let tbl := word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0
  let sb0 : SymBuf := { base := ab 0, len := 25792, constBytes := some stack, cache16 := [(144, tbl)] }
  have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
    symBufsMatch_cons (symBuf_matches_const_cache16 hLen (by decide) (by decide) (by rw [off400Atom_leBytes128]; exact hOff400))
      symBufsMatch_nil
  have ⟨senv', hStep, hArgs⟩ := b333_ops_step (ab 0) (ab 0 + 25856#64) (zetasPtr + 124#64) stack tbl
  have hBlk : mlkemV5Decaps768_l1.blocks[333]? = some (decaps768Blk 333) := rfl
  have hTerm : (decaps768Blk 333).term = .br 334 [3, 2, 15, 8, 7, 0, 9] := rfl
  have hReach : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => SymBufsMatch [sb0] m' ∧
        out = .jump 334
          [ .int .w64 0#64, .int .w64 (zetasPtr + 124#64), .int .w64 (ab 0 + 25856#64),
            .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
            .int .w64 (ab 0 + 20832#64), .v128 tbl ] [])
      333 [.int .w64 (ab 0 + 25856#64)] [] [.init (ab 0) .full stack] arm64BufRawSem := by
    refine bufReaches_br_of_stepMlKemOpsFast (sargs := [.val (.int .w64 (ab 0 + 25856#64))])
      hBlk hTerm (symBases_agree [sb0])
      (fun s sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; simp [SymVal.eval, hSym15])
      (fun s sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; rfl)
      hStep hM0 fun m' hM' => by
        rw [hArgs]
        simp only [List.map_cons, List.map_nil, SymVal.eval, symBases, sb0, List.getElem?_cons_zero, BitVec.add_zero]
        exact BufReaches.done _ _ _ _ ⟨hM', rfl⟩
  have hPre : (ptsTo (ab 0) .full stack ∗ F) ⊢ (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPre.trans (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768
    (bufReaches_keptAllocaPlan hReach) ?_ (fun _ _ _ ⟨_, h⟩ => by cases h))
  intro nb nvs nrs m' ⟨hM', hOut⟩
  cases hOut
  rcases symBufsMatch_cons_elim hM' with ⟨c0', r0', hm', hc0', hr0'⟩
  have hr0Eq := symBufsMatch_nil_elim hr0'; subst hr0Eq; subst hm'
  rcases hc0' with ⟨bs0', hEq0', _, _, hConst0', _, _, _⟩; subst hEq0'
  have hBs : bs0' = stack := hConst0' stack rfl
  subst hBs
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, sb0]
  exact hCont

private def b334OutPair (vLo vHi c62209v c3329v tbl : BitVec 128) (zWord32 : BitVec 32) :
    BitVec 128 × BitVec 128 :=
  let zTbl := simdTbl16b (zWord32.zeroExtend 128) tbl
  let a := simdZip1_2d vLo vHi
  let b := simdZip2_2d vLo vHi
  let a' := simdAdd8h b a
  let diff := simdSub8h b a
  let b' := simdSub8h
    (simdSshr8h (simdSqdmulh8h diff zTbl) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h diff (simdMul8h zTbl c62209v)) c3329v) 1)
  (bvInsertBits 64 64 (a' ||| a') b', simdZip2_2d a' b')

private theorem b334OutPair_eq (vLo vHi tbl : BitVec 128) (zWord32 : BitVec 32) :
    b334OutPair vLo vHi (dup8x16 62209#16) (dup8x16 3329#16) tbl zWord32 =
      hwInvNttLayer4Pair vLo vHi (simdTbl16b (zWord32.zeroExtend 128) tbl) := by
  unfold b334OutPair hwInvNttLayer4Pair hwMontMulVec8h
  dsimp only
  rw [bvInsertBits_64_64_or_self]

private theorem b334_ops_step (bV off zPtr x29 base : BitVec 64) (zWord32 : BitVec 32)
    (vLo vHi c62209v c3329v tbl : BitVec 128) :
    let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vLo), (16, vHi)] }
    let senv4 : List SymVal :=
      [ .val (.int .w32 zWord32), .val (.int .w64 (zPtr + 18446744073709551612#64)),
        .val (.int .w64 18446744073709551612#64), .ptr 0 0,
        .val (.v128 tbl), .val (.int .w64 base), .val (.v128 c3329v),
        .val (.v128 c62209v), .val (.int .w64 x29), .val (.int .w64 zPtr), .val (.int .w64 off) ]
    let out := b334OutPair vLo vHi c62209v c3329v tbl zWord32
    let sbV' : SymBuf := { base := bV, len := 32, cache16 := [(16, out.2), (0, out.1)] }
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        ((decaps768Blk 334).ops.drop 4) senv4 [sbV] = some (senv', [sbV']) ∧
      symEnvGet senv' 0 = .val (.bool (!(off + 32#64 - 512#64 == 0#64))) ∧
      [25, 33, 40, 39, 38, 37, 36].map (symEnvGet senv') =
        [ .val (.int .w64 (off + 32#64)), .val (.int .w64 (zPtr + 18446744073709551612#64)),
          .val (.int .w64 x29), .val (.v128 c62209v), .val (.v128 c3329v),
          .val (.int .w64 base), .val (.v128 tbl) ] ∧
      [40].map (symEnvGet senv') = [.val (.int .w64 x29)] := by
  let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vLo), (16, vHi)] }
  let senv4 : List SymVal :=
    [ .val (.int .w32 zWord32), .val (.int .w64 (zPtr + 18446744073709551612#64)),
      .val (.int .w64 18446744073709551612#64), .ptr 0 0,
      .val (.v128 tbl), .val (.int .w64 base), .val (.v128 c3329v),
      .val (.v128 c62209v), .val (.int .w64 x29), .val (.int .w64 zPtr), .val (.int .w64 off) ]
  have hS : (decaps768Blk 334).ops.drop 4 =
      ((decaps768Blk 334).ops.drop 4).take 18 ++ (decaps768Blk 334).ops.drop 22 := rfl
  have hAll : ∃ senvMid,
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        (((decaps768Blk 334).ops.drop 4).take 18) senv4 [sbV] = some (senvMid, [sbV]) ∧
      ∃ senv',
        stepMlKemOpsFast (fun _ => none) (fun _ => none)
          ((decaps768Blk 334).ops.drop 22) senvMid [sbV] =
            some (senv', [{ base := bV, len := 32, cache16 := [(16, (b334OutPair vLo vHi c62209v c3329v tbl zWord32).2), (0, (b334OutPair vLo vHi c62209v c3329v tbl zWord32).1)] }]) ∧
        symEnvGet senv' 0 = .val (.bool (!(off + 32#64 - 512#64 == 0#64))) ∧
        [25, 33, 40, 39, 38, 37, 36].map (symEnvGet senv') =
          [ .val (.int .w64 (off + 32#64)), .val (.int .w64 (zPtr + 18446744073709551612#64)),
            .val (.int .w64 x29), .val (.v128 c62209v), .val (.v128 c3329v),
            .val (.int .w64 base), .val (.v128 tbl) ] ∧
        [40].map (symEnvGet senv') = [.val (.int .w64 x29)] :=
    ⟨_, rfl, _, rfl, rfl, rfl, rfl⟩
  rcases hAll with ⟨senvMid, hMid, senv', h2, hCond, hT, hE⟩
  refine ⟨senv', ?_, hCond, hT, hE⟩
  rw [hS, stepMlKemOpsFast_append, hMid]
  exact h2

private theorem b334_one_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {p1 : Poly16} {stack : List (BitVec 8)} {F : SepProp}
    {c : Nat} (hc : c < 16)
    (hLen : stack.length = 25792)
    (hPC : (stack.drop (20832 + 32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 p1 ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 p1 ⟨2 * c + 1, by omega⟩))
    (hCont :
      let out := hwInvNttLayer4Pair (PolyVec128 p1 ⟨2 * c, by omega⟩)
        (PolyVec128 p1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c)
      let stack' := updateSlice stack (20832 + 32 * c) (AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2)
      if c + 1 < 16 then
        (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 334
            [ .int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
              .int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1))),
              .int .w64 (ab 0 + 25856#64),
              .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
              .int .w64 (ab 0 + 20832#64),
              .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] []
      else
        (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 335 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 334
        [ .int .w64 (BitVec.ofNat 64 (32 * c)),
          .int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)),
          .int .w64 (ab 0 + 25856#64),
          .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
          .int .w64 (ab 0 + 20832#64),
          .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] [] := by
  let vLo := PolyVec128 p1 ⟨2 * c, by omega⟩
  let vHi := PolyVec128 p1 ⟨2 * c + 1, by omega⟩
  let tbl := word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0
  let bV := ab 0 + BitVec.ofNat 64 (20832 + 32 * c)
  let zPtr := zetasPtr + BitVec.ofNat 64 (124 - 4 * c)
  let zBytes := (Decaps768Defs.zetasAtom.bytes.drop (124 - 4 * c)).take 4
  have hZBytesLen : zBytes.length = 4 := by simp [zBytes, zetasAtom_len]; omega
  let zWord32 := word32OfBytesLE (AtomSep.Pure.readSlice Decaps768Defs.zetasAtom.bytes (124 - 4 * c) 4) 0
  let out := hwInvNttLayer4Pair vLo vHi (hwZetaTblLayer4 c)
  have hOutEq : b334OutPair vLo vHi (dup8x16 62209#16) (dup8x16 3329#16) tbl zWord32 = out :=
    b334OutPair_eq vLo vHi tbl zWord32
  have hSplitSt := ptsTo_split_window (ab 0) stack (20832 + 32 * c) 32 (by omega) (by omega)
  have hSplitZ := ptsTo_split_window_dq zetasPtr dqZ Decaps768Defs.zetasAtom.bytes (124 - 4 * c) 4
    (by rw [zetasAtom_len]; omega) (by rw [zetasAtom_len]; decide)
  let Rst := ptsTo (ab 0) .full (stack.take (20832 + 32 * c)) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (20832 + 32 * c + 32)) .full (stack.drop (20832 + 32 * c + 32))
  let Rz := ptsTo zetasPtr dqZ (Decaps768Defs.zetasAtom.bytes.take (124 - 4 * c)) ∗
    ptsTo (zetasPtr + BitVec.ofNat 64 (124 - 4 * c + 4)) dqZ (Decaps768Defs.zetasAtom.bytes.drop (124 - 4 * c + 4))
  let sbV : SymBuf := { base := bV, len := 32, cache16 := [(0, vLo), (16, vHi)] }
  let m0 : BufMem := [.init bV .full (AsmCore.leBytes128 vLo ++ AsmCore.leBytes128 vHi)]
  have hM0 : SymBufsMatch [sbV] m0 := symBufsMatch_cons symBuf_matches_pair16 symBufsMatch_nil
  have ⟨senv', hStep, hCondRaw, hTArgsRaw, hEArgsRaw⟩ :=
    b334_ops_step bV (BitVec.ofNat 64 (32 * c)) zPtr (ab 0 + 25856#64) (ab 0 + 20832#64)
      zWord32 vLo vHi (dup8x16 62209#16) (dup8x16 3329#16) tbl
  have hStepEq := evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 334 (by decide)
    [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 zPtr, .int .w64 (ab 0 + 25856#64),
      .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
      .int .w64 (ab 0 + 20832#64), .v128 tbl ] []
  have hOpsSplit : (decaps768Blk 334).ops.map PromotedOp.orig =
      .orig (.pure (.bin .add .w64) [1, 6]) ::
      .orig (.pure (.const .w64 18446744073709551612#64) []) ::
      .orig (.pure (.bin .add .w64) [7, 0]) ::
      .orig (.load .w32 8) ::
      (((decaps768Blk 334).ops.drop 4).map .orig ++ []) := rfl
  have hTerm334 : (decaps768Blk 334).term =
      .condBr 0 334 [25, 33, 40, 39, 38, 37, 36] 335 [40] := rfl
  have hPre :
      (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      (ptsTo zPtr dqZ zBytes ∗ (interpBufMem arm64V4Arch.logic m0 ∗ Rst ∗ Rz ∗ F)) := by
    rw [hSplitSt, hPC, hSplitZ]
    simp only [m0, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, bV, zPtr, zBytes, Rst, Rz]
    sep_perm
  refine Entails.trans hPre (Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768))
  rw [hStepEq, hOpsSplit, hTerm334]
  simp only [evalPromotedOps, evalCorePureOp, envGetList, envGet, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, argAt, Val.asInt, ↓reduceDIte,
    List.getD_cons_zero, List.getD_cons_succ, evalBinOp, Val.as64]
  refine wpFuncM_load_ptsTo arm64V4Arch envCtx cfg (fun o _ => onExit o) (w := .w32) (a := zPtr)
    (dq := dqZ) (bs := zBytes) hZBytesLen ?_
  rw [zetas_decodeLE_w32 hc]
  have hPermAfterLoad :
      ((interpBufMem arm64V4Arch.logic m0 ∗ Rst ∗ Rz ∗ F) ∗ ptsTo zPtr dqZ zBytes) ⊢
      (interpBufMem arm64V4Arch.logic m0 ∗ (ptsTo zPtr dqZ zBytes ∗ Rst ∗ Rz ∗ F)) := by sep_perm
  refine hPermAfterLoad.trans ?_
  have hBvAdd : ab 0 + 20832#64 + BitVec.ofNat 64 (32 * c) = bV := by
    simp only [bV]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEnv4Eq :
      [ .val (.int .w32 zWord32), .val (.int .w64 (zPtr + 18446744073709551612#64)),
        .val (.int .w64 18446744073709551612#64), .ptr 0 0,
        .val (.v128 tbl), .val (.int .w64 (ab 0 + 20832#64)),
        .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 62209#16)),
        .val (.int .w64 (ab 0 + 25856#64)), .val (.int .w64 zPtr),
        .val (.int .w64 (BitVec.ofNat 64 (32 * c))) ].map (SymVal.eval (symBases [sbV])) =
      [ .int .w32 zWord32, .int .w64 (zPtr + 18446744073709551612#64),
        .int .w64 18446744073709551612#64, .int .w64 (ab 0 + 20832#64 + BitVec.ofNat 64 (32 * c)),
        .v128 tbl, .int .w64 (ab 0 + 20832#64),
        .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .int .w64 (ab 0 + 25856#64), .int .w64 zPtr,
        .int .w64 (BitVec.ofNat 64 (32 * c)) ] := by
    simp only [List.map_cons, List.map_nil, SymVal.eval, symBases, sbV, List.getElem?_cons_zero, hBvAdd]
  rw [← hEnv4Eq]
  refine arm64WpFuncM_of_stepMlKemOpsFast (symBases_agree [sbV])
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep hM0 ?_
  intro m' hM'
  simp only [evalPromotedOps, evalPromotedTerm]
  rcases symBufsMatch_cons_elim hM' with ⟨c0', r0', hm', hc0', hr0'⟩
  have hr0Eq := symBufsMatch_nil_elim hr0'; subst hr0Eq; subst hm'
  rcases hc0' with ⟨bs0', hEq0', hLen0', _, _, hC16_0', _, _⟩; subst hEq0'
  have hBs0' : bs0' = AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2 := by
    have h0 := hC16_0' 0 (b334OutPair vLo vHi (dup8x16 62209#16) (dup8x16 3329#16) tbl zWord32).1 rfl
    have h16 := hC16_0' 16 (b334OutPair vLo vHi (dup8x16 62209#16) (dup8x16 3329#16) tbl zWord32).2 rfl
    rw [hOutEq] at h0 h16
    exact bytes32_of_cache16 hLen0' h0.2.2 h16.2.2
  subst hBs0'
  have hRejoin :
      (interpBufMem arm64V4Arch.logic [.init bV .full (AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2)] ∗
        (ptsTo zPtr dqZ zBytes ∗ Rst ∗ Rz ∗ F)) ⊢
      (ptsTo (ab 0) .full (updateSlice stack (20832 + 32 * c) (AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2)) ∗
        ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) := by
    have hUpd := ptsTo_updateSlice_window (ab 0) stack (AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2)
      (20832 + 32 * c) 32 (by simp) (by omega) (by omega)
    rw [hUpd, hSplitZ]
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, bV, zPtr, zBytes, Rst, Rz]
    sep_perm
  have hCondEval : (envGet (senv'.map (SymVal.eval (symBases [sbV]))) 0).asBool = decide (c + 1 < 16) := by
    have hE := envGet_map_symVal (symBases [sbV]) senv' 0
    rw [hCondRaw] at hE
    rw [hE]
    simp only [SymVal.eval, Val.asBool]
    have hEq : (BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64) = decide (c = 15) := by
      have h1 : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * c + 32) := (BitVec.ofNat_add _ _).symm
      rw [h1]
      by_cases h15 : c = 15
      · subst h15; decide
      · simp only [h15, decide_false, beq_eq_false_iff_ne]
        intro hZero
        have hSub : BitVec.ofNat 64 (32 * c + 32) = 512#64 := by
          rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (32 * c + 32)) 512#64, hZero, BitVec.zero_add]
        have hNat := congrArg BitVec.toNat hSub
        simp only [BitVec.toNat_ofNat] at hNat
        omega
    rw [hEq]
    by_cases h15 : c = 15
    · simp [h15]
    · simp [h15]; omega
  rw [hCondEval]
  dsimp only at hCont
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true, ↓reduceIte, arm64WpFuncM_ret] at hCont ⊢
    have hTArgs : envGetList (senv'.map (SymVal.eval (symBases [sbV])))
          [25, 33, 40, 39, 38, 37, 36] =
        [ .int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
          .int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1))),
          .int .w64 (ab 0 + 25856#64),
          .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
          .int .w64 (ab 0 + 20832#64), .v128 tbl ] := by
      have hMap : envGetList (senv'.map (SymVal.eval (symBases [sbV])))
            [25, 33, 40, 39, 38, 37, 36] =
          ([25, 33, 40, 39, 38, 37, 36].map (symEnvGet senv')).map (SymVal.eval (symBases [sbV])) := by
        simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
      rw [hMap, hTArgsRaw]
      simp only [List.map_cons, List.map_nil, SymVal.eval]
      have ha1 : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [← BitVec.ofNat_add]; congr 1
      have ha2 : zPtr + 18446744073709551612#64 = zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
        simp only [zPtr]
        rw [BitVec.add_assoc]
        apply congrArg (zetasPtr + ·)
        have hSub : BitVec.ofNat 64 (124 - 4 * c) + 18446744073709551612#64 =
            BitVec.ofNat 64 (124 - 4 * c) - 4#64 := by bv_omega
        rw [hSub]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [ha1, ha2]
    rw [hTArgs]
    exact hRejoin.trans hCont
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret] at hCont ⊢
    have hEArgs : envGetList (senv'.map (SymVal.eval (symBases [sbV]))) [40] =
        [.int .w64 (ab 0 + 25856#64)] := by
      have hMap : envGetList (senv'.map (SymVal.eval (symBases [sbV]))) [40] =
          ([40].map (symEnvGet senv')).map (SymVal.eval (symBases [sbV])) := by
        simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
      rw [hMap, hEArgsRaw]; rfl
    rw [hEArgs]
    exact hRejoin.trans hCont

private theorem step_b334_to_b335
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {p1 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hp1 : p1.size = 256)
    (hLen0 : stack0.length = 25792)
    (hP1 : (stack0.drop 20832).take 512 = poly16ToBytes p1)
    (hCont :
      let p2 := (neonInvNttStage16 4 63 false p1).1
      let stack1 := updateSlice stack0 20832 (poly16ToBytes p2)
      (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 335 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 334
        [ .int .w64 0#64, .int .w64 (zetasPtr + 124#64), .int .w64 (ab 0 + 25856#64),
          .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
          .int .w64 (ab 0 + 20832#64),
          .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] [] := by
  let p2 := (neonInvNttStage16 4 63 false p1).1
  let b1 := poly16ToBytes p1
  let b2 := poly16ToBytes p2
  have hB1Len : b1.length = 512 := Decaps768Defs.poly16ToBytes_length p1
  have hB2Len : b2.length = 512 := Decaps768Defs.poly16ToBytes_length p2
  have hLoop : ∀ (rem : Nat), rem ≤ 16 → rem > 0 →
      let c := 16 - rem
      let pref := b2.take (32 * c) ++ b1.drop (32 * c)
      let st := updateSlice stack0 20832 pref
      (ptsTo (ab 0) .full st ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 334
          [ .int .w64 (BitVec.ofNat 64 (32 * c)),
            .int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)),
            .int .w64 (ab 0 + 25856#64),
            .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
            .int .w64 (ab 0 + 20832#64),
            .v128 (word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] [] := by
    intro rem
    induction rem with
    | zero => intro _ hPos; omega
    | succ r ih =>
        intro hLe _
        dsimp only
        let c := 16 - (r + 1)
        have hc : c < 16 := by omega
        let pref := b2.take (32 * c) ++ b1.drop (32 * c)
        have hPrefLen : pref.length = 512 := by simp [pref, hB1Len, hB2Len]; omega
        let st := updateSlice stack0 20832 pref
        have hStLen : st.length = 25792 := by
          rw [updateSlice_length (by omega), hLen0]
        have hPC : (st.drop (20832 + 32 * c)).take 32 =
            AsmCore.leBytes128 (PolyVec128 p1 ⟨2 * c, by omega⟩) ++
            AsmCore.leBytes128 (PolyVec128 p1 ⟨2 * c + 1, by omega⟩) := by
          have h512 : (st.drop 20832).take 512 = pref := updateSlice_slice_eq hPrefLen (by omega)
          have hSub : (st.drop (20832 + 32 * c)).take 32 = (pref.drop (32 * c)).take 32 := by
            rw [← h512, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
          rw [hSub]
          have hDrop : pref.drop (32 * c) = b1.drop (32 * c) := by
            simp [pref, hB2Len, show min (32 * c) 512 = 32 * c by omega]
          rw [hDrop]; exact poly16ToBytes_pair32 p1 hc
        refine b334_one_iter hc hStLen hPC ?_
        dsimp only
        have hPair := polyVec128_invNttStage4 hp1 hc
        let out := hwInvNttLayer4Pair (PolyVec128 p1 ⟨2 * c, by omega⟩)
          (PolyVec128 p1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c)
        have hPatchEq : AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2 = (b2.drop (32 * c)).take 32 := by
          have h1 : out.1 = PolyVec128 p2 ⟨2 * c, by omega⟩ := (congrArg Prod.fst hPair).symm
          have h2 : out.2 = PolyVec128 p2 ⟨2 * c + 1, by omega⟩ := (congrArg Prod.snd hPair).symm
          rw [h1, h2]; exact (poly16ToBytes_pair32 p2 hc).symm
        let patch := AsmCore.leBytes128 out.1 ++ AsmCore.leBytes128 out.2
        have hPatchLen : patch.length = 32 := by simp [patch]
        let pref' := b2.take (32 * (c + 1)) ++ b1.drop (32 * (c + 1))
        have hPref'Eq : updateSlice pref (32 * c) patch = pref' := by
          unfold updateSlice
          have hT : pref.take (32 * c) = b2.take (32 * c) := by
            simp [pref, hB2Len, show min (32 * c) 512 = 32 * c by omega]
          have hD : pref.drop (32 * c + patch.length) = b1.drop (32 * (c + 1)) := by
            rw [hPatchLen]
            simp only [pref, List.drop_append, List.length_take, hB2Len,
              show min (32 * c) 512 = 32 * c by omega,
              List.drop_eq_nil_of_le (show (b2.take (32 * c)).length ≤ 32 * c + 32 by simp),
              List.nil_append, List.drop_drop]
            congr 1; omega
          have hBT : b2.take (32 * c) ++ patch = b2.take (32 * (c + 1)) := by
            dsimp only [patch]
            rw [hPatchEq, show 32 * (c + 1) = 32 * c + 32 by omega, List.take_add]
          rw [hT, hD, hBT]
        have hStEq : updateSlice st (20832 + 32 * c) patch = updateSlice stack0 20832 pref' := by
          rw [updateSlice_nested (by omega) (by omega), hPref'Eq]
        rw [hStEq]
        by_cases hr : r = 0
        · subst hr
          have hc15 : c = 15 := rfl
          simp only [show ¬ (15 + 1 < 16) by decide, ↓reduceIte]
          have hFinal : pref' = b2 := by
            simp only [pref', hc15, show 32 * (15 + 1) = 512 by rfl,
              List.take_of_length_le (Nat.le_of_eq hB2Len),
              List.drop_eq_nil_of_le (Nat.le_of_eq hB1Len), List.append_nil]
          rw [hFinal]; exact hCont
        · have hlt : 16 - (r + 1) + 1 < 16 := by omega
          have hEq : 16 - (r + 1) + 1 = 16 - r := by omega
          simp only [hlt, ↓reduceIte]
          have hIH := ih (by omega) (by omega)
          dsimp only at hIH
          simpa only [pref', c, hEq] using hIH
  have h0 := hLoop 16 (Nat.le_refl _) (by decide)
  have hInit : updateSlice stack0 20832 b1 = stack0 := by
    have hL : b1.length = 512 := hB1Len
    have hEq : b1 = (stack0.drop 20832).take 512 := hP1.symm
    unfold updateSlice
    rw [hL, hEq]
    have hD : (stack0.drop 20832).take 512 ++ stack0.drop 21344 = stack0.drop 20832 := by
      have : stack0.drop 21344 = (stack0.drop 20832).drop 512 := by rw [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [List.append_assoc, hD, List.take_append_drop]
  simpa [hInit] using h0

/-- Segment B3 + B4 (`b331 → b332 → b333 → b334 → b335`): runs InvNTT Layers 1 & 2 in place
    at `ab 0 + 20832..21344`. -/
private theorem step_b331_to_b335
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {p0 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hSym13 : envCtx.symAddr 13 = zetasPtr + 248#64)
    (hSym15 : envCtx.symAddr 15 = zetasPtr + 124#64)
    (hp0 : p0.size = 256)
    (hLen0 : stack0.length = 25792)
    (hOff400 : (stack0.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hOff3f0 : (stack0.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hP0 : (stack0.drop 20832).take 512 = poly16ToBytes p0)
    (hCont :
      let p2 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1
      let stack2 := updateSlice stack0 20832 (poly16ToBytes p2)
      (ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 335 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 331 [.int .w64 (ab 0 + 25856#64)] [] := by
  refine step_b331_to_b332 hSym13 hLen0 hOff3f0 ?_
  refine step_b332_to_b333 hp0 hLen0 hP0 ?_
  dsimp only
  let p1 := (neonInvNttStage16 2 127 true p0).1
  have hp1 : p1.size = 256 := neonInvNttStage16_size hp0 (by decide) (by decide)
  let stack1 := updateSlice stack0 20832 (poly16ToBytes p1)
  have hLen1 : stack1.length = 25792 := by
    rw [updateSlice_length (by rw [Decaps768Defs.poly16ToBytes_length, hLen0]; omega), hLen0]
  have hOff400_1 : (stack1.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := by
    rw [updateSlice_slice_disjoint_left (by omega) (by omega)]; exact hOff400
  have hP1 : (stack1.drop 20832).take 512 = poly16ToBytes p1 :=
    updateSlice_slice_eq (Decaps768Defs.poly16ToBytes_length p1) (by omega)
  refine step_b333_to_b334 hSym15 hLen1 hOff400_1 ?_
  refine step_b334_to_b335 hp1 hLen1 hP1 ?_
  dsimp only
  have hOver : updateSlice (updateSlice stack0 20832 (poly16ToBytes p1)) 20832
      (poly16ToBytes (neonInvNttStage16 4 63 false p1).1) =
      updateSlice stack0 20832 (poly16ToBytes (neonInvNttStage16 4 63 false p1).1) := by
    have h1 := updateSlice_nested (bs := stack0) (inner := poly16ToBytes p1)
      (patch := poly16ToBytes (neonInvNttStage16 4 63 false p1).1) (baseOff := 20832) (innerOff := 0)
      (by rw [Decaps768Defs.poly16ToBytes_length, hLen0]; omega)
      (by rw [Decaps768Defs.poly16ToBytes_length, Decaps768Defs.poly16ToBytes_length])
    rw [Nat.add_zero] at h1
    rw [h1]
    have hIn : updateSlice (poly16ToBytes p1) 0 (poly16ToBytes (neonInvNttStage16 4 63 false p1).1) =
        poly16ToBytes (neonInvNttStage16 4 63 false p1).1 := by
      unfold updateSlice
      simp only [List.take_zero, List.nil_append, Nat.zero_add, Decaps768Defs.poly16ToBytes_length,
        List.drop_eq_nil_of_le (show (poly16ToBytes p1).length ≤ 512 by simp), List.append_nil]
    rw [hIn]
  rw [hOver]
  exact hCont

/-! ## Section 6: Segment C (`b335..b358` + `b359 → b360`, InvNTT Stages 3–8 & `memcpy`) -/

private def stackChunk16 (bs : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  word128OfBytesLE bs (16 * k)

private theorem stackChunk16_encode {bs : List (BitVec 8)} {k : Nat} (hk : 16 * k + 16 ≤ bs.length) :
    (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (stackChunk16 bs k)) := by
  exact (AtomSep.Pure.leBytes128_word128OfBytesLE hk).symm

private theorem symBuf_matches_chunk16_cache {base : BitVec 64} {stack : List (BitVec 8)}
    {c16 : List (Nat × BitVec 128)}
    (hLen : stack.length = 25792)
    (hCache : ∀ off v, lookupNat c16 off = some v →
      off % 16 = 0 ∧ off + 16 ≤ 25792 ∧ (stack.drop off).take 16 = AsmCore.leBytes128 v) :
    SymBuf.Matches { base := base, len := 25792, chunk16 := some (stackChunk16 stack), cache16 := c16 }
      (.init base .full stack) := by
  refine ⟨stack, rfl, hLen, by dsimp only; decide, (fun _ h => by cases h), ?_, (fun _ _ h => by cases h), ?_⟩
  · intro off v hLk
    exact hCache off v hLk
  · intro f k hf _ hBnd
    cases hf
    dsimp only at hBnd
    exact stackChunk16_encode (by omega)

private theorem stack_slice_preserved_of_chunk16
    {base : BitVec 64} {stack stack' : List (BitVec 8)} {c16 : List (Nat × BitVec 128)}
    (hLen : stack.length = 25792)
    (hM : SymBuf.Matches { base := base, len := 25792, chunk16 := some (stackChunk16 stack), cache16 := c16 }
      (.init base .full stack'))
    {off len : Nat} (hBnd : off + len ≤ 25792)
    (hDisj : ∀ k, off / 16 ≤ k → k ≤ (off + len - 1) / 16 → lookupNat c16 (16 * k) = none) :
    (stack'.drop off).take len = (stack.drop off).take len := by
  rcases hM with ⟨bs', hEq', hLen', _, _, _, _, hCh'⟩
  injection hEq' with _ _ hBs'; subst hBs'
  apply List.ext_getElem
  · simp [hLen, hLen']
  · intro i hi1 hi2
    have hi : i < len := by simp [hLen'] at hi1; omega
    simp only [List.getElem_take, List.getElem_drop]
    let idx := off + i
    let k := idx / 16
    have hkLo : off / 16 ≤ k := Nat.div_le_div_right (by omega)
    have hkHi : k ≤ (off + len - 1) / 16 := Nat.div_le_div_right (by omega)
    have hMiss : lookupNat c16 (16 * k) = none := hDisj k hkLo hkHi
    have hK16 : 16 * k + 16 ≤ 25792 := by dsimp only [k, idx]; omega
    have hSlice' := hCh' (stackChunk16 stack) k rfl hMiss hK16
    have hSlice := stackChunk16_encode (bs := stack) (k := k) (by omega)
    have hEq16 : (stack'.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := hSlice'.trans hSlice.symm
    have hMod : idx % 16 < 16 := Nat.mod_lt _ (by decide)
    have hAt := congrArg (fun l => l[idx % 16]?) hEq16
    have hIdxLt : idx < 25792 := by dsimp only [idx]; omega
    have hIdxLt' : idx < stack'.length := by dsimp only at hLen'; omega
    have hIdxLt0 : idx < stack.length := by omega
    have hL1 : ((stack'.drop (16 * k)).take 16)[idx % 16]? = some (stack'[idx]'hIdxLt') := by
      rw [List.getElem?_take_of_lt hMod, List.getElem?_drop,
        show 16 * k + idx % 16 = idx by dsimp only [k]; omega,
        List.getElem?_eq_getElem hIdxLt']
    have hL2 : ((stack.drop (16 * k)).take 16)[idx % 16]? = some (stack[idx]'hIdxLt0) := by
      rw [List.getElem?_take_of_lt hMod, List.getElem?_drop,
        show 16 * k + idx % 16 = idx by dsimp only [k]; omega,
        List.getElem?_eq_getElem hIdxLt0]
    rw [hL1, hL2] at hAt
    exact Option.some.inj hAt

private theorem poly512_of_cache16
    {base : BitVec 64} {stack : List (BitVec 8)} {sb : SymBuf} {vecs : Fin 32 → BitVec 128}
    (hM : sb.Matches (.init base .full stack))
    (hSlots : ∀ k : Fin 32, lookupNat sb.cache16 (20832 + 16 * k.val) = some (vecs k)) :
    (stack.drop 20832).take 512 = vec32ToBytes vecs := by
  rcases hM with ⟨bs', hEq', hLen', _, _, hC16, _, _⟩
  injection hEq' with _ _ hBs'; subst hBs'
  have h512 : 20832 + 512 ≤ stack.length := by
    have h0 := (hC16 (20832 + 16 * 31) (vecs ⟨31, by decide⟩) (hSlots ⟨31, by decide⟩)).2.1
    omega
  apply List.ext_getElem
  · simp [hLen', Decaps768Defs.vec32ToBytes_length]; omega
  · intro i hi1 hi2
    have hi : i < 512 := by rw [Decaps768Defs.vec32ToBytes_length] at hi2; exact hi2
    let k : Fin 32 := ⟨i / 16, by omega⟩
    have hLk := hC16 (20832 + 16 * k.val) (vecs k) (hSlots k)
    have hSlice1 : (stack.drop (20832 + 16 * k.val)).take 16 = AsmCore.leBytes128 (vecs k) := hLk.2.2
    have hSlice2 : ((vec32ToBytes vecs).drop (16 * k.val)).take 16 = AsmCore.leBytes128 (vecs k) :=
      Decaps768Defs.vec32ToBytes_slice16 vecs k
    have hEq := hSlice1.trans hSlice2.symm
    have hMod : i % 16 < 16 := Nat.mod_lt _ (by decide)
    have hAt := congrArg (fun l => l[i % 16]?) hEq
    have hL1 : ((stack.drop (20832 + 16 * k.val)).take 16)[i % 16]? =
        some (((stack.drop 20832).take 512)[i]'hi1) := by
      rw [List.getElem?_take_of_lt hMod, List.getElem?_drop,
        show 20832 + 16 * k.val + i % 16 = 20832 + i by dsimp only [k]; omega,
        List.getElem?_eq_getElem (by omega)]
      simp [List.getElem_take, List.getElem_drop]
    have hL2 : (((vec32ToBytes vecs).drop (16 * k.val)).take 16)[i % 16]? =
        some ((vec32ToBytes vecs)[i]'hi2) := by
      rw [List.getElem?_take_of_lt hMod, List.getElem?_drop,
        show 16 * k.val + i % 16 = i by dsimp only [k]; omega,
        List.getElem?_eq_getElem hi2]
    rw [hL1, hL2] at hAt
    exact Option.some.inj hAt

private theorem lookupNat_mem {l : List (Nat × BitVec 128)} {k : Nat} {v : BitVec 128}
    (h : lookupNat l k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    simp only [lookupNat] at h
    split at h
    · rename_i heq; cases h; have := Nat.eq_of_beq_eq_true heq; subst this; exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

private theorem lookupNat_none_of_forall_ne {l : List (Nat × BitVec 128)} {k : Nat}
    (h : ∀ p ∈ l, p.1 ≠ k) : lookupNat l k = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [lookupNat]
    have h1 : hd.1 ≠ k := h hd (List.Mem.head _)
    have hBeq : Nat.beq hd.1 k = false := by
      cases hb : Nat.beq hd.1 k
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h1
    rw [hBeq]
    exact ih (fun p hp => h p (List.Mem.tail _ hp))

private theorem invConstFolds :
    (945012447998944081030505509309251766#128 : BitVec 128) = dup8x16 182#16 ∧
    (1048859969757069804220670949892686026#128 : BitVec 128) = dup8x16 202#16 ∧
    (5316993114016037027336470557871834112#128 : BitVec 128) = dup8x16 1024#16 ∧
    (323002139300386343124531078118684750591#128 : BitVec 128) = dup8x16 62207#16 ∧
    (339223122199005581086834919937817182003#128 : BitVec 128) = dup8x16 65331#16 ∧
    (339399662985994394816258201186809020245#128 : BitVec 128) = dup8x16 65365#16 ∧
    (339612550405598552548798040340005060478#128 : BitVec 128) = dup8x16 65406#16 := by
  decide

private theorem invBarrettFold (v : BitVec 128) :
    simdMla8h v (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
      (dup8x16 62207#16) = hwBarrett8h v := rfl

private theorem invMontFolds (d : BitVec 128) :
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64778#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 31498#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 1) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65177#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 14745#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 2) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64019#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 787#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 3) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1493#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 13525#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 4) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1422#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 53134#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 5) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 287#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 28191#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 6) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 202#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 48842#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 7) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65365#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 44629#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 8) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 622#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 27758#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 9) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1577#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 61737#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 10) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 182#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 49846#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 11) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 962#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 10690#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 12) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64334#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 1358#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 13) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64062#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 54334#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 14) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1468#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 31164#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 15) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 573#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 59709#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 16) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64211#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 17363#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 17) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 264#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 39176#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 18) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 383#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 36479#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 19) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64707#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 5571#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 20) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1458#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 64434#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 21) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63934#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 21438#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 22) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65406#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 39294#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 23) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64855#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 37463#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 24) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1017#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 24313#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 25) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 732#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 55004#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 26) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 608#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 8800#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 27) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63994#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 18426#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 28) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 411#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 8859#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 29) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65331#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 26675#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 30) ∧
    (simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63965#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 49373#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 31) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem invStage3Folds (s : Vec32) :
    simdAdd8h s.v0 s.v1 = (hwStage3 s).v0 ∧ hwMontMulTwisted8h (simdSub8h s.v1 s.v0) 31 = (hwStage3 s).v1 ∧
    simdAdd8h s.v2 s.v3 = (hwStage3 s).v2 ∧ hwMontMulTwisted8h (simdSub8h s.v3 s.v2) 30 = (hwStage3 s).v3 ∧
    simdAdd8h s.v4 s.v5 = (hwStage3 s).v4 ∧ hwMontMulTwisted8h (simdSub8h s.v5 s.v4) 29 = (hwStage3 s).v5 ∧
    simdAdd8h s.v6 s.v7 = (hwStage3 s).v6 ∧ hwMontMulTwisted8h (simdSub8h s.v7 s.v6) 28 = (hwStage3 s).v7 ∧
    simdAdd8h s.v8 s.v9 = (hwStage3 s).v8 ∧ hwMontMulTwisted8h (simdSub8h s.v9 s.v8) 27 = (hwStage3 s).v9 ∧
    simdAdd8h s.v10 s.v11 = (hwStage3 s).v10 ∧ hwMontMulTwisted8h (simdSub8h s.v11 s.v10) 26 = (hwStage3 s).v11 ∧
    simdAdd8h s.v12 s.v13 = (hwStage3 s).v12 ∧ hwMontMulTwisted8h (simdSub8h s.v13 s.v12) 25 = (hwStage3 s).v13 ∧
    simdAdd8h s.v14 s.v15 = (hwStage3 s).v14 ∧ hwMontMulTwisted8h (simdSub8h s.v15 s.v14) 24 = (hwStage3 s).v15 ∧
    simdAdd8h s.v16 s.v17 = (hwStage3 s).v16 ∧ hwMontMulTwisted8h (simdSub8h s.v17 s.v16) 23 = (hwStage3 s).v17 ∧
    simdAdd8h s.v18 s.v19 = (hwStage3 s).v18 ∧ hwMontMulTwisted8h (simdSub8h s.v19 s.v18) 22 = (hwStage3 s).v19 ∧
    simdAdd8h s.v20 s.v21 = (hwStage3 s).v20 ∧ hwMontMulTwisted8h (simdSub8h s.v21 s.v20) 21 = (hwStage3 s).v21 ∧
    simdAdd8h s.v22 s.v23 = (hwStage3 s).v22 ∧ hwMontMulTwisted8h (simdSub8h s.v23 s.v22) 20 = (hwStage3 s).v23 ∧
    simdAdd8h s.v24 s.v25 = (hwStage3 s).v24 ∧ hwMontMulTwisted8h (simdSub8h s.v25 s.v24) 19 = (hwStage3 s).v25 ∧
    simdAdd8h s.v26 s.v27 = (hwStage3 s).v26 ∧ hwMontMulTwisted8h (simdSub8h s.v27 s.v26) 18 = (hwStage3 s).v27 ∧
    simdAdd8h s.v28 s.v29 = (hwStage3 s).v28 ∧ hwMontMulTwisted8h (simdSub8h s.v29 s.v28) 17 = (hwStage3 s).v29 ∧
    simdAdd8h s.v30 s.v31 = (hwStage3 s).v30 ∧ hwMontMulTwisted8h (simdSub8h s.v31 s.v30) 16 = (hwStage3 s).v31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem invStage4Folds (s : Vec32) :
    hwBarrett8h (simdAdd8h s.v2 s.v0) = (hwStage4 s).v0 ∧ hwBarrett8h (simdAdd8h s.v3 s.v1) = (hwStage4 s).v1 ∧
    hwMontMulTwisted8h (simdSub8h s.v2 s.v0) 15 = (hwStage4 s).v2 ∧ hwMontMulTwisted8h (simdSub8h s.v3 s.v1) 15 = (hwStage4 s).v3 ∧
    hwBarrett8h (simdAdd8h s.v6 s.v4) = (hwStage4 s).v4 ∧ hwBarrett8h (simdAdd8h s.v7 s.v5) = (hwStage4 s).v5 ∧
    hwMontMulTwisted8h (simdSub8h s.v6 s.v4) 14 = (hwStage4 s).v6 ∧ hwMontMulTwisted8h (simdSub8h s.v7 s.v5) 14 = (hwStage4 s).v7 ∧
    hwBarrett8h (simdAdd8h s.v10 s.v8) = (hwStage4 s).v8 ∧ hwBarrett8h (simdAdd8h s.v11 s.v9) = (hwStage4 s).v9 ∧
    hwMontMulTwisted8h (simdSub8h s.v10 s.v8) 13 = (hwStage4 s).v10 ∧ hwMontMulTwisted8h (simdSub8h s.v11 s.v9) 13 = (hwStage4 s).v11 ∧
    hwBarrett8h (simdAdd8h s.v14 s.v12) = (hwStage4 s).v12 ∧ hwBarrett8h (simdAdd8h s.v15 s.v13) = (hwStage4 s).v13 ∧
    hwMontMulTwisted8h (simdSub8h s.v14 s.v12) 12 = (hwStage4 s).v14 ∧ hwMontMulTwisted8h (simdSub8h s.v15 s.v13) 12 = (hwStage4 s).v15 ∧
    hwBarrett8h (simdAdd8h s.v18 s.v16) = (hwStage4 s).v16 ∧ hwBarrett8h (simdAdd8h s.v19 s.v17) = (hwStage4 s).v17 ∧
    hwMontMulTwisted8h (simdSub8h s.v18 s.v16) 11 = (hwStage4 s).v18 ∧ hwMontMulTwisted8h (simdSub8h s.v19 s.v17) 11 = (hwStage4 s).v19 ∧
    hwBarrett8h (simdAdd8h s.v22 s.v20) = (hwStage4 s).v20 ∧ hwBarrett8h (simdAdd8h s.v23 s.v21) = (hwStage4 s).v21 ∧
    hwMontMulTwisted8h (simdSub8h s.v22 s.v20) 10 = (hwStage4 s).v22 ∧ hwMontMulTwisted8h (simdSub8h s.v23 s.v21) 10 = (hwStage4 s).v23 ∧
    hwBarrett8h (simdAdd8h s.v26 s.v24) = (hwStage4 s).v24 ∧ hwBarrett8h (simdAdd8h s.v27 s.v25) = (hwStage4 s).v25 ∧
    hwMontMulTwisted8h (simdSub8h s.v26 s.v24) 9 = (hwStage4 s).v26 ∧ hwMontMulTwisted8h (simdSub8h s.v27 s.v25) 9 = (hwStage4 s).v27 ∧
    hwBarrett8h (simdAdd8h s.v30 s.v28) = (hwStage4 s).v28 ∧ hwBarrett8h (simdAdd8h s.v31 s.v29) = (hwStage4 s).v29 ∧
    hwMontMulTwisted8h (simdSub8h s.v30 s.v28) 8 = (hwStage4 s).v30 ∧ hwMontMulTwisted8h (simdSub8h s.v31 s.v29) 8 = (hwStage4 s).v31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem invStage5Folds (s : Vec32) :
    hwBarrett8h (simdAdd8h s.v4 s.v0) = (hwStage5 s).v0 ∧ hwBarrett8h (simdAdd8h s.v5 s.v1) = (hwStage5 s).v1 ∧
    hwBarrett8h (simdAdd8h s.v6 s.v2) = (hwStage5 s).v2 ∧ hwBarrett8h (simdAdd8h s.v7 s.v3) = (hwStage5 s).v3 ∧
    hwMontMulTwisted8h (simdSub8h s.v4 s.v0) 7 = (hwStage5 s).v4 ∧ hwMontMulTwisted8h (simdSub8h s.v5 s.v1) 7 = (hwStage5 s).v5 ∧
    hwMontMulTwisted8h (simdSub8h s.v6 s.v2) 7 = (hwStage5 s).v6 ∧ hwMontMulTwisted8h (simdSub8h s.v7 s.v3) 7 = (hwStage5 s).v7 ∧
    hwBarrett8h (simdAdd8h s.v12 s.v8) = (hwStage5 s).v8 ∧ hwBarrett8h (simdAdd8h s.v13 s.v9) = (hwStage5 s).v9 ∧
    hwBarrett8h (simdAdd8h s.v14 s.v10) = (hwStage5 s).v10 ∧ hwBarrett8h (simdAdd8h s.v15 s.v11) = (hwStage5 s).v11 ∧
    hwMontMulTwisted8h (simdSub8h s.v12 s.v8) 6 = (hwStage5 s).v12 ∧ hwMontMulTwisted8h (simdSub8h s.v13 s.v9) 6 = (hwStage5 s).v13 ∧
    hwMontMulTwisted8h (simdSub8h s.v14 s.v10) 6 = (hwStage5 s).v14 ∧ hwMontMulTwisted8h (simdSub8h s.v15 s.v11) 6 = (hwStage5 s).v15 ∧
    hwBarrett8h (simdAdd8h s.v20 s.v16) = (hwStage5 s).v16 ∧ hwBarrett8h (simdAdd8h s.v21 s.v17) = (hwStage5 s).v17 ∧
    hwBarrett8h (simdAdd8h s.v22 s.v18) = (hwStage5 s).v18 ∧ hwBarrett8h (simdAdd8h s.v23 s.v19) = (hwStage5 s).v19 ∧
    hwMontMulTwisted8h (simdSub8h s.v20 s.v16) 5 = (hwStage5 s).v20 ∧ hwMontMulTwisted8h (simdSub8h s.v21 s.v17) 5 = (hwStage5 s).v21 ∧
    hwMontMulTwisted8h (simdSub8h s.v22 s.v18) 5 = (hwStage5 s).v22 ∧ hwMontMulTwisted8h (simdSub8h s.v23 s.v19) 5 = (hwStage5 s).v23 ∧
    hwBarrett8h (simdAdd8h s.v28 s.v24) = (hwStage5 s).v24 ∧ hwBarrett8h (simdAdd8h s.v29 s.v25) = (hwStage5 s).v25 ∧
    hwBarrett8h (simdAdd8h s.v30 s.v26) = (hwStage5 s).v26 ∧ hwBarrett8h (simdAdd8h s.v31 s.v27) = (hwStage5 s).v27 ∧
    hwMontMulTwisted8h (simdSub8h s.v28 s.v24) 4 = (hwStage5 s).v28 ∧ hwMontMulTwisted8h (simdSub8h s.v29 s.v25) 4 = (hwStage5 s).v29 ∧
    hwMontMulTwisted8h (simdSub8h s.v30 s.v26) 4 = (hwStage5 s).v30 ∧ hwMontMulTwisted8h (simdSub8h s.v31 s.v27) 4 = (hwStage5 s).v31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem invStage6Folds (s : Vec32) :
    hwBarrett8h (simdAdd8h s.v8 s.v0) = (hwStage6 s).v0 ∧ hwBarrett8h (simdAdd8h s.v9 s.v1) = (hwStage6 s).v1 ∧
    hwBarrett8h (simdAdd8h s.v10 s.v2) = (hwStage6 s).v2 ∧ hwBarrett8h (simdAdd8h s.v11 s.v3) = (hwStage6 s).v3 ∧
    hwBarrett8h (simdAdd8h s.v12 s.v4) = (hwStage6 s).v4 ∧ hwBarrett8h (simdAdd8h s.v13 s.v5) = (hwStage6 s).v5 ∧
    hwBarrett8h (simdAdd8h s.v14 s.v6) = (hwStage6 s).v6 ∧ hwBarrett8h (simdAdd8h s.v15 s.v7) = (hwStage6 s).v7 ∧
    hwMontMulTwisted8h (simdSub8h s.v8 s.v0) 3 = (hwStage6 s).v8 ∧ hwMontMulTwisted8h (simdSub8h s.v9 s.v1) 3 = (hwStage6 s).v9 ∧
    hwMontMulTwisted8h (simdSub8h s.v10 s.v2) 3 = (hwStage6 s).v10 ∧ hwMontMulTwisted8h (simdSub8h s.v11 s.v3) 3 = (hwStage6 s).v11 ∧
    hwMontMulTwisted8h (simdSub8h s.v12 s.v4) 3 = (hwStage6 s).v12 ∧ hwMontMulTwisted8h (simdSub8h s.v13 s.v5) 3 = (hwStage6 s).v13 ∧
    hwMontMulTwisted8h (simdSub8h s.v14 s.v6) 3 = (hwStage6 s).v14 ∧ hwMontMulTwisted8h (simdSub8h s.v15 s.v7) 3 = (hwStage6 s).v15 ∧
    hwBarrett8h (simdAdd8h s.v24 s.v16) = (hwStage6 s).v16 ∧ hwBarrett8h (simdAdd8h s.v25 s.v17) = (hwStage6 s).v17 ∧
    hwBarrett8h (simdAdd8h s.v26 s.v18) = (hwStage6 s).v18 ∧ hwBarrett8h (simdAdd8h s.v27 s.v19) = (hwStage6 s).v19 ∧
    hwBarrett8h (simdAdd8h s.v28 s.v20) = (hwStage6 s).v20 ∧ hwBarrett8h (simdAdd8h s.v29 s.v21) = (hwStage6 s).v21 ∧
    hwBarrett8h (simdAdd8h s.v30 s.v22) = (hwStage6 s).v22 ∧ hwBarrett8h (simdAdd8h s.v31 s.v23) = (hwStage6 s).v23 ∧
    hwMontMulTwisted8h (simdSub8h s.v24 s.v16) 2 = (hwStage6 s).v24 ∧ hwMontMulTwisted8h (simdSub8h s.v25 s.v17) 2 = (hwStage6 s).v25 ∧
    hwMontMulTwisted8h (simdSub8h s.v26 s.v18) 2 = (hwStage6 s).v26 ∧ hwMontMulTwisted8h (simdSub8h s.v27 s.v19) 2 = (hwStage6 s).v27 ∧
    hwMontMulTwisted8h (simdSub8h s.v28 s.v20) 2 = (hwStage6 s).v28 ∧ hwMontMulTwisted8h (simdSub8h s.v29 s.v21) 2 = (hwStage6 s).v29 ∧
    hwMontMulTwisted8h (simdSub8h s.v30 s.v22) 2 = (hwStage6 s).v30 ∧ hwMontMulTwisted8h (simdSub8h s.v31 s.v23) 2 = (hwStage6 s).v31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem invStage7Folds (s : Vec32) :
    hwBarrett8h (simdAdd8h s.v16 s.v0) = (hwStage7 s).v0 ∧ hwBarrett8h (simdAdd8h s.v17 s.v1) = (hwStage7 s).v1 ∧
    hwBarrett8h (simdAdd8h s.v18 s.v2) = (hwStage7 s).v2 ∧ hwBarrett8h (simdAdd8h s.v19 s.v3) = (hwStage7 s).v3 ∧
    hwBarrett8h (simdAdd8h s.v20 s.v4) = (hwStage7 s).v4 ∧ hwBarrett8h (simdAdd8h s.v21 s.v5) = (hwStage7 s).v5 ∧
    hwBarrett8h (simdAdd8h s.v22 s.v6) = (hwStage7 s).v6 ∧ hwBarrett8h (simdAdd8h s.v23 s.v7) = (hwStage7 s).v7 ∧
    hwBarrett8h (simdAdd8h s.v24 s.v8) = (hwStage7 s).v8 ∧ hwBarrett8h (simdAdd8h s.v25 s.v9) = (hwStage7 s).v9 ∧
    hwBarrett8h (simdAdd8h s.v26 s.v10) = (hwStage7 s).v10 ∧ hwBarrett8h (simdAdd8h s.v27 s.v11) = (hwStage7 s).v11 ∧
    hwBarrett8h (simdAdd8h s.v28 s.v12) = (hwStage7 s).v12 ∧ hwBarrett8h (simdAdd8h s.v29 s.v13) = (hwStage7 s).v13 ∧
    hwBarrett8h (simdAdd8h s.v30 s.v14) = (hwStage7 s).v14 ∧ hwBarrett8h (simdAdd8h s.v31 s.v15) = (hwStage7 s).v15 ∧
    hwMontMulTwisted8h (simdSub8h s.v16 s.v0) 1 = (hwStage7 s).v16 ∧ hwMontMulTwisted8h (simdSub8h s.v17 s.v1) 1 = (hwStage7 s).v17 ∧
    hwMontMulTwisted8h (simdSub8h s.v18 s.v2) 1 = (hwStage7 s).v18 ∧ hwMontMulTwisted8h (simdSub8h s.v19 s.v3) 1 = (hwStage7 s).v19 ∧
    hwMontMulTwisted8h (simdSub8h s.v20 s.v4) 1 = (hwStage7 s).v20 ∧ hwMontMulTwisted8h (simdSub8h s.v21 s.v5) 1 = (hwStage7 s).v21 ∧
    hwMontMulTwisted8h (simdSub8h s.v22 s.v6) 1 = (hwStage7 s).v22 ∧ hwMontMulTwisted8h (simdSub8h s.v23 s.v7) 1 = (hwStage7 s).v23 ∧
    hwMontMulTwisted8h (simdSub8h s.v24 s.v8) 1 = (hwStage7 s).v24 ∧ hwMontMulTwisted8h (simdSub8h s.v25 s.v9) 1 = (hwStage7 s).v25 ∧
    hwMontMulTwisted8h (simdSub8h s.v26 s.v10) 1 = (hwStage7 s).v26 ∧ hwMontMulTwisted8h (simdSub8h s.v27 s.v11) 1 = (hwStage7 s).v27 ∧
    hwMontMulTwisted8h (simdSub8h s.v28 s.v12) 1 = (hwStage7 s).v28 ∧ hwMontMulTwisted8h (simdSub8h s.v29 s.v13) 1 = (hwStage7 s).v29 ∧
    hwMontMulTwisted8h (simdSub8h s.v30 s.v14) 1 = (hwStage7 s).v30 ∧ hwMontMulTwisted8h (simdSub8h s.v31 s.v15) 1 = (hwStage7 s).v31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem invStage8Folds (s : Vec32) :
    hwBarrett8h s.v0 = (hwStage8Barrett s).v0 ∧ hwBarrett8h s.v1 = (hwStage8Barrett s).v1 ∧
    hwBarrett8h s.v2 = (hwStage8Barrett s).v2 ∧ hwBarrett8h s.v3 = (hwStage8Barrett s).v3 ∧
    hwBarrett8h s.v4 = (hwStage8Barrett s).v4 ∧ hwBarrett8h s.v5 = (hwStage8Barrett s).v5 ∧
    hwBarrett8h s.v6 = (hwStage8Barrett s).v6 ∧ hwBarrett8h s.v7 = (hwStage8Barrett s).v7 ∧
    hwBarrett8h s.v8 = (hwStage8Barrett s).v8 ∧ hwBarrett8h s.v9 = (hwStage8Barrett s).v9 ∧
    hwBarrett8h s.v10 = (hwStage8Barrett s).v10 ∧ hwBarrett8h s.v11 = (hwStage8Barrett s).v11 ∧
    hwBarrett8h s.v12 = (hwStage8Barrett s).v12 ∧ hwBarrett8h s.v13 = (hwStage8Barrett s).v13 ∧
    hwBarrett8h s.v14 = (hwStage8Barrett s).v14 ∧ hwBarrett8h s.v15 = (hwStage8Barrett s).v15 ∧
    hwBarrett8h s.v16 = (hwStage8Barrett s).v16 ∧ hwBarrett8h s.v17 = (hwStage8Barrett s).v17 ∧
    hwBarrett8h s.v18 = (hwStage8Barrett s).v18 ∧ hwBarrett8h s.v19 = (hwStage8Barrett s).v19 ∧
    hwBarrett8h s.v20 = (hwStage8Barrett s).v20 ∧ hwBarrett8h s.v21 = (hwStage8Barrett s).v21 ∧
    hwBarrett8h s.v22 = (hwStage8Barrett s).v22 ∧ hwBarrett8h s.v23 = (hwStage8Barrett s).v23 ∧
    hwBarrett8h s.v24 = (hwStage8Barrett s).v24 ∧ hwBarrett8h s.v25 = (hwStage8Barrett s).v25 ∧
    hwBarrett8h s.v26 = (hwStage8Barrett s).v26 ∧ hwBarrett8h s.v27 = (hwStage8Barrett s).v27 ∧
    hwBarrett8h s.v28 = (hwStage8Barrett s).v28 ∧ hwBarrett8h s.v29 = (hwStage8Barrett s).v29 ∧
    hwBarrett8h s.v30 = (hwStage8Barrett s).v30 ∧ hwBarrett8h s.v31 = (hwStage8Barrett s).v31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def invTailInitCache (s2 : Vec32) : List (Nat × BitVec 128) :=
  [ (20832, s2.v0), (20848, s2.v1), (20864, s2.v2), (20880, s2.v3),
    (20896, s2.v4), (20912, s2.v5), (20928, s2.v6), (20944, s2.v7),
    (20960, s2.v8), (20976, s2.v9), (20992, s2.v10), (21008, s2.v11),
    (21024, s2.v12), (21040, s2.v13), (21056, s2.v14), (21072, s2.v15),
    (21088, s2.v16), (21104, s2.v17), (21120, s2.v18), (21136, s2.v19),
    (21152, s2.v20), (21168, s2.v21), (21184, s2.v22), (21200, s2.v23),
    (21216, s2.v24), (21232, s2.v25), (21248, s2.v26), (21264, s2.v27),
    (21280, s2.v28), (21296, s2.v29), (21312, s2.v30), (21328, s2.v31) ]

private def invAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private theorem stepMlKemOps_append_some {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {ops1 ops2 : List Op}
    {senv senv1 senv2 : List SymVal} {sbufs sbufs1 sbufs2 : List SymBuf}
    (h1 : stepMlKemOps symMap allocaMap ops1 senv sbufs = some (senv1, sbufs1))
    (h2 : stepMlKemOps symMap allocaMap ops2 senv1 sbufs1 = some (senv2, sbufs2)) :
    stepMlKemOps symMap allocaMap (ops1 ++ ops2) senv sbufs = some (senv2, sbufs2) := by
  rw [← stepMlKemOpsFast_eq, stepMlKemOpsFast_append, stepMlKemOpsFast_eq, h1]
  dsimp only [Option.bind]
  rw [stepMlKemOpsFast_eq]
  exact h2

private def evalSargs (ab0 : BitVec 64) (sargs : List SymVal) : List Val :=
  sargs.map (SymVal.eval (fun i => if i == 0 then ab0 else 0#64))

private theorem stepMlKemOps_congr_ops_env {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {opsFlat ops : List Op}
    {senvFlat senv senv' : List SymVal} {sb sbRaw sb' : SymBuf}
    (hOps : opsFlat = ops) (hEnv : senvFlat = senv) (hBuf : sbRaw = sb')
    (hStep : stepMlKemOps symMap allocaMap opsFlat senvFlat [sb] = some (senv', [sbRaw])) :
    stepMlKemOps symMap allocaMap ops senv [sb] = some (senv', [sb']) := by
  subst hOps; subst hEnv; subst hBuf; exact hStep

private theorem step_inv_blk_folded {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {opsFlat : List Op} {sargs sargsRev sargsRaw sargs' senv' : List SymVal} {sb sbRaw sb' : SymBuf} {m : BufMem}
    (hBlk : mlkemV5Decaps768_l1.blocks[b]? = some blk)
    (hTerm : blk.term = .br nextBlk nextArgs)
    (hBase : sb.base = ab 0)
    (hOps : opsFlat = blk.ops)
    (hRev : sargsRev = sargs.reverse)
    (hStep : stepMlKemOps (fun _ => none) invAllocaMap opsFlat sargsRev [sb] = some (senv', [sbRaw]))
    (hNextArgs : nextArgs.map (symEnvGet senv') = sargsRaw)
    (hArgs : sargsRaw = sargs')
    (hBuf : sbRaw = sb')
    (hM : SymBufsMatch [sb] m)
    (hNext : ∀ m', SymBufsMatch [sb'] m' →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        (evalSargs (ab 0) sargs') [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop b
      (evalSargs (ab 0) sargs) [] m arm64BufRawSem :=
  bufReaches_br_of_stepMlKemOpsFast (b := b) (blk := blk)
    (bases := fun i => if i == 0 then ab 0 else 0#64)
    hBlk hTerm
    (by intro i sb0 hi; cases i with | zero => simp at hi; subst hi; exact hBase | succ _ => simp at hi)
    (fun _ _ h => by cases h)
    (fun slot sv h => by cases slot with | zero => cases h; rfl | succ _ => cases h)
    ((stepMlKemOpsFast_eq _ _ _ _ _).trans (hOps ▸ hRev ▸ hStep)) hM (fun m' hM' => by
      change BufReaches _ _ _ _ _ _ (evalSargs (ab 0) (nextArgs.map (symEnvGet senv'))) _ _ _
      rw [hNextArgs, hArgs]
      exact hNext m' (hBuf ▸ hM'))

section InvMetaStepper
open Lean (Expr MetaM mkAppN mkApp mkConst mkNatLit)

private meta partial def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e0 := e.consumeMData
  if let .lit (.natVal n) := e0 then return some n
  let e := (← Lean.Meta.whnf e0).consumeMData
  match e with
  | .lit (.natVal n) => return some n
  | _ =>
    if e.isConstOf ``Nat.zero then return some 0
    else if e.isAppOfArity ``Nat.succ 1 then
      return (← getNatLit? (e.getAppArgs[0]!)).map (· + 1)
    else return none

private meta def whnfNatExpr (e : Expr) : MetaM Expr := do
  let e0 := e.consumeMData
  if let .lit (.natVal _) := e0 then return e0
  if let some n ← getNatLit? e0 then return mkNatLit n else Lean.Meta.whnf e0

private meta def isNormalizedBv (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.ofNat 2 then
    let args := e.getAppArgs
    match args[0]!.consumeMData, args[1]!.consumeMData with
    | .lit (.natVal _), .lit (.natVal _) => true
    | _, _ => false
  else false

private meta def isVec32Proj (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn.consumeMData
  match fn.constName? with
  | some nm => nm.getPrefix == ``Decaps768InvNttPure.Vec32
  | none => false

private meta def normClosedBv (w : Nat) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if isNormalizedBv e || e.hasFVar then return e
  let toNatE := mkAppN (mkConst ``BitVec.toNat) #[mkNatLit w, e]
  if let some n ← getNatLit? toNatE then
    return mkAppN (mkConst ``BitVec.ofNat) #[mkNatLit w, mkNatLit n]
  return e

private meta partial def normBv128 (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if isVec32Proj e || isNormalizedBv e then
    return e
  else if e.isAppOfArity ``dup8x16 1 then
    let arg := e.getAppArgs[0]!.consumeMData
    if isNormalizedBv arg then return e
    return mkApp (mkConst ``dup8x16) (← normClosedBv 16 arg)
  else
    match e with
    | .app f a => return mkApp (← normBv128 f) (← normBv128 a)
    | _ => return e

private meta def normValExpr (e : Expr) : MetaM Expr := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``Val.v128 1 then
    let v := e0.getAppArgs[0]!
    if isVec32Proj v || isNormalizedBv v then return e0
    return mkApp (mkConst ``Val.v128) (← normBv128 v)
  let e := (← Lean.Meta.whnf e0).consumeMData
  if e.isAppOfArity ``Val.int 2 then
    let args := e.getAppArgs
    if isNormalizedBv args[1]! then return e
    let w := (← Lean.Meta.whnf args[0]!).consumeMData
    let bits : Option Nat :=
      if w.isConstOf ``W.w64 then some 64
      else if w.isConstOf ``W.w32 then some 32
      else if w.isConstOf ``W.w16 then some 16
      else if w.isConstOf ``W.w8 then some 8
      else none
    match bits with
    | some b => return mkAppN (mkConst ``Val.int) #[w, ← normClosedBv b args[1]!]
    | none => return e
  else if e.isAppOfArity ``Val.v128 1 then
    return mkApp (mkConst ``Val.v128) (← normBv128 (e.getAppArgs[0]!))
  else return e

private meta def normSymValExpr (e : Expr) : MetaM Expr := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``SymVal.ptr 2 then
    let args := e0.getAppArgs
    if args[0]!.consumeMData.isRawNatLit && args[1]!.consumeMData.isRawNatLit then return e0
    return mkAppN (mkConst ``SymVal.ptr) #[← whnfNatExpr args[0]!, ← whnfNatExpr args[1]!]
  else if e0.isAppOfArity ``SymVal.val 1 then
    return mkApp (mkConst ``SymVal.val) (← normValExpr (e0.getAppArgs[0]!))
  let e := (← Lean.Meta.whnf e0).consumeMData
  if e.isAppOfArity ``SymVal.ptr 2 then
    let args := e.getAppArgs
    return mkAppN (mkConst ``SymVal.ptr) #[← whnfNatExpr args[0]!, ← whnfNatExpr args[1]!]
  else if e.isAppOfArity ``SymVal.val 1 then
    return mkApp (mkConst ``SymVal.val) (← normValExpr (e.getAppArgs[0]!))
  else return e

private meta partial def normSymValList (lim : Option Nat) (e : Expr) : MetaM Expr := do
  match lim with
  | some 0 => return e
  | _ =>
    let e := (← Lean.Meta.whnf e).consumeMData
    if e.isAppOfArity ``List.cons 3 then
      let args := e.getAppArgs
      let hd ← normSymValExpr args[1]!
      let tl ← normSymValList (lim.map (· - 1)) args[2]!
      return mkAppN (mkConst ``List.cons [0]) #[mkConst ``SymVal, hd, tl]
    else return e

private meta partial def normCache16List (e : Expr) : MetaM Expr := do
  let e := (← Lean.Meta.whnf e).consumeMData
  if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    let elemTy := args[0]!
    let p := (← Lean.Meta.whnf args[1]!).consumeMData
    let pNorm ←
      if p.isAppOfArity ``Prod.mk 4 then
        let pa := p.getAppArgs
        let k ← whnfNatExpr pa[2]!
        let v ← normBv128 pa[3]!
        pure (mkAppN (mkConst ``Prod.mk [0, 0]) #[mkConst ``Nat, mkApp (mkConst ``BitVec) (mkNatLit 128), k, v])
      else pure p
    let tl ← normCache16List args[2]!
    return mkAppN (mkConst ``List.cons [0]) #[elemTy, pNorm, tl]
  else return e

private meta def normSymBufExpr (e : Expr) : MetaM Expr := do
  let e := (← Lean.Meta.whnf e).consumeMData
  if e.isAppOfArity ``SymBuf.mk 7 then
    let args := e.getAppArgs
    let f0 ← Lean.Meta.whnf args[0]!
    let f1 ← whnfNatExpr args[1]!
    let f2 ← Lean.Meta.whnf args[2]!
    let f3 ← Lean.Meta.whnf args[3]!
    let f4 ← Lean.Meta.whnf args[4]!
    let f5 ← normCache16List args[5]!
    let f6 ← Lean.Meta.whnf args[6]!
    return mkAppN (mkConst ``SymBuf.mk) #[f0, f1, f2, f3, f4, f5, f6]
  else return e

private meta def mkOpListExpr (ops : Array Expr) : Expr :=
  ops.foldr (fun op acc => mkAppN (mkConst ``List.cons [0]) #[mkConst ``Op, op, acc])
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Op))

private meta def splitOpsByStore (opsExpr : Expr) : MetaM (Array (Expr × Nat × Bool)) := do
  let mut chunks : Array (Expr × Nat × Bool) := #[]
  let mut cur : Array Expr := #[]
  let mut pushes : Nat := 0
  let mut e := opsExpr
  while true do
    let ew := (← Lean.Meta.whnf e).consumeMData
    if ew.isAppOfArity ``List.cons 3 then
      let args := ew.getAppArgs
      let op := args[1]!
      let opW := (← Lean.Meta.whnf op).consumeMData
      let isStore := opW.isAppOf ``Op.store
      cur := cur.push op
      if !isStore then pushes := pushes + 1
      if isStore || cur.size >= 16 then
        chunks := chunks.push (mkOpListExpr cur, pushes, isStore)
        cur := #[]
        pushes := 0
      e := args[2]!
    else
      break
  if cur.size > 0 then
    chunks := chunks.push (mkOpListExpr cur, pushes, false)
  return chunks

private meta def proveStepMlKemOpsChunked (symMap allocaMap opsExpr senv0 sb0 : Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  let chunks ← splitOpsByStore opsExpr
  let mkSingle (sb : Expr) : Expr :=
    mkAppN (mkConst ``List.cons [0]) #[mkConst ``SymBuf, sb, mkApp (mkConst ``List.nil [0]) (mkConst ``SymBuf)]
  let somePair (senv sb : Expr) : Expr :=
    let prodTy := mkAppN (mkConst ``Prod [0, 0]) #[
      mkApp (mkConst ``List [0]) (mkConst ``SymVal),
      mkApp (mkConst ``List [0]) (mkConst ``SymBuf)]
    let pair := mkAppN (mkConst ``Prod.mk [0, 0]) #[
      mkApp (mkConst ``List [0]) (mkConst ``SymVal),
      mkApp (mkConst ``List [0]) (mkConst ``SymBuf),
      senv, mkSingle sb]
    mkAppN (mkConst ``Option.some [0]) #[prodTy, pair]
  let mut senvCur := senv0
  let mut sbCur := sb0
  let mut opsAcc : Option Expr := none
  let mut prfAcc : Option Expr := none
  for (cOps, pushes, hasStore) in chunks do
    let callE := mkAppN (mkConst ``stepMlKemOps) #[symMap, allocaMap, cOps, senvCur, mkSingle sbCur]
    let resW := (← Lean.Meta.whnf callE).consumeMData
    if !resW.isAppOfArity ``Option.some 2 then
      throwError "proveStepMlKemOpsChunked: expected Option.some, got {resW}"
    let pairW := (← Lean.Meta.whnf (resW.getAppArgs[1]!)).consumeMData
    if !pairW.isAppOfArity ``Prod.mk 4 then
      throwError "proveStepMlKemOpsChunked: expected Prod.mk, got {pairW}"
    let pairArgs := pairW.getAppArgs
    let senvRaw := pairArgs[2]!
    let senvNext ← normSymValList (some pushes) senvRaw
    let sbNext ←
      if hasStore then
        let sbsW := (← Lean.Meta.whnf pairArgs[3]!).consumeMData
        if !sbsW.isAppOfArity ``List.cons 3 then
          throwError "proveStepMlKemOpsChunked: expected List.cons, got {sbsW}"
        normSymBufExpr (sbsW.getAppArgs[1]!)
      else
        pure sbCur
    let cPrf ← Lean.Meta.mkEqRefl (somePair senvNext sbNext)
    match opsAcc, prfAcc with
    | none, none =>
      opsAcc := some cOps
      prfAcc := some cPrf
    | some prevOps, some prevPrf =>
      let combPrf := mkAppN (mkConst ``stepMlKemOps_append_some) #[
        symMap, allocaMap, prevOps, cOps, senv0, senvCur, senvNext,
        mkSingle sb0, mkSingle sbCur, mkSingle sbNext, prevPrf, cPrf]
      opsAcc := some (← Lean.Meta.mkAppM ``HAppend.hAppend #[prevOps, cOps])
      prfAcc := some combPrf
    | _, _ => unreachable!
    senvCur := senvNext
    sbCur := sbNext
  return (opsAcc.get!, senvCur, sbCur, prfAcc.get!)

private meta partial def addAndTheorems (thms : Lean.Meta.SimpTheorems) (orig : Lean.Meta.Origin)
    (xs : Array Expr) (proof : Expr) (ty : Expr) : MetaM Lean.Meta.SimpTheorems := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then
    let args := ty.getAppArgs
    let lhs := args[0]!; let rhs := args[1]!
    let thms ← addAndTheorems thms orig xs (mkAppN (mkConst ``And.left) #[lhs, rhs, proof]) lhs
    addAndTheorems thms orig xs (mkAppN (mkConst ``And.right) #[lhs, rhs, proof]) rhs
  else
    let fullProof ← Lean.Meta.mkLambdaFVars xs proof
    thms.add orig #[] fullProof

private meta def addDeclWithAnd (thms : Lean.Meta.SimpTheorems) (nm : Lean.Name) : MetaM Lean.Meta.SimpTheorems := do
  let info ← Lean.getConstInfo nm
  Lean.Meta.forallTelescope info.type fun xs body =>
    addAndTheorems thms (.decl nm) xs (mkAppN (mkConst nm) xs) body

private meta def mkInvSimpCtx (extraFVars : Array Lean.FVarId) : MetaM Lean.Meta.Simp.Context := do
  let mut thms : Lean.Meta.SimpTheorems := {}
  thms ← addDeclWithAnd thms ``invConstFolds
  thms ← thms.addConst ``BitVec.or_self
  thms ← thms.addConst ``invBarrettFold
  thms ← addDeclWithAnd thms ``invMontFolds
  for fv in extraFVars do
    let ty ← fv.getType
    thms ← addAndTheorems thms (.fvar fv) #[] (.fvar fv) ty
  Lean.Meta.Simp.mkContext (config := {}) (simpTheorems := #[thms])
    (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)

private meta def simpBv128 (ctx : Lean.Meta.Simp.Context) (v : Expr) : MetaM (Expr × Option Expr) := do
  let v0 := v.consumeMData
  if isVec32Proj v0 then return (v0, none)
  if v0.isAppOfArity ``dup8x16 1 && isNormalizedBv (v0.getAppArgs[0]!) then return (v0, none)
  let (r, _) ← Lean.Meta.simp v0 ctx
  if r.expr == v0 then return (v0, none)
  else return (r.expr, some (← r.getProof))

private meta partial def simpListBy (elemTy : Expr) (f : Expr → MetaM (Expr × Option Expr)) (e : Expr) :
    MetaM (Expr × Option Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    let hd := args[1]!
    let tl := args[2]!
    let (hd', hHd?) ← f hd
    let (tl', hTl?) ← simpListBy elemTy f tl
    let consFn := mkApp (mkConst ``List.cons [0]) elemTy
    match hHd?, hTl? with
    | none, none => return (e, none)
    | some hHd, none =>
      let res := mkAppN consFn #[hd', tl]
      let p ← Lean.Meta.mkCongrFun (← Lean.Meta.mkCongrArg consFn hHd) tl
      return (res, some p)
    | none, some hTl =>
      let res := mkAppN consFn #[hd, tl']
      let p ← Lean.Meta.mkCongrArg (mkApp consFn hd) hTl
      return (res, some p)
    | some hHd, some hTl =>
      let res := mkAppN consFn #[hd', tl']
      let p ← Lean.Meta.mkCongr (← Lean.Meta.mkCongrArg consFn hHd) hTl
      return (res, some p)
  else return (e, none)

private meta def simpSymVal (ctx : Lean.Meta.Simp.Context) (sv : Expr) : MetaM (Expr × Option Expr) := do
  let sv := sv.consumeMData
  if sv.isAppOfArity ``SymVal.val 1 then
    let valE := (sv.getAppArgs[0]!).consumeMData
    if valE.isAppOfArity ``Val.v128 1 then
      let v := valE.getAppArgs[0]!
      let (v', hV?) ← simpBv128 ctx v
      match hV? with
      | none => return (sv, none)
      | some hV =>
        let hVal ← Lean.Meta.mkCongrArg (mkConst ``Val.v128) hV
        let hSv ← Lean.Meta.mkCongrArg (mkConst ``SymVal.val) hVal
        return (mkApp (mkConst ``SymVal.val) (mkApp (mkConst ``Val.v128) v'), some hSv)
    else return (sv, none)
  else return (sv, none)

private meta def simpCache16Elem (ctx : Lean.Meta.Simp.Context) (p : Expr) : MetaM (Expr × Option Expr) := do
  let p := p.consumeMData
  if p.isAppOfArity ``Prod.mk 4 then
    let pa := p.getAppArgs
    let k := pa[2]!
    let v := pa[3]!
    let (v', hV?) ← simpBv128 ctx v
    match hV? with
    | none => return (p, none)
    | some hV =>
      let fn := mkAppN (mkConst ``Prod.mk [0, 0]) #[mkConst ``Nat, mkApp (mkConst ``BitVec) (mkNatLit 128), k]
      return (mkApp fn v', some (← Lean.Meta.mkCongrArg fn hV))
  else return (p, none)

private meta def simpSymValListEq (ctx : Lean.Meta.Simp.Context) (e : Expr) : MetaM (Expr × Expr) := do
  let (e', h?) ← simpListBy (mkConst ``SymVal) (simpSymVal ctx) e
  return (e', h?.getD (← Lean.Meta.mkEqRefl e))

private meta def simpSymBufCache16 (ctx : Lean.Meta.Simp.Context) (sbExpr : Expr) : MetaM (Expr × Expr) := do
  let sbExpr := sbExpr.consumeMData
  if sbExpr.isAppOfArity ``SymBuf.mk 7 then
    let args := sbExpr.getAppArgs
    let elemTy := mkAppN (mkConst ``Prod [0, 0]) #[mkConst ``Nat, mkApp (mkConst ``BitVec) (mkNatLit 128)]
    let c16Ty := mkApp (mkConst ``List [0]) elemTy
    let (c16', hC?) ← simpListBy elemTy (simpCache16Elem ctx) args[5]!
    match hC? with
    | none => return (sbExpr, ← Lean.Meta.mkEqRefl sbExpr)
    | some hC =>
      let sb' := mkAppN (mkConst ``SymBuf.mk) (args.set! 5 c16')
      let lam ← Lean.Meta.withLocalDeclD `c c16Ty fun cFVar =>
        Lean.Meta.mkLambdaFVars #[cFVar] (mkAppN (mkConst ``SymBuf.mk) (args.set! 5 cFVar))
      return (sb', ← Lean.Meta.mkCongrArg lam hC)
  else return (sbExpr, ← Lean.Meta.mkEqRefl sbExpr)

private meta def extractDecaps768Blocks : MetaM (Array Expr) := do
  let listE ← Lean.Meta.whnf (mkApp (mkConst ``V4Fn.blocks) (mkConst ``mlkemV5Decaps768_l1))
  let mut out : Array Expr := #[]
  let mut e := listE
  while true do
    let ew := (← Lean.Meta.whnf e).consumeMData
    if ew.isAppOfArity ``List.cons 3 then
      let args := ew.getAppArgs
      out := out.push args[1]!
      e := args[2]!
    else break
  return out

private meta def getLocalFVarsByName (names : List Lean.Name) : MetaM (Array Lean.FVarId) := do
  let lctx ← Lean.getLCtx
  let mut out : Array Lean.FVarId := #[]
  for nm in names do
    if let some decl := lctx.findFromUserName? nm then
      out := out.push decl.fvarId
  return out

private meta def stepInvBrBlocks (n : Nat) : Lean.Elab.Tactic.TacticM Unit := do
  let blocksArr ← extractDecaps768Blocks
  let mvar0 ← Lean.Elab.Tactic.getMainGoal
  let ctx ← mvar0.withContext do
    let foldFVars ← getLocalFVarsByName [`hF3, `hF4, `hF5, `hF6, `hF7, `hF8]
    if foldFVars.size != 6 then
      throwError "stepInvBrBlocks: expected 6 stage fold hyps, found {foldFVars.size}"
    mkInvSimpCtx foldFVars
  let symMap := Lean.Expr.lam `s (mkConst ``SymId) (mkApp (mkConst ``Option.none [0]) (mkConst ``SymVal)) .default
  let allocaMap := mkConst ``invAllocaMap
  for _ in [:n] do
    let mvarId ← Lean.Elab.Tactic.getMainGoal
    let nextGoal ← mvarId.withContext do
      let target := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
      let tArgs := target.getAppArgs
      let symAddr := tArgs[1]!
      let ab := tArgs[2]!
      let tls := tArgs[3]!
      let stopE := tArgs[4]!
      let bNat := (← getNatLit? tArgs[5]!).get!
      let evalSargsE := tArgs[6]!.consumeMData
      if !evalSargsE.isAppOfArity ``evalSargs 2 then
        throwError "stepInvBrBlocks: block {bNat} expected evalSargs, got {evalSargsE}"
      let esArgs := evalSargsE.getAppArgs
      let ab0 := esArgs[0]!
      let sargs := esArgs[1]!
      let mE := tArgs[8]!
      let lctx ← Lean.getLCtx
      let mut hMFVar? : Option (Lean.FVarId × Expr) := none
      for decl in lctx do
        if !decl.isImplementationDetail then
          let ty := (← Lean.instantiateMVars decl.type).consumeMData
          if ty.isAppOfArity ``SymBufsMatch 2 then
            let tyArgs := ty.getAppArgs
            if tyArgs[1]!.consumeMData == mE.consumeMData then
              let sbsW := (← Lean.Meta.whnf tyArgs[0]!).consumeMData
              if sbsW.isAppOfArity ``List.cons 3 then
                hMFVar? := some (decl.fvarId, sbsW.getAppArgs[1]!)
      let some (hMFVar, sbExpr) := hMFVar? | throwError "stepInvBrBlocks: SymBufsMatch hypothesis not found for block {bNat}"
      let blkExpr := blocksArr[bNat]!
      let blkW := (← Lean.Meta.whnf blkExpr).consumeMData
      let opsExpr := blkW.getAppArgs[1]!
      let termW := (← Lean.Meta.whnf blkW.getAppArgs[2]!).consumeMData
      if !termW.isAppOfArity ``Term.br 2 then
        throwError "stepInvBrBlocks: block {bNat} expected Term.br, got {termW}"
      let termArgs := termW.getAppArgs
      let nextBlkExpr := termArgs[0]!
      let nextArgsExpr := termArgs[1]!
      let sargsRev ← normSymValList none (mkAppN (mkConst ``List.reverse [0]) #[mkConst ``SymVal, sargs])
      let (opsFlat, senv', sbRaw, hStep) ← proveStepMlKemOpsChunked symMap allocaMap opsExpr sargsRev sbExpr
      let sargsRaw ← normSymValList none (mkAppN (mkConst ``List.map [0, 0]) #[
        mkConst ``VarId, mkConst ``SymVal, mkApp (mkConst ``symEnvGet) senv', nextArgsExpr])
      let (sargs', hArgs) ← simpSymValListEq ctx sargsRaw
      let (sb', hBuf) ← simpSymBufCache16 ctx sbRaw
      let hBlk ← Lean.Meta.mkEqRefl (mkAppN (mkConst ``Option.some [0]) #[mkConst ``V4Block, blkExpr])
      let hTerm ← Lean.Meta.mkEqRefl (mkAppN (mkConst ``Term.br) #[nextBlkExpr, nextArgsExpr])
      let hBase ← Lean.Meta.mkEqRefl ab0
      let hOps ← Lean.Meta.mkEqRefl opsExpr
      let hRev ← Lean.Meta.mkEqRefl sargsRev
      let hNextArgs ← Lean.Meta.mkEqRefl sargsRaw
      let nextGoalTy ←
        Lean.Meta.withLocalDeclD `m' (mkConst ``BufMem) fun m'FVar =>
        Lean.Meta.withLocalDeclD `hM'
          (mkAppN (mkConst ``SymBufsMatch) #[
            mkAppN (mkConst ``List.cons [0]) #[mkConst ``SymBuf, sb', mkApp (mkConst ``List.nil [0]) (mkConst ``SymBuf)],
            m'FVar]) fun hM'FVar => do
          let reachNext := mkAppN (mkConst ``BufReaches) #[
            tArgs[0]!, symAddr, ab, tls, stopE, nextBlkExpr,
            mkAppN (mkConst ``evalSargs) #[ab0, sargs'], tArgs[7]!, m'FVar, tArgs[9]!]
          Lean.Meta.mkForallFVars #[m'FVar, hM'FVar] reachNext
      let nextMVar ← Lean.Meta.mkFreshExprMVar nextGoalTy
      let prf := mkAppN (mkConst ``step_inv_blk_folded) #[
        symAddr, ab, tls, stopE, mkNatLit bNat, nextBlkExpr, blkExpr, nextArgsExpr,
        opsFlat, sargs, sargsRev, sargsRaw, sargs', senv', sbExpr, sbRaw, sb', mE,
        hBlk, hTerm, hBase, hOps, hRev, hStep, hNextArgs, hArgs, hBuf, .fvar hMFVar, nextMVar]
      mvarId.assign prf
      let (_, nextMVarId) ← nextMVar.mvarId!.introNP 2
      return nextMVarId
    Lean.Elab.Tactic.replaceMainGoal [nextGoal]

private meta def stepInvB359Pre : Lean.Elab.Tactic.TacticM Unit := do
  let symMap := Lean.Expr.lam `s (mkConst ``SymId) (mkApp (mkConst ``Option.none [0]) (mkConst ``SymVal)) .default
  let allocaMap := mkConst ``invAllocaMap
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  mvarId.withContext do
    let foldFVars ← getLocalFVarsByName [`hF8]
    if foldFVars.size != 1 then
      throwError "stepInvB359Pre: expected hF8, found {foldFVars.size}"
    let ctx ← mkInvSimpCtx foldFVars
    let target := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
    if !target.isAppOfArity ``Eq 3 then
      throwError "stepInvB359Pre: expected Eq, got {target}"
    let lhs := (target.getAppArgs[1]!).consumeMData
    let lArgs := lhs.getAppArgs
    let opsExpr := lArgs[2]!
    let senvOrig := lArgs[3]!
    let senv0 ← normSymValList none senvOrig
    let sbsW := (← Lean.Meta.whnf lArgs[4]!).consumeMData
    let sb0 := sbsW.getAppArgs[1]!
    let (opsFlat, senv', sbRaw, hStep) ← proveStepMlKemOpsChunked symMap allocaMap opsExpr senv0 sb0
    let (sb', hBuf) ← simpSymBufCache16 ctx sbRaw
    let hOps ← Lean.Meta.mkEqRefl opsExpr
    let hEnv ← Lean.Meta.mkEqRefl senv0
    let fullPrf := mkAppN (mkConst ``stepMlKemOps_congr_ops_env) #[
      symMap, allocaMap, opsFlat, opsExpr, senv0, senvOrig, senv', sb0, sbRaw, sb',
      hOps, hEnv, hBuf, hStep]
    let _ ← Lean.Meta.isDefEq (← Lean.Meta.inferType fullPrf) target
    mvarId.assign fullPrf

private theorem invTail_step_b335_to_b359_raw
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ch16 : Nat → BitVec 128) (s2 : Vec32) (m0 : BufMem)
    (hM0 : SymBufsMatch [{ base := ab 0, len := 25792, chunk16 := some ch16, cache16 := invTailInitCache s2 }] m0) :
    let s8 := hwStage8Barrett (hwStage7 (hwStage6 (hwStage5 (hwStage4 (hwStage3 s2)))))
    let Stop : StepOutcome → BufMem → Prop := fun out m' =>
      ∃ (sargs59 : List SymVal) (c59 : List (Nat × BitVec 128)) (senvPre : List SymVal) (cPre : List (Nat × BitVec 128)),
        let sb59 : SymBuf := { base := ab 0, len := 25792, chunk16 := some ch16, cache16 := c59 }
        let sbPre : SymBuf := { base := ab 0, len := 25792, chunk16 := some ch16, cache16 := cPre }
        out = .jump 359 (sargs59.map (SymVal.eval (fun i => if i == 0 then ab 0 else 0#64))) [] ∧
        SymBufsMatch [sb59] m' ∧
        stepMlKemOps (fun _ => none) invAllocaMap
          ((decaps768Blk 359).ops.take 34) sargs59.reverse [sb59] = some (senvPre, [sbPre]) ∧
        symEnvGet senvPre 47 = .ptr 0 24064 ∧
        symEnvGet senvPre 46 = .ptr 0 20832 ∧
        symEnvGet senvPre 45 = .val (.int .w64 512#64) ∧
        symEnvGet senvPre 44 = .ptr 0 24064 ∧
        symEnvGet senvPre 43 = .ptr 0 25856 ∧
        lookupNat cPre 2272 = some (dup8x16 20159#16) ∧
        lookupNat cPre 2352 = some (dup8x16 3329#16) ∧
        (∀ k : Fin 32, lookupNat cPre (20832 + 16 * k.val) = some (s8.get k)) ∧
        (∀ off, (∀ p ∈ cPre, p.1 ≠ off) → lookupNat cPre off = none) ∧
        (∀ p ∈ cPre, (2272 ≤ p.1 ∧ p.1 < 2384) ∨ (20832 ≤ p.1 ∧ p.1 < 21344))
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      335 ([.ptr 0 25856].map (SymVal.eval (fun i => if i == 0 then ab 0 else 0#64))) [] m0 arm64BufRawSem := by
  dsimp only
  generalize hs3 : hwStage3 s2 = s3
  generalize hs4 : hwStage4 s3 = s4
  generalize hs5 : hwStage5 s4 = s5
  generalize hs6 : hwStage6 s5 = s6
  generalize hs7 : hwStage7 s6 = s7
  generalize hs8 : hwStage8Barrett s7 = s8
  have hF3 := invStage3Folds s2; rw [hs3] at hF3
  have hF4 := invStage4Folds s3; rw [hs4] at hF4
  have hF5 := invStage5Folds s4; rw [hs5] at hF5
  have hF6 := invStage6Folds s5; rw [hs6] at hF6
  have hF7 := invStage7Folds s6; rw [hs7] at hF7
  have hF8 := invStage8Folds s7; rw [hs8] at hF8
  dsimp only [invTailInitCache] at hM0
  change BufReaches _ _ _ _ _ 335 (evalSargs (ab 0) [.ptr 0 25856]) [] m0 _
  run_tac stepInvBrBlocks 24
  refine BufReaches.done _ _ _ _ ?_
  dsimp only [evalSargs]
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨rfl, hM', ?_, ?_⟩
  · run_tac stepInvB359Pre
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> rfl
    · exact fun off hNe => lookupNat_none_of_forall_ne hNe
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

end InvMetaStepper

private theorem b359_post_ops_step (ab0 : BitVec 64) (ch16 : Nat → BitVec 128)
    (cPre : List (Nat × BitVec 128)) (senvPre : List SymVal)
    (h44 : symEnvGet senvPre 44 = .ptr 0 24064)
    (h43 : symEnvGet senvPre 43 = .ptr 0 25856)
    (h2272 : lookupNat cPre 2272 = some (dup8x16 20159#16))
    (h2352 : lookupNat cPre 2352 = some (dup8x16 3329#16)) :
    let sb : SymBuf := { base := ab0, len := 25792, chunk16 := some ch16, cache16 := cPre }
    let senvAfterCall := SymVal.ptr 0 24064 :: senvPre
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        ((decaps768Blk 359).ops.drop 35) senvAfterCall [sb] = some (senv', [sb]) ∧
      [10, 8, 66, 6, 4, 15, 17, 21, 20, 2, 0].map (symEnvGet senv') =
        [ .ptr 0 24080, .ptr 0 19312, .ptr 0 25856, .ptr 0 24592,
          .val (.int .w64 16#64), .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 20159#16)),
          .val (.v128 5316993114016037027336470557871834112#128),
          .val (.v128 323002139300386343124531078118684750591#128),
          .val (.int .w64 1441#64), .val (.int .w64 55457#64) ] := by
  dsimp only
  let sb : SymBuf := { base := ab0, len := 25792, chunk16 := some ch16, cache16 := cPre }
  let aMap : AllocaId → Option SymVal := fun s => if s == 0 then some (.ptr 0 0) else none
  let opsA : List Op := [
    .pure (.const128 5316993114016037027336470557871834112#128) [],
    .pure (.const128 323002139300386343124531078118684750591#128) [],
    .pure (.allocaAddr 0 16384) [],
    .pure (.allocaAddr 0 2272) []]
  let opsB : List Op := [
    .pure (.const .w64 2912#64) [],
    .pure (.bin .add .w64) [5, 0],
    .pure (.allocaAddr 0 24576) [],
    .pure (.const .w64 16#64) []]
  let opsC : List Op := [
    .pure (.const .w64 16#64) [],
    .pure (.bin .add .w64) [4, 0],
    .pure (.const .w64 16#64) [],
    .pure (.bin .add .w64) [5, 0],
    .pure (.const .w32 16#32) [],
    .pure (.zext .w32 .w64) [0],
    .pure (.const .w32 1441#32) [],
    .pure (.zext .w32 .w64) [0],
    .pure (.const .w32 55457#32) [],
    .pure (.zext .w32 .w64) [0]]
  have hOpsEq : (decaps768Blk 359).ops.drop 35 =
      opsA ++ [.load .w128 0] ++ [.pure (.allocaAddr 0 2352) []] ++ [.load .w128 0] ++
      opsB ++ [.pure (.bin .add .w64) [56, 0]] ++ opsC := rfl
  have hL2272 : symBufLoad sb .w128 2272 = some (.v128 (dup8x16 20159#16)) := by
    simp [symBufLoad, sb, h2272, MemW.bytes]
  have hL2352 : symBufLoad sb .w128 2352 = some (.v128 (dup8x16 3329#16)) := by
    simp [symBufLoad, sb, h2352, MemW.bytes]
  let e0 := SymVal.ptr 0 24064 :: senvPre
  let e1 := .ptr 0 2272 :: .ptr 0 16384 ::
    .val (.v128 323002139300386343124531078118684750591#128) ::
    .val (.v128 5316993114016037027336470557871834112#128) :: e0
  let e2 := .val (.v128 (dup8x16 20159#16)) :: e1
  let e3 := .ptr 0 2352 :: e2
  let e4 := .val (.v128 (dup8x16 3329#16)) :: e3
  let e5 := .val (.int .w64 16#64) :: .ptr 0 24576 :: .ptr 0 19296 :: .val (.int .w64 2912#64) :: e4
  let e6 := .ptr 0 24080 :: e5
  let e7 := .val (.int .w64 55457#64) :: .val (.int .w32 55457#32) ::
    .val (.int .w64 1441#64) :: .val (.int .w32 1441#32) ::
    .val (.int .w64 16#64) :: .val (.int .w32 16#32) ::
    .ptr 0 24592 :: .val (.int .w64 16#64) ::
    .ptr 0 19312 :: .val (.int .w64 16#64) :: e6
  have h1 : stepMlKemOpsFast (fun _ => none) aMap opsA e0 [sb] = some (e1, [sb]) := rfl
  have h2 : stepMlKemOpsFast (fun _ => none) aMap [.load .w128 0] e1 [sb] = some (e2, [sb]) := by
    simp [stepMlKemOpsFast, stepMlKemOp, strictHead, symEnvGet, e1, e2, hL2272]
  have h3 : stepMlKemOpsFast (fun _ => none) aMap [.pure (.allocaAddr 0 2352) []] e2 [sb] = some (e3, [sb]) := rfl
  have h4 : stepMlKemOpsFast (fun _ => none) aMap [.load .w128 0] e3 [sb] = some (e4, [sb]) := by
    simp [stepMlKemOpsFast, stepMlKemOp, strictHead, symEnvGet, e3, e4, hL2352]
  have h5 : stepMlKemOpsFast (fun _ => none) aMap opsB e4 [sb] = some (e5, [sb]) := rfl
  have h56 : symEnvGet e5 56 = .ptr 0 24064 := by
    simpa [e5, e4, e3, e2, e1, e0, symEnvGet] using h44
  have h6 : stepMlKemOpsFast (fun _ => none) aMap [.pure (.bin .add .w64) [56, 0]] e5 [sb] = some (e6, [sb]) := by
    have h0 : symEnvGet e5 0 = .val (.int .w64 16#64) := rfl
    rw [stepMlKemOpsFast_eq]
    dsimp only [stepMlKemOps, stepMlKemOp, List.map]
    rw [h56, h0]; rfl
  have h7 : stepMlKemOpsFast (fun _ => none) aMap opsC e6 [sb] = some (e7, [sb]) := rfl
  refine ⟨e7, ?_, ?_⟩
  · change stepMlKemOpsFast (fun _ => none) aMap ((decaps768Blk 359).ops.drop 35) e0 [sb] = some (e7, [sb])
    simp only [hOpsEq, stepMlKemOpsFast_append, h1, h2, h3, h4, h5, h6, h7, Option.bind_some]
  · have h66 : symEnvGet e7 66 = .ptr 0 25856 := by
      simpa [e7, e6, e5, e4, e3, e2, e1, e0, symEnvGet] using h43
    simp only [List.map_cons, List.map_nil, h66]
    rfl

/-- Segment C (`b335..b358` + `b359 → b360`): runs InvNTT Stages 3–8 (`hwInvNttTailVecs`),
    copies the 512-byte output from `20832..21344` to `24064..24576` via `memcpy`, and enters `b360`. -/
private theorem step_b335_to_b360
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {p0 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hp0 : p0.size = 256)
    (hLen0 : stack0.length = 25792)
    (hP2 : (stack0.drop 20832).take 512 =
      poly16ToBytes (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 25792 →
      (stack1.drop 24064).take 512 = poly16ToBytes (neonInvNttMontgomery16 p0) →
      (∀ off len, off + len ≤ 25792 →
        (off + len ≤ 2272 ∨ (2384 ≤ off ∧ off + len ≤ 20832) ∨ (21344 ≤ off ∧ off + len ≤ 24064) ∨ 24576 ≤ off) →
        (stack1.drop off).take len = (stack0.drop off).take len) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 360
          [ .int .w64 (ab 0 + 24080#64), .int .w64 (ab 0 + 19312#64),
            .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 24592#64),
            .int .w64 16#64, .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
            .v128 5316993114016037027336470557871834112#128,
            .v128 323002139300386343124531078118684750591#128,
            .int .w64 1441#64, .int .w64 55457#64 ] []) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 335 [.int .w64 (ab 0 + 25856#64)] [] := by
  let p1 := (neonInvNttStage16 2 127 true p0).1
  let p2 := (neonInvNttStage16 4 63 false p1).1
  have hp1 : p1.size = 256 := neonInvNttStage16_size hp0 (by decide) (by decide)
  let s2 := Vec32.ofFn (PolyVec128 p2)
  let sb0 : SymBuf := { base := ab 0, len := 25792, chunk16 := some (stackChunk16 stack0), cache16 := invTailInitCache s2 }
  have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack0] := by
    refine symBufsMatch_cons (symBuf_matches_chunk16_cache hLen0 ?_) symBufsMatch_nil
    intro off v hLk
    have hSlot : ∀ k : Fin 32, (stack0.drop (20832 + 16 * k.val)).take 16 = AsmCore.leBytes128 (s2.get k) := by
      intro k
      have hSub : (stack0.drop (20832 + 16 * k.val)).take 16 =
          (((stack0.drop 20832).take 512).drop (16 * k.val)).take 16 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
      rw [hSub, hP2]
      have hSl := Decaps768Defs.vec32ToBytes_slice16 (PolyVec128 p2) k
      simpa [s2, Decaps768Defs.poly16ToBytes] using hSl
    have hLkPair : ∃ k : Fin 32, off = 20832 + 16 * k.val ∧ v = s2.get k := by
      have hMem := lookupNat_mem hLk
      have hEq : invTailInitCache s2 = (List.finRange 32).map (fun k => (20832 + 16 * k.val, s2.get k)) := rfl
      rw [hEq, List.mem_map] at hMem
      rcases hMem with ⟨k, _, hk⟩
      injection hk with h1 h2; exact ⟨k, h1.symm, h2.symm⟩
    rcases hLkPair with ⟨k, rfl, rfl⟩
    exact ⟨by omega, by omega, hSlot k⟩
  have hReach := invTail_step_b335_to_b359_raw envCtx.symAddr ab cfg.tlsBase (stackChunk16 stack0) s2
    [.init (ab 0) .full stack0] hM0
  have hPre : (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPre.trans (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768
    (bufReaches_keptAllocaPlan hReach) ?_ (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut))
  intro nb nvs nrs m59 ⟨sargs59, c59, senvPre, cPre, hOut, hM59, hStepPre,
      h47, h46, h45, h44, h43, h2272, h2352, hSlots8, hMiss8, hRange8⟩
  cases hOut
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 359 (by decide)]
  have hOp34 : (decaps768Blk 359).ops[34]? = some (.call 0 1 [47, 46, 45]) := rfl
  have hOps59 : (decaps768Blk 359).ops.map PromotedOp.orig =
      ((decaps768Blk 359).ops.take 34).map .orig ++
      (.orig (.call 0 1 [47, 46, 45]) :: (((decaps768Blk 359).ops.drop 35).map .orig ++ [])) := by
    rw [List.append_nil, ← List.map_cons, ← List.map_append]
    apply congrArg (List.map PromotedOp.orig)
    have hLen34 : 34 < (decaps768Blk 359).ops.length := by
      have hne : (decaps768Blk 359).ops[34]? ≠ none := by rw [hOp34]; decide
      exact Nat.lt_of_not_ge fun hge => hne (List.getElem?_eq_none hge)
    have hDrop : (decaps768Blk 359).ops.drop 34 =
        .call 0 1 [47, 46, 45] :: (decaps768Blk 359).ops.drop 35 := by
      rw [List.drop_eq_getElem_cons hLen34]
      have hEl : (decaps768Blk 359).ops[34]'hLen34 = .call 0 1 [47, 46, 45] := by
        have := (List.getElem?_eq_getElem hLen34).symm.trans hOp34; exact Option.some.inj this
      rw [hEl]
    rw [← hDrop, List.take_append_drop]
  have hTerm59 : (decaps768Blk 359).term = .br 360 [10, 8, 66, 6, 4, 15, 17, 21, 20, 2, 0] := rfl
  rw [hOps59, hTerm59, ← List.map_reverse]
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else 0#64
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases)
    (by intro i sb hi; cases i with | zero => simp at hi; subst hi; rfl | succ _ => simp at hi)
    (fun _ _ h => by cases h)
    (fun slot sv h => by cases slot with | zero => cases h; rfl | succ _ => cases h)
    ((stepMlKemOpsFast_eq _ _ _ _ _).trans hStepPre) hM59 ?_
  intro mPre hMPre
  rcases symBufsMatch_cons_elim hMPre with ⟨cPreCell, rNil, hmPre, hcPre, hrNil⟩
  have hrNilEq := symBufsMatch_nil_elim hrNil; subst hrNilEq; subst hmPre
  rcases hcPre with ⟨stPre, hEqPre, hLenPre, _, _, hC16Pre, _, hChPre⟩
  subst hEqPre
  dsimp only at hLenPre
  have hMPreCell : ({ base := ab 0, len := 25792, chunk16 := some (stackChunk16 stack0), cache16 := cPre } : SymBuf).Matches
      (.init (ab 0) .full stPre) :=
    ⟨stPre, rfl, hLenPre, by dsimp only; decide, (fun _ h => by cases h), hC16Pre, (fun _ _ h => by cases h), hChPre⟩
  have hInvVecs : (hwStage8Barrett (hwStage7 (hwStage6 (hwStage5 (hwStage4 (hwStage3 s2)))))).get =
      PolyVec128 (neonInvNttMontgomery16 p0) :=
    hwInvNttFull_polyVec128 hp0
      (fun c hc => polyVec128_invNttStage2 hp0 hc)
      (fun c hc => polyVec128_invNttStage4 hp1 hc)
  have hPolyPre : (stPre.drop 20832).take 512 = poly16ToBytes (neonInvNttMontgomery16 p0) := by
    have h1 := poly512_of_cache16 hMPreCell hSlots8
    rw [hInvVecs] at h1
    exact h1
  have hPreMemcpy : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stPre] ∗ F) ⊢
      (ptsTo (ab 0) .full stPre ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPreMemcpy.trans ?_
  have hCallArgs : envGetList (senvPre.map (SymVal.eval bases)) [47, 46, 45] =
      [.int .w64 (ab 0 + 24064#64), .int .w64 (ab 0 + 20832#64), .int .w64 512#64] := by
    simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal, h47, h46, h45, SymVal.eval, bases]
    rfl
  simp only [evalPromotedOps]
  rw [hCallArgs]
  refine arm64WpFuncM_memcpy_stack (dstOff := 24064) (srcOff := 20832) (len := 512)
    hMemcpy (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) ?_
  let stAfter := updateSlice stPre 24064 ((stPre.drop 20832).take 512)
  have hLenAfter : stAfter.length = 25792 := by
    rw [updateSlice_length (by simp [hLenPre]), hLenPre]
  have h2272After : (stAfter.drop 2272).take 16 = AsmCore.leBytes128 (dup8x16 20159#16) := by
    rw [updateSlice_slice_disjoint_left (by omega) (by decide)]
    exact (hC16Pre 2272 (dup8x16 20159#16) h2272).2.2
  have h2352After : (stAfter.drop 2352).take 16 = AsmCore.leBytes128 (dup8x16 3329#16) := by
    rw [updateSlice_slice_disjoint_left (by omega) (by decide)]
    exact (hC16Pre 2352 (dup8x16 3329#16) h2352).2.2
  let cPost : List (Nat × BitVec 128) := [(2272, dup8x16 20159#16), (2352, dup8x16 3329#16)]
  let sbPost : SymBuf := { base := ab 0, len := 25792, chunk16 := some (stackChunk16 stAfter), cache16 := cPost }
  have hMPost : SymBufsMatch [sbPost] [.init (ab 0) .full stAfter] := by
    refine symBufsMatch_cons (symBuf_matches_chunk16_cache hLenAfter ?_) symBufsMatch_nil
    intro off v hLk
    simp only [cPost, lookupNat] at hLk
    split at hLk
    · rename_i heq; cases hLk; have := Nat.eq_of_beq_eq_true heq; subst this
      exact ⟨by decide, by decide, h2272After⟩
    · split at hLk
      · rename_i heq; cases hLk; have := Nat.eq_of_beq_eq_true heq; subst this
        exact ⟨by decide, by decide, h2352After⟩
      · cases hLk
  have ⟨senvPost, hStepPost, hArgsPost⟩ := b359_post_ops_step (ab 0) (stackChunk16 stAfter) cPost senvPre
    h44 h43 rfl rfl
  have hToPost : (ptsTo (ab 0) .full stAfter ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stAfter] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hToPost.trans ?_
  have hConsEnv :
      [Val.int W.w64 (ab 0 + 24064#64)].reverse ++ senvPre.map (SymVal.eval bases) =
      (SymVal.ptr 0 24064 :: senvPre).map (SymVal.eval bases) := by
    simp [SymVal.eval, bases]
  rw [hConsEnv]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases)
    (by intro i sb hi; cases i with | zero => simp at hi; subst hi; rfl | succ _ => simp at hi)
    (fun _ _ h => by cases h)
    (fun slot sv h => by split at h <;> cases h; rename_i hs; have := beq_iff_eq.mp hs; subst this; rfl)
    hStepPost hMPost ?_
  intro mFin hMFin
  rcases symBufsMatch_cons_elim hMFin with ⟨cFin, rFin, hmFin, hcFin, hrFin⟩
  have hrFinEq := symBufsMatch_nil_elim hrFin; subst hrFinEq; subst hmFin
  rcases hcFin with ⟨stFin, hEqFin, hLenFin, _, _, hC16Fin, _, hChFin⟩
  subst hEqFin
  dsimp only at hLenFin
  have hStFinEqAfter : stFin = stAfter := by
    apply List.ext_getElem
    · rw [hLenFin, hLenAfter]
    · intro idx hIdx1 hIdx2
      have hIdx : idx < 25792 := by omega
      let k := idx / 16
      have hK16 : 16 * k + 16 ≤ 25792 := by dsimp only [k]; omega
      have hEq16 : (stFin.drop (16 * k)).take 16 = (stAfter.drop (16 * k)).take 16 := by
        by_cases h1 : 16 * k = 2272
        · rw [h1, (hC16Fin 2272 (dup8x16 20159#16) rfl).2.2, h2272After]; rfl
        · by_cases h2 : 16 * k = 2352
          · rw [h2, (hC16Fin 2352 (dup8x16 3329#16) rfl).2.2, h2352After]; rfl
          · have hMiss : lookupNat cPost (16 * k) = none := by
              simp only [cPost, lookupNat]
              have hb1 : Nat.beq 2272 (16 * k) = false := by cases hb : Nat.beq 2272 (16 * k) <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true hb).symm h1]
              have hb2 : Nat.beq 2352 (16 * k) = false := by cases hb : Nat.beq 2352 (16 * k) <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true hb).symm h2]
              rw [hb1, hb2]; rfl
            exact (hChFin (stackChunk16 stAfter) k rfl hMiss hK16).trans (stackChunk16_encode (by omega)).symm
      have hMod : idx % 16 < 16 := Nat.mod_lt _ (by decide)
      have hAt := congrArg (fun l => l[idx % 16]?) hEq16
      have hL1 : ((stFin.drop (16 * k)).take 16)[idx % 16]? = some (stFin[idx]'hIdx1) := by
        rw [List.getElem?_take_of_lt hMod, List.getElem?_drop,
          show 16 * k + idx % 16 = idx by dsimp only [k]; omega, List.getElem?_eq_getElem hIdx1]
      have hL2 : ((stAfter.drop (16 * k)).take 16)[idx % 16]? = some (stAfter[idx]'hIdx2) := by
        rw [List.getElem?_take_of_lt hMod, List.getElem?_drop,
          show 16 * k + idx % 16 = idx by dsimp only [k]; omega, List.getElem?_eq_getElem hIdx2]
      rw [hL1, hL2] at hAt; exact Option.some.inj hAt
  subst hStFinEqAfter
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  have hArgs360 : envGetList (senvPost.map (SymVal.eval bases)) [10, 8, 66, 6, 4, 15, 17, 21, 20, 2, 0] =
      [ .int .w64 (ab 0 + 24080#64), .int .w64 (ab 0 + 19312#64),
        .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 24592#64),
        .int .w64 16#64, .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
        .v128 5316993114016037027336470557871834112#128,
        .v128 323002139300386343124531078118684750591#128,
        .int .w64 1441#64, .int .w64 55457#64 ] := by
    have hMap : envGetList (senvPost.map (SymVal.eval bases)) [10, 8, 66, 6, 4, 15, 17, 21, 20, 2, 0] =
        ([10, 8, 66, 6, 4, 15, 17, 21, 20, 2, 0].map (symEnvGet senvPost)).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
    rw [hMap, hArgsPost]; rfl
  rw [hArgs360]
  have hBack : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stAfter] ∗ F) ⊢
      (ptsTo (ab 0) .full stAfter ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hBack.trans (hCont stAfter hLenAfter ?_ ?_)
  · have hP := updateSlice_slice_eq (bs := stPre) (patch := (stPre.drop 20832).take 512) (off := 24064) (n := 512)
      (by simp [hLenPre]) (by omega)
    rw [hP, hPolyPre]
  · intro off len hBnd hDisj
    have hPresPre : (stPre.drop off).take len = (stack0.drop off).take len := by
      refine stack_slice_preserved_of_chunk16 hLen0 hMPreCell hBnd ?_
      intro k hkLo hkHi
      refine hMiss8 (16 * k) fun p hp => ?_
      have hr := hRange8 p hp
      omega
    rcases hDisj with h1 | h2 | h3 | h4
    · rw [updateSlice_slice_disjoint_left (by omega) (by omega), hPresPre]
    · rw [updateSlice_slice_disjoint_left (by omega) (by omega), hPresPre]
    · rw [updateSlice_slice_disjoint_left (by omega) (by omega), hPresPre]
    · rw [updateSlice_slice_disjoint_right (by simp [hLenPre]) (by simp [hLenPre]; omega), hPresPre]

/-! ### Section 7: Segment B2 (`b323..b330 → b331`, Dot Product `tHat · rHat`) -/

private theorem zetas_w16_cond_false {k : Nat} (hk : k < 128) :
    (BitVec.truncate 32 ((word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).zeroExtend 64) - 32768#32 == 0#32) = false := by
  have hne := Decaps768Defs.zetasAtom_u16_zext32_ne_0x8000 hk
  cases h : (BitVec.truncate 32 ((word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).zeroExtend 64) - 32768#32 == 0#32) with
  | false => rfl
  | true =>
    exfalso
    have hSub : BitVec.truncate 32 ((word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).zeroExtend 64) - 32768#32 = 0#32 :=
      beq_iff_eq.mp h
    have hEq : (word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).zeroExtend 32 = 32768#32 := by
      have hNat := congrArg BitVec.toNat hSub
      have hw := (word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).isLt
      simp only [BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] at hNat
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    exact absurd (beq_iff_eq.mpr hEq) (by rw [hne]; decide)

private theorem zetas_word16_eq_zetaTableAt_all :
    ((List.range 128).all fun k =>
      zetasTimesMontgomeryR.getD k 0#16 == zetaTableAt k) = true := by
  decide

private theorem zetasAtom_word16_eq_zetaTableAt {k : Nat} (hk : k < 128) :
    word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k) = zetaTableAt k := by
  rw [Decaps768Defs.zetasAtom_word16_eq hk]
  have h := List.all_eq_true.mp zetas_word16_eq_zetaTableAt_all k (List.mem_range.mpr hk)
  exact beq_iff_eq.mp h

private theorem bv16_zext64_trunc32_zext128 (z : BitVec 16) :
    ((z.zeroExtend 64).truncate 32).zeroExtend 128 = (z.zeroExtend 32).zeroExtend 128 := by
  have hz := z.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

private theorem bv16_zext64_trunc16 (z : BitVec 16) :
    (z.zeroExtend 64).truncate 16 = z := by
  have hz := z.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

private theorem bv16_neg32_trunc16 (z : BitVec 16) :
    ((0#32 - (z.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16 = -z := by
  apply BitVec.eq_of_toNat_eq
  have hz : z.toNat < 2 ^ 16 := z.isLt
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

private def b328OutPair (lhs0 lhs1 rhs0 rhs1 : BitVec 128)
    (z0w z1w z2w z3w c62209 c3329 : BitVec 64) : BitVec 128 × BitVec 128 :=
  let v17 := dup8x16 (c62209.truncate 16)
  let v18 := dup8x16 (c3329.truncate 16)
  let nz1 := (0#32 - z1w.truncate 32).zeroExtend 64
  let nz0 := (0#32 - z0w.truncate 32).zeroExtend 64
  let nz2 := (0#32 - z2w.truncate 32).zeroExtend 64
  let nz3 := (0#32 - z3w.truncate 32).zeroExtend 64
  let v20 := simdIns16 (simdIns16 (simdIns16 ((z0w.truncate 32).zeroExtend 128) 1 (z2w.truncate 16))
    2 (nz0.truncate 16)) 3 (nz2.truncate 16)
  let v21 := simdIns16 (simdIns16 (simdIns16 ((z1w.truncate 32).zeroExtend 128) 1 (z3w.truncate 16))
    2 (nz1.truncate 16)) 3 (nz3.truncate 16)
  let v6 := simdTrn2_8h lhs0 lhs1
  let v2 := simdTrn1_8h lhs0 lhs1
  let v7 := simdTrn2_8h rhs0 rhs1
  let v4 := simdTrn1_8h rhs0 rhs1
  let v16a := simdMul8h v6 v7
  let v19a := simdSqdmulh8h v6 v7
  let v3a := simdSmull4s false v4 v6
  let v6a := simdSmull4s true v4 v6
  let v16b := simdMul8h v16a v17
  let v19b := simdSshr8h v19a 1
  let v3b := simdSmlal4s false v3a v7 v2
  let v6b := simdSmlal4s true v6a v7 v2
  let v16c := simdSub8h v19b (simdSshr8h (simdSqdmulh8h v16b v18) 1)
  let v5a := simdExt16b v16c v16c 8
  let v16d := simdSmlal4s false (simdSmull4s false v16c v20) v4 v2
  let v5b := simdSmlal4s true (simdSmull4s false v5a v21) v4 v2
  let oddLo := simdTrn1_8h v3b v6b
  let oddHi := simdTrn2_8h v3b v6b
  let evLo := simdTrn1_8h v16d v5b
  let evHi := simdTrn2_8h v16d v5b
  let oddRed := simdSub8h oddHi (simdSshr8h (simdSqdmulh8h (simdMul8h oddLo v17) v18) 1)
  let evRed := simdSub8h evHi (simdSshr8h (simdSqdmulh8h (simdMul8h evLo v17) v18) 1)
  unshufflePair evRed oddRed

private theorem b328OutPair_eq_nttMulChunkVecs (lhs0 lhs1 rhs0 rhs1 : BitVec 128)
    (z0 z1 z2 z3 : BitVec 16) :
    b328OutPair lhs0 lhs1 rhs0 rhs1
      (z0.zeroExtend 64) (z1.zeroExtend 64) (z2.zeroExtend 64) (z3.zeroExtend 64)
      62209#64 3329#64 =
    nttMulChunkVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 := by
  simp only [b328OutPair, nttMulChunkVecs, bv16_zext64_trunc32_zext128, bv16_zext64_trunc16,
    bv16_neg32_trunc16]
  rfl

private theorem stepMlKemOpsFast_of_chunked {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {opsFlat ops : List Op}
    {senvFlat senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    (hOps : opsFlat = ops) (hEnv : senvFlat = senv)
    (hStep : stepMlKemOps symMap allocaMap opsFlat senvFlat sbufs = some (senv', sbufs')) :
    stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs') := by
  rw [stepMlKemOpsFast_eq, ← hOps, ← hEnv]; exact hStep

section MultiBufMetaStepper
open Lean (Expr MetaM mkAppN mkApp mkConst mkNatLit)

private meta partial def normSymBufList (e : Expr) : MetaM Expr := do
  let e := (← Lean.Meta.whnf e).consumeMData
  if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    let hd ← normSymBufExpr args[1]!
    let tl ← normSymBufList args[2]!
    return mkAppN (mkConst ``List.cons [0]) #[mkConst ``SymBuf, hd, tl]
  else return e

private meta def proveStepOpsMulti (symMap allocaMap opsExpr senv0 sbufs0 : Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  let chunks ← splitOpsByStore opsExpr
  let somePair (senv sbufs : Expr) : Expr :=
    let prodTy := mkAppN (mkConst ``Prod [0, 0]) #[
      mkApp (mkConst ``List [0]) (mkConst ``SymVal),
      mkApp (mkConst ``List [0]) (mkConst ``SymBuf)]
    let pair := mkAppN (mkConst ``Prod.mk [0, 0]) #[
      mkApp (mkConst ``List [0]) (mkConst ``SymVal),
      mkApp (mkConst ``List [0]) (mkConst ``SymBuf),
      senv, sbufs]
    mkAppN (mkConst ``Option.some [0]) #[prodTy, pair]
  let mut senvCur := senv0
  let mut sbufsCur := sbufs0
  let mut opsAcc : Option Expr := none
  let mut prfAcc : Option Expr := none
  for (cOps, pushes, hasStore) in chunks do
    let callE := mkAppN (mkConst ``stepMlKemOps) #[symMap, allocaMap, cOps, senvCur, sbufsCur]
    let resW := (← Lean.Meta.whnf callE).consumeMData
    if !resW.isAppOfArity ``Option.some 2 then
      throwError "proveStepOpsMulti: expected Option.some, got {resW}"
    let pairW := (← Lean.Meta.whnf (resW.getAppArgs[1]!)).consumeMData
    if !pairW.isAppOfArity ``Prod.mk 4 then
      throwError "proveStepOpsMulti: expected Prod.mk, got {pairW}"
    let pairArgs := pairW.getAppArgs
    let senvNext ← normSymValList (some pushes) pairArgs[2]!
    let sbufsNext ← if hasStore then normSymBufList pairArgs[3]! else pure sbufsCur
    let cPrf ← Lean.Meta.mkEqRefl (somePair senvNext sbufsNext)
    match opsAcc, prfAcc with
    | none, none =>
      opsAcc := some cOps
      prfAcc := some cPrf
    | some prevOps, some prevPrf =>
      let combPrf := mkAppN (mkConst ``stepMlKemOps_append_some) #[
        symMap, allocaMap, prevOps, cOps, senv0, senvCur, senvNext,
        sbufs0, sbufsCur, sbufsNext, prevPrf, cPrf]
      opsAcc := some (← Lean.Meta.mkAppM ``HAppend.hAppend #[prevOps, cOps])
      prfAcc := some combPrf
    | _, _ => unreachable!
    senvCur := senvNext
    sbufsCur := sbufsNext
  return (opsAcc.get!, senvCur, sbufsCur, prfAcc.get!)

private meta def tacStepMlKemOpsFast : Lean.Elab.Tactic.TacticM Unit := do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  mvarId.withContext do
    let target := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
    if !target.isAppOfArity ``Eq 3 then
      throwError "tacStepMlKemOpsFast: expected Eq, got {target}"
    let lhs := (target.getAppArgs[1]!).consumeMData
    if !lhs.isAppOfArity ``stepMlKemOpsFast 5 then
      throwError "tacStepMlKemOpsFast: expected stepMlKemOpsFast, got {lhs}"
    let lArgs := lhs.getAppArgs
    let symMap := lArgs[0]!
    let allocaMap := lArgs[1]!
    let opsExpr := lArgs[2]!
    let senvOrig := lArgs[3]!
    let sbufsOrig := lArgs[4]!
    let senv0 ← normSymValList none senvOrig
    let sbufs0 ← normSymBufList sbufsOrig
    let (opsFlat, senv', sbufs', hStep) ← proveStepOpsMulti symMap allocaMap opsExpr senv0 sbufs0
    let hOps ← Lean.Meta.mkEqRefl opsExpr
    let hEnv ← Lean.Meta.mkEqRefl senv0
    let prf := mkAppN (mkConst ``stepMlKemOpsFast_of_chunked) #[
      symMap, allocaMap, opsFlat, opsExpr, senv0, senvOrig, senv', sbufs0, sbufs',
      hOps, hEnv, hStep]
    let ok ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) target
    if !ok then
      throwError "tacStepMlKemOpsFast: result type mismatch:\n{← Lean.Meta.inferType prf}\nvs\n{target}"
    mvarId.assign prf

end MultiBufMetaStepper

private theorem b328_ops_step (bT bR bOut off z0w z1w z2w z3w c62209 c3329 : BitVec 64)
    (lhs0 lhs1 rhs0 rhs1 o0 o1 : BitVec 128) (tail : List SymVal)
    (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r28 r30 : SymVal) :
    let sbT : SymBuf := { base := bT, len := 32, cache16 := [(0, lhs0), (16, lhs1)] }
    let sbR : SymBuf := { base := bR, len := 32, cache16 := [(0, rhs0), (16, rhs1)] }
    let sbOut : SymBuf := { base := bOut, len := 32, cache16 := [(0, o0), (16, o1)] }
    let senv2 : List SymVal :=
      [ .ptr 1 0, .ptr 0 0,
        .val (.int .w64 z3w), .val (.int .w64 z2w), .val (.int .w64 z0w), r30,
        .val (.int .w64 off), r28, .val (.int .w64 c3329),
        r26, r25, r24, r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13,
        .val (.int .w64 c62209), r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1,
        .val (.int .w64 z1w) ] ++ tail
    let out := b328OutPair lhs0 lhs1 rhs0 rhs1 z0w z1w z2w z3w c62209 c3329
    let sbOut' : SymBuf := { base := bOut, len := 32, cache16 := [(16, out.2), (0, out.1)] }
    ∃ senvA,
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        (((decaps768Blk 328).ops.drop 2).take 44) senv2 [sbT, sbR, sbOut] =
        some (senvA, [sbT, sbR, sbOut]) ∧
      symEnvGet senvA 51 = r28 ∧
      symEnvGet senvA 50 = .val (.int .w64 off) ∧
      ∃ senvB,
        stepMlKemOpsFast (fun _ => none) (fun _ => none)
          ((decaps768Blk 328).ops.drop 47) (.ptr 2 0 :: senvA) [sbT, sbR, sbOut] =
          some (senvB, [sbT, sbR, sbOut']) ∧
        symEnvGet senvB 0 = .val (.bool (!(off + 32#64 - 512#64 == 0#64))) ∧
        [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
         107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 40, 92].map (symEnvGet senvB) =
          [ r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, .val (.int .w64 c62209),
            r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26,
            .val (.int .w64 c3329), r28, .val (.int .w64 (off + 32#64)), r30 ] ∧
        [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
         107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94].map (symEnvGet senvB) =
          [ r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, .val (.int .w64 c62209),
            r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26,
            .val (.int .w64 c3329), r28 ] := by
  dsimp only
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · run_tac tacStepMlKemOpsFast
  · rfl
  · rfl
  · apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_⟩
    · run_tac tacStepMlKemOpsFast
    · rfl
    · rfl
    · rfl

private def dotOuterArgs (j : Nat) (zPtr134 ab0 : BitVec 64) (acc : Poly16) : List Val :=
  let v (k : Fin 32) : Val := .v128 (PolyVec128 acc k)
  [ .int .w64 (BitVec.ofNat 64 j), .int .w64 zPtr134,
    .int .w64 (ab0 + BitVec.ofNat 64 (11984 + 512 * j)), .int .w64 (ab0 + 25856#64),
    .v128 0#128, v ⟨31, by decide⟩,
    .int .w64 (ab0 + BitVec.ofNat 64 (5808 + 512 * j)),
    v ⟨24, by decide⟩, v ⟨25, by decide⟩, v ⟨26, by decide⟩, v ⟨27, by decide⟩,
    .int .w64 62209#64, v ⟨23, by decide⟩,
    v ⟨28, by decide⟩, v ⟨29, by decide⟩,
    v ⟨13, by decide⟩, v ⟨14, by decide⟩,
    v ⟨17, by decide⟩, v ⟨18, by decide⟩, v ⟨19, by decide⟩, v ⟨20, by decide⟩,
    v ⟨15, by decide⟩, v ⟨16, by decide⟩,
    v ⟨21, by decide⟩, v ⟨22, by decide⟩, v ⟨30, by decide⟩,
    .int .w64 3329#64, .int .w64 (ab0 + 22528#64) ]

private def dotInnerHead (j : Nat) (zPtr134 ab0 : BitVec 64) (acc : Poly16) : List Val :=
  let v (k : Fin 32) : Val := .v128 (PolyVec128 acc k)
  [ .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 zPtr134,
    .int .w64 (ab0 + BitVec.ofNat 64 (11984 + 512 * j)), .int .w64 (ab0 + 25856#64),
    .v128 0#128, v ⟨31, by decide⟩,
    .int .w64 (ab0 + BitVec.ofNat 64 (5808 + 512 * j)),
    v ⟨24, by decide⟩, v ⟨25, by decide⟩, v ⟨26, by decide⟩, v ⟨27, by decide⟩,
    .int .w64 62209#64, v ⟨23, by decide⟩,
    v ⟨28, by decide⟩, v ⟨29, by decide⟩,
    v ⟨13, by decide⟩, v ⟨14, by decide⟩,
    v ⟨17, by decide⟩, v ⟨18, by decide⟩, v ⟨19, by decide⟩, v ⟨20, by decide⟩,
    v ⟨15, by decide⟩, v ⟨16, by decide⟩,
    v ⟨21, by decide⟩, v ⟨22, by decide⟩, v ⟨30, by decide⟩,
    .int .w64 3329#64, .int .w64 (ab0 + 22528#64) ]

private theorem evalBlock_324 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Val)
    (off zPtr : BitVec 64) :
    evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 (keptAllocaPlan 25792)) symAddr ab tls 324
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
       p20, p21, p22, p23, p24, p25, p26, p27, .int .w64 off, .int .w64 zPtr] [] =
    FuncM.load .w16 (zPtr + 18446744073709551610#64) (fun v =>
      let z := (Val.asInt .w16 v).zeroExtend 64
      if (z.truncate 32 - 32768#32 == 0#32) = true then FuncM.ret (.jump 364 [] [])
      else FuncM.ret (.jump 325
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
         p20, p21, p22, p23, p24, p25, p26, p27, .int .w64 off, .int .w64 zPtr, .int .w64 z] [])) := by
  rw [evalPromotedBlockStep_decaps768 symAddr ab tls 324 (by decide)]
  rfl

private theorem evalBlock_325 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Val)
    (off zPtr : BitVec 64) (z0v : Val) :
    evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 (keptAllocaPlan 25792)) symAddr ab tls 325
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
       p20, p21, p22, p23, p24, p25, p26, p27, .int .w64 off, .int .w64 zPtr, z0v] [] =
    FuncM.load .w16 (zPtr + 18446744073709551614#64) (fun v =>
      let z := (Val.asInt .w16 v).zeroExtend 64
      if (z.truncate 32 - 32768#32 == 0#32) = true then FuncM.ret (.jump 365 [] [])
      else FuncM.ret (.jump 326
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
         p20, p21, p22, p23, p24, p25, p26, p27, .int .w64 off, .int .w64 zPtr, z0v, .int .w64 z] [])) := by
  rw [evalPromotedBlockStep_decaps768 symAddr ab tls 325 (by decide)]
  rfl

private theorem evalBlock_326 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Val)
    (off zPtr : BitVec 64) (z0v z2v : Val) :
    evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 (keptAllocaPlan 25792)) symAddr ab tls 326
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
       p20, p21, p22, p23, p24, p25, p26, p27, .int .w64 off, .int .w64 zPtr, z0v, z2v] [] =
    FuncM.load .w16 (zPtr + 18446744073709551612#64) (fun v =>
      let z := (Val.asInt .w16 v).zeroExtend 64
      if (z.truncate 32 - 32768#32 == 0#32) = true then FuncM.ret (.jump 366 [] [])
      else FuncM.ret (.jump 327
        [.int .w64 z, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
         p20, p21, p22, p23, p24, p25, p26, p27, .int .w64 off, .int .w64 zPtr, z0v, z2v] [])) := by
  rw [evalPromotedBlockStep_decaps768 symAddr ab tls 326 (by decide)]
  rfl

private theorem evalBlock_327 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (z1v p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Val)
    (off zPtr : BitVec 64) (z0v z2v : Val) :
    evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 (keptAllocaPlan 25792)) symAddr ab tls 327
      [z1v, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
       p20, p21, p22, p23, p24, p25, p26, p27, .int .w64 off, .int .w64 zPtr, z0v, z2v] [] =
    FuncM.load .w16 zPtr (fun v =>
      let z := (Val.asInt .w16 v).zeroExtend 64
      if (z.truncate 32 - 32768#32 == 0#32) = true then FuncM.ret (.jump 367 [] [])
      else FuncM.ret (.jump 328
        [z1v, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
         p20, p21, p22, p23, p24, p25, p26, p27, .int .w64 off, .int .w64 (zPtr + 8#64), z0v, z2v, .int .w64 z] [])) := by
  rw [evalPromotedBlockStep_decaps768 symAddr ab tls 327 (by decide)]
  rfl

private theorem b328_ops_split :
    (decaps768Blk 328).ops.map PromotedOp.orig =
      .orig (.pure (.bin .add .w64) [26, 4]) :: .orig (.pure (.bin .add .w64) [31, 5]) ::
      ((((decaps768Blk 328).ops.drop 2).take 44).map .orig ++
        (.orig (.pure (.bin .add .w64) [51, 50]) :: (((decaps768Blk 328).ops.drop 47).map .orig ++ []))) := by
  have h0 : (decaps768Blk 328).ops.take 2 =
      [.pure (.bin .add .w64) [26, 4], .pure (.bin .add .w64) [31, 5]] := rfl
  have h1 : ((decaps768Blk 328).ops.drop 46).take 1 =
      [.pure (.bin .add .w64) [51, 50]] := rfl
  have hEq : (decaps768Blk 328).ops =
      (decaps768Blk 328).ops.take 2 ++
      (((decaps768Blk 328).ops.drop 2).take 44 ++
        (((decaps768Blk 328).ops.drop 46).take 1 ++ (decaps768Blk 328).ops.drop 47)) := by
    let xs := (decaps768Blk 328).ops
    calc xs = xs.take 2 ++ xs.drop 2 := (List.take_append_drop 2 xs).symm
      _ = xs.take 2 ++ ((xs.drop 2).take 44 ++ (xs.drop 2).drop 44) := by
          rw [List.take_append_drop 44 (xs.drop 2)]
      _ = xs.take 2 ++ ((xs.drop 2).take 44 ++ xs.drop 46) := by rw [List.drop_drop]
      _ = xs.take 2 ++ ((xs.drop 2).take 44 ++ ((xs.drop 46).take 1 ++ (xs.drop 46).drop 1)) := by
          rw [List.take_append_drop 1 (xs.drop 46)]
      _ = xs.take 2 ++ ((xs.drop 2).take 44 ++ ((xs.drop 46).take 1 ++ xs.drop 47)) := by
          rw [List.drop_drop]
  conv_lhs => rw [hEq]
  rw [h0, h1]
  simp only [List.map_append, List.map_cons, List.cons_append, List.nil_append, List.append_nil]

private theorem b328_term_eq :
    (decaps768Blk 328).term =
      .condBr 0 324 [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
        107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 40, 92]
        329 [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
        107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94] := rfl

private theorem b328_eval_head (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (z1v p0 p1 p3 p4 p5 : Val) (tAddr0 : BitVec 64)
    (p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Val)
    (rAddr0 off zPtrNext : BitVec 64) (z0v z2v z3v : Val) :
    evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 (keptAllocaPlan 25792)) symAddr ab tls 328
      [z1v, p0, p1, .int .w64 rAddr0, p3, p4, p5, .int .w64 tAddr0,
       p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27,
       .int .w64 off, .int .w64 zPtrNext, z0v, z2v, z3v] [] =
    evalPromotedOps symAddr ab tls
      ((((decaps768Blk 328).ops.drop 2).take 44).map .orig ++
        (.orig (.pure (.bin .add .w64) [51, 50]) :: (((decaps768Blk 328).ops.drop 47).map .orig ++ [])))
      [.int .w64 (rAddr0 + off), .int .w64 (tAddr0 + off),
       z3v, z2v, z0v, .int .w64 zPtrNext, .int .w64 off,
       p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7,
       .int .w64 tAddr0, p5, p4, p3, .int .w64 rAddr0, p1, p0, z1v] []
      (fun env' regs' => evalPromotedTerm
        (.condBr 0 324 [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
          107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 40, 92]
          329 [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
          107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94]) env' regs') := by
  rw [evalPromotedBlockStep_decaps768 symAddr ab tls 328 (by decide), b328_ops_split, b328_term_eq]
  rfl

private theorem b324_to_b329_one_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {tJ rJ acc : Poly16} {stack : List (BitVec 8)} {F : SepProp}
    {j c : Nat} (hj : j < 3) (hc : c < 16)
    (hLen : stack.length = 25792)
    (hTC : (stack.drop (5808 + 512 * j + 32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 tJ ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 tJ ⟨2 * c + 1, by omega⟩))
    (hRC : (stack.drop (11984 + 512 * j + 32 * c)).take 32 =
      AsmCore.leBytes128 (PolyVec128 rJ ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 rJ ⟨2 * c + 1, by omega⟩))
    (hCont :
      let prod := neonPolyNttMul16 tJ rJ
      let patch := AsmCore.leBytes128 (PolyVec128 prod ⟨2 * c, by omega⟩) ++
                   AsmCore.leBytes128 (PolyVec128 prod ⟨2 * c + 1, by omega⟩)
      let stack' := updateSlice stack (22528 + 32 * c) patch
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        if c + 1 < 16 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 324
            (dotInnerHead j (zetasPtr + 134#64) (ab 0) acc ++
              [.int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
               .int .w64 (zetasPtr + 134#64 + BitVec.ofNat 64 (8 * (c + 1)))]) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 329 (dotInnerHead j (zetasPtr + 134#64) (ab 0) acc) []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 324
        (dotInnerHead j (zetasPtr + 134#64) (ab 0) acc ++
          [.int .w64 (BitVec.ofNat 64 (32 * c)),
           .int .w64 (zetasPtr + 134#64 + BitVec.ofNat 64 (8 * c))]) [] := by
  dsimp only at hCont
  let zPtr := zetasPtr + 134#64 + BitVec.ofNat 64 (8 * c)
  let off := BitVec.ofNat 64 (32 * c)
  let z0 := word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * (64 + 4 * c))
  let z1 := word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * (64 + 4 * c + 1))
  let z2 := word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * (64 + 4 * c + 2))
  let z3 := word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * (64 + 4 * c + 3))
  have hZ0Addr : zPtr + 18446744073709551610#64 = zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c)) := by
    dsimp only [zPtr]
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * c)), ← BitVec.add_assoc 134#64]
    rw [show (134#64 + 18446744073709551610#64 : BitVec 64) = 128#64 from rfl, ← BitVec.ofNat_add]
    exact congrArg (fun n => zetasPtr + BitVec.ofNat 64 n) (by omega)
  have hZ2Addr : zPtr + 18446744073709551614#64 = zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 2)) := by
    dsimp only [zPtr]
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * c)), ← BitVec.add_assoc 134#64]
    rw [show (134#64 + 18446744073709551614#64 : BitVec 64) = 132#64 from rfl, ← BitVec.ofNat_add]
    exact congrArg (fun n => zetasPtr + BitVec.ofNat 64 n) (by omega)
  have hZ1Addr : zPtr + 18446744073709551612#64 = zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 1)) := by
    dsimp only [zPtr]
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * c)), ← BitVec.add_assoc 134#64]
    rw [show (134#64 + 18446744073709551612#64 : BitVec 64) = 130#64 from rfl, ← BitVec.ofNat_add]
    exact congrArg (fun n => zetasPtr + BitVec.ofNat 64 n) (by omega)
  have hZ3Addr : zPtr = zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 3)) := by
    dsimp only [zPtr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n => zetasPtr + BitVec.ofNat 64 n) (by omega)
  -- Helper: step each of b324..b327 (12 ops, 1 w16 load from zetasAtom)
  have hLoadZ (k : Nat) (hk : k < 128) (addr : BitVec 64) (hAddr : addr = zetasPtr + BitVec.ofNat 64 (2 * k))
      {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp} {kf : Val → FuncM α}
      (hK : (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (kf (.int .w16 (word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k))))) :
      (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (.load .w16 addr kf) := by
    have hZSplit := ptsTo_split_window_dq zetasPtr dqZ Decaps768Defs.zetasAtom.bytes (2 * k) 2
      (by rw [zetasAtom_len]; omega) (by rw [zetasAtom_len]; omega)
    have hZLen2 : ((Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2).length = (MemW.w16).bytes := by
      simp [zetasAtom_len, MemW.bytes]; omega
    rw [hAddr]
    refine (by rw [hZSplit]; sep_perm :
      (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      (ptsTo (zetasPtr + BitVec.ofNat 64 (2 * k)) dqZ ((Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2) ∗
       (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ (Decaps768Defs.zetasAtom.bytes.take (2 * k)) ∗
        ptsTo (zetasPtr + BitVec.ofNat 64 (2 * k + 2)) dqZ (Decaps768Defs.zetasAtom.bytes.drop (2 * k + 2)) ∗ F))).trans ?_
    refine wpFuncM_load_ptsTo arm64V4Arch envCtx cfg (fun o _ => onExit o) (w := .w16)
      (a := zetasPtr + BitVec.ofNat 64 (2 * k)) (dq := dqZ)
      (bs := (Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2) hZLen2 ?_
    rw [zetas_decodeLE_w16 hk]
    change ((ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ (Decaps768Defs.zetasAtom.bytes.take (2 * k)) ∗
      ptsTo (zetasPtr + BitVec.ofNat 64 (2 * k + 2)) dqZ (Decaps768Defs.zetasAtom.bytes.drop (2 * k + 2)) ∗ F) ∗
      ptsTo (zetasPtr + BitVec.ofNat 64 (2 * k)) dqZ ((Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2)) ⊢ _
    exact (by rw [hZSplit]; sep_perm : _ ⊢
      (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F)).trans hK
  -- b324 → b325 → b326 → b327 → b328 (4 tiny rfl-backed block lemmas!)
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  dsimp only [dotInnerHead, List.cons_append, List.nil_append]
  rw [evalBlock_324]
  refine hLoadZ (64 + 4 * c) (by omega) _ hZ0Addr ?_
  simp only [Val.asInt, ↓reduceDIte]
  rw [zetas_w16_cond_false (k := 64 + 4 * c) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
  -- b325 → b326
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalBlock_325]
  refine hLoadZ (64 + 4 * c + 2) (by omega) _ hZ2Addr ?_
  simp only [Val.asInt, ↓reduceDIte]
  rw [zetas_w16_cond_false (k := 64 + 4 * c + 2) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
  -- b326 → b327
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalBlock_326]
  refine hLoadZ (64 + 4 * c + 1) (by omega) _ hZ1Addr ?_
  simp only [Val.asInt, ↓reduceDIte]
  rw [zetas_w16_cond_false (k := 64 + 4 * c + 1) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
  -- b327 → b328
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalBlock_327]
  refine hLoadZ (64 + 4 * c + 3) (by omega) _ hZ3Addr ?_
  simp only [Val.asInt, ↓reduceDIte]
  rw [zetas_w16_cond_false (k := 64 + 4 * c + 3) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
  -- b328 → b324 / b329
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [b328_eval_head]
  -- Split stack into 3 disjoint 32-byte windows: tJ[c], rJ[c], prod[c]
  let oT := 5808 + 512 * j + 32 * c
  let oR := 11984 + 512 * j + 32 * c
  let oOut := 22528 + 32 * c
  let tAddr := ab 0 + BitVec.ofNat 64 oT
  let rAddr := ab 0 + BitVec.ofNat 64 oR
  let outAddr := ab 0 + BitVec.ofNat 64 oOut
  have hTAddr : ab 0 + BitVec.ofNat 64 (5808 + 512 * j) + off = tAddr := by
    dsimp only [tAddr, oT, off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hRAddr : ab 0 + BitVec.ofNat 64 (11984 + 512 * j) + off = rAddr := by
    dsimp only [rAddr, oR, off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hOutAddr : ab 0 + 22528#64 + off = outAddr := by
    dsimp only [outAddr, oOut, off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hTAddr, hRAddr]
  have hSplitOut := ptsTo_split_window (ab 0) stack oOut 32 (by omega) (by omega)
  have hTakeLen : (stack.take oOut).length = oOut := by simp [hLen]; omega
  have hSplitTR := ptsTo_split_disjoint2 (ab 0) (stack.take oOut) oT 32 oR 32
    (by dsimp only [oT, oR]; omega) (by rw [hTakeLen]; dsimp only [oR, oOut]; omega) (by rw [hTakeLen]; omega)
  have hTDrop : ((stack.take oOut).drop oT).take 32 = (stack.drop oT).take 32 := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by dsimp only [oT, oOut]; omega)]
  have hRDrop : ((stack.take oOut).drop oR).take 32 = (stack.drop oR).take 32 := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by dsimp only [oR, oOut]; omega)]
  rw [hTDrop, hTC, hRDrop, hRC] at hSplitTR
  let bsOut := (stack.drop oOut).take 32
  have hBsOutLen : bsOut.length = 32 := by simp [bsOut, hLen]; omega
  let o0 := word128OfBytesLE bsOut 0
  let o1 := word128OfBytesLE bsOut 16
  have hBsOutEq : bsOut = AsmCore.leBytes128 o0 ++ AsmCore.leBytes128 o1 := by
    have h1 : bsOut = bsOut.take 16 ++ bsOut.drop 16 := (List.take_append_drop 16 bsOut).symm
    have h0e : bsOut.take 16 = AsmCore.leBytes128 o0 := by
      have := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bsOut) (off := 0) (by omega)
      simpa [o0] using this.symm
    have h16e : bsOut.drop 16 = AsmCore.leBytes128 o1 := by
      have := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bsOut) (off := 16) (by omega)
      have hTake16 : (bsOut.drop 16).take 16 = bsOut.drop 16 := List.take_of_length_le (by simp [hBsOutLen])
      rw [hTake16] at this; exact this.symm
    rw [h1, h0e, h16e]
  let restStack : SepProp :=
    ptsTo (ab 0) .full ((stack.take oOut).take oT) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (oT + 32)) .full (((stack.take oOut).drop (oT + 32)).take (oR - (oT + 32))) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (oR + 32)) .full ((stack.take oOut).drop (oR + 32)) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (oOut + 32)) .full (stack.drop (oOut + 32))
  let F' : SepProp := restStack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F
  let m0 : BufMem :=
    [ .init tAddr .full (AsmCore.leBytes128 (PolyVec128 tJ ⟨2 * c, by omega⟩) ++ AsmCore.leBytes128 (PolyVec128 tJ ⟨2 * c + 1, by omega⟩)),
      .init rAddr .full (AsmCore.leBytes128 (PolyVec128 rJ ⟨2 * c, by omega⟩) ++ AsmCore.leBytes128 (PolyVec128 rJ ⟨2 * c + 1, by omega⟩)),
      .init outAddr .full (AsmCore.leBytes128 o0 ++ AsmCore.leBytes128 o1) ]
  have hPreBuf :
      (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic m0 ∗ F') := by
    simp only [m0, F', restStack, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    rw [hSplitOut, hSplitTR]
    rw [show (stack.drop oOut).take 32 = AsmCore.leBytes128 o0 ++ AsmCore.leBytes128 o1 from hBsOutEq]
    sep_perm
  refine hPreBuf.trans ?_
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => tAddr | 1 => rAddr | 2 => outAddr | _ => 0#64
  let sbT : SymBuf := { base := tAddr, len := 32, cache16 := [(0, PolyVec128 tJ ⟨2 * c, by omega⟩), (16, PolyVec128 tJ ⟨2 * c + 1, by omega⟩)] }
  let sbR : SymBuf := { base := rAddr, len := 32, cache16 := [(0, PolyVec128 rJ ⟨2 * c, by omega⟩), (16, PolyVec128 rJ ⟨2 * c + 1, by omega⟩)] }
  let sbOut : SymBuf := { base := outAddr, len := 32, cache16 := [(0, o0), (16, o1)] }
  have hM0 : SymBufsMatch [sbT, sbR, sbOut] m0 :=
    symBufsMatch_cons symBuf_matches_pair16
      (symBufsMatch_cons symBuf_matches_pair16
        (symBufsMatch_cons symBuf_matches_pair16 symBufsMatch_nil))
  have hBases : ∀ i sb, ([sbT, sbR, sbOut] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi
    cases i with
    | zero => simp at hi; subst hi; rfl
    | succ i => cases i with
      | zero => simp at hi; subst hi; rfl
      | succ i => cases i with
        | zero => simp at hi; subst hi; rfl
        | succ _ => simp at hi
  let v (k : Fin 32) : SymVal := .val (.v128 (PolyVec128 acc k))
  have hStep := b328_ops_step tAddr rAddr outAddr off
    (z0.zeroExtend 64) (z1.zeroExtend 64) (z2.zeroExtend 64) (z3.zeroExtend 64) 62209#64 3329#64
    (PolyVec128 tJ ⟨2 * c, by omega⟩) (PolyVec128 tJ ⟨2 * c + 1, by omega⟩)
    (PolyVec128 rJ ⟨2 * c, by omega⟩) (PolyVec128 rJ ⟨2 * c + 1, by omega⟩) o0 o1 []
    (.val (.int .w64 (BitVec.ofNat 64 (j + 1)))) (.val (.int .w64 (zetasPtr + 134#64)))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (11984 + 512 * j)))) (.val (.int .w64 (ab 0 + 25856#64)))
    (.val (.v128 0#128)) (v ⟨31, by decide⟩)
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (5808 + 512 * j))))
    (v ⟨24, by decide⟩) (v ⟨25, by decide⟩) (v ⟨26, by decide⟩) (v ⟨27, by decide⟩)
    (v ⟨23, by decide⟩) (v ⟨28, by decide⟩) (v ⟨29, by decide⟩)
    (v ⟨13, by decide⟩) (v ⟨14, by decide⟩) (v ⟨17, by decide⟩) (v ⟨18, by decide⟩)
    (v ⟨19, by decide⟩) (v ⟨20, by decide⟩) (v ⟨15, by decide⟩) (v ⟨16, by decide⟩)
    (v ⟨21, by decide⟩) (v ⟨22, by decide⟩) (v ⟨30, by decide⟩)
    (.val (.int .w64 (ab 0 + 22528#64))) (.val (.int .w64 (zPtr + 8#64)))
  rcases hStep with ⟨senvA, hStepA, h51, h50, senvB, hStepB, hCondB, hTrueB, hFalseB⟩
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases) hBases
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStepA hM0 ?_
  intro mA hMA
  simp only [evalPromotedOps, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
    envGet_map_symVal, h51, h50, SymVal.eval]
  simp only [argAt, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.asInt, ↓reduceDIte, W.bits, evalBinOp, hOutAddr]
  have hConsA : Val.int W.w64 outAddr :: senvA.map (SymVal.eval bases) =
      (.ptr 2 0 :: senvA).map (SymVal.eval bases) := by
    simp [SymVal.eval, bases]
  rw [hConsA]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases) hBases
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStepB hMA ?_
  intro mB hMB
  rcases symBufsMatch_cons_elim hMB with ⟨cT, r1B, hmB, hcT, hr1B⟩
  rcases symBufsMatch_cons_elim hr1B with ⟨cR, r2B, hr1Eq, hcR, hr2B⟩
  rcases symBufsMatch_cons_elim hr2B with ⟨cOut, rNilB, hr2Eq, hcOut, hrNilB⟩
  have hrNilEq := symBufsMatch_nil_elim hrNilB; subst hrNilEq; subst hr2Eq; subst hr1Eq; subst hmB
  rcases hcT with ⟨bsT', hEqT, hLenT', _, _, hC16T, _, _⟩; subst hEqT
  rcases hcR with ⟨bsR', hEqR, hLenR', _, _, hC16R, _, _⟩; subst hEqR
  rcases hcOut with ⟨bsOut', hEqOut, hLenOut', _, _, hC16Out, _, _⟩; subst hEqOut
  have hBsT' : bsT' = AsmCore.leBytes128 (PolyVec128 tJ ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 tJ ⟨2 * c + 1, by omega⟩) :=
    bytes32_of_cache16 hLenT' (hC16T 0 _ rfl).2.2 (hC16T 16 _ rfl).2.2
  have hBsR' : bsR' = AsmCore.leBytes128 (PolyVec128 rJ ⟨2 * c, by omega⟩) ++
      AsmCore.leBytes128 (PolyVec128 rJ ⟨2 * c + 1, by omega⟩) :=
    bytes32_of_cache16 hLenR' (hC16R 0 _ rfl).2.2 (hC16R 16 _ rfl).2.2
  let outP := b328OutPair (PolyVec128 tJ ⟨2 * c, by omega⟩) (PolyVec128 tJ ⟨2 * c + 1, by omega⟩)
    (PolyVec128 rJ ⟨2 * c, by omega⟩) (PolyVec128 rJ ⟨2 * c + 1, by omega⟩)
    (z0.zeroExtend 64) (z1.zeroExtend 64) (z2.zeroExtend 64) (z3.zeroExtend 64) 62209#64 3329#64
  have hBsOut' : bsOut' = AsmCore.leBytes128 outP.1 ++ AsmCore.leBytes128 outP.2 :=
    bytes32_of_cache16 hLenOut' (hC16Out 0 _ rfl).2.2 (hC16Out 16 _ rfl).2.2
  have hOutEq : outP = (PolyVec128 (neonPolyNttMul16 tJ rJ) ⟨2 * c, by omega⟩,
      PolyVec128 (neonPolyNttMul16 tJ rJ) ⟨2 * c + 1, by omega⟩) := by
    dsimp only [outP]
    rw [b328OutPair_eq_nttMulChunkVecs]
    have hz0 : z0 = zetaTableAt (64 + 4 * c) := zetasAtom_word16_eq_zetaTableAt (by omega)
    have hz1 : z1 = zetaTableAt (64 + 4 * c + 1) := zetasAtom_word16_eq_zetaTableAt (by omega)
    have hz2 : z2 = zetaTableAt (64 + 4 * c + 2) := zetasAtom_word16_eq_zetaTableAt (by omega)
    have hz3 : z3 = zetaTableAt (64 + 4 * c + 3) := zetasAtom_word16_eq_zetaTableAt (by omega)
    rw [hz0, hz1, hz2, hz3]
    exact nttMulChunkVecs_eq_polyVec128 tJ rJ c hc
  rw [hOutEq] at hBsOut'
  let patch := AsmCore.leBytes128 (PolyVec128 (neonPolyNttMul16 tJ rJ) ⟨2 * c, by omega⟩) ++
               AsmCore.leBytes128 (PolyVec128 (neonPolyNttMul16 tJ rJ) ⟨2 * c + 1, by omega⟩)
  have hPatchLen : patch.length = 32 := by simp [patch, AsmCore.leBytes128]
  have hRejoin :
      (interpBufMem arm64V4Arch.logic [.init tAddr .full bsT', .init rAddr .full bsR', .init outAddr .full bsOut'] ∗ F') ⊢
      (ptsTo (ab 0) .full (updateSlice stack oOut patch) ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) := by
    simp only [F', restStack, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    rw [hBsT', hBsR', hBsOut', ptsTo_updateSlice_window (ab 0) stack patch oOut 32 hPatchLen (by omega) (by omega), hSplitTR]
    sep_perm
  refine hRejoin.trans ?_
  simp only [evalPromotedOps, evalPromotedTerm, envGet_map_symVal, hCondB, SymVal.eval, Val.asBool]
  have hCondVal : (!(off + 32#64 - 512#64 == 0#64)) = decide (c + 1 < 16) := by
    have h1 : off + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
      dsimp only [off]; rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h1]
    by_cases hlt : c + 1 < 16
    · have hne : BitVec.ofNat 64 (32 * (c + 1)) - 512#64 ≠ 0#64 := by
        intro hEq; have := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
      have hbf : (BitVec.ofNat 64 (32 * (c + 1)) - 512#64 == 0#64) = false := by
        cases hb : (BitVec.ofNat 64 (32 * (c + 1)) - 512#64 == 0#64) <;> [rfl; exact absurd (beq_iff_eq.mp hb) hne]
      rw [hbf]; simp [hlt]
    · have hc15 : c = 15 := by omega
      rw [hc15]; decide
  rw [hCondVal]
  have hMapTrue :
      envGetList (senvB.map (SymVal.eval bases))
        [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
         107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 40, 92] =
      dotInnerHead j (zetasPtr + 134#64) (ab 0) acc ++
        [.int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
         .int .w64 (zetasPtr + 134#64 + BitVec.ofNat 64 (8 * (c + 1)))] := by
    have hM : envGetList (senvB.map (SymVal.eval bases))
        [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
         107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 40, 92] =
      ([121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
        107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 40, 92].map
        (symEnvGet senvB)).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
    rw [hM, hTrueB]
    have hOffNext : off + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
      dsimp only [off]; rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hZNext : zPtr + 8#64 = zetasPtr + 134#64 + BitVec.ofNat 64 (8 * (c + 1)) := by
      dsimp only [zPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (fun n => zetasPtr + 134#64 + BitVec.ofNat 64 n) (by omega)
    simp only [dotInnerHead, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, SymVal.eval, v, hOffNext, hZNext]
  have hMapFalse :
      envGetList (senvB.map (SymVal.eval bases))
        [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
         107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94] =
      dotInnerHead j (zetasPtr + 134#64) (ab 0) acc := by
    have hM : envGetList (senvB.map (SymVal.eval bases))
        [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
         107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94] =
      ([121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
        107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94].map
        (symEnvGet senvB)).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
    rw [hM, hFalseB]
    simp only [dotInnerHead, List.map_cons, List.map_nil, SymVal.eval, v]
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true, ↓reduceIte, arm64WpFuncM_ret, hMapTrue] at hCont ⊢
    exact hCont
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret, hMapFalse] at hCont ⊢
    exact hCont

private theorem step_b324_to_b329
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {tJ rJ acc : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    {j : Nat} (hj : j < 3)
    (hLen0 : stack0.length = 25792)
    (hTJ : (stack0.drop (5808 + 512 * j)).take 512 = poly16ToBytes tJ)
    (hRJ : (stack0.drop (11984 + 512 * j)).take 512 = poly16ToBytes rJ)
    (hCont :
      let prod := neonPolyNttMul16 tJ rJ
      let stack1 := updateSlice stack0 22528 (poly16ToBytes prod)
      (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 329 (dotInnerHead j (zetasPtr + 134#64) (ab 0) acc) []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 324
        (dotInnerHead j (zetasPtr + 134#64) (ab 0) acc ++
          [.int .w64 0#64, .int .w64 (zetasPtr + 134#64)]) [] := by
  dsimp only at hCont
  let prod := neonPolyNttMul16 tJ rJ
  have hLoop : ∀ (rem c : Nat) (hc : c < 16) (_hrem : rem = 16 - c) (outBuf : List (BitVec 8)),
      outBuf.length = 512 →
      (∀ k (hk : k < c),
        (outBuf.drop (32 * k)).take 32 =
          AsmCore.leBytes128 (PolyVec128 prod ⟨2 * k, by omega⟩) ++
          AsmCore.leBytes128 (PolyVec128 prod ⟨2 * k + 1, by omega⟩)) →
      (ptsTo (ab 0) .full (updateSlice stack0 22528 outBuf) ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 324
          (dotInnerHead j (zetasPtr + 134#64) (ab 0) acc ++
            [.int .w64 (BitVec.ofNat 64 (32 * c)),
             .int .w64 (zetasPtr + 134#64 + BitVec.ofNat 64 (8 * c))]) [] := by
    intro rem
    induction rem with
    | zero => intro c hc hrem; omega
    | succ rem ih =>
      intro c hc hrem outBuf hOutLen hPrev
      let st := updateSlice stack0 22528 outBuf
      have hStLen : st.length = 25792 := by rw [updateSlice_length (by omega), hLen0]
      have hTC : (st.drop (5808 + 512 * j + 32 * c)).take 32 =
          AsmCore.leBytes128 (PolyVec128 tJ ⟨2 * c, by omega⟩) ++
          AsmCore.leBytes128 (PolyVec128 tJ ⟨2 * c + 1, by omega⟩) := by
        rw [updateSlice_slice_disjoint_left (by omega) (by omega)]
        have hSub : (stack0.drop (5808 + 512 * j + 32 * c)).take 32 =
            (((stack0.drop (5808 + 512 * j)).take 512).drop (32 * c)).take 32 := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
        rw [hSub, hTJ, poly16ToBytes_pair32 tJ hc]
      have hRC : (st.drop (11984 + 512 * j + 32 * c)).take 32 =
          AsmCore.leBytes128 (PolyVec128 rJ ⟨2 * c, by omega⟩) ++
          AsmCore.leBytes128 (PolyVec128 rJ ⟨2 * c + 1, by omega⟩) := by
        rw [updateSlice_slice_disjoint_left (by omega) (by omega)]
        have hSub : (stack0.drop (11984 + 512 * j + 32 * c)).take 32 =
            (((stack0.drop (11984 + 512 * j)).take 512).drop (32 * c)).take 32 := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
        rw [hSub, hRJ, poly16ToBytes_pair32 rJ hc]
      refine b324_to_b329_one_iter (tJ := tJ) (rJ := rJ) (acc := acc) hj hc hStLen hTC hRC ?_
      dsimp only
      let patch := AsmCore.leBytes128 (PolyVec128 prod ⟨2 * c, by omega⟩) ++
                   AsmCore.leBytes128 (PolyVec128 prod ⟨2 * c + 1, by omega⟩)
      have hPatchLen : patch.length = 32 := by simp [patch, AsmCore.leBytes128]
      let outBuf' := updateSlice outBuf (32 * c) patch
      have hOut'Len : outBuf'.length = 512 := by rw [updateSlice_length (by omega), hOutLen]
      have hSt' : updateSlice st (22528 + 32 * c) patch = updateSlice stack0 22528 outBuf' :=
        updateSlice_nested (by omega) (by omega)
      rw [hSt']
      have hPrev' : ∀ k (hk : k < c + 1),
          (outBuf'.drop (32 * k)).take 32 =
            AsmCore.leBytes128 (PolyVec128 prod ⟨2 * k, by omega⟩) ++
            AsmCore.leBytes128 (PolyVec128 prod ⟨2 * k + 1, by omega⟩) := by
        intro k hk
        by_cases hkc : k = c
        · subst hkc
          exact updateSlice_slice_eq hPatchLen (by omega)
        · rw [updateSlice_slice_disjoint_left (by omega) (by omega)]
          exact hPrev k (by omega)
      by_cases hlt : c + 1 < 16
      · simp only [hlt, ↓reduceIte]
        exact ih (c + 1) hlt (by omega) outBuf' hOut'Len hPrev'
      · simp only [hlt, ↓reduceIte]
        have hc15 : c + 1 = 16 := by omega
        have hOutEq : outBuf' = poly16ToBytes prod :=
          poly16ToBytes_eq_of_pairs32 hOut'Len (fun k hk => hPrev' k (by omega))
        rw [hOutEq]
        exact hCont
  have hInit := hLoop 16 0 (by decide) (by decide) ((stack0.drop 22528).take 512)
    (by simp [hLen0]) (fun k hk => by omega)
  have hUpdId : updateSlice stack0 22528 ((stack0.drop 22528).take 512) = stack0 := by
    unfold updateSlice
    have hL : ((stack0.drop 22528).take 512).length = 512 := by simp [hLen0]
    rw [hL, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hZ0 : zetasPtr + 134#64 + BitVec.ofNat 64 (8 * 0) = zetasPtr + 134#64 := by
    simp
  rw [hUpdId, hZ0] at hInit
  exact hInit

/-! ### Section 7c: Reusable `chunk16` Preservation Helpers & `b323` / `b329..b330` Outer Loop -/

private theorem symBuf_matches_chunk16 {base : BitVec 64} {bs : List (BitVec 8)}
    (hLen : bs.length = 25792) :
    SymBuf.Matches { base := base, len := 25792, chunk16 := some (fun k => word128OfBytesLE bs (16 * k)) }
      (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, by dsimp only; decide, (fun _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), ?_⟩
  intro f k hf _ hBnd
  cases hf
  dsimp only at hBnd
  exact (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16 * k) (by omega)).symm

private theorem lookupNat_none_of_map_fst {α : Type} {l : List (Nat × α)} {P : Nat → Bool} {x : Nat}
    (hAll : (l.map Prod.fst).all P = true) (hNx : P x = false) : lookupNat l x = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hAll
    simp only [lookupNat]
    have hne : Nat.beq hd.1 x = false := by
      cases hb : Nat.beq hd.1 x with
      | false => rfl
      | true =>
        have heq : hd.1 = x := Nat.eq_of_beq_eq_true hb
        rw [heq] at hAll; rw [hNx] at hAll; cases hAll.1
    rw [hne]; exact ih hAll.2

private theorem slice_eq_of_chunk16_range {bs0 bs1 : List (BitVec 8)} {lo len : Nat}
    (hLen0 : bs0.length = 25792) (hLen1 : bs1.length = 25792)
    (hBnd : lo + len ≤ 25792)
    (hSame : ∀ k, lo / 16 ≤ k → k < (lo + len + 15) / 16 →
      (bs1.drop (16 * k)).take 16 = (bs0.drop (16 * k)).take 16) :
    (bs1.drop lo).take len = (bs0.drop lo).take len := by
  apply List.ext_getElem
  · simp [hLen0, hLen1]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    have hi : i < len := by simp [hLen1] at h1; omega
    let k := (lo + i) / 16
    let r := (lo + i) % 16
    have hklo : lo / 16 ≤ k := Nat.div_le_div_right (by omega)
    have hkhi : k < (lo + len + 15) / 16 := by
      dsimp only [k]; omega
    have hr : r < 16 := Nat.mod_lt _ (by decide)
    have hkr : 16 * k + r = lo + i := by dsimp only [k, r]; omega
    have hEq := hSame k hklo hkhi
    have hGet := congrArg (fun l => l[r]?) hEq
    have hr1 : r < ((bs1.drop (16 * k)).take 16).length := by simp [hLen1]; omega
    have hr0 : r < ((bs0.drop (16 * k)).take 16).length := by simp [hLen0]; omega
    rw [List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr0] at hGet
    simp only [Option.some.injEq, List.getElem_take, List.getElem_drop] at hGet
    simpa [hkr] using hGet

private theorem slice_eq_of_chunk16_cache {base : BitVec 64} {bs0 bs1 : List (BitVec 8)}
    {cache16 : List (Nat × BitVec 128)} {P : Nat → Bool} {lo len : Nat}
    (hLen0 : bs0.length = 25792) (hLen1 : bs1.length = 25792) (hBnd : lo + len ≤ 25792)
    (hChunk : ∀ k, lookupNat cache16 (16 * k) = none → 16 * k + 16 ≤ 25792 →
      (bs1.drop (16 * k)).take 16 = AsmCore.leBytes128 (word128OfBytesLE bs0 (16 * k)))
    (hAll : (cache16.map Prod.fst).all P = true)
    (hDisj : ∀ k, lo / 16 ≤ k → k < (lo + len + 15) / 16 → P (16 * k) = false) :
    (bs1.drop lo).take len = (bs0.drop lo).take len := by
  refine slice_eq_of_chunk16_range hLen0 hLen1 hBnd (fun k hlo hhi => ?_)
  have hNone := lookupNat_none_of_map_fst hAll (hDisj k hlo hhi)
  have hkBnd : 16 * k + 16 ≤ 25792 := by omega
  rw [hChunk k hNone hkBnd, AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs0) (off := 16 * k) (by omega)]

private theorem poly16ToBytes_eq_of_vecs16 {bs : List (BitVec 8)} {p : Poly16}
    (hLen : bs.length = 512)
    (hVec : ∀ k : Fin 32, (bs.drop (16 * k.val)).take 16 = AsmCore.leBytes128 (PolyVec128 p k)) :
    bs = poly16ToBytes p := by
  refine poly16ToBytes_eq_of_pairs32 hLen (fun c hc => ?_)
  have h1 : (bs.drop (32 * c)).take 32 =
      ((bs.drop (32 * c)).take 32).take 16 ++ ((bs.drop (32 * c)).take 32).drop 16 :=
    (List.take_append_drop 16 _).symm
  rw [h1, List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop]
  have hL : (bs.drop (32 * c)).take 16 = AsmCore.leBytes128 (PolyVec128 p ⟨2 * c, by omega⟩) := by
    have := hVec ⟨2 * c, by omega⟩
    simpa [show 16 * (2 * c) = 32 * c by omega] using this
  have hR : (bs.drop (32 * c + 16)).take 16 = AsmCore.leBytes128 (PolyVec128 p ⟨2 * c + 1, by omega⟩) := by
    have := hVec ⟨2 * c + 1, by omega⟩
    simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega] using this
  rw [hL, hR]

private theorem word128OfBytesLE_of_slice16 {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hSlice : (bs.drop off).take 16 = AsmCore.leBytes128 v) :
    word128OfBytesLE bs off = v := by
  have hLen : off + 16 ≤ bs.length := by
    have h1 := congrArg List.length hSlice
    simp only [List.length_take, List.length_drop, AtomSep.length_leBytes128] at h1
    omega
  have hEq : AsmCore.leBytes128 (word128OfBytesLE bs off) = AsmCore.leBytes128 v := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE hLen, hSlice]
  have h2 := congrArg (fun l => word128OfBytesLE l 0) hEq
  simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using h2

private theorem poly16ToBytes_vec16 (p : Poly16) (k : Fin 32) :
    ((poly16ToBytes p).drop (16 * k.val)).take 16 = AsmCore.leBytes128 (PolyVec128 p k) := by
  have hPair := poly16ToBytes_pair32 p (c := k.val / 2) (by omega)
  by_cases hEven : k.val % 2 = 0
  · have hTake := congrArg (List.take 16) hPair
    have hL16 : (AsmCore.leBytes128 (PolyVec128 p ⟨2 * (k.val / 2), by omega⟩)).length = 16 :=
      AtomSep.length_leBytes128 _
    simp only [List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32),
      List.take_append_of_le_length (le_of_eq hL16.symm),
      List.take_of_length_le (le_of_eq hL16)] at hTake
    have hk : 32 * (k.val / 2) = 16 * k.val := by omega
    have hIdx : (⟨2 * (k.val / 2), by omega⟩ : Fin 32) = k := Fin.ext (by dsimp only; omega)
    rw [hk, hIdx] at hTake; exact hTake
  · have hDrop := congrArg (List.drop 16) hPair
    have hL16 : (AsmCore.leBytes128 (PolyVec128 p ⟨2 * (k.val / 2), by omega⟩)).length = 16 :=
      AtomSep.length_leBytes128 _
    simp only [List.drop_take, List.drop_drop,
      List.drop_append_of_le_length (le_of_eq hL16.symm),
      List.drop_of_length_le (le_of_eq hL16), List.nil_append] at hDrop
    have hk : 32 * (k.val / 2) + 16 = 16 * k.val := by omega
    have hIdx : (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin 32) = k := Fin.ext (by dsimp only; omega)
    rw [hk, hIdx] at hDrop; exact hDrop

private def zeroPoly16 : Poly16 := Array.replicate 256 0#16

private theorem polyAdd16_zero_left (p : Poly16) (hp : p.size = 256) :
    polyAdd16 zeroPoly16 p = p := by
  apply Array.ext
  · simp [polyAdd16, hp]
  · intro i hi1 hi2
    simp only [polyAdd16, Array.getElem_ofFn, zeroPoly16, Array.getD_eq_getD_getElem?]
    have hi256 : i < 256 := by omega
    have h0 : (Array.replicate 256 (0#16))[i]? = some 0#16 := by
      rw [Array.getElem?_eq_getElem (by simp [hi256])]; simp
    have hp' : p[i]? = some p[i] := Array.getElem?_eq_getElem hi2
    rw [h0, hp']; simp

private theorem polyVec128_zeroPoly16 (k : Fin 32) :
    PolyVec128 zeroPoly16 k = 0#128 := by
  fin_cases k <;> decide

private def accSpillOk (stack : List (BitVec 8)) (acc : Poly16) : Prop :=
  ∀ k (hk : k < 13),
    (stack.drop (2368 - 16 * k)).take 16 = AsmCore.leBytes128 (PolyVec128 acc ⟨k, by omega⟩)

private theorem b323_ops_step (ab0 jVal z134 rJ fp tJ p22528 : BitVec 64)
    (a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : BitVec 128)
    (f : Nat → BitVec 128) :
    let sb0 : SymBuf := { base := ab0, len := 25792, chunk16 := some f }
    let senv0 : List SymVal :=
      [ .val (.int .w64 p22528), .val (.int .w64 3329#64),
        .val (.v128 a30), .val (.v128 a22), .val (.v128 a21),
        .val (.v128 a16), .val (.v128 a15),
        .val (.v128 a20), .val (.v128 a19), .val (.v128 a18), .val (.v128 a17),
        .val (.v128 a14), .val (.v128 a13),
        .val (.v128 a29), .val (.v128 a28), .val (.v128 a23),
        .val (.int .w64 62209#64),
        .val (.v128 a27), .val (.v128 a26), .val (.v128 a25), .val (.v128 a24),
        .val (.int .w64 tJ), .val (.v128 a31), .val (.v128 0#128),
        .val (.int .w64 fp), .val (.int .w64 rJ), .val (.int .w64 z134),
        .val (.int .w64 jVal) ]
    ∃ senv' cache',
      stepMlKemOpsFast (fun _ => none) (fun | 0 => some (.ptr 0 0) | _ => none)
        (decaps768Blk 323).ops senv0 [sb0] =
        some (senv', [{ base := ab0, len := 25792, chunk16 := some f, cache16 := cache' }]) ∧
      (cache'.map Prod.fst).all (fun o => decide (22528 ≤ o ∧ o < 23040)) = true ∧
      [34, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46,
       45, 44, 43, 42, 41, 40, 39, 36, 32].map (symEnvGet senv') =
        [ .val (.int .w64 (jVal + 1#64)), .val (.int .w64 z134),
          .val (.int .w64 rJ), .val (.int .w64 fp),
          .val (.v128 0#128), .val (.v128 a31), .val (.int .w64 tJ),
          .val (.v128 a24), .val (.v128 a25), .val (.v128 a26), .val (.v128 a27),
          .val (.int .w64 62209#64), .val (.v128 a23), .val (.v128 a28), .val (.v128 a29),
          .val (.v128 a13), .val (.v128 a14),
          .val (.v128 a17), .val (.v128 a18), .val (.v128 a19), .val (.v128 a20),
          .val (.v128 a15), .val (.v128 a16),
          .val (.v128 a21), .val (.v128 a22), .val (.v128 a30),
          .val (.int .w64 3329#64), .val (.int .w64 p22528),
          .val (.int .w64 0#64), .val (.int .w64 z134) ] := by
  dsimp only
  apply Exists.intro
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · run_tac tacStepMlKemOpsFast
  · rfl
  · simp only [List.map_cons, List.map_nil, symEnvGet, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, W.bits, BitVec.zero_or]

private def dotAccVecAt (f : Nat → BitVec 128)
    (a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : BitVec 128)
    (k : Fin 32) : BitVec 128 :=
  match k.val with
  | 13 => a13 | 14 => a14 | 15 => a15 | 16 => a16 | 17 => a17
  | 18 => a18 | 19 => a19 | 20 => a20 | 21 => a21 | 22 => a22
  | 23 => a23 | 24 => a24 | 25 => a25 | 26 => a26 | 27 => a27
  | 28 => a28 | 29 => a29 | 30 => a30 | 31 => a31
  | n => f (148 - n)

private theorem dotAccVecAt_polyVec128 {f : Nat → BitVec 128} {acc : Poly16}
    (hLow : ∀ k (hk : k < 13), f (148 - k) = PolyVec128 acc ⟨k, by omega⟩) (k : Fin 32) :
    dotAccVecAt f
      (PolyVec128 acc ⟨13, by decide⟩) (PolyVec128 acc ⟨14, by decide⟩)
      (PolyVec128 acc ⟨15, by decide⟩) (PolyVec128 acc ⟨16, by decide⟩)
      (PolyVec128 acc ⟨17, by decide⟩) (PolyVec128 acc ⟨18, by decide⟩)
      (PolyVec128 acc ⟨19, by decide⟩) (PolyVec128 acc ⟨20, by decide⟩)
      (PolyVec128 acc ⟨21, by decide⟩) (PolyVec128 acc ⟨22, by decide⟩)
      (PolyVec128 acc ⟨23, by decide⟩) (PolyVec128 acc ⟨24, by decide⟩)
      (PolyVec128 acc ⟨25, by decide⟩) (PolyVec128 acc ⟨26, by decide⟩)
      (PolyVec128 acc ⟨27, by decide⟩) (PolyVec128 acc ⟨28, by decide⟩)
      (PolyVec128 acc ⟨29, by decide⟩) (PolyVec128 acc ⟨30, by decide⟩)
      (PolyVec128 acc ⟨31, by decide⟩) k = PolyVec128 acc k := by
  fin_cases k <;> first | rfl | exact hLow _ (by decide)

private theorem b329_b330_ops_step (ab0 jNext z134 rJ fp tJ p22528 : BitVec 64)
    (a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : BitVec 128)
    (f : Nat → BitVec 128) :
    let sb0 : SymBuf := { base := ab0, len := 25792, chunk16 := some f }
    let senv29 : List SymVal :=
      [ .val (.int .w64 p22528), .val (.int .w64 3329#64),
        .val (.v128 a30), .val (.v128 a22), .val (.v128 a21),
        .val (.v128 a16), .val (.v128 a15),
        .val (.v128 a20), .val (.v128 a19), .val (.v128 a18), .val (.v128 a17),
        .val (.v128 a14), .val (.v128 a13),
        .val (.v128 a29), .val (.v128 a28), .val (.v128 a23),
        .val (.int .w64 62209#64),
        .val (.v128 a27), .val (.v128 a26), .val (.v128 a25), .val (.v128 a24),
        .val (.int .w64 tJ), .val (.v128 a31), .val (.v128 0#128),
        .val (.int .w64 fp), .val (.int .w64 rJ), .val (.int .w64 z134),
        .val (.int .w64 jNext) ]
    ∃ senv29' cache29 senv30' cache30,
      stepMlKemOpsFast (fun _ => none) (fun | 0 => some (.ptr 0 0) | _ => none)
        (decaps768Blk 329).ops senv29 [sb0] =
        some (senv29', [{ base := ab0, len := 25792, chunk16 := some f, cache16 := cache29 }]) ∧
      stepMlKemOpsFast (fun _ => none) (fun | 0 => some (.ptr 0 0) | _ => none)
        (decaps768Blk 330).ops
        (([127, 126, 68, 124, 123, 122, 1, 83, 120, 119, 118, 117, 116, 12, 91, 14, 10,
           115, 114, 113, 3, 111, 110, 109, 108, 107, 5, 106, 105, 104, 103, 102, 101, 100].map
          (symEnvGet senv29')).reverse)
        [{ base := ab0, len := 25792, chunk16 := some f, cache16 := cache29 }] =
        some (senv30', [{ base := ab0, len := 25792, chunk16 := some f, cache16 := cache30 }]) ∧
      (cache30.map Prod.fst).all (fun o =>
        decide ((2176 ≤ o ∧ o < 2384) ∨ (20832 ≤ o ∧ o < 21344))) = true ∧
      ((List.finRange 13).map (fun k => lookupNat cache30 (2368 - 16 * k.val)) =
        (List.finRange 13).map (fun k => some (simdAdd8h (f (1408 + k.val)) (f (148 - k.val))))) ∧
      ((List.finRange 32).map (fun k => lookupNat cache30 (20832 + 16 * k.val)) =
        (List.finRange 32).map (fun k =>
          some (simdAdd8h (f (1408 + k.val))
            (dotAccVecAt f a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 k)))) ∧
      symEnvGet senv30' 0 = .val (.bool (!(jNext - 3#64 == 0#64))) ∧
      [112, 111, 110, 109, 108, 10, 105, 30, 34, 22, 26, 100, 42, 14, 18, 92, 70, 66,
       54, 58, 46, 74, 62, 50, 38, 8, 80, 79].map (symEnvGet senv30') =
        [ .val (.int .w64 jNext), .val (.int .w64 z134),
          .val (.int .w64 (rJ + 512#64)), .val (.int .w64 fp),
          .val (.v128 0#128), .val (.v128 (simdAdd8h (f 1439) a31)),
          .val (.int .w64 (tJ + 512#64)),
          .val (.v128 (simdAdd8h (f 1432) a24)), .val (.v128 (simdAdd8h (f 1433) a25)),
          .val (.v128 (simdAdd8h (f 1434) a26)), .val (.v128 (simdAdd8h (f 1435) a27)),
          .val (.int .w64 62209#64), .val (.v128 (simdAdd8h (f 1431) a23)),
          .val (.v128 (simdAdd8h (f 1436) a28)), .val (.v128 (simdAdd8h (f 1437) a29)),
          .val (.v128 (simdAdd8h (f 1421) a13)), .val (.v128 (simdAdd8h (f 1422) a14)),
          .val (.v128 (simdAdd8h (f 1425) a17)), .val (.v128 (simdAdd8h (f 1426) a18)),
          .val (.v128 (simdAdd8h (f 1427) a19)), .val (.v128 (simdAdd8h (f 1428) a20)),
          .val (.v128 (simdAdd8h (f 1423) a15)), .val (.v128 (simdAdd8h (f 1424) a16)),
          .val (.v128 (simdAdd8h (f 1429) a21)), .val (.v128 (simdAdd8h (f 1430) a22)),
          .val (.v128 (simdAdd8h (f 1438) a30)),
          .val (.int .w64 3329#64), .val (.int .w64 p22528) ] ∧
      symEnvGet senv30' 109 = .val (.int .w64 fp) := by
  dsimp only
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · run_tac tacStepMlKemOpsFast
  · run_tac tacStepMlKemOpsFast
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem b323_term_eq :
    (decaps768Blk 323).term =
      .br 324 [34, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46,
        45, 44, 43, 42, 41, 40, 39, 36, 32] := rfl

private theorem b329_term_eq :
    (decaps768Blk 329).term =
      .br 330 [127, 126, 68, 124, 123, 122, 1, 83, 120, 119, 118, 117, 116, 12, 91, 14, 10,
        115, 114, 113, 3, 111, 110, 109, 108, 107, 5, 106, 105, 104, 103, 102, 101, 100] := rfl

private theorem b330_term_eq :
    (decaps768Blk 330).term =
      .condBr 0 323 [112, 111, 110, 109, 108, 10, 105, 30, 34, 22, 26, 100, 42, 14, 18, 92, 70, 66,
        54, 58, 46, 74, 62, 50, 38, 8, 80, 79] 331 [109] := rfl

private theorem step_b323_one_outer
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {tJ rJ acc : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    {j : Nat} (hj : j < 3)
    (hLen0 : stack0.length = 25792)
    (hTJ : (stack0.drop (5808 + 512 * j)).take 512 = poly16ToBytes tJ)
    (hRJ : (stack0.drop (11984 + 512 * j)).take 512 = poly16ToBytes rJ)
    (hSpill0 : accSpillOk stack0 acc)
    (hCont : ∀ stackF : List (BitVec 8),
      let acc' := polyAdd16 acc (neonPolyNttMul16 tJ rJ)
      stackF.length = 25792 →
      accSpillOk stackF acc' →
      (stackF.drop 20832).take 512 = poly16ToBytes acc' →
      (∀ lo len, lo + len ≤ 25792 →
        (lo + len ≤ 2176 ∨ (2384 ≤ lo ∧ lo + len ≤ 20832) ∨ 23040 ≤ lo) →
        (stackF.drop lo).take len = (stack0.drop lo).take len) →
      (ptsTo (ab 0) .full stackF ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        if j + 1 < 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 323 (dotOuterArgs (j + 1) (zetasPtr + 134#64) (ab 0) acc') []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 331 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 323 (dotOuterArgs j (zetasPtr + 134#64) (ab 0) acc) [] := by
  let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE stack0 (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 25792, chunk16 := some f0 }
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 | _ => 0#64
  have hBases0 : ∀ i sb, ([sb0] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi; cases i with | zero => simp at hi; subst hi; rfl | succ _ => simp at hi
  have hAlloca0 : ∀ slot sv, (fun | 0 => some (.ptr 0 0) | _ => none : AllocaId → Option SymVal) slot = some sv →
      sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hs; cases slot with | zero => simp at hs; subst hs; rfl | succ _ => simp at hs
  -- Step 1: b323 → b324
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 323 (by decide), b323_term_eq]
  have hPre0 : (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0] ∗
       (ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F)) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPre0.trans ?_
  have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack0] :=
    symBufsMatch_cons (symBuf_matches_chunk16 hLen0) symBufsMatch_nil
  have hS23 := b323_ops_step (ab 0) (BitVec.ofNat 64 j) (zetasPtr + 134#64)
    (ab 0 + BitVec.ofNat 64 (11984 + 512 * j)) (ab 0 + 25856#64)
    (ab 0 + BitVec.ofNat 64 (5808 + 512 * j)) (ab 0 + 22528#64)
    (PolyVec128 acc ⟨13, by decide⟩) (PolyVec128 acc ⟨14, by decide⟩)
    (PolyVec128 acc ⟨15, by decide⟩) (PolyVec128 acc ⟨16, by decide⟩)
    (PolyVec128 acc ⟨17, by decide⟩) (PolyVec128 acc ⟨18, by decide⟩)
    (PolyVec128 acc ⟨19, by decide⟩) (PolyVec128 acc ⟨20, by decide⟩)
    (PolyVec128 acc ⟨21, by decide⟩) (PolyVec128 acc ⟨22, by decide⟩)
    (PolyVec128 acc ⟨23, by decide⟩) (PolyVec128 acc ⟨24, by decide⟩)
    (PolyVec128 acc ⟨25, by decide⟩) (PolyVec128 acc ⟨26, by decide⟩)
    (PolyVec128 acc ⟨27, by decide⟩) (PolyVec128 acc ⟨28, by decide⟩)
    (PolyVec128 acc ⟨29, by decide⟩) (PolyVec128 acc ⟨30, by decide⟩)
    (PolyVec128 acc ⟨31, by decide⟩) f0
  rcases hS23 with ⟨senv23', cache23, hStep23, hKeys23, hArgs23⟩
  rw [← List.append_nil ((decaps768Blk 323).ops.map PromotedOp.orig)]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases) hBases0
    (fun _ _ h => by cases h) hAlloca0 hStep23 hM0 ?_
  intro m1 hM1
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, rNil1, hm1, hc1, hrNil1⟩
  have hNil1 := symBufsMatch_nil_elim hrNil1; subst hNil1; subst hm1
  rcases hc1 with ⟨stack1, hEq1, hLen1, _, _, _, _, hChunk1⟩; subst hEq1
  dsimp only at hLen1
  have hPost1 : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack1] ∗
      (ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F)) ⊢
      (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPost1.trans ?_
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  have hArgs23Eq :
      envGetList (senv23'.map (SymVal.eval bases))
        [34, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46,
         45, 44, 43, 42, 41, 40, 39, 36, 32] =
      dotInnerHead j (zetasPtr + 134#64) (ab 0) acc ++
        [.int .w64 0#64, .int .w64 (zetasPtr + 134#64)] := by
    have hM : envGetList (senv23'.map (SymVal.eval bases))
        [34, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46,
         45, 44, 43, 42, 41, 40, 39, 36, 32] =
      ([34, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46,
        45, 44, 43, 42, 41, 40, 39, 36, 32].map (symEnvGet senv23')).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal]
    rw [hM, hArgs23]
    have hJ1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [← BitVec.ofNat_add]
    simp only [dotInnerHead, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      SymVal.eval, hJ1]
  rw [hArgs23Eq]
  -- Regions untouched by b323 (only 22528..23040 written)
  have hPres1 : ∀ lo len, lo + len ≤ 25792 → (lo + len ≤ 22528 ∨ 23040 ≤ lo) →
      (stack1.drop lo).take len = (stack0.drop lo).take len := by
    intro lo len hBnd hDisj
    exact slice_eq_of_chunk16_cache (base := ab 0) hLen0 hLen1 hBnd
      (fun k hN hkB => hChunk1 f0 k rfl hN hkB) hKeys23
      (fun k hlo hhi => by simp only [decide_eq_false_iff_not]; omega)
  have hTJ1 : (stack1.drop (5808 + 512 * j)).take 512 = poly16ToBytes tJ := by
    rw [hPres1 _ _ (by omega) (Or.inl (by omega)), hTJ]
  have hRJ1 : (stack1.drop (11984 + 512 * j)).take 512 = poly16ToBytes rJ := by
    rw [hPres1 _ _ (by omega) (Or.inl (by omega)), hRJ]
  -- Step 2: b324..b328 → b329
  refine step_b324_to_b329 (tJ := tJ) (rJ := rJ) (acc := acc) hj hLen1 hTJ1 hRJ1 ?_
  dsimp only
  let prod := neonPolyNttMul16 tJ rJ
  let stack2 := updateSlice stack1 22528 (poly16ToBytes prod)
  have hProdBytesLen : (poly16ToBytes prod).length = 512 := Decaps768Defs.poly16ToBytes_length prod
  have hLen2 : stack2.length = 25792 := by
    dsimp only [stack2]; rw [updateSlice_length (by omega), hLen1]
  have hPres2 : ∀ lo len, lo + len ≤ 25792 → (lo + len ≤ 22528 ∨ 23040 ≤ lo) →
      (stack2.drop lo).take len = (stack0.drop lo).take len := by
    intro lo len hBnd hDisj
    rcases hDisj with hL | hR
    · rw [updateSlice_slice_disjoint_left (by omega) (by omega)]
      exact hPres1 lo len hBnd (Or.inl hL)
    · rw [updateSlice_slice_disjoint_right (by omega) (by omega)]
      exact hPres1 lo len hBnd (Or.inr hR)
  have hProdSlice2 : (stack2.drop 22528).take 512 = poly16ToBytes prod :=
    updateSlice_slice_eq hProdBytesLen (by omega)
  -- Step 3: b329 → b330 → (b323 | b331)
  let f2 : Nat → BitVec 128 := fun k => word128OfBytesLE stack2 (16 * k)
  let sb2 : SymBuf := { base := ab 0, len := 25792, chunk16 := some f2 }
  have hBases2 : ∀ i sb, ([sb2] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi; cases i with | zero => simp at hi; subst hi; rfl | succ _ => simp at hi
  have hF2Prod : ∀ k (hk : k < 32), f2 (1408 + k) = PolyVec128 prod ⟨k, hk⟩ := by
    intro k hk
    refine word128OfBytesLE_of_slice16 ?_
    have hSub : (stack2.drop (16 * (1408 + k))).take 16 =
        (((stack2.drop 22528).take 512).drop (16 * k)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
      congr 2; omega
    rw [hSub, hProdSlice2, poly16ToBytes_vec16 prod ⟨k, hk⟩]
  have hF2Acc : ∀ k (hk : k < 13), f2 (148 - k) = PolyVec128 acc ⟨k, by omega⟩ := by
    intro k hk
    refine word128OfBytesLE_of_slice16 ?_
    have hEqOff : 16 * (148 - k) = 2368 - 16 * k := by omega
    rw [hEqOff, hPres2 _ _ (by omega) (Or.inl (by omega))]
    exact hSpill0 k hk
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 329 (by decide), b329_term_eq]
  have hPre2 : (ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2] ∗
       (ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F)) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPre2.trans ?_
  have hM2 : SymBufsMatch [sb2] [.init (ab 0) .full stack2] :=
    symBufsMatch_cons (symBuf_matches_chunk16 hLen2) symBufsMatch_nil
  have hS2930 := b329_b330_ops_step (ab 0) (BitVec.ofNat 64 (j + 1)) (zetasPtr + 134#64)
    (ab 0 + BitVec.ofNat 64 (11984 + 512 * j)) (ab 0 + 25856#64)
    (ab 0 + BitVec.ofNat 64 (5808 + 512 * j)) (ab 0 + 22528#64)
    (PolyVec128 acc ⟨13, by decide⟩) (PolyVec128 acc ⟨14, by decide⟩)
    (PolyVec128 acc ⟨15, by decide⟩) (PolyVec128 acc ⟨16, by decide⟩)
    (PolyVec128 acc ⟨17, by decide⟩) (PolyVec128 acc ⟨18, by decide⟩)
    (PolyVec128 acc ⟨19, by decide⟩) (PolyVec128 acc ⟨20, by decide⟩)
    (PolyVec128 acc ⟨21, by decide⟩) (PolyVec128 acc ⟨22, by decide⟩)
    (PolyVec128 acc ⟨23, by decide⟩) (PolyVec128 acc ⟨24, by decide⟩)
    (PolyVec128 acc ⟨25, by decide⟩) (PolyVec128 acc ⟨26, by decide⟩)
    (PolyVec128 acc ⟨27, by decide⟩) (PolyVec128 acc ⟨28, by decide⟩)
    (PolyVec128 acc ⟨29, by decide⟩) (PolyVec128 acc ⟨30, by decide⟩)
    (PolyVec128 acc ⟨31, by decide⟩) f2
  rcases hS2930 with ⟨senv29', cache29, senv30', cache30, hStep29, hStep30, hKeys30,
    hSpillLk, hAll32Lk, hCond30, hTArgs30, hFArgs30⟩
  rw [← List.append_nil ((decaps768Blk 329).ops.map PromotedOp.orig)]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases) hBases2
    (fun _ _ h => by cases h) hAlloca0 hStep29 hM2 ?_
  intro m29 hM29
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  -- Step b330
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 330 (by decide), b330_term_eq]
  have hMap29 :
      (envGetList (senv29'.map (SymVal.eval bases))
        [127, 126, 68, 124, 123, 122, 1, 83, 120, 119, 118, 117, 116, 12, 91, 14, 10,
         115, 114, 113, 3, 111, 110, 109, 108, 107, 5, 106, 105, 104, 103, 102, 101, 100]).reverse =
      (([127, 126, 68, 124, 123, 122, 1, 83, 120, 119, 118, 117, 116, 12, 91, 14, 10,
         115, 114, 113, 3, 111, 110, 109, 108, 107, 5, 106, 105, 104, 103, 102, 101, 100].map
        (symEnvGet senv29')).reverse).map (SymVal.eval bases) := by
    rw [envGetList_map_symVal, List.map_reverse]
  rw [hMap29, ← List.append_nil ((decaps768Blk 330).ops.map PromotedOp.orig)]
  have hBases29 : ∀ i sb, ([{ base := ab 0, len := 25792, chunk16 := some f2, cache16 := cache29 }] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi; cases i with | zero => simp at hi; subst hi; rfl | succ _ => simp at hi
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases) hBases29
    (fun _ _ h => by cases h) hAlloca0 hStep30 hM29 ?_
  intro m30 hM30
  rcases symBufsMatch_cons_elim hM30 with ⟨cF, rNilF, hmF, hcF, hrNilF⟩
  have hNilF := symBufsMatch_nil_elim hrNilF; subst hNilF; subst hmF
  rcases hcF with ⟨stackF, hEqF, hLenF, _, _, hC16F, _, hChunkF⟩; subst hEqF
  dsimp only at hLenF
  have hPostF : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackF] ∗
      (ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F)) ⊢
      (ptsTo (ab 0) .full stackF ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPostF.trans ?_
  -- Prove stackF satisfies all postconditions of hCont!
  let acc' := polyAdd16 acc prod
  have hAddVec : ∀ k (hk : k < 32),
      simdAdd8h (f2 (1408 + k)) (PolyVec128 acc ⟨k, hk⟩) = PolyVec128 acc' ⟨k, hk⟩ := by
    intro k hk
    rw [hF2Prod k hk]
    exact Encaps1DotProdBase.simdAdd8h_polyVec128 acc prod ⟨k, hk⟩
  have hSpillF : accSpillOk stackF acc' := by
    intro k hk
    have hGet := congrArg (fun l => l[k]?) hSpillLk
    have hk13 : k < (List.finRange 13).length := by simp [hk]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk13, List.getElem_finRange,
      Option.map_some, Option.some.injEq, Fin.val_cast] at hGet
    have hSl := (hC16F _ _ hGet).2.2
    rw [hF2Acc k hk, hAddVec k (by omega)] at hSl
    exact hSl
  have hAccBytesF : (stackF.drop 20832).take 512 = poly16ToBytes acc' := by
    refine poly16ToBytes_eq_of_vecs16 (by simp [hLenF]) (fun k => ?_)
    have hSub : (((stackF.drop 20832).take 512).drop (16 * k.val)).take 16 =
        (stackF.drop (20832 + 16 * k.val)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [hSub]
    have hGet := congrArg (fun l => l[k.val]?) hAll32Lk
    have hk32 : k.val < (List.finRange 32).length := by simp
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk32, List.getElem_finRange,
      Option.map_some, Option.some.injEq, Fin.val_cast] at hGet
    have hCastK : (Fin.cast (List.length_finRange (n := 32)) ⟨k.val, hk32⟩) = k := Fin.ext rfl
    rw [hCastK] at hGet
    have hSl := (hC16F _ _ hGet).2.2
    rw [dotAccVecAt_polyVec128 hF2Acc, hAddVec k.val k.isLt] at hSl
    exact hSl
  have hPresF : ∀ lo len, lo + len ≤ 25792 →
      (lo + len ≤ 2176 ∨ (2384 ≤ lo ∧ lo + len ≤ 20832) ∨ 23040 ≤ lo) →
      (stackF.drop lo).take len = (stack0.drop lo).take len := by
    intro lo len hBnd hDisj
    have hEq2 : (stackF.drop lo).take len = (stack2.drop lo).take len :=
      slice_eq_of_chunk16_cache (base := ab 0) hLen2 hLenF hBnd
        (fun k hN hkB => hChunkF f2 k rfl hN hkB) hKeys30
        (fun k hlo hhi => by simp only [decide_eq_false_iff_not]; omega)
    rw [hEq2]
    exact hPres2 lo len hBnd (by omega)
  have hC := hCont stackF hLenF hSpillF hAccBytesF hPresF
  simp only [evalPromotedOps, evalPromotedTerm, envGet_map_symVal, hCond30, SymVal.eval, Val.asBool]
  have hCondVal : (!(BitVec.ofNat 64 (j + 1) - 3#64 == 0#64)) = decide (j + 1 < 3) := by
    have hjCase : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hjCase with rfl | rfl | rfl <;> decide
  rw [hCondVal]
  by_cases hlt : j + 1 < 3
  · simp only [hlt, decide_true, ↓reduceIte, arm64WpFuncM_ret] at hC ⊢
    have hTMap :
        envGetList (senv30'.map (SymVal.eval bases))
          [112, 111, 110, 109, 108, 10, 105, 30, 34, 22, 26, 100, 42, 14, 18, 92, 70, 66,
           54, 58, 46, 74, 62, 50, 38, 8, 80, 79] =
        dotOuterArgs (j + 1) (zetasPtr + 134#64) (ab 0) acc' := by
      rw [envGetList_map_symVal, hTArgs30]
      have hRNext : ab 0 + BitVec.ofNat 64 (11984 + 512 * j) + 512#64 =
          ab 0 + BitVec.ofNat 64 (11984 + 512 * (j + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (fun n => ab 0 + BitVec.ofNat 64 n) (by omega)
      have hTNext : ab 0 + BitVec.ofNat 64 (5808 + 512 * j) + 512#64 =
          ab 0 + BitVec.ofNat 64 (5808 + 512 * (j + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (fun n => ab 0 + BitVec.ofNat 64 n) (by omega)
      simp only [dotOuterArgs, List.map_cons, List.map_nil, SymVal.eval, hRNext, hTNext,
        hAddVec 13 (by decide), hAddVec 14 (by decide), hAddVec 15 (by decide),
        hAddVec 16 (by decide), hAddVec 17 (by decide), hAddVec 18 (by decide),
        hAddVec 19 (by decide), hAddVec 20 (by decide), hAddVec 21 (by decide),
        hAddVec 22 (by decide), hAddVec 23 (by decide), hAddVec 24 (by decide),
        hAddVec 25 (by decide), hAddVec 26 (by decide), hAddVec 27 (by decide),
        hAddVec 28 (by decide), hAddVec 29 (by decide), hAddVec 30 (by decide),
        hAddVec 31 (by decide)]
    rw [hTMap]; exact hC
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret] at hC ⊢
    have hFMap : envGetList (senv30'.map (SymVal.eval bases)) [109] = [.int .w64 (ab 0 + 25856#64)] := by
      simp only [envGetList, List.map_cons, List.map_nil, envGet_map_symVal, hFArgs30, SymVal.eval]
    rw [hFMap]; exact hC

private theorem step_b323_to_b331
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac}
    {t0 t1 t2 r0 r1 r2 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hLen0 : stack0.length = 25792)
    (hT0 : (stack0.drop 5808).take 512 = poly16ToBytes t0)
    (hT1 : (stack0.drop 6320).take 512 = poly16ToBytes t1)
    (hT2 : (stack0.drop 6832).take 512 = poly16ToBytes t2)
    (hR0 : (stack0.drop 11984).take 512 = poly16ToBytes r0)
    (hR1 : (stack0.drop 12496).take 512 = poly16ToBytes r1)
    (hR2 : (stack0.drop 13008).take 512 = poly16ToBytes r2)
    (hSpill0 : accSpillOk stack0 zeroPoly16)
    (hCont : ∀ stackF : List (BitVec 8),
      let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 t0 r0) (neonPolyNttMul16 t1 r1))
                             (neonPolyNttMul16 t2 r2)
      stackF.length = 25792 →
      (stackF.drop 20832).take 512 = poly16ToBytes dot16 →
      (∀ lo len, lo + len ≤ 25792 →
        (lo + len ≤ 2176 ∨ (2384 ≤ lo ∧ lo + len ≤ 20832) ∨ 23040 ≤ lo) →
        (stackF.drop lo).take len = (stack0.drop lo).take len) →
      (ptsTo (ab 0) .full stackF ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 331 [.int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 323 (dotOuterArgs 0 (zetasPtr + 134#64) (ab 0) zeroPoly16) [] := by
  -- j = 0
  refine step_b323_one_outer (tJ := t0) (rJ := r0) (acc := zeroPoly16) (j := 0) (by decide)
    hLen0 hT0 hR0 hSpill0 ?_
  intro stack1; dsimp only; intro hLen1 hSpill1 _ hPres1
  simp only [show 0 + 1 < 3 from by decide, ↓reduceIte]
  have hM0Size : (neonPolyNttMul16 t0 r0).size = 256 := by simp [neonPolyNttMul16]
  have hAcc1 : polyAdd16 zeroPoly16 (neonPolyNttMul16 t0 r0) = neonPolyNttMul16 t0 r0 :=
    polyAdd16_zero_left _ hM0Size
  rw [hAcc1] at hSpill1 ⊢
  -- j = 1
  have hT1' : (stack1.drop (5808 + 512 * 1)).take 512 = poly16ToBytes t1 := by
    rw [hPres1 _ _ (by omega) (Or.inr (Or.inl (by omega)))]; exact hT1
  have hR1' : (stack1.drop (11984 + 512 * 1)).take 512 = poly16ToBytes r1 := by
    rw [hPres1 _ _ (by omega) (Or.inr (Or.inl (by omega)))]; exact hR1
  refine step_b323_one_outer (tJ := t1) (rJ := r1) (acc := neonPolyNttMul16 t0 r0) (j := 1) (by decide)
    hLen1 hT1' hR1' hSpill1 ?_
  intro stack2; dsimp only; intro hLen2 hSpill2 _ hPres2
  simp only [show 1 + 1 < 3 from by decide, ↓reduceIte]
  -- j = 2
  have hT2' : (stack2.drop (5808 + 512 * 2)).take 512 = poly16ToBytes t2 := by
    rw [hPres2 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        hPres1 _ _ (by omega) (Or.inr (Or.inl (by omega)))]; exact hT2
  have hR2' : (stack2.drop (11984 + 512 * 2)).take 512 = poly16ToBytes r2 := by
    rw [hPres2 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        hPres1 _ _ (by omega) (Or.inr (Or.inl (by omega)))]; exact hR2
  refine step_b323_one_outer (tJ := t2) (rJ := r2)
    (acc := polyAdd16 (neonPolyNttMul16 t0 r0) (neonPolyNttMul16 t1 r1)) (j := 2) (by decide)
    hLen2 hT2' hR2' hSpill2 ?_
  intro stack3; dsimp only; intro hLen3 _ hAcc3 hPres3
  simp only [show ¬(2 + 1 < 3) from by omega, ↓reduceIte]
  exact hCont stack3 hLen3 hAcc3 (fun lo len hBnd hDisj => by
    rw [hPres3 lo len hBnd hDisj, hPres2 lo len hBnd hDisj, hPres1 lo len hBnd hDisj])

/-! ## Section 8: Segment A + B1 (`b317..b322 → b323`, `memcpy rHat` + `e2` copy + `m'` decompress + zero init) -/

private def stepOpWithW32 (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (lowW32 : Nat → BitVec 32) (op : Op) (senv : List SymVal) (sbufs : List SymBuf) :
    Option (List SymVal × List SymBuf) :=
  match op with
  | .load .w32 addrVar =>
      match symEnvGet senv addrVar, sbufs[0]? with
      | .ptr 0 off, some sb0 =>
          if Nat.blt off 144 && Nat.beq (off % 4) 0 && Nat.ble 144 sb0.len then
            match sb0.chunk16 with
            | some _ =>
                match lookupNat sb0.cache16 (16 * (off / 16)) with
                | none => some (.val (.int .w32 (lowW32 (off / 4))) :: senv, sbufs)
                | some _ => none
            | none => none
          else none
      | _, _ => none
  | _ => stepMlKemOp symMap allocaMap op senv sbufs

private def stepOpsWithW32 (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (lowW32 : Nat → BitVec 32) : List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      (stepOpWithW32 symMap allocaMap lowW32 op senv sbufs).bind fun p =>
        stepOpsWithW32 symMap allocaMap lowW32 rest p.1 p.2

private theorem stepOpsWithW32_append_some {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {lowW32 : Nat → BitVec 32}
    {ops1 ops2 : List Op} {senv0 senv1 senv2 : List SymVal} {sbufs0 sbufs1 sbufs2 : List SymBuf}
    (h1 : stepOpsWithW32 symMap allocaMap lowW32 ops1 senv0 sbufs0 = some (senv1, sbufs1))
    (h2 : stepOpsWithW32 symMap allocaMap lowW32 ops2 senv1 sbufs1 = some (senv2, sbufs2)) :
    stepOpsWithW32 symMap allocaMap lowW32 (ops1 ++ ops2) senv0 sbufs0 = some (senv2, sbufs2) := by
  induction ops1 generalizing senv0 sbufs0 with
  | nil => simp only [stepOpsWithW32, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons op tl ih =>
    simp only [List.cons_append, stepOpsWithW32, Option.bind_eq_some_iff] at h1 ⊢
    rcases h1 with ⟨p, hp, htl⟩
    exact ⟨p, hp, ih htl⟩

private theorem symBufStore_preserves_base_len_chunk16 {sb sb' : SymBuf} {w : MemW} {off : Nat} {sv : SymVal}
    (h : symBufStore sb w off sv = some sb') :
    sb'.base = sb.base ∧ (sb'.chunk16 = none ∨ sb'.chunk16 = sb.chunk16) := by
  unfold symBufStore at h
  split at h
  · split at h
    · split at h <;> injection h with hEq <;> subst hEq <;> first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr rfl⟩
    · split at h <;> injection h with hEq <;> subst hEq <;> exact ⟨rfl, Or.inl rfl⟩
    · injection h with hEq; subst hEq; exact ⟨rfl, Or.inl rfl⟩
  · cases h

private theorem stepMlKemOp_preserves_base_chunk16 {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {op : Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    (h : stepMlKemOp symMap allocaMap op senv sbufs = some (senv', sbufs')) :
    (∀ (i : Nat) (sb' : SymBuf), sbufs'[i]? = some sb' → ∃ sb : SymBuf, sbufs[i]? = some sb ∧ sb'.base = sb.base) ∧
    (∀ (sb' : SymBuf) (f : Nat → BitVec 128), sbufs'[0]? = some sb' → sb'.chunk16 = some f →
      ∃ sb : SymBuf, sbufs[0]? = some sb ∧ sb.chunk16 = some f) := by
  cases op with
  | store w addrVar valVar =>
    simp only [stepMlKemOp] at h
    cases hG : symEnvGet senv addrVar with
    | val _ | ptrPage _ _ | ptrPageOff _ _ => simp only [hG] at h; cases h
    | ptr bi off =>
      simp only [hG] at h
      cases hSb : sbufs[bi]? with
      | none => simp only [hSb, Option.bind_none] at h; cases h
      | some sb =>
        simp only [hSb, Option.bind_some] at h
        cases hSt : symBufStore sb w off (symEnvGet senv valVar) with
        | none => simp only [hSt, Option.map_none] at h; cases h
        | some sbNew =>
          simp only [hSt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have ⟨hBase, hCh⟩ := symBufStore_preserves_base_len_chunk16 hSt
          refine ⟨fun i sb' hi => ?_, fun sb' f hi hf => ?_⟩
          · by_cases hEq : i = bi
            · subst hEq
              have hLt : i < sbufs.length := by
                cases hL : decide (i < sbufs.length) with
                | true => exact of_decide_eq_true hL
                | false =>
                  have : sbufs[i]? = none := List.getElem?_eq_none (by have := of_decide_eq_false hL; omega)
                  rw [this] at hSb; cases hSb
              rw [List.getElem?_set_self hLt] at hi; cases hi
              exact ⟨sb, hSb, hBase⟩
            · rw [List.getElem?_set_ne (Ne.symm hEq)] at hi
              exact ⟨sb', hi, rfl⟩
          · by_cases hEq : 0 = bi
            · subst hEq
              have hLt : 0 < sbufs.length := by
                cases sbufs with
                | nil => simp at hSb
                | cons _ _ => simp
              rw [List.getElem?_set_self hLt] at hi; cases hi
              rcases hCh with hNone | hSame
              · rw [hNone] at hf; cases hf
              · exact ⟨sb, hSb, hSame.symm.trans hf⟩
            · rw [List.getElem?_set_ne (Ne.symm hEq)] at hi
              exact ⟨sb', hi, hf⟩
  | pure p argVars =>
    simp only [stepMlKemOp, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, hEq⟩; injection hEq with _ hS; subst hS
    exact ⟨fun i sb' hi => ⟨sb', hi, rfl⟩, fun sb' f hi hf => ⟨sb', hi, hf⟩⟩
  | load w addrVar =>
    simp only [stepMlKemOp] at h
    cases hG : symEnvGet senv addrVar with
    | val _ | ptrPage _ _ | ptrPageOff _ _ => simp only [hG] at h; cases h
    | ptr bi off =>
      simp only [hG] at h
      cases hSb : sbufs[bi]? with
      | none => simp only [hSb, Option.bind_none] at h; cases h
      | some sb =>
        simp only [hSb, Option.bind_some] at h
        cases hLd : symBufLoad sb w off with
        | none => simp only [hLd, Option.map_none] at h; cases h
        | some v =>
          simp only [hLd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact ⟨fun i sb' hi => ⟨sb', hi, rfl⟩, fun sb' f hi hf => ⟨sb', hi, hf⟩⟩
  | isaRaw id argVars =>
    simp only [stepMlKemOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, _, _, hEq⟩; injection hEq with _ hS; subst hS
    exact ⟨fun i sb' hi => ⟨sb', hi, rfl⟩, fun sb' f hi hf => ⟨sb', hi, hf⟩⟩
  | assert condVar =>
    simp only [stepMlKemOp] at h
    cases hG : symEnvGet senv condVar with
    | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => simp only [hG] at h; cases h
    | val v =>
      cases v with
      | bool b =>
        cases b with
        | false => simp only [hG] at h; cases h
        | true =>
          simp only [hG, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact ⟨fun i sb' hi => ⟨sb', hi, rfl⟩, fun sb' f hi hf => ⟨sb', hi, hf⟩⟩
      | _ => simp only [hG] at h; cases h
  | _ => simp only [stepMlKemOp] at h; cases h

private theorem val_decodeLE_w32_leBytes32 (v : BitVec 32) :
    Val.decodeLE .w32 (AsmCore.leBytes32 v) = .int .w32 v := by
  simp only [Val.decodeLE, AsmCore.leBytes32, AsmCore.word32OfBytesLE]
  congr 1
  bv_solve

private theorem arm64WpFuncM_of_stepOpsWithW32 {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {lowW32 : Nat → BitVec 32}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {m : BufMem} {F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hBuf0W32 : ∀ sb0 f, sbufs[0]? = some sb0 → sb0.chunk16 = some f →
      ∀ idx < 36, ((AsmCore.leBytes128 (f (idx / 4))).drop (4 * (idx % 4))).take 4 =
        AsmCore.leBytes32 (lowW32 idx))
    (hStep : stepOpsWithW32 symMap allocaMap lowW32 ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  induction ops generalizing senv sbufs m with
  | nil =>
    simp only [stepOpsWithW32, Option.some.injEq, Prod.mk.injEq] at hStep
    rcases hStep with ⟨rfl, rfl⟩
    exact hCont m hMatch
  | cons op tl ih =>
    simp only [stepOpsWithW32, Option.bind_eq_some_iff] at hStep
    rcases hStep with ⟨⟨senv1, sbufs1⟩, hOp, hTl⟩
    have hCons : ((op :: tl).map PromotedOp.orig ++ rest) =
        ([op].map PromotedOp.orig ++ (tl.map PromotedOp.orig ++ rest)) := rfl
    by_cases hIsW32 : ∃ addrVar, op = .load .w32 addrVar
    · rcases hIsW32 with ⟨addrVar, rfl⟩
      simp only [stepOpWithW32] at hOp
      cases hG : symEnvGet senv addrVar with
      | val _ | ptrPage _ _ | ptrPageOff _ _ => simp only [hG] at hOp; cases hOp
      | ptr bi off =>
        cases bi with
        | succ _ => simp only [hG] at hOp; cases hOp
        | zero =>
          simp only [hG] at hOp
          cases hSb0 : sbufs[0]? with
          | none => simp only [hSb0] at hOp; cases hOp
          | some sb0 =>
            simp only [hSb0] at hOp
            by_cases hCond : Nat.blt off 144 && Nat.beq (off % 4) 0 && Nat.ble 144 sb0.len
            · simp only [hCond, ↓reduceIte] at hOp
              cases hCh0 : sb0.chunk16 with
              | none => simp only [hCh0] at hOp; cases hOp
              | some f0 =>
                simp only [hCh0] at hOp
                cases hLk0 : lookupNat sb0.cache16 (16 * (off / 16)) with
                | some _ => simp only [hLk0] at hOp; cases hOp
                | none =>
                  simp only [hLk0, Option.some.injEq, Prod.mk.injEq] at hOp
                  rcases hOp with ⟨rfl, rfl⟩
                  have hOffLt : off < 144 := by
                    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at hCond; omega
                  have hOffMod : off % 4 = 0 := by
                    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at hCond; omega
                  have hLen144 : 144 ≤ sb0.len := by
                    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at hCond; omega
                  cases sbufs with
                  | nil => simp at hSb0
                  | cons sbHead sbTail =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hSb0
                    subst hSb0
                    rcases symBufsMatch_cons_elim hMatch with ⟨c0, mTail, hmEq, hc0, hmTail⟩
                    subst hmEq
                    rcases hc0 with ⟨bs0, hc0Eq, hLen0, hBnd0, hConst0, hC160, hC80, hChunk0⟩
                    subst hc0Eq
                    have hBase0 : sbHead.base = bases 0 := hBases 0 sbHead rfl
                    have hChunk16Eq := hChunk0 f0 (off / 16) hCh0 hLk0 (by omega)
                    have hSlice4 : (bs0.drop off).take 4 = AsmCore.leBytes32 (lowW32 (off / 4)) := by
                      have hSub : (bs0.drop off).take 4 =
                          (((bs0.drop (16 * (off / 16))).take 16).drop (4 * ((off / 4) % 4))).take 4 := by
                        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
                        congr 2; omega
                      rw [hSub, hChunk16Eq]
                      have hW := hBuf0W32 sbHead f0 rfl hCh0 (off / 4) (by omega)
                      have hQ : (off / 4) / 4 = off / 16 := by omega
                      rw [hQ] at hW
                      exact hW
                    have hSplit := ptsTo_split_window_dq sbHead.base sbHead.dq bs0 off 4
                      (by omega) (by omega)
                    have hLen4 : ((bs0.drop off).take 4).length = (MemW.w32).bytes := by
                      rw [hSlice4]; exact AtomSep.length_leBytes32 _
                    have hAddrEval : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                        sbHead.base + BitVec.ofNat 64 off := by
                      rw [envGet_map_symVal, hG, hBase0]
                      cases off with
                      | zero => simp [SymVal.eval, Val.as64]
                      | succ _ => rfl
                    simp only [List.map_cons, List.cons_append, evalPromotedOps, hAddrEval]
                    refine (by
                      simp only [interpBufMem_arm64_init]
                      rw [hSplit]; sep_perm :
                      (interpBufMem arm64V4Arch.logic (.init sbHead.base sbHead.dq bs0 :: mTail) ∗ F) ⊢
                      (ptsTo (sbHead.base + BitVec.ofNat 64 off) sbHead.dq ((bs0.drop off).take 4) ∗
                       (ptsTo sbHead.base sbHead.dq (bs0.take off) ∗
                        ptsTo (sbHead.base + BitVec.ofNat 64 (off + 4)) sbHead.dq (bs0.drop (off + 4)) ∗
                        interpBufMem arm64V4Arch.logic mTail ∗ F))).trans ?_
                    refine wpFuncM_load_ptsTo arm64V4Arch envCtx cfg (fun o _ => onExit o) (w := .w32)
                      (a := sbHead.base + BitVec.ofNat 64 off) (dq := sbHead.dq)
                      (bs := (bs0.drop off).take 4) hLen4 ?_
                    rw [hSlice4, val_decodeLE_w32_leBytes32]
                    have hRejoin :
                        ((ptsTo sbHead.base sbHead.dq (bs0.take off) ∗
                          ptsTo (sbHead.base + BitVec.ofNat 64 (off + 4)) sbHead.dq (bs0.drop (off + 4)) ∗
                          interpBufMem arm64V4Arch.logic mTail ∗ F) ∗
                         ptsTo (sbHead.base + BitVec.ofNat 64 off) sbHead.dq (AsmCore.leBytes32 (lowW32 (off / 4)))) ⊢
                        (interpBufMem arm64V4Arch.logic (.init sbHead.base sbHead.dq bs0 :: mTail) ∗ F) := by
                      simp only [interpBufMem_arm64_init]
                      rw [← hSlice4, hSplit]; sep_perm
                    have hEnvCons : Val.int W.w32 (lowW32 (off / 4)) :: senv.map (SymVal.eval bases) =
                        (.val (.int .w32 (lowW32 (off / 4))) :: senv).map (SymVal.eval bases) := rfl
                    rw [hEnvCons]
                    exact hRejoin.trans (ih hBases hBuf0W32 hTl
                      (symBufsMatch_cons ⟨bs0, rfl, hLen0, hBnd0, hConst0, hC160, hC80, hChunk0⟩ hmTail))
            · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hOp; cases hOp
    · have hOpMl : stepMlKemOp symMap allocaMap op senv sbufs = some (senv1, sbufs1) := by
        cases op with
        | load w addrVar =>
          cases w with
          | w32 => exact absurd ⟨addrVar, rfl⟩ hIsW32
          | _ => exact hOp
        | _ => exact hOp
      rw [hCons]
      have hFast : stepMlKemOpsFast symMap allocaMap [op] senv sbufs = some (senv1, sbufs1) := by
        rw [stepMlKemOpsFast_eq]; simp only [stepMlKemOps, Option.bind_eq_some_iff]
        exact ⟨(senv1, sbufs1), hOpMl, rfl⟩
      have ⟨hPB, hPC⟩ := stepMlKemOp_preserves_base_chunk16 hOpMl
      refine arm64WpFuncM_of_stepMlKemOpsFast hBases hSym hAlloca hFast hMatch fun m1 hM1 => ?_
      exact ih (fun i sb1 hi => by rcases hPB i sb1 hi with ⟨sb, hsb, hEq⟩; rw [hEq]; exact hBases i sb hsb)
        (fun sb1 f hi hf => by rcases hPC sb1 f hi hf with ⟨sb, hsb, hch⟩; exact hBuf0W32 sb f hsb hch)
        hTl hM1

private theorem stepOpsWithW32_of_chunked {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {lowW32 : Nat → BitVec 32}
    {opsFlat ops : List Op} {senvFlat senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    (hOps : opsFlat = ops) (hEnv : senvFlat = senv)
    (hStep : stepOpsWithW32 symMap allocaMap lowW32 opsFlat senvFlat sbufs = some (senv', sbufs')) :
    stepOpsWithW32 symMap allocaMap lowW32 ops senv sbufs = some (senv', sbufs') := by
  rw [← hOps, ← hEnv]; exact hStep

section W32MetaStepper
open Lean (Expr MetaM mkAppN mkApp mkConst mkNatLit)

private meta def proveStepOpsWithW32 (symMap allocaMap lowW32 opsExpr senv0 sbufs0 : Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  let chunks ← splitOpsByStore opsExpr
  let somePair (senv sbufs : Expr) : Expr :=
    let prodTy := mkAppN (mkConst ``Prod [0, 0]) #[
      mkApp (mkConst ``List [0]) (mkConst ``SymVal),
      mkApp (mkConst ``List [0]) (mkConst ``SymBuf)]
    let pair := mkAppN (mkConst ``Prod.mk [0, 0]) #[
      mkApp (mkConst ``List [0]) (mkConst ``SymVal),
      mkApp (mkConst ``List [0]) (mkConst ``SymBuf),
      senv, sbufs]
    mkAppN (mkConst ``Option.some [0]) #[prodTy, pair]
  let mut senvCur := senv0
  let mut sbufsCur := sbufs0
  let mut opsAcc : Option Expr := none
  let mut prfAcc : Option Expr := none
  for (cOps, pushes, hasStore) in chunks do
    let callE := mkAppN (mkConst ``stepOpsWithW32) #[symMap, allocaMap, lowW32, cOps, senvCur, sbufsCur]
    let resW := (← Lean.Meta.whnf callE).consumeMData
    if !resW.isAppOfArity ``Option.some 2 then
      throwError "proveStepOpsWithW32: expected Option.some, got {resW}"
    let pairW := (← Lean.Meta.whnf (resW.getAppArgs[1]!)).consumeMData
    if !pairW.isAppOfArity ``Prod.mk 4 then
      throwError "proveStepOpsWithW32: expected Prod.mk, got {pairW}"
    let pairArgs := pairW.getAppArgs
    let senvNext ← normSymValList (some pushes) pairArgs[2]!
    let sbufsNext ← if hasStore then normSymBufList pairArgs[3]! else pure sbufsCur
    let cPrf ← Lean.Meta.mkEqRefl (somePair senvNext sbufsNext)
    match opsAcc, prfAcc with
    | none, none =>
      opsAcc := some cOps
      prfAcc := some cPrf
    | some prevOps, some prevPrf =>
      let combPrf := mkAppN (mkConst ``stepOpsWithW32_append_some) #[
        symMap, allocaMap, lowW32, prevOps, cOps, senv0, senvCur, senvNext,
        sbufs0, sbufsCur, sbufsNext, prevPrf, cPrf]
      opsAcc := some (← Lean.Meta.mkAppM ``HAppend.hAppend #[prevOps, cOps])
      prfAcc := some combPrf
    | _, _ => unreachable!
    senvCur := senvNext
    sbufsCur := sbufsNext
  return (opsAcc.get!, senvCur, sbufsCur, prfAcc.get!)

private meta def tacStepOpsWithW32 : Lean.Elab.Tactic.TacticM Unit := do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  mvarId.withContext do
    let target := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
    if !target.isAppOfArity ``Eq 3 then
      throwError "tacStepOpsWithW32: expected Eq, got {target}"
    let lhs := (target.getAppArgs[1]!).consumeMData
    if !lhs.isAppOfArity ``stepOpsWithW32 6 then
      throwError "tacStepOpsWithW32: expected stepOpsWithW32, got {lhs}"
    let lArgs := lhs.getAppArgs
    let symMap := lArgs[0]!
    let allocaMap := lArgs[1]!
    let lowW32 := lArgs[2]!
    let opsExpr := lArgs[3]!
    let senvOrig := lArgs[4]!
    let sbufsOrig := lArgs[5]!
    let senv0 ← normSymValList none senvOrig
    let sbufs0 ← normSymBufList sbufsOrig
    let (opsFlat, senv', sbufs', hStep) ← proveStepOpsWithW32 symMap allocaMap lowW32 opsExpr senv0 sbufs0
    let hOps ← Lean.Meta.mkEqRefl opsExpr
    let hEnv ← Lean.Meta.mkEqRefl senv0
    let prf := mkAppN (mkConst ``stepOpsWithW32_of_chunked) #[
      symMap, allocaMap, lowW32, opsFlat, opsExpr, senv0, senvOrig, senv', sbufs0, sbufs',
      hOps, hEnv, hStep]
    let ok ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) target
    if !ok then
      throwError "tacStepOpsWithW32: result type mismatch:\n{← Lean.Meta.inferType prf}\nvs\n{target}"
    mvarId.assign prf

end W32MetaStepper

private def decaps768E2SrcChunk (k : Fin 32) : Nat :=
  if k.val < 30 then 89 + k.val else if k.val = 30 then 120 else 122

private def decaps768MSpillSlot (k : Fin 32) : Nat :=
  match k.val with
  | 0 => 3 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 6 | 5 => 7 | 6 => 9 | 7 => 8
  | 8 => 10 | 9 => 11 | 10 => 13 | 11 => 12 | 12 => 14 | 13 => 15 | 14 => 16 | 15 => 17
  | 16 => 19 | 17 => 18 | 18 => 20 | 19 => 21 | 20 => 23 | 21 => 22 | 22 => 24 | 23 => 25
  | 24 => 27 | 25 => 26 | 26 => 29 | 27 => 30 | 28 => 33 | 29 => 28 | 30 => 32 | _ => 31

private def hwDecompress1Word32 (w : BitVec 32) : BitVec 128 :=
  dup8x16 1665#16 &&&
    ~~~(simdCmeqZero8h
      (simdSshl8h (dup8x16 ((w.zeroExtend 64).truncate 16))
        0xfff9fffafffbfffcfffdfffe00ff0000#128 &&&
        5192376087906286159508272029171713#128))

private theorem sshl_cst5c0_eq (v : BitVec 128) :
    simdSshl8h v 0xfff9fffafffbfffcfffdfffe00ff0000#128 =
      simdSshl8h v 0xfff9fffafffbfffcfffdfffeffff0000#128 := by
  unfold simdSshl8h
  congr 1; funext j; fin_cases j <;> rfl

private theorem hwDecompress1Word32_zeroExtend (b : BitVec 8) :
    hwDecompress1Word32 (b.zeroExtend 32) = hwDecompress1ByteVec b := by
  have hExt : ((b.zeroExtend 32).zeroExtend 64).truncate 16 = b.zeroExtend 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hb : b.toNat < 256 := b.isLt
    omega
  have hOne : (5192376087906286159508272029171713#128 : BitVec 128) = dup8x16 1#16 := by decide
  simp only [hwDecompress1Word32, hwDecompress1ByteVec, neonDecompress1_8h, sshl_cst5c0_eq, hExt, hOne]

private theorem off5c0Atom_bytes_eq :
    libcrux_ml_kem_cst16_off5c0Atom.bytes =
      AsmCore.leBytes128 0xfff9fffafffbfffcfffdfffe00ff0000#128 := by
  decide

private theorem decaps768MSpillBytes_slot (m' : List (BitVec 8)) (k : Fin 32) :
    ((decaps768MSpillBytes m').drop (4 * (decaps768MSpillSlot k - 2))).take 4 =
      AsmCore.leBytes32 ((m'.getD k.val 0#8).zeroExtend 32) := by
  have hSlice4 : ∀ (i : Nat) (xs : List (List (BitVec 8))),
      (∀ x ∈ xs, x.length = 4) → (hi : i < xs.length) →
      (xs.flatten.drop (4 * i)).take 4 = xs[i] := by
    intro i xs
    induction xs generalizing i with
    | nil => intro _ hi; simp at hi
    | cons hd tl ih =>
      intro hL hi
      have hHd : hd.length = 4 := hL hd (List.mem_cons_self ..)
      have hTl : ∀ x ∈ tl, x.length = 4 := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      cases i with
      | zero =>
        simp only [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      | succ j =>
        simp only [List.flatten_cons, List.getElem_cons_succ]
        rw [List.drop_append, hHd, List.drop_of_length_le (by omega), List.nil_append]
        have hSub : 4 * (j + 1) - 4 = 4 * j := by omega
        rw [hSub]
        exact ih j hTl (by simp at hi; omega)
  let w := fun i => AsmCore.leBytes32 ((m'.getD i 0#8).zeroExtend 32)
  let ws : List (List (BitVec 8)) :=
    [w 1, w 0, w 3, w 2, w 4, w 5, w 7, w 6,
     w 8, w 9, w 11, w 10, w 12, w 13, w 14, w 15,
     w 17, w 16, w 18, w 19, w 21, w 20, w 22, w 23,
     w 25, w 24, w 29, w 26, w 27, w 31, w 30, w 28]
  have hFlat : decaps768MSpillBytes m' = ws.flatten := by
    change w 1 ++ w 0 ++ w 3 ++ w 2 ++ w 4 ++ w 5 ++ w 7 ++ w 6 ++
      w 8 ++ w 9 ++ w 11 ++ w 10 ++ w 12 ++ w 13 ++ w 14 ++ w 15 ++
      w 17 ++ w 16 ++ w 18 ++ w 19 ++ w 21 ++ w 20 ++ w 22 ++ w 23 ++
      w 25 ++ w 24 ++ w 29 ++ w 26 ++ w 27 ++ w 31 ++ w 30 ++ w 28 = ws.flatten
    simp only [ws, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hWsLen : ws.length = 32 := rfl
  have hWLen : ∀ x ∈ ws, x.length = 4 := by
    intro x hx
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact AtomSep.length_leBytes32 _
  rw [hFlat]
  fin_cases k <;> exact hSlice4 _ ws hWLen (by rw [hWsLen]; decide)

private theorem b317_to_b322_ops_step (ab0 ro5c0Ptr : BitVec 64) (dq5c0 : Dfrac)
    (s0 r0Ptr s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fpPtr : SymVal)
    (f0 : Nat → BitVec 128) (lowW32 : Nat → BitVec 32) :
    let symM : SymId → Option SymVal := fun
      | 46 => some (.ptr 1 0)
      | 11 => some (.ptr 2 0)
      | _ => none
    let allocaM : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    let sbStack0 : SymBuf := { base := ab0, len := 25792, chunk16 := some f0 }
    let sbOff5c0 : SymBuf := { base := ro5c0Ptr, len := 16, dq := dq5c0, cache16 := [(0, 0xfff9fffafffbfffcfffdfffe00ff0000#128)] }
    let senv17 : List SymVal := [s0, r0Ptr, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, fpPtr]
    ∃ senv17' cache17 senv18' cache18 senv19' cache19 senv20' cache20 senv21' cache21 senv22' cache22,
      stepOpsWithW32 symM allocaM lowW32 ((decaps768Blk 317).ops.drop 12) senv17 [sbStack0, sbOff5c0] =
        some (senv17', [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache17 }, sbOff5c0]) ∧
      stepOpsWithW32 symM allocaM lowW32 (decaps768Blk 318).ops
        (([84, 3, 103, 114, 52, 61, 13, 2, 19, 11, 0, 12, 9, 1, 14, 79, 97].map (symEnvGet senv17')).reverse)
        [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache17 }, sbOff5c0] =
        some (senv18', [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache18 }, sbOff5c0]) ∧
      stepOpsWithW32 symM allocaM lowW32 (decaps768Blk 319).ops
        (([108, 106, 105, 104, 103, 21, 1, 60, 14, 100, 4, 32, 10, 7, 3, 42, 93, 12].map (symEnvGet senv18')).reverse)
        [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache18 }, sbOff5c0] =
        some (senv19', [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache19 }, sbOff5c0]) ∧
      stepOpsWithW32 symM allocaM lowW32 (decaps768Blk 320).ops
        (([115, 3, 114, 113, 112, 111, 1, 2, 11, 107, 106, 0, 16, 10, 13, 99, 98].map (symEnvGet senv19')).reverse)
        [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache19 }, sbOff5c0] =
        some (senv20', [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache20 }, sbOff5c0]) ∧
      stepOpsWithW32 symM allocaM lowW32 (decaps768Blk 321).ops
        (([108, 6, 106, 105, 104, 103, 16, 5, 99, 98, 1, 15, 3, 4, 0, 14, 2, 93, 92].map (symEnvGet senv20')).reverse)
        [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache20 }, sbOff5c0] =
        some (senv21', [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache21 }, sbOff5c0]) ∧
      stepOpsWithW32 symM allocaM lowW32 (decaps768Blk 322).ops
        (([90, 47, 88, 87, 35, 0, 39, 82, 36, 73, 72].map (symEnvGet senv21')).reverse)
        [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache21 }, sbOff5c0] =
        some (senv22', [{ base := ab0, len := 25792, chunk16 := some f0, cache16 := cache22 }, sbOff5c0]) ∧
      (cache22.map Prod.fst).all (fun o =>
        decide ((2176 ≤ o ∧ o < 2384) ∨ (19296 ≤ o ∧ o < 19808) ∨
                (20832 ≤ o ∧ o < 21344) ∨ (24576 ≤ o ∧ o < 25088))) = true ∧
      ((List.finRange 32).map (fun k => lookupNat cache22 (24576 + 16 * k.val)) =
        (List.finRange 32).map (fun k => some (f0 (decaps768E2SrcChunk k)))) ∧
      ((List.finRange 32).map (fun k => lookupNat cache22 (19296 + 16 * k.val)) =
        (List.finRange 32).map (fun k => some (hwDecompress1Word32 (lowW32 (decaps768MSpillSlot k))))) ∧
      ((List.finRange 13).map (fun k => lookupNat cache22 (2368 - 16 * k.val)) =
        (List.finRange 13).map (fun _ => some (0#128 : BitVec 128))) ∧
      [88, 87, 86, 85, 84, 1, 82, 42, 45, 3, 6, 81, 12, 48, 51, 27, 21, 33, 15, 18, 36, 24,
       30, 39, 9, 54, 79, 78].map (symEnvGet senv22') =
        [ .val (.int .w64 0#64), .ptr 2 0, r0Ptr, fpPtr,
          .val (.v128 0#128), .val (.v128 0#128), .ptr 0 5808,
          .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
          .val (.int .w64 62209#64), .val (.v128 0#128),
          .val (.v128 0#128), .val (.v128 0#128),
          .val (.v128 0#128), .val (.v128 0#128),
          .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
          .val (.v128 0#128), .val (.v128 0#128),
          .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
          .val (.int .w64 3329#64), .ptr 0 22528 ] := by
  dsimp only
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · run_tac tacStepOpsWithW32
  · run_tac tacStepOpsWithW32
  · run_tac tacStepOpsWithW32
  · run_tac tacStepOpsWithW32
  · run_tac tacStepOpsWithW32
  · run_tac tacStepOpsWithW32
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem b317_ops_split :
    (decaps768Blk 317).ops.map PromotedOp.orig =
      ((decaps768Blk 317).ops.take 11).map .orig ++
        (.orig (.call 0 1 [5, 3, 7]) :: (((decaps768Blk 317).ops.drop 12).map .orig ++ [])) := by
  have h11 : ((decaps768Blk 317).ops.drop 11).take 1 = [.call 0 1 [5, 3, 7]] := rfl
  have hEq : (decaps768Blk 317).ops =
      (decaps768Blk 317).ops.take 11 ++
        (((decaps768Blk 317).ops.drop 11).take 1 ++ (decaps768Blk 317).ops.drop 12) := by
    let xs := (decaps768Blk 317).ops
    calc xs = xs.take 11 ++ xs.drop 11 := (List.take_append_drop 11 xs).symm
      _ = xs.take 11 ++ ((xs.drop 11).take 1 ++ (xs.drop 11).drop 1) := by
          rw [List.take_append_drop 1 (xs.drop 11)]
      _ = xs.take 11 ++ ((xs.drop 11).take 1 ++ xs.drop 12) := by rw [List.drop_drop]
  conv_lhs => rw [hEq]
  rw [h11]
  simp only [List.map_append, List.map_cons, List.cons_append, List.nil_append, List.append_nil]

private theorem b317_term_eq :
    (decaps768Blk 317).term =
      .br 318 [84, 3, 103, 114, 52, 61, 13, 2, 19, 11, 0, 12, 9, 1, 14, 79, 97] := rfl
private theorem b318_term_eq :
    (decaps768Blk 318).term =
      .br 319 [108, 106, 105, 104, 103, 21, 1, 60, 14, 100, 4, 32, 10, 7, 3, 42, 93, 12] := rfl
private theorem b319_term_eq :
    (decaps768Blk 319).term =
      .br 320 [115, 3, 114, 113, 112, 111, 1, 2, 11, 107, 106, 0, 16, 10, 13, 99, 98] := rfl
private theorem b320_term_eq :
    (decaps768Blk 320).term =
      .br 321 [108, 6, 106, 105, 104, 103, 16, 5, 99, 98, 1, 15, 3, 4, 0, 14, 2, 93, 92] := rfl
private theorem b321_term_eq :
    (decaps768Blk 321).term =
      .br 322 [90, 47, 88, 87, 35, 0, 39, 82, 36, 73, 72] := rfl
private theorem b322_term_eq :
    (decaps768Blk 322).term =
      .br 323 [88, 87, 86, 85, 84, 1, 82, 42, 45, 3, 6, 81, 12, 48, 51, 27, 21, 33, 15, 18, 36,
        24, 30, 39, 9, 54, 79, 78] := rfl

private theorem b317_eval_pre_memcpy (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 (keptAllocaPlan 25792)) symAddr ab tls 317
      [.int .w64 (ab 0 + 25856#64)] [] =
    FuncM.call 0 1 [.int .w64 (ab 0 + 8192#64 + 3792#64), .int .w64 (ab 0 + 16384#64 + 2912#64), .int .w64 1536#64]
      (fun rets =>
        evalPromotedOps symAddr ab tls (((decaps768Blk 317).ops.drop 12).map .orig ++ [])
          (rets.reverse ++
           [.int .w64 (ab 0 + 8192#64 + 3792#64), .int .w64 3792#64, .int .w64 (ab 0 + 8192#64),
            .int .w64 (ab 0 + 16384#64 + 2912#64), .int .w64 2912#64,
            .int .w64 (ab 0 + 8192#64 + 3792#64), .int .w64 3792#64,
            .int .w64 1536#64, .int .w32 1536#32, .int .w64 (ab 0 + 16384#64),
            .int .w64 (ab 0 + 8192#64), .int .w64 (ab 0 + 25856#64)]) []
          (fun env' regs' => evalPromotedTerm
            (.br 318 [84, 3, 103, 114, 52, 61, 13, 2, 19, 11, 0, 12, 9, 1, 14, 79, 97]) env' regs')) := by
  rw [evalPromotedBlockStep_decaps768 symAddr ab tls 317 (by decide), b317_ops_split, b317_term_eq]
  rfl

private theorem step_b317_to_b323
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {ro5c0Ptr zetasPtr : BitVec 64} {dq5c0 : Dfrac}
    {e2 : Poly16} {r0 r1 r2 : Poly16} {m' : List (BitVec 8)} {stack0 : List (BitVec 8)} {F : SepProp}
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hSym11 : envCtx.symAddr 11 = zetasPtr + 134#64)
    (hSym46 : envCtx.symAddr 46 = ro5c0Ptr)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 25792)
    (hmLen : m'.length = 32)
    (hMSpill0 : (stack0.drop 8).take 128 = decaps768MSpillBytes m')
    (hE20 : ∀ k : Fin 32,
      (stack0.drop (16 * decaps768E2SrcChunk k)).take 16 = AsmCore.leBytes128 (PolyVec128 e2 k))
    (hR0 : (stack0.drop 19296).take 512 = poly16ToBytes r0)
    (hR1 : (stack0.drop 19808).take 512 = poly16ToBytes r1)
    (hR2 : (stack0.drop 20320).take 512 = poly16ToBytes r2)
    (hCont : ∀ stackF : List (BitVec 8),
      let msg16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
      stackF.length = 25792 →
      (stackF.drop 11984).take 512 = poly16ToBytes r0 →
      (stackF.drop 12496).take 512 = poly16ToBytes r1 →
      (stackF.drop 13008).take 512 = poly16ToBytes r2 →
      (stackF.drop 19296).take 512 = poly16ToBytes msg16 →
      (stackF.drop 24576).take 512 = poly16ToBytes e2 →
      accSpillOk stackF zeroPoly16 →
      (∀ lo len, lo + len ≤ 25792 →
        (lo + len ≤ 2176 ∨ (2384 ≤ lo ∧ lo + len ≤ 11984) ∨
         (13520 ≤ lo ∧ lo + len ≤ 19296) ∨ 25088 ≤ lo) →
        (stackF.drop lo).take len = (stack0.drop lo).take len) →
      (ptsTo (ab 0) .full stackF ∗ ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 323 (dotOuterArgs 0 (zetasPtr + 134#64) (ab 0) zeroPoly16) []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 317 [.int .w64 (ab 0 + 25856#64)] [] := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [b317_eval_pre_memcpy]
  have h11984 : ab 0 + 8192#64 + 3792#64 = ab 0 + 11984#64 := by
    rw [BitVec.add_assoc]; rfl
  have h19296 : ab 0 + 16384#64 + 2912#64 = ab 0 + 19296#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h11984, h19296]
  -- Op 11: memcpy(ab 0 + 11984, ab 0 + 19296, 1536)
  refine arm64WpFuncM_memcpy_stack (dstOff := 11984) (srcOff := 19296) (len := 1536)
    hMemcpy (by rw [hLen0]; exact hAb) (by rw [hLen0]; decide) (by omega) (by omega) (by omega) ?_
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  let stack1 := updateSlice stack0 11984 ((stack0.drop 19296).take 1536)
  have hSrcLen : ((stack0.drop 19296).take 1536).length = 1536 := by simp [hLen0]
  have hLen1 : stack1.length = 25792 := by
    dsimp only [stack1]; rw [updateSlice_length (by omega), hLen0]
  have hPres1 : ∀ lo len, lo + len ≤ 25792 → (lo + len ≤ 11984 ∨ 13520 ≤ lo) →
      (stack1.drop lo).take len = (stack0.drop lo).take len := by
    intro lo len hBnd hDisj
    rcases hDisj with hL | hR
    · exact updateSlice_slice_disjoint_left (by omega) hL
    · exact updateSlice_slice_disjoint_right (by omega) (by omega)
  have hCopied1 : (stack1.drop 11984).take 1536 =
      poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2 := by
    have hEq := updateSlice_slice_eq (bs := stack0) (off := 11984) (n := 1536) hSrcLen (by omega)
    rw [hEq]
    have hSplit1 : (stack0.drop 19296).take 1536 =
        (stack0.drop 19296).take 512 ++ ((stack0.drop 19808).take 512 ++ (stack0.drop 20320).take 512) := by
      have ha : (stack0.drop 19296).take 1536 =
          ((stack0.drop 19296).take 1536).take 512 ++ ((stack0.drop 19296).take 1536).drop 512 :=
        (List.take_append_drop 512 _).symm
      have hb : ((stack0.drop 19296).take 1536).drop 512 =
          (stack0.drop 19808).take 1024 := by
        rw [List.drop_take, List.drop_drop]
      have hc : (stack0.drop 19808).take 1024 =
          ((stack0.drop 19808).take 1024).take 512 ++ ((stack0.drop 19808).take 1024).drop 512 :=
        (List.take_append_drop 512 _).symm
      rw [ha, hb, hc, List.take_take, Nat.min_eq_left (by decide),
          List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop]
    rw [hSplit1, hR0, hR1, hR2, List.append_assoc]
  -- Prepare 2-buffer symbolic state: [sbStack1, sbOff5c0]
  let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE stack1 (16 * k)
  let lowW32 : Nat → BitVec 32 := fun idx => word32OfBytesLE stack1 (4 * idx)
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 | 1 => ro5c0Ptr | 2 => zetasPtr + 134#64 | _ => 0#64
  let symM : SymId → Option SymVal := fun | 46 => some (.ptr 1 0) | 11 => some (.ptr 2 0) | _ => none
  let allocaM : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  let sbStack0 : SymBuf := { base := ab 0, len := 25792, chunk16 := some f0 }
  let sbOff5c0 : SymBuf := { base := ro5c0Ptr, len := 16, dq := dq5c0, cache16 := [(0, 0xfff9fffafffbfffcfffdfffe00ff0000#128)] }
  have hBasesMk : ∀ cache, ∀ i sb,
      ([{ base := ab 0, len := 25792, chunk16 := some f0, cache16 := cache }, sbOff5c0] : List SymBuf)[i]? = some sb →
      sb.base = bases i := by
    intro cache i sb hi
    cases i with
    | zero => simp at hi; subst hi; rfl
    | succ i => cases i with
      | zero => simp at hi; subst hi; rfl
      | succ _ => simp at hi
  have hSym : ∀ s sv, symM s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro s sv hs
    dsimp only [symM] at hs
    split at hs
    · cases hs; simp [SymVal.eval, bases, hSym46]
    · cases hs; simp [SymVal.eval, bases, hSym11]
    · cases hs
  have hAlloca : ∀ slot sv, allocaM slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hs; cases slot with | zero => simp [allocaM] at hs; subst hs; rfl | succ _ => simp [allocaM] at hs
  have hBuf0W32 : ∀ cache, ∀ sb0 f,
      ([{ base := ab 0, len := 25792, chunk16 := some f0, cache16 := cache }, sbOff5c0] : List SymBuf)[0]? = some sb0 →
      sb0.chunk16 = some f →
      ∀ idx < 36, ((AsmCore.leBytes128 (f (idx / 4))).drop (4 * (idx % 4))).take 4 =
        AsmCore.leBytes32 (lowW32 idx) := by
    intro cache sb0 f h0 hch idx hidx
    simp at h0; subst h0; simp at hch; subst hch
    dsimp only [f0, lowW32]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
        show 16 * (idx / 4) + 4 * (idx % 4) = 4 * idx by omega]
    exact (AtomSep.Pure.leBytes32_word32OfBytesLE (xs := stack1) (off := 4 * idx) (by omega)).symm
  have hPreBuf :
      (ptsTo (ab 0) .full stack1 ∗ ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack1, .init ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine hPreBuf.trans ?_
  have hM0 : SymBufsMatch [sbStack0, sbOff5c0]
      [.init (ab 0) .full stack1, .init ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes] := by
    refine symBufsMatch_cons (symBuf_matches_chunk16 hLen1) (symBufsMatch_cons ?_ symBufsMatch_nil)
    rw [off5c0Atom_bytes_eq]
    exact symBuf_matches_one16
  have hStepAll := b317_to_b322_ops_step (ab 0) ro5c0Ptr dq5c0
    (.val (.int .w64 (ab 0 + 11984#64)))
    (.val (.int .w64 (ab 0 + 11984#64)))
    (.val (.int .w64 3792#64)) (.val (.int .w64 (ab 0 + 8192#64)))
    (.val (.int .w64 (ab 0 + 19296#64))) (.val (.int .w64 2912#64))
    (.val (.int .w64 (ab 0 + 11984#64))) (.val (.int .w64 3792#64))
    (.val (.int .w64 1536#64)) (.val (.int .w32 1536#32))
    (.val (.int .w64 (ab 0 + 16384#64))) (.val (.int .w64 (ab 0 + 8192#64)))
    (.val (.int .w64 (ab 0 + 25856#64))) f0 lowW32
  rcases hStepAll with ⟨senv17', cache17, senv18', cache18, senv19', cache19, senv20', cache20,
    senv21', cache21, senv22', cache22, hS17, hS18, hS19, hS20, hS21, hS22,
    hKeys22, hE2Lk, hMsgLk, hZeroLk, hArgs22⟩
  -- Step b317[12..126]
  refine arm64WpFuncM_of_stepOpsWithW32 (bases := bases) (hBasesMk []) hSym hAlloca (hBuf0W32 []) hS17 hM0 ?_
  intro m17 hM17
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  -- Step b318
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 318 (by decide), b318_term_eq,
      envGetList_map_symVal, ← List.map_reverse, ← List.append_nil ((decaps768Blk 318).ops.map PromotedOp.orig)]
  refine arm64WpFuncM_of_stepOpsWithW32 (bases := bases) (hBasesMk cache17) hSym hAlloca (hBuf0W32 cache17) hS18 hM17 ?_
  intro m18 hM18
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  -- Step b319
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 319 (by decide), b319_term_eq,
      envGetList_map_symVal, ← List.map_reverse, ← List.append_nil ((decaps768Blk 319).ops.map PromotedOp.orig)]
  refine arm64WpFuncM_of_stepOpsWithW32 (bases := bases) (hBasesMk cache18) hSym hAlloca (hBuf0W32 cache18) hS19 hM18 ?_
  intro m19 hM19
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  -- Step b320
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 320 (by decide), b320_term_eq,
      envGetList_map_symVal, ← List.map_reverse, ← List.append_nil ((decaps768Blk 320).ops.map PromotedOp.orig)]
  refine arm64WpFuncM_of_stepOpsWithW32 (bases := bases) (hBasesMk cache19) hSym hAlloca (hBuf0W32 cache19) hS20 hM19 ?_
  intro m20 hM20
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  -- Step b321
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 321 (by decide), b321_term_eq,
      envGetList_map_symVal, ← List.map_reverse, ← List.append_nil ((decaps768Blk 321).ops.map PromotedOp.orig)]
  refine arm64WpFuncM_of_stepOpsWithW32 (bases := bases) (hBasesMk cache20) hSym hAlloca (hBuf0W32 cache20) hS21 hM20 ?_
  intro m21 hM21
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  -- Step b322
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps768 envCtx.symAddr ab cfg.tlsBase 322 (by decide), b322_term_eq,
      envGetList_map_symVal, ← List.map_reverse, ← List.append_nil ((decaps768Blk 322).ops.map PromotedOp.orig)]
  refine arm64WpFuncM_of_stepOpsWithW32 (bases := bases) (hBasesMk cache21) hSym hAlloca (hBuf0W32 cache21) hS22 hM21 ?_
  intro m22 hM22
  rcases symBufsMatch_cons_elim hM22 with ⟨cF, r1F, hm22, hcF, hr1F⟩
  rcases symBufsMatch_cons_elim hr1F with ⟨c5c0, rNilF, hr1Eq, hc5c0, hrNilF⟩
  have hNilF := symBufsMatch_nil_elim hrNilF; subst hNilF; subst hr1Eq; subst hm22
  rcases hcF with ⟨stackF, hEqF, hLenF, _, _, hC16F, _, hChunkF⟩; subst hEqF
  dsimp only at hLenF
  rcases hc5c0 with ⟨bs5c0', hEq5c0, hLen5c0', _, _, hC165c0, _, _⟩; subst hEq5c0
  dsimp only at hLen5c0'
  have hBs5c0 : bs5c0' = libcrux_ml_kem_cst16_off5c0Atom.bytes := by
    rw [off5c0Atom_bytes_eq]
    have h0 := (hC165c0 0 _ rfl).2.2
    rw [List.drop_zero, List.take_of_length_le (by omega)] at h0
    exact h0.trans (by decide)
  have hPostBuf :
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackF, .init ro5c0Ptr dq5c0 bs5c0'] ∗ F) ⊢
      (ptsTo (ab 0) .full stackF ∗ ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, hBs5c0]; sep_perm
  refine hPostBuf.trans ?_
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  have hArgs22Eq :
      envGetList (senv22'.map (SymVal.eval bases))
        [88, 87, 86, 85, 84, 1, 82, 42, 45, 3, 6, 81, 12, 48, 51, 27, 21, 33, 15, 18, 36, 24,
         30, 39, 9, 54, 79, 78] =
      dotOuterArgs 0 (zetasPtr + 134#64) (ab 0) zeroPoly16 := by
    rw [envGetList_map_symVal, hArgs22]
    simp only [dotOuterArgs, List.map_cons, List.map_nil, SymVal.eval, bases, polyVec128_zeroPoly16]
  rw [hArgs22Eq]
  -- Regions untouched by b317[12..126]..b322 (compared to stack1)
  have hPresF1 : ∀ lo len, lo + len ≤ 25792 →
      (lo + len ≤ 2176 ∨ (2384 ≤ lo ∧ lo + len ≤ 19296) ∨
       (19808 ≤ lo ∧ lo + len ≤ 20832) ∨ (21344 ≤ lo ∧ lo + len ≤ 24576) ∨ 25088 ≤ lo) →
      (stackF.drop lo).take len = (stack1.drop lo).take len := by
    intro lo len hBnd hDisj
    exact slice_eq_of_chunk16_cache (base := ab 0) hLen1 hLenF hBnd
      (fun k hN hkB => hChunkF f0 k rfl hN hkB) hKeys22
      (fun k hlo hhi => by simp only [decide_eq_false_iff_not]; omega)
  have hR11984 : (stackF.drop 11984).take 1536 =
      poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2 := by
    rw [hPresF1 _ _ (by omega) (Or.inr (Or.inl (by omega))), hCopied1]
  have hLR0 : (poly16ToBytes r0).length = 512 := Decaps768Defs.poly16ToBytes_length r0
  have hLR1 : (poly16ToBytes r1).length = 512 := Decaps768Defs.poly16ToBytes_length r1
  have hRF0 : (stackF.drop 11984).take 512 = poly16ToBytes r0 := by
    calc (stackF.drop 11984).take 512
        = ((stackF.drop 11984).take 1536).take 512 := by
            rw [List.take_take, Nat.min_eq_left (by decide)]
      _ = (poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2).take 512 := by rw [hR11984]
      _ = poly16ToBytes r0 := by
            rw [List.append_assoc, List.take_append_of_le_length (by omega),
                List.take_of_length_le (by omega)]
  have hRF1 : (stackF.drop 12496).take 512 = poly16ToBytes r1 := by
    calc (stackF.drop 12496).take 512
        = (((stackF.drop 11984).take 1536).drop 512).take 512 := by
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide), List.drop_drop]
      _ = ((poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2).drop 512).take 512 := by
            rw [hR11984]
      _ = poly16ToBytes r1 := by
            rw [List.append_assoc, List.drop_append_of_le_length (by omega),
                List.drop_of_length_le (by omega), List.nil_append,
                List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hRF2 : (stackF.drop 13008).take 512 = poly16ToBytes r2 := by
    calc (stackF.drop 13008).take 512
        = ((stackF.drop 11984).take 1536).drop 1024 := by
            rw [List.drop_take, List.drop_drop]
      _ = (poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2).drop 1024 := by rw [hR11984]
      _ = poly16ToBytes r2 := by
            rw [List.drop_append_of_le_length (by simp [hLR0, hLR1]),
                List.drop_of_length_le (by simp [hLR0, hLR1]), List.nil_append]
  have hE2F : (stackF.drop 24576).take 512 = poly16ToBytes e2 := by
    refine poly16ToBytes_eq_of_vecs16 (by simp [hLenF]) (fun k => ?_)
    have hSub : (((stackF.drop 24576).take 512).drop (16 * k.val)).take 16 =
        (stackF.drop (24576 + 16 * k.val)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [hSub]
    have hGet := congrArg (fun l => l[k.val]?) hE2Lk
    have hk32 : k.val < (List.finRange 32).length := by simp
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk32, List.getElem_finRange,
      Option.map_some, Option.some.injEq, Fin.val_cast] at hGet
    have hCastK : (Fin.cast (List.length_finRange (n := 32)) ⟨k.val, hk32⟩) = k := Fin.ext rfl
    rw [hCastK] at hGet
    have hSl := (hC16F _ _ hGet).2.2
    have hF0E2 : f0 (decaps768E2SrcChunk k) = PolyVec128 e2 k := by
      refine word128OfBytesLE_of_slice16 ?_
      have hOffBnd : 16 * decaps768E2SrcChunk k + 16 ≤ 11984 := by
        dsimp only [decaps768E2SrcChunk]; split <;> [omega; split <;> omega]
      rw [hPres1 _ _ (by omega) (Or.inl hOffBnd)]
      exact hE20 k
    rw [hF0E2] at hSl
    exact hSl
  let msg16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
  have hMsgF : (stackF.drop 19296).take 512 = poly16ToBytes msg16 := by
    refine poly16ToBytes_eq_of_vecs16 (by simp [hLenF]) (fun k => ?_)
    have hSub : (((stackF.drop 19296).take 512).drop (16 * k.val)).take 16 =
        (stackF.drop (19296 + 16 * k.val)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [hSub]
    have hGet := congrArg (fun l => l[k.val]?) hMsgLk
    have hk32 : k.val < (List.finRange 32).length := by simp
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk32, List.getElem_finRange,
      Option.map_some, Option.some.injEq, Fin.val_cast] at hGet
    have hCastK : (Fin.cast (List.length_finRange (n := 32)) ⟨k.val, hk32⟩) = k := Fin.ext rfl
    rw [hCastK] at hGet
    have hSl := (hC16F _ _ hGet).2.2
    have hSlotBnd : 2 ≤ decaps768MSpillSlot k ∧ decaps768MSpillSlot k < 34 := by
      fin_cases k <;> decide
    have hW32Eq : lowW32 (decaps768MSpillSlot k) = (m'.getD k.val 0#8).zeroExtend 32 := by
      have hSl4 : (stack1.drop (4 * decaps768MSpillSlot k)).take 4 =
          AsmCore.leBytes32 ((m'.getD k.val 0#8).zeroExtend 32) := by
        rw [hPres1 _ _ (by omega) (Or.inl (by omega))]
        have hSub4 : (stack0.drop (4 * decaps768MSpillSlot k)).take 4 =
            (((stack0.drop 8).take 128).drop (4 * (decaps768MSpillSlot k - 2))).take 4 := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
          have hOff4 : 8 + 4 * (decaps768MSpillSlot k - 2) = 4 * decaps768MSpillSlot k := by omega
          rw [hOff4]
        rw [hSub4, hMSpill0]
        exact decaps768MSpillBytes_slot m' k
      have hEq := congrArg (fun l => word32OfBytesLE l 0) hSl4
      have hLhs : word32OfBytesLE ((stack1.drop (4 * decaps768MSpillSlot k)).take 4) 0 =
          lowW32 (decaps768MSpillSlot k) := by
        have hBytes := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := stack1) (off := 4 * decaps768MSpillSlot k) (by omega)
        have h2 := congrArg (fun l => word32OfBytesLE l 0) hBytes
        simpa [lowW32, AtomSep.Pure.word32OfBytesLE_leBytes32] using h2.symm
      rw [hLhs, AtomSep.Pure.word32OfBytesLE_leBytes32] at hEq
      exact hEq
    rw [hW32Eq, hwDecompress1Word32_zeroExtend, hwDecompress1ByteVec_eq_polyVec128 hmLen k] at hSl
    exact hSl
  have hSpillF : accSpillOk stackF zeroPoly16 := by
    intro k hk
    have hGet := congrArg (fun l => l[k]?) hZeroLk
    have hk13 : k < (List.finRange 13).length := by simp [hk]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk13, List.getElem_finRange,
      Option.map_some, Option.some.injEq, Fin.val_cast] at hGet
    have hSl := (hC16F _ _ hGet).2.2
    rw [polyVec128_zeroPoly16]
    exact hSl
  have hPresF0 : ∀ lo len, lo + len ≤ 25792 →
      (lo + len ≤ 2176 ∨ (2384 ≤ lo ∧ lo + len ≤ 11984) ∨
       (13520 ≤ lo ∧ lo + len ≤ 19296) ∨ 25088 ≤ lo) →
      (stackF.drop lo).take len = (stack0.drop lo).take len := by
    intro lo len hBnd hDisj
    rw [hPresF1 lo len hBnd (by omega), hPres1 lo len hBnd (by omega)]
  exact hCont stackF hLenF hRF0 hRF1 hRF2 hMsgF hE2F hSpillF hPresF0

/-! ## Section 9: Top-Level Phase 8 Theorem (`b317..b363 → ret`) -/

private theorem off5d0Atom_bytes_eq :
    libcrux_ml_kem_cst16_off5d0Atom.bytes =
      AsmCore.leBytes128 0x000c000800040000000c000800040000#128 := by
  decide

private theorem e2_chunks_of_three_slices {stack0 : List (BitVec 8)} {e2 : Poly16}
    (hE2_0 : (stack0.drop 1424).take 480 = (poly16ToBytes e2).take 480)
    (hE2_30 : (stack0.drop 1920).take 16 = ((poly16ToBytes e2).drop 480).take 16)
    (hE2_31 : (stack0.drop 1952).take 16 = ((poly16ToBytes e2).drop 496).take 16) :
    ∀ k : Fin 32,
      (stack0.drop (16 * decaps768E2SrcChunk k)).take 16 = AsmCore.leBytes128 (PolyVec128 e2 k) := by
  intro k
  by_cases hlt : k.val < 30
  · have hCh : 16 * decaps768E2SrcChunk k = 1424 + 16 * k.val := by
      simp only [decaps768E2SrcChunk, hlt, ↓reduceIte]; omega
    rw [hCh]
    have hL : (stack0.drop (1424 + 16 * k.val)).take 16 =
        (((stack0.drop 1424).take 480).drop (16 * k.val)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    have hR : (((poly16ToBytes e2).take 480).drop (16 * k.val)).take 16 =
        ((poly16ToBytes e2).drop (16 * k.val)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hL, hE2_0, hR]
    exact poly16ToBytes_vec16 e2 k
  · by_cases h30 : k.val = 30
    · have hCh : 16 * decaps768E2SrcChunk k = 1920 := by
        simp [decaps768E2SrcChunk, h30]
      rw [hCh, hE2_30, show (480 : Nat) = 16 * k.val by omega]
      exact poly16ToBytes_vec16 e2 k
    · have h31 : k.val = 31 := by omega
      have hCh : 16 * decaps768E2SrcChunk k = 1952 := by
        simp [decaps768E2SrcChunk, hlt, h30]
      rw [hCh, hE2_31, show (496 : Nat) = 16 * k.val by omega]
      exact poly16ToBytes_vec16 e2 k

private theorem ct2Bytes_eq_compressAndEncode
    {dot16 e2 : Poly16} {dotF fe2 : Poly} {m' : List (BitVec 8)}
    (hdot_b : PolyBounded16 6528 dot16)
    (hdot_r : PolyRepresentsMontInv dot16 dotF)
    (hdot_can : PolyCanonical dotF)
    (he2_b : PolyBounded16 2 e2)
    (he2_r : PolyRepresents e2 fe2) :
    let msg16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
    let v16 := reencVPoly16 (neonInvNttMontgomery16 dot16) e2 msg16
    ((List.range 16).map fun c =>
      if h : c < 16 then
        neonSerialize4Bytes
          (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
          (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
      else []).flatten =
      compressAndEncode 4 (polyAdd (polyAdd (polyInvNtt dotF) fe2) (decodeAndDecompress 1 m')) := by
  dsimp only
  let msg16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
  let v16 := reencVPoly16 (neonInvNttMontgomery16 dot16) e2 msg16
  obtain ⟨hmsg_b, hmsg_r⟩ := decodeAndDecompress_poly16_spec (d := 1) m' (Or.inl rfl)
    (fun i hi => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1.byteDecodeRaw_lt_two_pow 1 (by decide) m' i hi)
  have hMapEq :
      ((List.range 16).map fun c =>
        if h : c < 16 then
          neonSerialize4Bytes
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
        else []).flatten =
      ((List.range 16).map fun c =>
        neonSerialize4Bytes
          (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16), by omega⟩))
          (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩))).flatten := by
    apply congrArg List.flatten
    apply List.map_congr_left
    intro c hc
    rw [List.mem_range] at hc
    simp only [hc, ↓reduceDIte, Nat.mod_eq_of_lt hc]
  rw [hMapEq]
  exact reencV_compress4_eq_polyAdd hdot_b hdot_r hdot_can he2_b he2_r hmsg_b hmsg_r

private theorem ct2Bytes_length (v16 : Poly16) :
    ((List.range 16).map fun c =>
      if h : c < 16 then
        neonSerialize4Bytes
          (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
          (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
      else []).flatten.length = 128 := by
  rw [List.length_flatten, List.map_map]
  have hConst :
      ((List.range 16).map (List.length ∘ fun c =>
        if h : c < 16 then
          neonSerialize4Bytes
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
            (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
        else [])) = (List.range 16).map (fun _ => 8) := by
    apply List.map_congr_left
    intro c hc
    rw [List.mem_range] at hc
    simp only [Function.comp_apply, hc, ↓reduceDIte, neonSerialize4Bytes, unpack64,
      List.length_cons, List.length_nil]
  rw [hConst]
  decide

public section

/-- **Wave 4C Phase 8 (`b317..b363 → ret`)** for `mlkem768::incremental::decapsulate_compressed_key`
    (`mlkemV5Decaps768_l1` under `keptAllocaPlan 25792`).

    Executes:
    1. `b317..b322`: copies `rHat` (`19296..20832` → `11984..13520`), gathers `e2` (`1424..1968` → `24576..25088`),
       decompresses spilled `m'` (`8..136` → `19296..19808`), and zeroes the dot accumulator;
    2. `b323..b330`: rank-3 NTT dot product `dot = tHat · rHat` (`5808..7344` × `11984..13520` → `20832..21344`);
    3. `b331..b359`: 7-layer NEON InvNTT (`20832..21344` → `24064..24576`);
    4. `b360..b362`: `v' = InvNTT(tHat · rHat) + e2 + decompress_1(m')` and Compress4/Serialize4
       `ct2'` into `19120..19248`;
    5. `b363`: copies `ct1' ++ ct2'` (`18160..19248` → `22528..23616`), invokes
       `compare_ciphertexts_select_shared_secret_in_constant_time` (`sym 48`, `ccId 4`) writing the
       selected 32-byte shared secret to `sretPtr`, reclaims `ptsTo (ab 0) .full _` to
       `|==> planKeptRes (keptAllocaPlan 25792) ab`, and returns (`Term.ret []`). -/
theorem decaps768V5_reencV_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr ro5c0Ptr ro5d0Ptr zetasPtr : BitVec 64} {dq5c0 dq5d0 dqZ : Dfrac}
    {t0 t1 t2 r0 r1 r2 e2 : Poly16}
    {ft0 ft1 ft2 fr0 fr1 fr2 fe2 : Poly}
    {m' ctBs ct1' kGood kRej stack0 : List (BitVec 8)}
    {F : SepProp}
    (hCalls : Decaps768ReencVCallsOk envCtx)
    (hSym11 : envCtx.symAddr 11 = zetasPtr + 134#64)
    (hSym13 : envCtx.symAddr 13 = zetasPtr + 248#64)
    (hSym15 : envCtx.symAddr 15 = zetasPtr + 124#64)
    (hSym46 : envCtx.symAddr 46 = ro5c0Ptr)
    (hSym47 : envCtx.symAddr 47 = ro5d0Ptr)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 25792)
    (hmLen : m'.length = 32)
    (hCtLen : ctBs.length = 1088)
    (hCt1'Len : ct1'.length = 960)
    (hKGoodLen : kGood.length = 32)
    (hKRejLen : kRej.length = 32)
    (hMSpill0 : (stack0.drop 8).take 128 = decaps768MSpillBytes m')
    (hSretP : (stack0.drop 136).take 8 = AsmCore.leBytes64 sretPtr)
    (hOff400 : (stack0.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hOff3f0 : (stack0.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hE2_0 : (stack0.drop 1424).take 480 = (poly16ToBytes e2).take 480)
    (hE2_30 : (stack0.drop 1920).take 16 = ((poly16ToBytes e2).drop 480).take 16)
    (hE2_31 : (stack0.drop 1952).take 16 = ((poly16ToBytes e2).drop 496).take 16)
    (hCt0 : (stack0.drop 3472).take 1088 = ctBs)
    (hKGood0 : (stack0.drop 4624).take 32 = kGood)
    (hT0 : (stack0.drop 5808).take 512 = poly16ToBytes t0)
    (hT1 : (stack0.drop 6320).take 512 = poly16ToBytes t1)
    (hT2 : (stack0.drop 6832).take 512 = poly16ToBytes t2)
    (hCt1' : (stack0.drop 18160).take 960 = ct1')
    (hR0 : (stack0.drop 19296).take 512 = poly16ToBytes r0)
    (hR1 : (stack0.drop 19808).take 512 = poly16ToBytes r1)
    (hR2 : (stack0.drop 20320).take 512 = poly16ToBytes r2)
    (hKRej0 : (stack0.drop 25744).take 32 = kRej)
    (ht0_b : PolyBounded16 4095 t0) (ht1_b : PolyBounded16 4095 t1) (ht2_b : PolyBounded16 4095 t2)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1) (hr2_b : PolyBounded16 4095 r2)
    (he2_b : PolyBounded16 2 e2)
    (ht0_r : PolyRepresents t0 ft0) (ht1_r : PolyRepresents t1 ft1) (ht2_r : PolyRepresents t2 ft2)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1) (hr2_r : PolyRepresents r2 fr2)
    (he2_r : PolyRepresents e2 fe2)
    (hPost :
      let ct2' := compressAndEncode 4
        (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 #[ft0, ft1, ft2] #[fr0, fr1, fr2])) fe2)
          (decodeAndDecompress 1 m'))
      (ptsTo sretPtr .full (if ctBs == ct1' ++ ct2' then kGood else kRej) ∗
       ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
       ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
       ptsTo ro5d0Ptr dq5d0 libcrux_ml_kem_cst16_off5d0Atom.bytes ∗ F) ⊢ post []) :
    (ptsTo (ab 0) .full stack0 ∗
     ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
     ptsTo ro5d0Ptr dq5d0 libcrux_ml_kem_cst16_off5d0Atom.bytes ∗
     ptsToUninit sretPtr 32 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 317 [.int .w64 (ab 0 + 25856#64)] [] := by
  -- 1. b317..b322 → b323
  have hE2Chunks := e2_chunks_of_three_slices hE2_0 hE2_30 hE2_31
  refine step_b317_to_b323
    (F := ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
          ptsTo ro5d0Ptr dq5d0 libcrux_ml_kem_cst16_off5d0Atom.bytes ∗
          ptsToUninit sretPtr 32 ∗ F)
    hCalls.memcpy_ok hSym11 hSym46 hAb hLen0 hmLen hMSpill0 hE2Chunks hR0 hR1 hR2 ?_
  intro stack1; dsimp only; intro hLen1 hR0_1 hR1_1 hR2_1 hMsg1 hE2_1 hSpill1 hPres10
  -- 2. b323..b330 → b331
  have hT0_1 : (stack1.drop 5808).take 512 = poly16ToBytes t0 := by
    rw [hPres10 _ _ (by omega) (Or.inr (Or.inl (by omega))), hT0]
  have hT1_1 : (stack1.drop 6320).take 512 = poly16ToBytes t1 := by
    rw [hPres10 _ _ (by omega) (Or.inr (Or.inl (by omega))), hT1]
  have hT2_1 : (stack1.drop 6832).take 512 = poly16ToBytes t2 := by
    rw [hPres10 _ _ (by omega) (Or.inr (Or.inl (by omega))), hT2]
  have hPre323 :
      (ptsTo (ab 0) .full stack1 ∗
        ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
        ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
        ptsTo ro5d0Ptr dq5d0 libcrux_ml_kem_cst16_off5d0Atom.bytes ∗
        ptsToUninit sretPtr 32 ∗ F) ⊢
      (ptsTo (ab 0) .full stack1 ∗
        ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
        (ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
         ptsTo ro5d0Ptr dq5d0 libcrux_ml_kem_cst16_off5d0Atom.bytes ∗
         ptsToUninit sretPtr 32 ∗ F)) := by
    sep_perm
  refine hPre323.trans
    (step_b323_to_b331 hLen1 hT0_1 hT1_1 hT2_1 hR0_1 hR1_1 hR2_1 hSpill1 ?_)
  intro stack2; dsimp only; intro hLen2 hDot2 hPres21
  -- Pure math: dot16 bounds & representation
  let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 t0 r0) (neonPolyNttMul16 t1 r1))
                         (neonPolyNttMul16 t2 r2)
  obtain ⟨hdot_b, hdot_r⟩ := neonVecDotNtt3_spec
    (fa := #[ft0, ft1, ft2]) (fb := #[fr0, fr1, fr2])
    ht0_b ht1_b ht2_b hr0_b hr1_b hr2_b ht0_r ht1_r ht2_r hr0_r hr1_r hr2_r
  have hDotSize : dot16.size = 256 := hdot_b.1
  -- 3. b331..b334 → b335
  have hOff400_2 : (stack2.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := by
    rw [hPres21 _ _ (by omega) (Or.inl (by omega)), hPres10 _ _ (by omega) (Or.inl (by omega)), hOff400]
  have hOff3f0_2 : (stack2.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := by
    rw [hPres21 _ _ (by omega) (Or.inl (by omega)), hPres10 _ _ (by omega) (Or.inl (by omega)), hOff3f0]
  refine step_b331_to_b335 hSym13 hSym15 hDotSize hLen2 hOff400_2 hOff3f0_2 hDot2 ?_
  dsimp only
  -- 4. b335..b359 → b360
  let p2 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot16).1).1
  let stack3 := updateSlice stack2 20832 (poly16ToBytes p2)
  have hP2Len : (poly16ToBytes p2).length = 512 := Decaps768Defs.poly16ToBytes_length p2
  have hLen3 : stack3.length = 25792 := by
    rw [updateSlice_length (by omega), hLen2]
  have hP2_3 : (stack3.drop 20832).take 512 = poly16ToBytes p2 :=
    updateSlice_slice_eq hP2Len (by omega)
  refine step_b335_to_b360
    (F := ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
          ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
          ptsTo ro5d0Ptr dq5d0 libcrux_ml_kem_cst16_off5d0Atom.bytes ∗
          ptsToUninit sretPtr 32 ∗ F)
    hCalls.memcpy_ok hAb hDotSize hLen3 hP2_3 ?_
  intro stack4 hLen4 hInv4 hPres43
  -- 5. b360..b362 → b363
  let msg16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
  have hMsg4 : (stack4.drop 19296).take 512 = poly16ToBytes msg16 := by
    rw [hPres43 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres21 _ _ (by omega) (Or.inr (Or.inl (by omega))), hMsg1]
  have hE2_4 : (stack4.drop 24576).take 512 = poly16ToBytes e2 := by
    rw [hPres43 _ _ (by omega) (Or.inr (Or.inr (Or.inr (by omega)))),
        updateSlice_slice_disjoint_right (by rw [Decaps768Defs.poly16ToBytes_length]; omega)
          (by rw [Decaps768Defs.poly16ToBytes_length]; omega),
        hPres21 _ _ (by omega) (Or.inr (Or.inr (by omega))), hE2_1]
  have hPre360 :
      (ptsTo (ab 0) .full stack4 ∗
        ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
        ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
        ptsTo ro5d0Ptr dq5d0 libcrux_ml_kem_cst16_off5d0Atom.bytes ∗
        ptsToUninit sretPtr 32 ∗ F) ⊢
      (ptsTo (ab 0) .full stack4 ∗
        ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗
        (ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
         ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
         ptsToUninit sretPtr 32 ∗ F)) := by
    rw [← off5d0Atom_bytes_eq]; sep_perm
  refine hPre360.trans (step_b360_to_b363 hSym47 hLen4 hInv4 hMsg4 hE2_4 ?_)
  dsimp only
  -- 6. b363 → ret
  let v16 := reencVPoly16 (neonInvNttMontgomery16 dot16) e2 msg16
  let ct2Bytes := ((List.range 16).map fun c =>
    if h : c < 16 then
      neonSerialize4Bytes
        (hwCompress4Vec (PolyVec128 v16 ⟨2 * c, by omega⟩))
        (hwCompress4Vec (PolyVec128 v16 ⟨2 * c + 1, by omega⟩))
    else []).flatten
  let stack5 := updateSlice stack4 24064 (poly16ToBytes v16)
  let stack6 := updateSlice stack5 19120 ct2Bytes
  have hV16Len : (poly16ToBytes v16).length = 512 := Decaps768Defs.poly16ToBytes_length v16
  have hCt2Len : ct2Bytes.length = 128 := ct2Bytes_length v16
  have hLen5 : stack5.length = 25792 := by
    rw [updateSlice_length (by omega), hLen4]
  have hLen6 : stack6.length = 25792 := by
    rw [updateSlice_length (by omega), hLen5]
  have hCt2Spec :
      ct2Bytes =
        compressAndEncode 4
          (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 #[ft0, ft1, ft2] #[fr0, fr1, fr2])) fe2)
            (decodeAndDecompress 1 m')) :=
    ct2Bytes_eq_compressAndEncode hdot_b hdot_r
      (vecDotNtt_canonical 3 #[ft0, ft1, ft2] #[fr0, fr1, fr2]) he2_b he2_r
  have hSretP6 : (stack6.drop 136).take 8 = AsmCore.leBytes64 sretPtr := by
    rw [updateSlice_slice_disjoint_left (by omega) (by omega),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres43 _ _ (by omega) (Or.inl (by omega)),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres21 _ _ (by omega) (Or.inl (by omega)),
        hPres10 _ _ (by omega) (Or.inl (by omega)), hSretP]
  have hCt6 : (stack6.drop 3472).take 1088 = ctBs := by
    rw [updateSlice_slice_disjoint_left (by omega) (by omega),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres43 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres21 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        hPres10 _ _ (by omega) (Or.inr (Or.inl (by omega))), hCt0]
  have hKGood6 : (stack6.drop 4624).take 32 = kGood := by
    rw [updateSlice_slice_disjoint_left (by omega) (by omega),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres43 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres21 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        hPres10 _ _ (by omega) (Or.inr (Or.inl (by omega))), hKGood0]
  have hKRej6 : (stack6.drop 25744).take 32 = kRej := by
    rw [updateSlice_slice_disjoint_right (by omega) (by omega),
        updateSlice_slice_disjoint_right (by omega) (by omega),
        hPres43 _ _ (by omega) (Or.inr (Or.inr (Or.inr (by omega)))),
        updateSlice_slice_disjoint_right (by rw [Decaps768Defs.poly16ToBytes_length]; omega)
          (by rw [Decaps768Defs.poly16ToBytes_length]; omega),
        hPres21 _ _ (by omega) (Or.inr (Or.inr (by omega))),
        hPres10 _ _ (by omega) (Or.inr (Or.inr (Or.inr (by omega)))), hKRej0]
  have hCt1'_6 : (stack6.drop 18160).take 960 = ct1' := by
    rw [updateSlice_slice_disjoint_left (by omega) (by omega),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres43 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        updateSlice_slice_disjoint_left (by omega) (by omega),
        hPres21 _ _ (by omega) (Or.inr (Or.inl (by omega))),
        hPres10 _ _ (by omega) (Or.inr (Or.inr (Or.inl (by omega)))), hCt1']
  have hCt2'_6 : (stack6.drop 19120).take 128 = ct2Bytes :=
    updateSlice_slice_eq hCt2Len (by omega)
  have hCtReenc6 : (stack6.drop 18160).take 1088 = ct1' ++ ct2Bytes := by
    calc (stack6.drop 18160).take 1088
        = ((stack6.drop 18160).take 1088).take 960 ++
          ((stack6.drop 18160).take 1088).drop 960 := (List.take_append_drop 960 _).symm
      _ = (stack6.drop 18160).take 960 ++ (stack6.drop 19120).take 128 := by
            rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop]
      _ = ct1' ++ ct2Bytes := by rw [hCt1'_6, hCt2'_6]
  have hPre363 :
      (ptsTo (ab 0) .full stack6 ∗
        ptsTo ro5d0Ptr dq5d0 (AsmCore.leBytes128 0x000c000800040000000c000800040000#128) ∗
        (ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
         ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
         ptsToUninit sretPtr 32 ∗ F)) ⊢
      (ptsTo (ab 0) .full stack6 ∗ ptsToUninit sretPtr 32 ∗
        (ptsTo ro5c0Ptr dq5c0 libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
         ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗
         ptsTo ro5d0Ptr dq5d0 libcrux_ml_kem_cst16_off5d0Atom.bytes ∗ F)) := by
    rw [← off5d0Atom_bytes_eq]; sep_perm
  refine hPre363.trans
    (step_b363_to_ret hCalls hAb hLen6 hSretP6 hCt6 hCtReenc6 hKGood6 hKRej6
      hCtLen (by simp [hCt1'Len, hCt2Len]) hKGoodLen hKRejLen ?_)
  rw [hCt2Spec]
  exact hPost

end

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencV
