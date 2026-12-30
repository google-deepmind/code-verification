/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5GenKpDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Phases 4+5 (`b205..b239 -> ret`) for `generate_keypair_compressed`

Verifies:
- **Part A (`b205..b218 -> b219`)**: Matrix-vector NTT dot product `A ◦ sHat`,
  `to_standard_domain (1353#16) + eHat`, and NEON Barrett reduction into `tHat` (`al + 0x08d0`)
  in pure Tier-1 `BufReaches` (zero external calls).
- **Part B (`b219..b239 -> ret`)**: `A` transpose, `9×` NEON `serialize_12` loops (`b221`, `b223`,
  `b225`, `b228`, `b230`, `b232`, `b234`, `b236`, `b238`), `SHA3-256(pk)` via `keccak2_136_06`,
  and final packing of `dkPke ++ pk2 ++ rho ++ H(pk) ++ z = (mlkem768Incremental.keyPair seed).toList`
  into `outPtr` (`2400` bytes) with stack alloca reclamation under `keptAllocaPlan 29968`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer
open scoped LibsignalBinary.Proofs.Common.FastSep

public section

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsToUninit)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open CryptoGames.MLKEM (
  Poly Poly16 mlkem768Incremental sampleMatrixWith sampleNtt sampleVecCbd2 polyNtt polyAdd
  vecDotNtt zeroPoly byteEncode mlkem768KeyPairWith mlkemQ neonPolyNttMul16
)
open CryptoGames.SHA3 (sha3_512List sha3_256List)
open GeneratedLean.VDec.MlKemV5GenKpDecomp (mlkemV5GenKp_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  evalMlKemRaw evalMlKemRaw_sound SymVal SymBuf SymBufsMatch symBases symBases_agree
  symEnvGet extractVals addPtrInt addPtrU64 symBufLoad symBufStore stepMlKemPure
  stepMlKemOp stepMlKemOps stepMlKemOpsFast keptAllocaPlan
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufReaches_ret_of_stepMlKemOpsFast bufFuncMReaches_of_stepMlKemOpsFast
  bufReaches_keptAllocaPlan evalPromotedOps_append_bind arm64WpFuncM_of_stepMlKemOpsFast
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  zetaAtom poly16VecBytes poly16VecBytes_length poly16VecBytes_bytesToPoly16
  leBytes128_polyVec128_bytesToPoly16 polyBounded16_mono
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (MatRepresents Vec3Represents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 lane16 dup8x16 vec128ToPoly16 polyVec128_vec128ToPoly16
  vec128ToPoly16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents polyAdd16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h simdTrn1_8h simdTrn2_8h
  simdTrn1_4s simdTrn2_4s simdExt16b simdSmull4s simdSmlal4s
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdUzp1_4s simdRev64_4s)

/-! ## 1. External Callee V4 Contracts (`memset`, `memcpy`, `keccak2_136_06`) & Plan Check -/

/-- V5 `V4CallSpec` for `memset(dst, c, n)` overwriting initialized `dstBs` (`stackNeed = 16`). -/
@[expose] def memsetFullV4Spec (ccId : ProofLib.V4.CallConvId) (dstBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dstBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo dst .full dstBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let ch := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (ch.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝

/-- V5 `V4CallSpec` for `memcpy(dst, src, n)` writing into `ptsToUninit dst n`. -/
@[expose] def memcpyUninitV4Spec (ccId : ProofLib.V4.CallConvId) (dq : Dfrac)
    (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜srcBs.length = n.toNat ∧
      dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rets = [.int .w64 dst]⌝

/-- V5 `V4CallSpec` for single-buffer `keccak2<136, 0x06>` (`SHA3-256`) overwriting
    two initialized 32-byte output buffers. -/
@[expose] def keccak2_136_06FullV4Spec (ccId : ProofLib.V4.CallConvId)
    (dqDesc dq : Dfrac) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 2 (.int .w64 0#64)).as64
    ⌜msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧
      old0.length = 32 ∧ old1.length = 32⌝ ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo out0 .full old0 ∗
    ptsTo out1 .full old1
  post := fun args rets =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo out0 .full (sha3_256List msg) ∗
    ptsTo out1 .full (sha3_256List msg) ∗
    ⌜rets.length = 1⌝

/-- Abstract external-callee contract bundle required by `b219..b239`. -/
structure GenKpDotSerCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memset_ok : ∀ (dstBs : List (BitVec 8)),
    envCtx.calls 0 1 (memsetFullV4Spec 1 dstBs)
  memcpy_ok : ∀ (dstBs srcBs : List (BitVec 8)),
    envCtx.calls 1 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  memcpyUninit_ok : ∀ (srcBs : List (BitVec 8)),
    envCtx.calls 1 1 (memcpyUninitV4Spec 1 .full srcBs)
  keccak06_ok : ∀ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 36 1 (keccak2_136_06FullV4Spec 1 .full .full p msg old0 old1)

/-- O(1) `checkMem2Reg` certificate for `keptAllocaPlan 29968` on `mlkemV5GenKp_l1`. -/
theorem checkMem2Reg_genKp :
    checkMem2Reg mlkemV5GenKp_l1 (keptAllocaPlan 29968) = true := by
  have hAllocas : mlkemV5GenKp_l1.allocas = [{ size := 29968, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan,
    hAllocas, List.isEmpty_nil, ↓reduceIte, Bool.and_true, List.all_nil, List.zipIdx_nil]
  decide

/-! ## 2. Pure Byte-Slice, `updateBytes`, & Separation-Logic Focusing Helpers -/

private theorem sep_pure_intro_l {φ : Prop} {P : SepProp} (h : φ) : P ⊢ ⌜φ⌝ ∗ P := by
  conv_lhs => rw [← AtomSep.emp_sepConj P]
  exact AtomSep.sepConj_mono_left P (AtomSep.pure_intro h)

private theorem updateBytes_length (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) : (updateBytes bs off patch).length = bs.length := by
  simp [updateBytes]; omega

private theorem drop_take_updateBytes_eq (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) : ((updateBytes bs off patch).drop off).take patch.length = patch := by
  unfold updateBytes
  have hlen : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append, hlen, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem drop_take_updateBytes_disjoint (bs patch : List (BitVec 8)) (off a n : Nat)
    (h : off + patch.length ≤ bs.length) (hdisj : a + n ≤ off ∨ off + patch.length ≤ a) :
    ((updateBytes bs off patch).drop a).take n = (bs.drop a).take n := by
  unfold updateBytes
  rcases hdisj with hle | hge
  · rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp; omega), List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · have hlen : (bs.take off).length = off := by simp; omega
    rw [List.append_assoc, List.drop_append, hlen, List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 2; omega

private theorem updateBytes_noop_of_eq (bs patch : List (BitVec 8)) (off : Nat)
    (heq : (bs.drop off).take patch.length = patch) : updateBytes bs off patch = bs := by
  unfold updateBytes; rw [List.append_assoc]
  have h1 : patch ++ bs.drop (off + patch.length) = bs.drop off := by
    have ht := List.take_append_drop patch.length (bs.drop off); rw [heq, List.drop_drop] at ht; exact ht
  rw [h1, List.take_append_drop]

private theorem ptsTo_split_slice (base : BitVec 64) (bs : List (BitVec 8)) (off len : Nat)
    (hbnd : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
      (ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have heq : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have h1 : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
      have := (List.take_append_drop len (bs.drop off)).symm; rw [List.drop_drop] at this; exact this
    rw [← h1, List.take_append_drop]
  have hl1 : (bs.take off).length = off := by simp; omega
  have hl2 : ((bs.drop off).take len).length = len := by simp; omega
  conv_lhs => rw [heq]
  rw [AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega),
      hl1, hl2, BitVec.add_assoc, ← BitVec.ofNat_add]; sep_perm

private theorem ptsTo_unfocus_slice (base : BitVec 64) (bs patch : List (BitVec 8))
    (off len : Nat) (hbnd : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) (hp : patch.length = len) :
    (ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
     (ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)))) ⊢
      ptsTo base .full (updateBytes bs off patch) := by
  unfold updateBytes
  have hl1 : (bs.take off).length = off := by simp; omega
  rw [hp, List.append_assoc, AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega),
      hl1, hp, BitVec.add_assoc, ← BitVec.ofNat_add]; sep_perm

private theorem ptsTo_split_two_disjoint (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 : Nat) (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      (ptsTo base .full (bs.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))) := by
  have hS : ∀ a b, bs.drop a = (bs.drop a).take b ++ bs.drop (a + b) := fun a b => by
    have := (List.take_append_drop b (bs.drop a)).symm; rw [List.drop_drop] at this; exact this
  have heq : bs = bs.take o1 ++ ((bs.drop o1).take l1 ++
      ((bs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++ ((bs.drop o2).take l2 ++ bs.drop (o2 + l2)))) := by
    have hMid : bs.drop (o1 + l1) = (bs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++ bs.drop o2 := by
      simpa [show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega] using hS (o1 + l1) (o2 - (o1 + l1))
    rw [← hS o2 l2, ← hMid, ← hS o1 l1, List.take_append_drop]
  have hl1 : (bs.take o1).length = o1 := by simp; omega
  have hl2 : ((bs.drop o1).take l1).length = l1 := by simp; omega
  have hl3 : ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))).length = o2 - (o1 + l1) := by simp; omega
  have hl4 : ((bs.drop o2).take l2).length = l2 := by simp; omega
  conv_lhs => rw [heq]
  rw [AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega),
      AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega), hl1, hl2, hl3, hl4,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega, BitVec.add_assoc, ← BitVec.ofNat_add]; sep_perm

private theorem ptsTo_unfocus_two_disjoint (base : BitVec 64) (bs p1 p2 : List (BitVec 8))
    (o1 l1 o2 l2 : Nat) (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (hp1 : p1.length = l1) (hp2 : p2.length = l2) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
     (ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)))) ⊢
      ptsTo base .full (updateBytes (updateBytes bs o1 p1) o2 p2) := by
  have heq : updateBytes (updateBytes bs o1 p1) o2 p2 =
      bs.take o1 ++ (p1 ++ ((bs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++ (p2 ++ bs.drop (o2 + l2)))) := by
    unfold updateBytes; rw [hp1, hp2]
    have hm : (bs.take o1 ++ p1).length = o1 + l1 := by simp; omega
    have ht : (bs.take o1 ++ p1 ++ bs.drop (o1 + l1)).take o2 =
        bs.take o1 ++ p1 ++ (bs.drop (o1 + l1)).take (o2 - (o1 + l1)) := by
      rw [List.take_append, hm, List.take_of_length_le (by rw [hm]; omega)]
    have hd : (bs.take o1 ++ p1 ++ bs.drop (o1 + l1)).drop (o2 + l2) = bs.drop (o2 + l2) := by
      rw [List.drop_append, hm, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop,
          show o1 + l1 + (o2 + l2 - (o1 + l1)) = o2 + l2 by omega]
    rw [ht, hd]; simp only [List.append_assoc]
  have hl1 : (bs.take o1).length = o1 := by simp; omega
  have hl3 : ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))).length = o2 - (o1 + l1) := by simp; omega
  rw [heq, AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega),
      AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega), hl1, hp1, hl3, hp2,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega, BitVec.add_assoc, ← BitVec.ofNat_add]; sep_perm

private theorem bv64_add_toNat_le {base : BitVec 64} {off n limit : Nat}
    (hb : base.toNat + limit ≤ 2 ^ 64) (h : off + n ≤ limit) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; have := (base + BitVec.ofNat 64 off).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 3. External-Call Steppers (`memset`, `memcpy`, `keccak2_136_06`) -/

private theorem arm64WpFuncM_call_memset_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {stack : List (BitVec 8)} {dstOff n : Nat} {k : List Val → FuncM α} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hBase : base.toNat + stack.length ≤ 2 ^ 64)
    (hSLen : stack.length < 2 ^ 64) (hDst : dstOff + n ≤ stack.length)
    (hCont : (ptsTo base .full (updateBytes stack dstOff (List.replicate n 0#8)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (base + BitVec.ofNat 64 dstOff)])) :
    (ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 0 1 [.int .w64 (base + BitVec.ofNat 64 dstOff), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)] k) := by
  let oldSlice := (stack.drop dstOff).take n
  let rest := ptsTo base .full (stack.take dstOff) ∗ ptsTo (base + BitVec.ofNat 64 (dstOff + n)) .full (stack.drop (dstOff + n))
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine arm64WpFuncM_call (memsetFullV4Spec 1 oldSlice) (hCalls.memset_ok oldSlice) (F := rest ∗ F) ?_ ?_
  · refine Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_split_slice base stack dstOff n hDst (by omega))) ?_
    dsimp only [memsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]; rw [hn]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sep_pure_intro_l ⟨by simp only [oldSlice, List.length_take, List.length_drop]; omega, bv64_add_toNat_le hBase hDst⟩))
    dsimp only [oldSlice, rest]; sep_perm
  · intro rets
    dsimp only [memsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn, show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl, ← AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_right fun hrets => by
      subst hrets; refine Entails.trans ?_ (Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_unfocus_slice base stack (List.replicate n 0#8) dstOff n hDst (by omega) (by simp))) hCont); dsimp only [rest]; sep_perm

private theorem arm64WpFuncM_call_memcpy_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {stack : List (BitVec 8)} {dstOff srcOff n : Nat} {k : List Val → FuncM α} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hBase : base.toNat + stack.length ≤ 2 ^ 64)
    (hSLen : stack.length < 2 ^ 64) (hDst : dstOff + n ≤ stack.length) (hSrc : srcOff + n ≤ stack.length)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hCont : (ptsTo base .full (updateBytes stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (base + BitVec.ofNat 64 dstOff)])) :
    (ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 1 1 [.int .w64 (base + BitVec.ofNat 64 dstOff), .int .w64 (base + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 n)] k) := by
  let dstSlice := (stack.drop dstOff).take n; let srcSlice := (stack.drop srcOff).take n
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdl : dstSlice.length = n := by simp only [dstSlice, List.length_take, List.length_drop]; omega
  have hsl : srcSlice.length = n := by simp only [srcSlice, List.length_take, List.length_drop]; omega
  have hRun : ∀ (rest : SepProp),
      (ptsTo base .full stack ⊢ ptsTo (base + BitVec.ofNat 64 dstOff) .full dstSlice ∗ ptsTo (base + BitVec.ofNat 64 srcOff) .full srcSlice ∗ rest) →
      ((ptsTo (base + BitVec.ofNat 64 dstOff) .full srcSlice ∗ ptsTo (base + BitVec.ofNat 64 srcOff) .full srcSlice ∗ rest) ⊢ ptsTo base .full (updateBytes stack dstOff srcSlice)) →
      (ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 1 1 [.int .w64 (base + BitVec.ofNat 64 dstOff), .int .w64 (base + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 n)] k) := by
    intro rest hSp hMg
    refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dstSlice srcSlice) (hCalls.memcpy_ok dstSlice srcSlice) (F := rest ∗ F) ?_ ?_
    · refine Entails.trans (AtomSep.sepConj_mono_left _ hSp) ?_
      dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]; rw [hn]
      refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sep_pure_intro_l ⟨hdl, hsl, bv64_add_toNat_le hBase hDst, bv64_add_toNat_le hBase hSrc⟩)); sep_perm
    · intro rets
      dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_right fun hrets => by subst hrets; refine Entails.trans ?_ (Entails.trans (AtomSep.sepConj_mono_left _ hMg) hCont); sep_perm
  rcases hDisj with hle | hge
  · refine hRun _ (ptsTo_split_two_disjoint base stack dstOff n srcOff n hle hSrc (by omega)) ?_
    have hmg := ptsTo_unfocus_two_disjoint base stack srcSlice srcSlice dstOff n srcOff n hle hSrc (by omega) hsl hsl
    rwa [updateBytes_noop_of_eq _ _ _ (by rw [hsl]; exact drop_take_updateBytes_disjoint stack srcSlice dstOff srcOff n (by omega) (Or.inr (by omega)))] at hmg
  · refine hRun _ (Entails.trans (ptsTo_split_two_disjoint base stack srcOff n dstOff n hge hDst (by omega)) (by dsimp only [dstSlice, srcSlice]; sep_perm)) ?_
    have hmg := ptsTo_unfocus_two_disjoint base stack srcSlice srcSlice srcOff n dstOff n hge hDst (by omega) hsl hsl
    rw [updateBytes_noop_of_eq stack srcSlice srcOff (by rw [hsl])] at hmg; exact Entails.trans (by sep_perm) hmg

private theorem arm64WpFuncM_call_memcpy_uninit {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {outDst base : BitVec 64} {stack : List (BitVec 8)} {srcOff n : Nat} {k : List Val → FuncM α} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hOut : outDst.toNat + n ≤ 2 ^ 64)
    (hBase : base.toNat + stack.length ≤ 2 ^ 64) (hSLen : stack.length < 2 ^ 64) (hSrc : srcOff + n ≤ stack.length)
    (hCont : (ptsTo outDst .full ((stack.drop srcOff).take n) ∗ ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 outDst])) :
    (ptsToUninit outDst n ∗ ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 1 1 [.int .w64 outDst, .int .w64 (base + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 n)] k) := by
  let srcSlice := (stack.drop srcOff).take n
  let rest := ptsTo base .full (stack.take srcOff) ∗ ptsTo (base + BitVec.ofNat 64 (srcOff + n)) .full (stack.drop (srcOff + n))
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsl : srcSlice.length = n := by simp only [srcSlice, List.length_take, List.length_drop]; omega
  refine arm64WpFuncM_call (memcpyUninitV4Spec 1 .full srcSlice) (hCalls.memcpyUninit_ok srcSlice) (F := rest ∗ F) ?_ ?_
  · refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (ptsTo_split_slice base stack srcOff n hSrc (by omega)))) ?_
    dsimp only [memcpyUninitV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]; rw [hn]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sep_pure_intro_l ⟨hsl, hOut, bv64_add_toNat_le hBase hSrc⟩)); dsimp only [srcSlice, rest]; sep_perm
  · intro rets
    dsimp only [memcpyUninitV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_right fun hrets => by
      subst hrets; have hmg := ptsTo_unfocus_slice base stack srcSlice srcOff n hSrc (by omega) hsl
      rw [updateBytes_noop_of_eq stack srcSlice srcOff (by rw [hsl])] at hmg
      refine Entails.trans ?_ (Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hmg)) hCont); dsimp only [srcSlice, rest]; sep_perm

private theorem arm64WpFuncM_call_keccak06_b226 {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {stack pk : List (BitVec 8)} {k : List Val → FuncM α} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hLen : stack.length = 29968) (hPkLen : pk.length = 1184)
    (hDesc : (stack.drop 0x2730).take 32 = keccakSlicePairBytes (base + 0x6cf0#64) 1184 (base + 0x6cf0#64) 1184)
    (hPk : (stack.drop 0x6cf0).take 1184 = pk)
    (hCont : ∀ rv : Val, (ptsTo base .full (updateBytes (updateBytes stack 0x7190 (sha3_256List pk)) 0x74e0 (sha3_256List pk)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 36 1 [.int .w64 (base + 0x2730#64), .int .w64 (base + 0x74e0#64), .int .w64 (base + 0x7190#64)] k) := by
  let old0 := (stack.drop 0x74e0).take 32; let old1 := (stack.drop 0x7190).take 32
  have hL : (stack.take 0x7190).length = 0x7190 := by rw [List.length_take, hLen]; exact Nat.min_eq_left (by decide)
  have hR : (stack.drop 0x7190).length = 29968 - 0x7190 := by rw [List.length_drop, hLen]
  have h0L : old0.length = 32 := by rw [List.length_take, List.length_drop, hLen]; exact Nat.min_eq_left (by decide)
  have h1L : old1.length = 32 := by rw [List.length_take, List.length_drop, hLen]; exact Nat.min_eq_left (by decide)
  have hLdesc : ((stack.take 0x7190).drop 0x2730).take 32 = (stack.drop 0x2730).take 32 := by
    rw [List.drop_take, List.take_take, show min 32 (0x7190 - 0x2730) = 32 by decide]
  have hLpk : ((stack.take 0x7190).drop 0x6cf0).take 1184 = (stack.drop 0x6cf0).take 1184 := by
    rw [List.drop_take, List.take_take, show min 1184 (0x7190 - 0x6cf0) = 1184 by decide]
  have ha0 : (base + 0x7190#64) + BitVec.ofNat 64 0 = base + 0x7190#64 := by bv_solve
  have ha1 : (base + 0x7190#64) + BitVec.ofNat 64 0x350 = base + 0x74e0#64 := by bv_solve
  let restL := ptsTo base .full ((stack.take 0x7190).take 0x2730) ∗
    ptsTo (base + BitVec.ofNat 64 (0x2730 + 32)) .full (((stack.take 0x7190).drop (0x2730 + 32)).take (0x6cf0 - (0x2730 + 32))) ∗
    ptsTo (base + BitVec.ofNat 64 (0x6cf0 + 1184)) .full ((stack.take 0x7190).drop (0x6cf0 + 1184))
  let restR := ptsTo (base + 0x7190#64) .full ((stack.drop 0x7190).take 0) ∗
    ptsTo ((base + 0x7190#64) + BitVec.ofNat 64 (0 + 32)) .full (((stack.drop 0x7190).drop (0 + 32)).take (0x350 - (0 + 32))) ∗
    ptsTo ((base + 0x7190#64) + BitVec.ofNat 64 (0x350 + 32)) .full ((stack.drop 0x7190).drop (0x350 + 32))
  have hS0 : ptsTo base .full stack ⊢ ptsTo base .full (stack.take 0x7190) ∗ ptsTo (base + 0x7190#64) .full (stack.drop 0x7190) := by
    conv_lhs => rw [← List.take_append_drop 0x7190 stack]
    rw [AtomSep.ptsTo_append (by rw [hL, hR]; decide), hL]; exact Entails.refl _
  refine arm64WpFuncM_call (keccak2_136_06FullV4Spec 1 .full .full (base + 0x6cf0#64) pk old0 old1)
    (hCalls.keccak06_ok (base + 0x6cf0#64) pk old0 old1) (F := (restL ∗ restR) ∗ F) ?_ ?_
  · refine Entails.trans (AtomSep.sepConj_mono_left _ (Entails.trans hS0 (AtomSep.sepConj_mono
      (ptsTo_split_two_disjoint base (stack.take 0x7190) 0x2730 32 0x6cf0 1184 (by decide) (by rw [hL]) (by rw [hL]; decide))
      (ptsTo_split_two_disjoint (base + 0x7190#64) (stack.drop 0x7190) 0 32 0x350 32 (by decide) (by rw [hR]; decide) (by rw [hR]; decide))))) ?_
    rw [hLdesc, hLpk, hDesc, hPk, show ((stack.drop 0x7190).drop 0).take 32 = old1 from by simp [old1],
        show ((stack.drop 0x7190).drop 0x350).take 32 = old0 from by rw [List.drop_drop], ha0, ha1]
    dsimp only [keccak2_136_06FullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]; rw [hPkLen]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sep_pure_intro_l ⟨by decide, bv64_add_toNat_le hBase (by decide), h0L, h1L⟩))
    dsimp only [restL, restR]; sep_perm
  · intro rets
    dsimp only [keccak2_136_06FullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    have hshaLen := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_256List_length pk
    have hDescLen : (keccakSlicePairBytes (base + 0x6cf0#64) 1184 (base + 0x6cf0#64) 1184).length = 32 := by
      rw [← hDesc, List.length_take, List.length_drop, hLen]; exact Nat.min_eq_left (by decide)
    have hUL := ptsTo_unfocus_two_disjoint base (stack.take 0x7190) (keccakSlicePairBytes (base + 0x6cf0#64) 1184 (base + 0x6cf0#64) 1184) pk
      0x2730 32 0x6cf0 1184 (by decide) (by rw [hL]) (by rw [hL]; decide) hDescLen hPkLen
    rw [updateBytes_noop_of_eq _ _ 0x2730 (by rw [hDescLen, hLdesc, hDesc]), updateBytes_noop_of_eq _ _ 0x6cf0 (by rw [hPkLen, hLpk, hPk])] at hUL
    have hUR := ptsTo_unfocus_two_disjoint (base + 0x7190#64) (stack.drop 0x7190) (sha3_256List pk) (sha3_256List pk)
      0 32 0x350 32 (by decide) (by rw [hR]; decide) (by rw [hR]; decide) hshaLen hshaLen
    have hM0 : (ptsTo base .full (stack.take 0x7190) ∗ ptsTo (base + 0x7190#64) .full (updateBytes (updateBytes (stack.drop 0x7190) 0 (sha3_256List pk)) 0x350 (sha3_256List pk))) ⊢
        ptsTo base .full (updateBytes (updateBytes stack 0x7190 (sha3_256List pk)) 0x74e0 (sha3_256List pk)) := by
      have hR' : (updateBytes (updateBytes (stack.drop 0x7190) 0 (sha3_256List pk)) 0x350 (sha3_256List pk)).length = 29968 - 0x7190 := by
        rw [updateBytes_length _ _ _ (by rw [updateBytes_length _ _ _ (by rw [hR, hshaLen]; decide), hR, hshaLen]; decide),
            updateBytes_length _ _ _ (by rw [hR, hshaLen]; decide), hR]
      have hApp : stack.take 0x7190 ++ updateBytes (updateBytes (stack.drop 0x7190) 0 (sha3_256List pk)) 0x350 (sha3_256List pk) =
          updateBytes (updateBytes stack 0x7190 (sha3_256List pk)) 0x74e0 (sha3_256List pk) := by
        unfold updateBytes; rw [hshaLen, List.take_zero, List.nil_append, List.drop_drop]
        have hl1 : (stack.take 0x7190 ++ sha3_256List pk).length = 0x71b0 := by rw [List.length_append, hL, hshaLen]
        have ht2 : (sha3_256List pk ++ stack.drop (0x7190 + (0 + 32))).take 0x350 = sha3_256List pk ++ (stack.drop 0x71b0).take (0x350 - 32) := by
          rw [List.take_append, hshaLen, List.take_of_length_le (by omega)]
        have hd2 : (sha3_256List pk ++ stack.drop (0x7190 + (0 + 32))).drop (0x350 + 32) = stack.drop 0x7500 := by
          rw [List.drop_append, hshaLen, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
        have ht3 : (stack.take 0x7190 ++ sha3_256List pk ++ stack.drop (0x7190 + 32)).take 0x74e0 =
            stack.take 0x7190 ++ sha3_256List pk ++ (stack.drop 0x71b0).take (0x350 - 32) := by
          rw [List.take_append, hl1, List.take_of_length_le (by omega)]
        have hd3 : (stack.take 0x7190 ++ sha3_256List pk ++ stack.drop (0x7190 + 32)).drop (0x74e0 + 32) = stack.drop 0x7500 := by
          rw [List.drop_append, hl1, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
        rw [ht2, hd2, ht3, hd3]; simp only [List.append_assoc]
      rw [← hApp, AtomSep.ptsTo_append (by rw [hL, hR']; decide), hL]; exact Entails.refl _
    rw [hPkLen]
    have hP0 : ((restL ∗ restR) ∗ F) ∗
        (ptsTo (base + 0x2730#64) .full (keccakSlicePairBytes (base + 0x6cf0#64) 1184 (base + 0x6cf0#64) 1184) ∗
         ptsTo (base + 0x6cf0#64) .full pk ∗
         ptsTo (base + 0x74e0#64) .full (sha3_256List pk) ∗
         ptsTo (base + 0x7190#64) .full (sha3_256List pk) ∗ ⌜rets.length = 1⌝) ⊢
        (((ptsTo (base + 0x2730#64) .full (keccakSlicePairBytes (base + 0x6cf0#64) 1184 (base + 0x6cf0#64) 1184) ∗
           ptsTo (base + 0x6cf0#64) .full pk ∗ restL) ∗
          (ptsTo ((base + 0x7190#64) + BitVec.ofNat 64 0) .full (sha3_256List pk) ∗
           ptsTo ((base + 0x7190#64) + BitVec.ofNat 64 0x350) .full (sha3_256List pk) ∗ restR)) ∗ F) ∗
        ⌜rets.length = 1⌝ := by
      rw [ha0, ha1]; dsimp only [restL, restR]; sep_perm
    refine Entails.trans hP0 (AtomSep.pure_sepConj_elim_right fun hrl => ?_)
    rcases rets with _ | ⟨rv, _ | _⟩
    · simp at hrl
    · exact Entails.trans (AtomSep.sepConj_mono_left _ (Entails.trans (AtomSep.sepConj_mono hUL hUR) hM0)) (hCont rv)
    · simp at hrl

/-! ## 3b. Pointer-OR Extension of `stepMlKemOpsFast` & Single Load/Store Steppers -/

private def matchOrPtr (senv : List SymVal) : Op → Option SymVal
  | .pure (.bin .or .w64) [v1, v2] =>
      match symEnvGet senv v1, symEnvGet senv v2 with
      | .val (.int .w64 0#64), .ptr i off | .ptr i off, .val (.int .w64 0#64) => some (.ptr i off)
      | .ptr 0 off, .val (.int .w64 12#64) | .val (.int .w64 12#64), .ptr 0 off =>
          if Nat.beq (off % 16) 0 then some (.ptr 0 (off + 12)) else none
      | _, _ => none
  | _ => none

private def stepExtOp (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (sbufs : List SymBuf) :
    Option (List SymVal × List SymBuf) :=
  match matchOrPtr senv op with
  | some sv => some (sv :: senv, sbufs)
  | none => stepMlKemOp symMap allocaMap op senv sbufs

private def stepExtOpsFast (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match stepExtOp symMap allocaMap op senv sbufs with
      | none => none
      | some (senv', sbufs') =>
          match op with
          | .store _ _ _ =>
              MlKemV5BufSim.strictSymBufs sbufs' fun sbufs'' =>
                stepExtOpsFast symMap allocaMap rest senv' sbufs''
          | _ =>
              MlKemV5BufSim.strictHead senv' fun senv'' =>
                stepExtOpsFast symMap allocaMap rest senv'' sbufs'

private theorem strictHead_id {β : Type} (senv : List SymVal) (k : List SymVal → β) :
    MlKemV5BufSim.strictHead senv k = k senv := by
  cases senv with | nil => rfl | cons h _ => cases h <;> rfl

private theorem strictList_id {α β : Type} : ∀ (xs : List α) (k : List α → β),
    MlKemV5BufSim.strictList xs k = k xs
  | [], _ => rfl
  | x :: xs, k => strictList_id xs (fun ys => k (x :: ys))

private theorem strictSymBufs_id {β : Type} : ∀ (sbufs : List SymBuf) (k : List SymBuf → β),
    MlKemV5BufSim.strictSymBufs sbufs k = k sbufs
  | [], _ => rfl
  | _ :: rest, k => by
      simp only [MlKemV5BufSim.strictSymBufs, MlKemV5BufSim.strictSymBuf, strictList_id]
      exact strictSymBufs_id rest _

private theorem stepExtOp_preserves_bases {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {op : Op} {senv senv' : List SymVal}
    {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepExtOp symMap allocaMap op senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  dsimp only [stepExtOp] at hStep
  cases hm : matchOrPtr senv op with
  | some sv => rw [hm] at hStep; cases hStep; exact hBases
  | none => rw [hm] at hStep; exact MlKemV5BufSim.stepMlKemOp_preserves_bases hStep hBases

private theorem stepExtOpsFast_preserves_bases {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {bases : Nat → BitVec 64} :
    ∀ {ops : List Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf},
      stepExtOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs') →
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i
  | [], _, _, _, _, hStep, hBases => by cases hStep; exact hBases
  | op :: ops, senv, senv', sbufs, sbufs', hStep, hBases => by
      dsimp only [stepExtOpsFast] at hStep
      cases h1 : stepExtOp symMap allocaMap op senv sbufs with
      | none => rw [h1] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv1, sbufs1⟩; rw [h1] at hStep
          have hRest : stepExtOpsFast symMap allocaMap ops senv1 sbufs1 = some (senv', sbufs') := by
            cases op <;> simpa [strictSymBufs_id, strictHead_id] using hStep
          exact stepExtOpsFast_preserves_bases hRest (stepExtOp_preserves_bases h1 hBases)

private theorem matchOrPtr_sound {bases : Nat → BitVec 64} (hAlign : (bases 0).toNat % 16 = 0)
    {senv : List SymVal} {op : Op} {sv : SymVal} (hm : matchOrPtr senv op = some sv) :
    ∃ v1 v2, op = .pure (.bin .or .w64) [v1, v2] ∧
      ∀ symAddr ab tls, evalCorePureOp symAddr ab tls (.bin .or .w64)
        (envGetList (senv.map (SymVal.eval bases)) [v1, v2]) = sv.eval bases := by
  have hp : ∀ i o, (SymVal.ptr i o).eval bases = .int .w64 (bases i + BitVec.ofNat 64 o) := fun i o => by
    cases o <;> simp [SymVal.eval]
  have h12 : ∀ o, Nat.beq (o % 16) 0 = true → (bases 0 + BitVec.ofNat 64 o) ||| 12#64 = bases 0 + BitVec.ofNat 64 (o + 12) :=
    fun o hm => by
      rw [FromSeedSerBase.orr_0xc_eq_add (FromSeedSerBase.add_aligned16_mod16 hAlign (Nat.eq_of_beq_eq_true hm)),
          BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold matchOrPtr at hm; split at hm
  · rename_i v1 v2; refine ⟨v1, v2, rfl, fun symAddr ab tls => ?_⟩
    rw [MlKemV5BufSim.envGetList_map_symVal]; simp only [List.map]; split at hm
    · rename_i i o h1 h2; cases hm; rw [h1, h2, hp]; simp [SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt]
    · rename_i i o h1 h2; cases hm; rw [h1, h2, hp]; simp [SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt]
    · rename_i o h1 h2; split at hm
      · rename_i hmod; cases hm; rw [h1, h2, hp, hp]
        simp only [SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD, ↓reduceDIte]; congr 1; exact h12 o hmod
      · cases hm
    · rename_i o h1 h2; split at hm
      · rename_i hmod; cases hm; rw [h1, h2, hp, hp]
        simp only [SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD, ↓reduceDIte]; congr 1; rw [BitVec.or_comm]; exact h12 o hmod
      · cases hm
    · cases hm
  · cases hm

private theorem bufFuncMReaches_of_stepExtOpsFast {α : Type} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {bases : Nat → BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    (hAlign : (bases 0).toNat % 16 = 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot)) :
    ∀ {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
      {sbufs sbufs' : List SymBuf} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
      {Q : α → BufMem → Prop} {m : BufMem},
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      stepExtOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs') → SymBufsMatch sbufs m →
      (∀ m', SymBufsMatch sbufs' m' →
        BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem
  | [], _, _, _, _, _, _, _, _, m, _, hStep, hMatch, hCont => by cases hStep; exact hCont m hMatch
  | op :: ops, rest, senv, senv', sbufs, sbufs', regs, k, Q, m, hBases, hStep, hMatch, hCont => by
      dsimp only [stepExtOpsFast] at hStep
      cases h1 : stepExtOp symMap allocaMap op senv sbufs with
      | none => rw [h1] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv1, sbufs1⟩; rw [h1] at hStep
          have hStepRest : stepExtOpsFast symMap allocaMap ops senv1 sbufs1 = some (senv', sbufs') := by
            cases op <;> simpa [strictSymBufs_id, strictHead_id] using hStep
          have hRest : ∀ m1, SymBufsMatch sbufs1 m1 →
              BufFuncMReaches m1 (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv1.map (SymVal.eval bases)) regs k) Q arm64BufRawSem :=
            fun m1 hM1 => bufFuncMReaches_of_stepExtOpsFast hAlign hSym hAlloca (stepExtOp_preserves_bases h1 hBases) hStepRest hM1 hCont
          simp only [List.map_cons, List.cons_append]; dsimp only [stepExtOp] at h1
          cases hm : matchOrPtr senv op with
          | some sv =>
              rw [hm] at h1; cases h1; rcases matchOrPtr_sound hAlign hm with ⟨v1, v2, rfl, hEv⟩
              exact buf_step_pure_val (v := sv.eval bases) (hEv symAddr ab tls) (hRest m hMatch)
          | none =>
              rw [hm] at h1
              have hOps1 : stepMlKemOpsFast symMap allocaMap [op] senv sbufs = some (senv1, sbufs1) := by
                cases op <;> simp [stepMlKemOpsFast, h1, strictSymBufs_id, strictHead_id]
              exact bufFuncMReaches_of_stepMlKemOpsFast hBases hSym hAlloca hOps1 hMatch hRest

private theorem arm64WpFuncM_of_stepExtOpsFast {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {m : BufMem} {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAlign : (bases 0).toNat % 16 = 0) (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepExtOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]; rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail]
  have hReach : BufFuncMReaches m (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map PromotedOp.orig) (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ SymBufsMatch sbufs' m') arm64BufRawSem := by
    rw [show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
    exact bufFuncMReaches_of_stepExtOpsFast hAlign hSym hAlloca hBases hStep hMatch (fun m' hM' => .ret ⟨rfl, hM'⟩)
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach ?_
  rintro ⟨e', r'⟩ m' ⟨hEq, hM'⟩; cases hEq; exact hCont m' hM'

private theorem promoteBlock_empty_ops (b : BlockId) (blk : V4Block) :
    (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map PromotedOp.orig := promoteOps_empty _ _

private def strictSymVal {β : Type} (sv : SymVal) (k : SymVal → β) : β :=
  match sv with
  | .val v => k (.val v)
  | .ptr i o => k (.ptr i o)
  | .ptrPage i o => k (.ptrPage i o)
  | .ptrPageOff i o => k (.ptrPageOff i o)

private theorem strictSymVal_id {β : Type} (sv : SymVal) (k : SymVal → β) : strictSymVal sv k = k sv := by
  cases sv <;> rfl

private def strictListSymVal {β : Type} : List SymVal → (List SymVal → β) → β
  | [], k => k []
  | v :: vs, k => strictSymVal v fun v' => strictListSymVal vs fun vs' => k (v' :: vs')

private theorem strictListSymVal_id {β : Type} : ∀ (vs : List SymVal) (k : List SymVal → β), strictListSymVal vs k = k vs
  | [], _ => rfl
  | v :: vs, k => by simp only [strictListSymVal, strictSymVal_id, strictListSymVal_id]

private def stepExtBr (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (blk : V4Block) (sargs : List SymVal) (sbufs : List SymBuf) : Option (BlockId × List SymVal × List SymBuf) :=
  match blk.term with
  | .br nb na => match stepExtOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
      | none => none
      | some (senv', sbufs') => strictListSymVal (na.map (symEnvGet senv')) fun na' =>
          MlKemV5BufSim.strictSymBufs sbufs' fun sbufs'' => some (nb, na', sbufs'')
  | _ => none

private def stepExtCondBr (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (blk : V4Block) (sargs : List SymVal) (sbufs : List SymBuf) :
    Option (SymVal × BlockId × List SymVal × BlockId × List SymVal × List SymBuf) :=
  match blk.term with
  | .condBr cv tb ta eb ea => match stepExtOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
      | none => none
      | some (senv', sbufs') => strictSymVal (symEnvGet senv' cv) fun cv' =>
          strictListSymVal (ta.map (symEnvGet senv')) fun ta' =>
            strictListSymVal (ea.map (symEnvGet senv')) fun ea' =>
              MlKemV5BufSim.strictSymBufs sbufs' fun sbufs'' => some (cv', tb, ta', eb, ea', sbufs'')
  | _ => none

private theorem bufReaches_br_of_stepExtOpsFast {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block}
    {sargs nextSArgs : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hAlign : (bases 0).toNat % 16 = 0)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepExtBr symMap allocaMap blk sargs sbufs = some (nextBlk, nextSArgs, sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' → BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
      nextBlk (nextSArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  dsimp only [stepExtBr] at hStep; cases hT : blk.term with
  | br nb na =>
      rw [hT] at hStep
      cases hOps : stepExtOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
      | none => rw [hOps] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv', sb'⟩; rw [hOps] at hStep; dsimp only at hStep
          rw [strictListSymVal_id, strictSymBufs_id] at hStep; cases hStep
          refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk (promoteBlock_empty_ops b blk) ?_
          rw [← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
          refine bufFuncMReaches_of_stepExtOpsFast hAlign hSym hAlloca hBases hOps hMatch fun m' hM' => ?_
          simp only [evalPromotedOps, hT, evalPromotedTerm, MlKemV5BufSim.envGetList_map_symVal]; exact .ret (hNext m' hM')
  | _ => rw [hT] at hStep; cases hStep

private theorem bufReaches_condBr_of_stepExtOpsFast {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block} {cv : SymVal} {cond : Bool}
    {sargs tSArgs eSArgs : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hAlign : (bases 0).toNat % 16 = 0)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepExtCondBr symMap allocaMap blk sargs sbufs = some (cv, tb, tSArgs, eb, eSArgs, sbufs'))
    (hCond : cv.eval bases = .bool cond) (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' → if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb (tSArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem
      else BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb (eSArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  dsimp only [stepExtCondBr] at hStep; cases hT : blk.term with
  | condBr cvar tb' ta' eb' ea' =>
      rw [hT] at hStep
      cases hOps : stepExtOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
      | none => rw [hOps] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv', sb'⟩; rw [hOps] at hStep; dsimp only at hStep
          rw [strictSymVal_id, strictListSymVal_id, strictListSymVal_id, strictSymBufs_id] at hStep; cases hStep
          refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk (promoteBlock_empty_ops b blk) ?_
          rw [← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
          refine bufFuncMReaches_of_stepExtOpsFast hAlign hSym hAlloca hBases hOps hMatch fun m' hM' => ?_
          simp only [evalPromotedOps, hT, evalPromotedTerm, MlKemV5BufSim.envGet_map_symVal, hCond, Val.asBool, MlKemV5BufSim.envGetList_map_symVal]
          cases cond <;> exact .ret (by simpa using hNext m' hM')
  | _ => rw [hT] at hStep; cases hStep

private abbrev MemLog := List (MemW × Val × Val)

private def isAddrIndepPure : CorePureOp → Bool
  | .symAddr _ _ | .allocaAddr _ _ | .tlsBase => false
  | _ => true

private def strictVal {β : Type} (v : Val) (k : Val → β) : β :=
  match v with | .int w x => k (.int w x) | .v128 x => k (.v128 x) | .bool b => k (.bool b)

private theorem strictVal_id {β : Type} (v : Val) (k : Val → β) : strictVal v k = k v := by cases v <;> rfl

private def evalArgsStrict : List Val → List VarId → List Val
  | _, [] => []
  | env, a :: rest => strictVal (envGet env a) fun v => v :: evalArgsStrict env rest

private theorem evalArgsStrict_eq : ∀ env args, evalArgsStrict env args = envGetList env args
  | _, [] => rfl
  | env, a :: rest => by simp only [evalArgsStrict, strictVal_id, envGetList, List.map, evalArgsStrict_eq]

private def evalPureVal (p : CorePureOp) (env : List Val) (args : List VarId) : Option Val :=
  match p, args with
  | .const w v, [] => some (.int w v)
  | .const128 v, [] => some (.v128 v)
  | .constBool b, [] => some (.bool b)
  | .bin .add .w64, [a, b] => match envGet env a, envGet env b with | .int .w64 x, .int .w64 y => some (.int .w64 (x + y)) | _, _ => none
  | .bin .sub .w64, [a, b] => match envGet env a, envGet env b with | .int .w64 x, .int .w64 y => some (.int .w64 (x - y)) | _, _ => none
  | .bin .add .w32, [a, b] => match envGet env a, envGet env b with | .int .w32 x, .int .w32 y => some (.int .w32 (x + y)) | _, _ => none
  | .bin .sub .w32, [a, b] => match envGet env a, envGet env b with | .int .w32 x, .int .w32 y => some (.int .w32 (x - y)) | _, _ => none
  | .bin .or .w64, [a, b] => match envGet env a, envGet env b with | .int .w64 x, .int .w64 y => some (.int .w64 (x ||| y)) | _, _ => none
  | .bin .or .w32, [a, b] => match envGet env a, envGet env b with | .int .w32 x, .int .w32 y => some (.int .w32 (x ||| y)) | _, _ => none
  | .bin .and .w64, [a, b] => match envGet env a, envGet env b with | .int .w64 x, .int .w64 y => some (.int .w64 (x &&& y)) | _, _ => none
  | .bin .and .w32, [a, b] => match envGet env a, envGet env b with | .int .w32 x, .int .w32 y => some (.int .w32 (x &&& y)) | _, _ => none
  | .cmp .eq .w64, [a, b] => match envGet env a, envGet env b with | .int .w64 x, .int .w64 y => some (.bool (x == y)) | _, _ => none
  | .boolNot, [a] => match envGet env a with | .bool b => some (.bool (!b)) | _ => none
  | .zext .w16 .w64, [a] => match envGet env a with | .int .w16 x => some (.int .w64 (x.zeroExtend 64)) | _ => none
  | .zext .w32 .w64, [a] => match envGet env a with | .int .w32 x => some (.int .w64 (x.zeroExtend 64)) | _ => none
  | .trunc .w64 .w32, [a] => match envGet env a with | .int .w64 x => some (.int .w32 (x.truncate 32)) | _ => none
  | .trunc .w64 .w16, [a] => match envGet env a with | .int .w64 x => some (.int .w16 (x.truncate 16)) | _ => none
  | p, args => if isAddrIndepPure p then some (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p (evalArgsStrict env args)) else none

private theorem evalCorePureOp_of_addrIndep (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    {p : CorePureOp} (hp : isAddrIndepPure p = true) (vals : List Val) :
    evalCorePureOp symAddr ab tls p vals = evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals := by
  cases p <;> simp [isAddrIndepPure] at hp <;> rfl

private theorem evalPureVal_sound (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    {p : CorePureOp} {env : List Val} {args : List VarId} {v : Val} (h : evalPureVal p env args = some v) :
    evalCorePureOp symAddr ab tls p (envGetList env args) = v := by
  unfold evalPureVal at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  all_goals try (
    split at h
    · cases h; rename_i h1 h2
      simp only [envGetList, List.map, h1, h2, evalCorePureOp, evalBinOp, evalCmpPred, Val.asInt, argAt, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
    · cases h)
  · split at h
    · rename_i b h1; cases h
      simp only [envGetList, List.map, h1, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD]
    · cases h
  all_goals try (
    split at h
    · rename_i x h1; cases h
      simp only [envGetList, List.map, h1, evalCorePureOp, Val.asInt, argAt, List.getD, List.getElem?_cons_zero, Option.getD, ↓reduceDIte]
    · cases h)
  · split at h
    · rename_i hp; cases h; rw [evalArgsStrict_eq]; exact evalCorePureOp_of_addrIndep symAddr ab tls hp _
    · cases h

private def strictListVal {β : Type} : List Val → (List Val → β) → β
  | [], k => k []
  | v :: vs, k => strictVal v fun v' => strictListVal vs fun vs' => k (v' :: vs')

private theorem strictListVal_id {β : Type} : ∀ (vs : List Val) (k : List Val → β), strictListVal vs k = k vs
  | [], _ => rfl
  | v :: vs, k => by simp only [strictListVal, strictVal_id, strictListVal_id]

private def stepValLogOps (hadWrite : Bool) : List Op → List Val → List Val → Option (List Val × MemLog × MemLog)
  | [], env, [] => some (env, [], [])
  | [], _, _ :: _ => none
  | op :: rest, env, loads =>
      match op with
      | .load w a =>
          if hadWrite then none else
          match loads with
          | v :: loads' => strictVal (envGet env a) fun a' =>
              match stepValLogOps false rest (v :: env) loads' with
              | none => none
              | some (e1, ls1, ws1) => some (e1, (w, a', v) :: ls1, ws1)
          | [] => none
      | .store w a v => strictVal (envGet env a) fun a' => strictVal (envGet env v) fun v' =>
          match stepValLogOps true rest env loads with
          | none => none
          | some (e1, ls1, ws1) => some (e1, ls1, (w, a', v') :: ws1)
      | .pure p args => match evalPureVal p env args with
          | none => none
          | some v' => strictVal v' fun v'' => stepValLogOps hadWrite rest (v'' :: env) loads
      | .isaRaw id args => match evalMlKemRaw id (evalArgsStrict env args) with
          | some [out] => strictVal out fun out' => stepValLogOps hadWrite rest (out' :: env) loads
          | _ => none
      | _ => none

private def stepValLogCondBr (blk : V4Block) (args loads : List Val) :
    Option (Val × BlockId × List Val × BlockId × List Val × MemLog × MemLog) :=
  match blk.term with
  | .condBr cv tb ta eb ea => match stepValLogOps false blk.ops args.reverse loads with
      | none => none
      | some (env', ls, ws) => strictVal (envGet env' cv) fun cv' =>
          strictListVal (evalArgsStrict env' ta) fun ta' =>
            strictListVal (evalArgsStrict env' ea) fun ea' =>
              some (cv', tb, ta', eb, ea', ls, ws)
  | _ => none

private def applyWritesCell0 : BufMem → MemLog → Option BufMem
  | m, [] => some m
  | m, (w, a, v) :: rest => (m[0]?).bind fun c => (c.write a.as64 w v).bind fun cs' => applyWritesCell0 (BufMem.replaceAt m 0 cs') rest

private theorem bufFuncMReaches_of_stepValLogOps {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64} :
    ∀ {ops : List Op} {hadWrite : Bool} {rest : List PromotedOp} {env env' loads : List Val}
      {ls ws : MemLog} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m m' : BufMem},
      stepValLogOps hadWrite ops env loads = some (env', ls, ws) →
      (hadWrite = false → ∀ e ∈ ls, ∃ (i : Nat) (c : BufCell), m[i]? = some c ∧ c.read e.2.1.as64 e.1 = some e.2.2) →
      applyWritesCell0 m ws = some m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env' regs k) Q arm64BufRawSem →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map PromotedOp.orig ++ rest) env regs k) Q arm64BufRawSem
  | [], _, _, _, _, [], _, _, _, _, _, m, m', hStep, _, hApp, hCont => by cases hStep; cases hApp; exact hCont
  | [], _, _, _, _, _ :: _, _, _, _, _, _, _, _, hStep, _, _, _ => by cases hStep
  | op :: ops, hadWrite, rest, env, env', loads, ls, ws, regs, k, Q, m, m', hStep, hLd, hApp, hCont => by
      simp only [List.map_cons, List.cons_append]
      cases op with
      | load w a =>
          dsimp only [stepValLogOps] at hStep; cases hadWrite
          · simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases loads with
            | nil => cases hStep
            | cons v loads' =>
                dsimp only at hStep; rw [strictVal_id] at hStep
                cases hRest : stepValLogOps false ops (v :: env) loads' with
                | none => rw [hRest] at hStep; cases hStep
                | some p =>
                    rcases p with ⟨e1, ls1, ws1⟩; rw [hRest] at hStep; cases hStep
                    rcases hLd rfl (w, envGet env a, v) (List.mem_cons_self ..) with ⟨i, c, hCell, hRead⟩
                    exact .load_at (v := v) hCell hRead
                      (bufFuncMReaches_of_stepValLogOps hRest (fun _ e he => hLd rfl e (List.mem_cons_of_mem _ he)) hApp hCont)
          · simp at hStep
      | store w a v =>
          dsimp only [stepValLogOps] at hStep; rw [strictVal_id, strictVal_id] at hStep
          cases hRest : stepValLogOps true ops env loads with
          | none => rw [hRest] at hStep; cases hStep
          | some p =>
              rcases p with ⟨e1, ls1, ws1⟩; rw [hRest] at hStep; cases hStep
              simp only [applyWritesCell0, Option.bind_eq_some_iff] at hApp; rcases hApp with ⟨c, hCell, cs', hWr, hApp2⟩
              exact .store_at (cs' := cs') hCell hWr (bufFuncMReaches_of_stepValLogOps hRest (by intro h; cases h) hApp2 hCont)
      | pure p args =>
          dsimp only [stepValLogOps] at hStep
          cases hv : evalPureVal p env args with
          | none => rw [hv] at hStep; cases hStep
          | some v' =>
              rw [hv] at hStep; dsimp only at hStep; rw [strictVal_id] at hStep
              exact buf_step_pure_val (v := v') (evalPureVal_sound symAddr ab tls hv) (bufFuncMReaches_of_stepValLogOps hStep hLd hApp hCont)
      | isaRaw id args =>
          dsimp only [stepValLogOps] at hStep
          cases hEv : evalMlKemRaw id (evalArgsStrict env args) with
          | none => rw [hEv] at hStep; cases hStep
          | some outs =>
              rw [hEv] at hStep; rw [evalArgsStrict_eq] at hEv; cases outs with
              | nil => cases hStep
              | cons out tail => cases tail with
                | cons _ _ => cases hStep
                | nil =>
                    dsimp only at hStep; rw [strictVal_id] at hStep
                    rcases evalMlKemRaw_sound id (envGetList env args) [out] hEv with ⟨eff, timing, retTys, hTab, hDet⟩
                    refine .isaRaw (eff := eff) (timing := timing) (retTys := retTys) hTab fun outs' hRel _ => ?_
                    rcases hRel with ⟨c, hR⟩; have hEq := hDet c _ hR; subst hEq
                    exact bufFuncMReaches_of_stepValLogOps hStep hLd hApp hCont
      | _ => simp [stepValLogOps] at hStep

private theorem bufReaches_condBr_of_stepValLog {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block}
    {args tVals eVals loads : List Val} {cv : Val} {cond : Bool} {ls ws : MemLog} {rs : RegEnv} {m m' : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hStep : stepValLogCondBr blk args loads = some (cv, tb, tVals, eb, eVals, ls, ws))
    (hLd : ∀ e ∈ ls, ∃ (i : Nat) (c : BufCell), m[i]? = some c ∧ c.read e.2.1.as64 e.1 = some e.2.2)
    (hApp : applyWritesCell0 m ws = some m') (hCond : cv = .bool cond)
    (hNext : if cond then BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb tVals rs m' arm64BufRawSem
      else BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb eVals rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b args rs m arm64BufRawSem := by
  dsimp only [stepValLogCondBr] at hStep; cases hT : blk.term with
  | condBr cvar tb' ta' eb' ea' =>
      rw [hT] at hStep
      cases hOps : stepValLogOps false blk.ops args.reverse loads with
      | none => rw [hOps] at hStep; cases hStep
      | some p =>
          rcases p with ⟨env', ls', ws'⟩; rw [hOps] at hStep; dsimp only at hStep
          rw [strictVal_id, strictListVal_id, strictListVal_id] at hStep
          cases hStep; rw [evalArgsStrict_eq, evalArgsStrict_eq] at hNext
          refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk (promoteBlock_empty_ops b blk) ?_
          rw [show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
          refine bufFuncMReaches_of_stepValLogOps hOps (fun _ => hLd) hApp ?_
          simp only [evalPromotedOps, hT, evalPromotedTerm, hCond, Val.asBool]; cases cond <;> exact .ret (by simpa using hNext)
  | _ => rw [hT] at hStep; cases hStep

/-! ## 4. Part A (`b205..b218 -> b219`): Matrix-Vector NTT Dot + Add `eHat` + Barrett -/

private def stackChunk16 (bs : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  AsmCore.word128OfBytesLE bs (16 * k)

private theorem symBuf_matches_stackChunk16 (base : BitVec 64) (bs : List (BitVec 8))
    (hLen : bs.length = 29968) :
    SymBuf.Matches { base := base, len := 29968, dq := .full, chunk16 := some (stackChunk16 bs) }
      (.init base .full bs) :=
  ⟨bs, rfl, hLen, (by change 29968 ≤ 2 ^ 64; decide), (by intro _ h; cases h), (by intro _ _ h; cases h), (by intro _ _ h; cases h),
   fun f k hf _ hlt => by cases hf; simp only [Val.encodeLE, Val.as128, stackChunk16]; exact (AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [hLen]; exact hlt)).symm⟩

private theorem vecs128BytesFrom_chunk16 (f : Fin 32 → BitVec 128) :
    ∀ (a n k : Nat), k < n →
      ((FromSeedDefs.vecs128BytesFrom f a n).drop (16 * k)).take 16 =
        leBytes128 (f ⟨(a + k) % 32, Nat.mod_lt _ (by decide)⟩)
  | _, 0, _, hk => by omega
  | a, n + 1, 0, _ => by
      simp only [FromSeedDefs.vecs128BytesFrom, Nat.mul_zero, List.drop_zero, Nat.add_zero]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  | a, n + 1, k + 1, hk => by
      simp only [FromSeedDefs.vecs128BytesFrom]
      have hl : (leBytes128 (f ⟨a % 32, Nat.mod_lt _ (by decide)⟩)).length = 16 := by simp
      rw [List.drop_append, hl, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 16 * (k + 1) - 16 = 16 * k by omega,
          vecs128BytesFrom_chunk16 f (a + 1) n k (by omega),
          show a + 1 + k = a + (k + 1) by omega]

private theorem poly16VecBytes_chunk16 (p : Poly16) (k : Nat) (hk : k < 32) :
    ((poly16VecBytes p).drop (16 * k)).take 16 = leBytes128 (PolyVec128 p ⟨k, hk⟩) := by
  simpa [poly16VecBytes, FromSeedDefs.vecs128Bytes, Nat.mod_eq_of_lt hk] using
    vecs128BytesFrom_chunk16 (PolyVec128 p) 0 32 k hk

private theorem slice_eq_of_chunks16 {bs1 bs2 : List (BitVec 8)} {len : Nat}
    (h1 : bs1.length = 16 * len) (h2 : bs2.length = 16 * len)
    (hCh : ∀ k < len, (bs1.drop (16 * k)).take 16 = (bs2.drop (16 * k)).take 16) : bs1 = bs2 := by
  induction len generalizing bs1 bs2 with
  | zero => simp at h1 h2; rw [h1, h2]
  | succ n ih =>
      have h0 : bs1.take 16 = bs2.take 16 := by simpa using hCh 0 (by omega)
      have ht : bs1.drop 16 = bs2.drop 16 := ih (by simp [h1]; omega) (by simp [h2]; omega) fun k hk => by
        simpa [List.drop_drop, show 16 + 16 * k = 16 * (k + 1) by omega] using hCh (k + 1) (by omega)
      rw [← List.take_append_drop 16 bs1, ← List.take_append_drop 16 bs2, h0, ht]

private theorem val_decodeLE_w128_leBytes128 (v : BitVec 128) :
    Val.decodeLE .w128 (leBytes128 v) = .v128 v := by
  simp only [Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128]

private abbrev kC4000 : BitVec 128 := 5316993114016037027336470557871834112#128
private abbrev kCf2ff : BitVec 128 := 323002139300386343124531078118684750591#128

private def zetaW16 (off : Nat) : BitVec 16 :=
  AsmCore.word16OfBytesLE ((zetaAtom.bytes.drop off).take 2) 0

private theorem zetaW16_ne_8000 (c : Nat) (hc : c < 16) :
    (((zetaW16 (128 + 8 * c)).zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false ∧
    (((zetaW16 (132 + 8 * c)).zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false ∧
    (((zetaW16 (130 + 8 * c)).zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false ∧
    (((zetaW16 (134 + 8 * c)).zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false := by
  interval_cases c <;> decide

private theorem val_decodeLE_w16_zeta (off : Nat) :
    Val.decodeLE .w16 ((zetaAtom.bytes.drop off).take 2) = .int .w16 (zetaW16 off) := rfl

private theorem applyWritesCell0_w128_2 (base : BitVec 64) (bs : List (BitVec 8)) (rest : BufMem)
    (o0 o1 : Nat) (v0 v1 : BitVec 128) (hLen : bs.length = 29968) (h0 : o0 + 16 ≤ 29968) (h1 : o1 + 16 ≤ 29968) :
    applyWritesCell0 (.init base .full bs :: rest)
      [(.w128, .int .w64 (base + BitVec.ofNat 64 o0), .v128 v0),
       (.w128, .int .w64 (base + BitVec.ofNat 64 o1), .v128 v1)] =
      some (.init base .full (updateBytes (updateBytes bs o0 (leBytes128 v0)) o1 (leBytes128 v1)) :: rest) := by
  have hL1 : (updateBytes bs o0 (leBytes128 v0)).length = 29968 := by
    rw [updateBytes_length _ _ _ (by simp [hLen]; omega), hLen]
  simp only [applyWritesCell0, List.getElem?_cons_zero, Option.bind_some, Val.as64,
    BufCell.write_init_at base bs o0 .w128 (.v128 v0) (by omega) (by simp [hLen]; omega),
    BufCell.write_init_at base (updateBytes bs o0 (leBytes128 v0)) o1 .w128 (.v128 v1) (by omega) (by simp [hL1]; omega),
    BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero,
    List.singleton_append, Val.encodeLE, Val.as128]

private theorem zetaW16_eq_mont (c : Nat) (hc : c < 16) :
    zetaW16 (128 + 8 * c) = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.montZetaAt (64 + 4 * c) ∧
    zetaW16 (132 + 8 * c) = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.montZetaAt (64 + 4 * c + 2) ∧
    zetaW16 (130 + 8 * c) = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.montZetaAt (64 + 4 * c + 1) ∧
    zetaW16 (134 + 8 * c) = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.montZetaAt (64 + 4 * c + 3) := by
  interval_cases c <;> decide

private theorem zeta_pack_nttMulZ (c : Nat) (hc : c < 16) :
    let q0 : BitVec 64 := (zetaW16 (128 + 8 * c)).zeroExtend 64
    let q2 : BitVec 64 := (zetaW16 (132 + 8 * c)).zeroExtend 64
    let q1 : BitVec 64 := (zetaW16 (130 + 8 * c)).zeroExtend 64
    let q3 : BitVec 64 := (zetaW16 (134 + 8 * c)).zeroExtend 64
    let mk (a b : BitVec 64) : BitVec 128 :=
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
            ((a.truncate 32).zeroExtend 128) 1 (b.truncate 16))
          2 (((0#32 - a.truncate 32).zeroExtend 64).truncate 16))
        3 (((0#32 - b.truncate 32).zeroExtend 64).truncate 16)
    mk q0 q2 = FromSeedMulBase.nttMulZLoLit c ∧ mk q1 q3 = FromSeedMulBase.nttMulZHiLit c := by
  have h1 : ∀ x : BitVec 16, ((x.zeroExtend 64).truncate 32).zeroExtend 128 = (x.zeroExtend 32).zeroExtend 128 := by intro x; bv_solve
  have h2 : ∀ x : BitVec 16, (x.zeroExtend 64).truncate 16 = x := by intro x; bv_solve
  have h3 : ∀ x : BitVec 16, ((0#32 - (x.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16 = -x := by intro x; bv_solve
  rcases zetaW16_eq_mont c hc with ⟨e0, e2, e1, e3⟩
  dsimp only [FromSeedMulBase.nttMulZLoLit, FromSeedMulBase.nttMulZHiLit]
  rw [h1, h2, h3, h3, h1, h2, h3, h3, e0, e2, e1, e3]; exact ⟨rfl, rfl⟩

private def b208Args (base zetaBase x29 : BitVec 64) (r col c : Nat) : List Val :=
  [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 (BitVec.ofNat 64 (512 * (col + 1))),
   .int .w64 (BitVec.ofNat 64 (16 + 512 * r)), .int .w64 (zetaBase + BitVec.ofNat 64 (134 + 8 * c)),
   .int .w64 x29, .v128 0#128, .int .w64 (BitVec.ofNat 64 (1536 * (r + 2))), .v128 kC4000, .v128 kCf2ff,
   .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r)), .int .w64 (zetaBase + 134#64),
   .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64, .int .w64 (base + 0x2730#64),
   .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
   .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * r)), .int .w64 (BitVec.ofNat 64 (1536 * (r + 1) + 512 * col)),
   .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * col)),
   .int .w64 (base + BitVec.ofNat 64 (0x0ed0 + 1536 * r + 512 * col))]

private def b214Args (base zetaBase x29 : BitVec 64) (r col : Nat) : List Val :=
  [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 (BitVec.ofNat 64 (512 * (col + 1))),
   .int .w64 (BitVec.ofNat 64 (16 + 512 * r)), .int .w64 x29, .v128 0#128,
   .int .w64 (BitVec.ofNat 64 (1536 * (r + 2))), .v128 kC4000, .v128 kCf2ff, .v128 (dup8x16 3329#16),
   .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r)), .int .w64 (zetaBase + 134#64),
   .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64, .int .w64 (base + 0x2730#64),
   .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
   .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * r)), .int .w64 (BitVec.ofNat 64 (1536 * (r + 1) + 512 * col))]

private theorem read_poly_chunk16 {base : BitVec 64} {stack : List (BitVec 8)} {p : Poly16}
    {baseOff k : Nat} (hLen : stack.length = 29968) (hk : k < 32) (hbnd : baseOff + 512 ≤ 29968)
    (hPoly : (stack.drop baseOff).take 512 = poly16VecBytes p) :
    (BufCell.init base .full stack).read (base + BitVec.ofNat 64 (baseOff + 16 * k)) .w128 =
      some (.v128 (PolyVec128 p ⟨k, hk⟩)) := by
  rw [BufCell.read_init_at _ _ _ _ _ (by rw [hLen]; decide) (by change _ + 16 ≤ _; omega)]
  have h2 : (stack.drop (baseOff + 16 * k)).take 16 = ((poly16VecBytes p).drop (16 * k)).take 16 := by
    rw [← hPoly, List.drop_take, List.take_take, List.drop_drop, show min 16 (512 - 16 * k) = 16 by omega]
  rw [h2, poly16VecBytes_chunk16 p k hk, val_decodeLE_w128_leBytes128]

private theorem bv64_add_neg_ofNat (a d : Nat) (h : d ≤ a) (hd : d ≤ 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - d) = BitVec.ofNat 64 (a - d) := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - d) + BitVec.ofNat 64 d := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add, show d + (2 ^ 64 - d) = 2 ^ 64 by omega,
      show BitVec.ofNat 64 (2 ^ 64) = 0#64 from rfl, BitVec.add_zero]

private theorem updateBytes_pair16_spec {stack stack0 : List (BitVec 8)} {dstOff c : Nat}
    {target : Poly16} (hSLen : stack.length = 29968) (hc : c < 16) (hdst : dstOff + 512 ≤ 29968)
    (hPref : ∀ k (hk : k < 2 * c), (stack.drop (dstOff + 16 * k)).take 16 = leBytes128 (PolyVec128 target ⟨k, by omega⟩))
    (hPres : ∀ o n, o + n ≤ dstOff ∨ dstOff + 512 ≤ o → (stack.drop o).take n = (stack0.drop o).take n) :
    let stack1 := updateBytes (updateBytes stack (dstOff + 32 * c) (leBytes128 (PolyVec128 target ⟨2 * c, by omega⟩)))
      (dstOff + 32 * c + 16) (leBytes128 (PolyVec128 target ⟨2 * c + 1, by omega⟩))
    stack1.length = 29968 ∧
    (∀ k (hk : k < 2 * (c + 1)), (stack1.drop (dstOff + 16 * k)).take 16 = leBytes128 (PolyVec128 target ⟨k, by omega⟩)) ∧
    (∀ o n, o + n ≤ dstOff ∨ dstOff + 512 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) := by
  intro stack1
  have hl128 : ∀ v, (leBytes128 v).length = 16 := fun _ => by simp
  have hL1 : (updateBytes stack (dstOff + 32 * c) (leBytes128 (PolyVec128 target ⟨2 * c, by omega⟩))).length = 29968 := by
    rw [updateBytes_length _ _ _ (by rw [hl128, hSLen]; omega), hSLen]
  refine ⟨by rw [show stack1 = updateBytes _ (dstOff + 32 * c + 16) _ from rfl,
      updateBytes_length _ _ _ (by rw [hl128, hL1]; omega), hL1], fun k hk => ?_, fun o n hd => ?_⟩
  · by_cases h1 : k = 2 * c + 1
    · subst h1; rw [show dstOff + 16 * (2 * c + 1) = dstOff + 32 * c + 16 by omega]
      have h := drop_take_updateBytes_eq (updateBytes stack (dstOff + 32 * c) (leBytes128 (PolyVec128 target ⟨2 * c, by omega⟩)))
        (leBytes128 (PolyVec128 target ⟨2 * c + 1, by omega⟩)) (dstOff + 32 * c + 16) (by rw [hl128, hL1]; omega)
      rwa [hl128] at h
    · rw [show stack1 = updateBytes _ (dstOff + 32 * c + 16) _ from rfl,
          drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hl128, hL1]; omega) (Or.inl (by omega))]
      by_cases h0 : k = 2 * c
      · subst h0; rw [show dstOff + 16 * (2 * c) = dstOff + 32 * c by omega]
        have h := drop_take_updateBytes_eq stack (leBytes128 (PolyVec128 target ⟨2 * c, by omega⟩))
          (dstOff + 32 * c) (by rw [hl128, hSLen]; omega)
        rwa [hl128] at h
      · rw [drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hl128, hSLen]; omega) (Or.inl (by omega))]
        exact hPref k (by omega)
  · rw [show stack1 = updateBytes _ (dstOff + 32 * c + 16) _ from rfl,
        drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hl128, hL1]; omega)
          (by rw [hl128]; rcases hd with h | h <;> [left; right] <;> omega),
        drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hl128, hSLen]; omega)
          (by rw [hl128]; rcases hd with h | h <;> [left; right] <;> omega)]
    exact hPres o n hd

private theorem nttMulNeonPairWithZ_eq_of_steps
    {zLo zHi vA0 vA1 vB0 vB1 aOdd bOdd aEven bEven tOdd c1Lo c1Hi r0 r1 : BitVec 128}
    (haO : simdTrn2_8h vA0 vA1 = aOdd) (hbO : simdTrn2_8h vB0 vB1 = bOdd)
    (haE : simdTrn1_8h vA0 vA1 = aEven) (hbE : simdTrn1_8h vB0 vB1 = bEven)
    (htO : simdSub8h (simdSshr8h (simdSqdmulh8h bOdd aOdd) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bOdd aOdd) (dup8x16 ((62209#64).truncate 16)))
        (dup8x16 ((3329#64).truncate 16))) 1) = tOdd)
    (hc1L : simdSmlal4s false (simdSmull4s false aEven bOdd) aOdd bEven = c1Lo)
    (hc1H : simdSmlal4s true (simdSmull4s true aEven bOdd) aOdd bEven = c1Hi)
    (hr1 : simdSub8h (simdTrn2_8h c1Lo c1Hi)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h c1Lo c1Hi) (dup8x16 ((62209#64).truncate 16)))
        (dup8x16 ((3329#64).truncate 16))) 1) = r1)
    (hr0 : let c0Lo := simdSmlal4s false (simdSmull4s false tOdd zLo) aEven bEven
      let c0Hi := simdSmlal4s true (simdSmull4s false (simdExt16b tOdd tOdd 8) zHi) aEven bEven
      simdSub8h (simdTrn2_8h c0Lo c0Hi)
        (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h c0Lo c0Hi) (dup8x16 ((62209#64).truncate 16)))
          (dup8x16 ((3329#64).truncate 16))) 1) = r0) :
    let u0 := simdTrn1_8h r0 r1; let u1 := simdTrn2_8h r0 r1
    let s0 := simdTrn1_4s u0 u1; let s1 := simdTrn2_4s u0 u1
    (simdUzp1_4s s0 (simdRev64_4s s0), simdUzp1_4s s1 (simdRev64_4s s1)) =
      FromSeedMulBase.nttMulNeonPairWithZ zLo zHi vA0 vA1 vB0 vB1 := by
  have h1 : (62209#64).truncate 16 = 0xf301#16 := rfl
  have h2 : (3329#64).truncate 16 = 0x0d01#16 := rfl
  rw [h1, h2] at htO hr1 hr0
  dsimp only [FromSeedMulBase.nttMulNeonPairWithZ]
  rw [haO, hbO, haE, hbE, htO, hc1L, hc1H, hr1, hr0]

private theorem bufReaches_step_blk_split3 {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {blk : V4Block} {n1 n2 : Nat}
    {args : List Val} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hBody : BufFuncMReaches m (evalPromotedOps symAddr ab tls
      ((blk.ops.take n1).map PromotedOp.orig ++
        (((blk.ops.drop n1).take n2).map PromotedOp.orig ++ ((blk.ops.drop (n1 + n2)).map PromotedOp.orig ++ [])))
      args.reverse rs (fun env' rs' => evalPromotedTerm blk.term env' rs'))
      (fun out m' => match out with
        | .ret rv rr => Stop (.ret rv rr) m'
        | .jump nb na nr => BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb na nr m' arm64BufRawSem)
      arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b args rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk (promoteBlock_empty_ops b blk) ?_
  have h1 : blk.ops = blk.ops.take n1 ++ ((blk.ops.drop n1).take n2 ++ blk.ops.drop (n1 + n2)) := by
    have h2 := (List.take_append_drop n2 (blk.ops.drop n1)).symm; rw [List.drop_drop] at h2
    rw [← h2, List.take_append_drop]
  rw [h1, List.map_append, List.map_append, ← List.append_nil ((blk.ops.drop (n1 + n2)).map PromotedOp.orig)]
  exact hBody

private theorem bufReaches_b212 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base zetaBase x29 : BitVec 64} {r col c : Nat} {vA0 vA1 vB0 vB1 : BitVec 128}
    {q0 q2 q1 q3 : BitVec 64} {zLo zHi : BitVec 128} {m : BufMem}
    (hzLo : Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16
      (BitVec.zeroExtend 128 (BitVec.truncate 32 q0)) 1 (BitVec.truncate 16 q2))
      2 (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 q0))))
      3 (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 q2))) = zLo)
    (hzHi : Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16
      (BitVec.zeroExtend 128 (BitVec.truncate 32 q1)) 1 (BitVec.truncate 16 q3))
      2 (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 q1))))
      3 (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 q3))) = zHi)
    (hLd : ∀ e ∈ ([(.w128, .int .w64 (base + BitVec.ofNat 64 (0x0ed0 + 1536 * r + 512 * col) + BitVec.ofNat 64 (32 * c)), .v128 vA0),
        (.w128, .int .w64 (base + BitVec.ofNat 64 (0x0ed0 + 1536 * r + 512 * col) + BitVec.ofNat 64 (32 * c) + 16#64), .v128 vA1),
        (.w128, .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * col) + BitVec.ofNat 64 (32 * c) + 6208#64), .v128 vB0),
        (.w128, .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * col) + BitVec.ofNat 64 (32 * c) + 6224#64), .v128 vB1)] : MemLog),
      ∃ (i : Nat) (cell : BufCell), m[i]? = some cell ∧ cell.read e.2.1.as64 e.1 = some e.2.2)
    (hNext : let pair := FromSeedMulBase.nttMulNeonPairWithZ zLo zHi vB0 vB1 vA0 vA1
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 213
        [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 (BitVec.ofNat 64 (512 * (col + 1))),
         .int .w64 (BitVec.ofNat 64 (16 + 512 * r)), .int .w64 (zetaBase + BitVec.ofNat 64 (134 + 8 * c) + 8#64),
         .int .w64 (base + 0x2730#64 + BitVec.ofNat 64 (32 * c)), .int .w64 x29, .v128 0#128, .v128 pair.1,
         .int .w64 (BitVec.ofNat 64 (1536 * (r + 2))), .v128 kC4000, .v128 kCf2ff,
         .v128 (dup8x16 ((3329#64).truncate 16)), .bool ((BitVec.ofNat 64 (32 * c) + 32#64 - 512#64) == 0#64),
         .v128 pair.2, .int .w64 (base + BitVec.ofNat 64 (17440 + 512 * r)), .int .w64 (zetaBase + 134#64),
         .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64, .int .w64 (base + 0x2730#64),
         .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * r)), .int .w64 (BitVec.ofNat 64 (1536 * (r + 1) + 512 * col)),
         .int .w64 (BitVec.ofNat 64 (32 * c) + 32#64), .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * col)),
         .int .w64 (base + BitVec.ofNat 64 (0x0ed0 + 1536 * r + 512 * col))] rs m arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 212
      [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 (BitVec.ofNat 64 (512 * (col + 1))),
       .int .w64 (BitVec.ofNat 64 (16 + 512 * r)), .int .w64 (zetaBase + BitVec.ofNat 64 (134 + 8 * c) + 8#64),
       .int .w64 q0, .int .w64 q1, .int .w64 x29, .v128 0#128, .int .w64 q2, .int .w64 q3,
       .int .w64 (BitVec.ofNat 64 (1536 * (r + 2))), .v128 kC4000, .v128 kCf2ff,
       .int .w64 (base + BitVec.ofNat 64 (17440 + 512 * r)), .int .w64 (zetaBase + 134#64),
       .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64, .int .w64 (base + 0x2730#64),
       .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
       .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * r)), .int .w64 (BitVec.ofNat 64 (1536 * (r + 1) + 512 * col)),
       .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * col)),
       .int .w64 (base + BitVec.ofNat 64 (0x0ed0 + 1536 * r + 512 * col))] rs m arm64BufRawSem := by
  refine bufReaches_step_blk_split3 (b := 212) (n1 := 65) (n2 := 17) rfl ?_
  refine bufFuncMReaches_of_stepValLogOps (hadWrite := false) (ws := [])
    (loads := [.v128 vA0, .v128 vA1, .v128 vB0, .v128 vB1]) rfl (fun _ => hLd) rfl ?_
  rw [hzLo, hzHi]
  generalize haO : simdTrn2_8h vB0 vB1 = aOdd
  generalize hbO : simdTrn2_8h vA0 vA1 = bOdd
  generalize haE : simdTrn1_8h vB0 vB1 = aEven
  generalize hbE : simdTrn1_8h vA0 vA1 = bEven
  generalize hc1L : simdSmlal4s false (simdSmull4s false aEven bOdd) aOdd bEven = c1Lo
  generalize hc1H : simdSmlal4s true (simdSmull4s true aEven bOdd) aOdd bEven = c1Hi
  generalize htO : simdSub8h (simdSshr8h (simdSqdmulh8h bOdd aOdd) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bOdd aOdd) (dup8x16 ((62209#64).truncate 16)))
      (dup8x16 ((3329#64).truncate 16))) 1) = tOdd
  refine bufFuncMReaches_of_stepValLogOps (hadWrite := false) (ws := []) (loads := []) rfl (by intro _ _ h; cases h) rfl ?_
  generalize hr1 : simdSub8h (simdTrn2_8h c1Lo c1Hi)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h c1Lo c1Hi) (dup8x16 ((62209#64).truncate 16)))
      (dup8x16 ((3329#64).truncate 16))) 1) = r1
  generalize hr0 : simdSub8h (simdTrn2_8h (simdSmlal4s false (simdSmull4s false tOdd zLo) aEven bEven)
      (simdSmlal4s true (simdSmull4s false (simdExt16b tOdd tOdd 8) zHi) aEven bEven))
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h (simdSmlal4s false (simdSmull4s false tOdd zLo) aEven bEven)
      (simdSmlal4s true (simdSmull4s false (simdExt16b tOdd tOdd 8) zHi) aEven bEven))
      (dup8x16 ((62209#64).truncate 16))) (dup8x16 ((3329#64).truncate 16))) 1) = r0
  refine bufFuncMReaches_of_stepValLogOps (hadWrite := false) (ws := []) (loads := []) rfl (by intro _ _ h; cases h) rfl ?_
  have hPair := nttMulNeonPairWithZ_eq_of_steps haO hbO haE hbE htO hc1L hc1H hr1 hr0
  have hP0 := congrArg Prod.fst hPair; have hP1 := congrArg Prod.snd hPair
  dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet]
  dsimp only at hP0 hP1 hNext
  rw [hP0, hP1]; exact .ret hNext

private theorem partA_nttMul_loop {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base zetaBase x29 : BitVec 64} {r col : Nat} {aPoly sPoly : Poly16}
    (hr : r < 3) (hcol : col < 3) {stack0 : List (BitVec 8)} (hLen0 : stack0.length = 29968)
    (hA : (stack0.drop (0x0ed0 + 1536 * r + 512 * col)).take 512 = poly16VecBytes aPoly)
    (hS : (stack0.drop (0x2110 + 512 * col)).take 512 = poly16VecBytes sPoly)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop 0x2730).take 512 = poly16VecBytes (neonPolyNttMul16 aPoly sPoly) →
      (∀ o n, o + n ≤ 0x2730 ∨ 0x2930 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
        (b214Args base zetaBase x29 r col) rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 208
      (b208Args base zetaBase x29 r col 0) rs [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
  let prod := neonPolyNttMul16 aPoly sPoly
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun rem args r' m =>
    ∃ c stack, rem + c = 16 ∧ ∃ (hc : c < 16), args = b208Args base zetaBase x29 r col c ∧ r' = rs ∧
      m = [.init base .full stack, .init zetaBase .discarded zetaAtom.bytes] ∧ stack.length = 29968 ∧
      (∀ k (hk : k < 2 * c), (stack.drop (0x2730 + 16 * k)).take 16 = leBytes128 (PolyVec128 prod ⟨k, by omega⟩)) ∧
      (∀ o n, o + n ≤ 0x2730 ∨ 0x2930 ≤ o → (stack.drop o).take n = (stack0.drop o).take n)
  refine BufReaches.loop_nat (pfn := promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) 208 Inv Stop ?_ 16
    (b208Args base zetaBase x29 r col 0) rs [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes]
    ⟨0, stack0, rfl, ⟨by decide, rfl, rfl, rfl, hLen0, fun _ hk => by omega, fun _ _ _ => rfl⟩⟩
  intro rem args r' m ih ⟨c, stack, hrem, ⟨hc, hargs, hr', hm, hSLen, hPref, hPres⟩⟩
  subst hargs; subst hr'; subst hm
  have hZ := zetaW16_ne_8000 c hc; have hZP := zeta_pack_nttMulZ c hc
  have hZetaRd : ∀ d, d ≤ 6 →
      (BufCell.init zetaBase .discarded zetaAtom.bytes).read
        (zetaBase + BitVec.ofNat 64 (128 + 8 * c + d)) .w16 = some (.int .w16 (zetaW16 (128 + 8 * c + d))) := fun d hd => by
    have hZLen : zetaAtom.bytes.length = 256 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.zetaAtom_bytes_len
    rw [BufCell.read_init_at _ _ _ _ _ (by rw [hZLen]; decide) (by change _ + 2 ≤ zetaAtom.bytes.length; rw [hZLen]; omega), val_decodeLE_w16_zeta]
  have hA' : (stack.drop (0x0ed0 + 1536 * r + 512 * col)).take 512 = poly16VecBytes aPoly :=
    (hPres _ _ (Or.inl (by omega))).trans hA
  have hS' : (stack.drop (0x2110 + 512 * col)).take 512 = poly16VecBytes sPoly :=
    (hPres _ _ (Or.inl (by omega))).trans hS
  have hLdZ : ∀ (off d : Nat), d ≤ 6 → off = 134 + 8 * c - (6 - d) →
      (BufCell.init zetaBase .discarded zetaAtom.bytes).read
        (zetaBase + BitVec.ofNat 64 (134 + 8 * c) + BitVec.ofNat 64 (2 ^ 64 - (6 - d))) .w16 =
        some (.int .w16 (zetaW16 off)) := fun off d hd ho => by
    rw [BitVec.add_assoc, bv64_add_neg_ofNat _ _ (by omega) (by omega), show 134 + 8 * c - (6 - d) = 128 + 8 * c + d by omega,
        show off = 128 + 8 * c + d by omega]; exact hZetaRd d hd
  refine bufReaches_condBr_of_stepValLog (b := 208) (cond := false) (loads := [.int .w16 (zetaW16 (128 + 8 * c))])
    rfl rfl (by rintro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨1, _, rfl, hLdZ _ 0 (by omega) (by omega)⟩)
    rfl (by congr 1; exact hZ.1) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine bufReaches_condBr_of_stepValLog (b := 209) (cond := false) (loads := [.int .w16 (zetaW16 (132 + 8 * c))])
    rfl rfl (by rintro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨1, _, rfl, hLdZ _ 4 (by omega) (by omega)⟩)
    rfl (by congr 1; exact hZ.2.1) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine bufReaches_condBr_of_stepValLog (b := 210) (cond := false) (loads := [.int .w16 (zetaW16 (130 + 8 * c))])
    rfl rfl (by rintro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨1, _, rfl, hLdZ _ 2 (by omega) (by omega)⟩)
    rfl (by congr 1; exact hZ.2.2.1) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine bufReaches_condBr_of_stepValLog (b := 211) (cond := false) (loads := [.int .w16 (zetaW16 (134 + 8 * c))])
    rfl rfl (by rintro e he; simp only [List.mem_singleton] at he; subst he; refine ⟨1, _, rfl, ?_⟩
                dsimp only [Val.as64]; rw [show 134 + 8 * c = 128 + 8 * c + 6 by omega]; exact hZetaRd 6 (by omega))
    rfl (by congr 1; exact hZ.2.2.2) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  let vA0 := PolyVec128 aPoly ⟨2 * c, by omega⟩; let vA1 := PolyVec128 aPoly ⟨2 * c + 1, by omega⟩
  let vB0 := PolyVec128 sPoly ⟨2 * c, by omega⟩; let vB1 := PolyVec128 sPoly ⟨2 * c + 1, by omega⟩
  refine bufReaches_b212 (vA0 := vA0) (vA1 := vA1) (vB0 := vB0) (vB1 := vB1) hZP.1 hZP.2 ?_ ?_
  · rintro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> refine ⟨0, _, rfl, ?_⟩ <;> dsimp only [Val.as64]
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 0x0ed0 + 1536 * r + 512 * col + 32 * c =
        0x0ed0 + 1536 * r + 512 * col + 16 * (2 * c) by omega]
      exact read_poly_chunk16 hSLen (by omega) (by omega) hA'
    · rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show 0x0ed0 + 1536 * r + 512 * col + (32 * c + 16) = 0x0ed0 + 1536 * r + 512 * col + 16 * (2 * c + 1) by omega]
      exact read_poly_chunk16 hSLen (by omega) (by omega) hA'
    · rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show 0x08d0 + 512 * col + (32 * c + 6208) = 0x2110 + 512 * col + 16 * (2 * c) by omega]
      exact read_poly_chunk16 hSLen (by omega) (by omega) hS'
    · rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show 0x08d0 + 512 * col + (32 * c + 6224) = 0x2110 + 512 * col + 16 * (2 * c + 1) by omega]
      exact read_poly_chunk16 hSLen (by omega) (by omega) hS'
  have hPair := FromSeedMulBase.nttMulPair_swap_step hc rfl rfl aPoly sPoly
  rw [hPair]
  let stack1 := updateBytes (updateBytes stack (0x2730 + 32 * c) (leBytes128 (PolyVec128 prod ⟨2 * c, by omega⟩)))
    (0x2730 + 32 * c + 16) (leBytes128 (PolyVec128 prod ⟨2 * c + 1, by omega⟩))
  have hApp : applyWritesCell0 [.init base .full stack, .init zetaBase .discarded zetaAtom.bytes]
      [(.w128, .int .w64 (base + 0x2730#64 + BitVec.ofNat 64 (32 * c)), .v128 (PolyVec128 prod ⟨2 * c, by omega⟩)),
       (.w128, .int .w64 (base + 0x2730#64 + BitVec.ofNat 64 (32 * c) + 16#64), .v128 (PolyVec128 prod ⟨2 * c + 1, by omega⟩))] =
      some [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact applyWritesCell0_w128_2 base stack _ _ _ _ _ hSLen (by omega) (by omega)
  have hCondEq : (!((BitVec.ofNat 64 (32 * c) + 32#64 - 512#64) == 0#64)) = decide (c + 1 < 16) :=
    (show ∀ c' < 16, (!((BitVec.ofNat 64 (32 * c') + 32#64 - 512#64) == 0#64)) = decide (c' + 1 < 16) from
      fun c' hc' => by interval_cases c' <;> decide) c hc
  refine bufReaches_condBr_of_stepValLog (b := 213) (cond := decide (c + 1 < 16)) (loads := []) rfl rfl
    (by intro _ h; cases h) hApp (congrArg Val.bool hCondEq) ?_
  obtain ⟨hS1Len, hPref1, hPres1⟩ := updateBytes_pair16_spec hSLen hc (by decide) hPref hPres
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true, ↓reduceIte]
    refine ih (rem - 1) (by omega) _ _ _ ⟨c + 1, stack1, by omega, ⟨hlt, ?_, rfl, rfl, hS1Len, hPref1, hPres1⟩⟩
    simp only [b208Args, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 134 + 8 * c + 8 = 134 + 8 * (c + 1) by omega, show 32 * c + 32 = 32 * (c + 1) by omega]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine hExit stack1 hS1Len (slice_eq_of_chunks16 (len := 32) (by rw [List.length_take, List.length_drop, hS1Len]; decide)
      (by rw [poly16VecBytes_length]) fun k hk => ?_) hPres1
    rw [List.drop_take, List.take_take, List.drop_drop, show min 16 (512 - 16 * k) = 16 by omega,
        poly16VecBytes_chunk16 prod k hk]; exact hPref1 k (by omega)

private theorem lookupNat_none_of_forall {α : Type} : ∀ {l : List (Nat × α)} {k : Nat},
    (∀ p ∈ l, p.1 ≠ k) → MlKemV5BufSim.lookupNat l k = none
  | [], _, _ => rfl
  | (k', _) :: rest, k, h => by
      have hne : Nat.beq k' k = false := by
        cases hb : Nat.beq k' k with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) (h (k', _) (List.mem_cons_self ..))
      simp only [MlKemV5BufSim.lookupNat, hne]; exact lookupNat_none_of_forall fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem lookupNat_none_of_keys_in {α : Type} {l : List (Nat × α)} {lo hi k : Nat}
    (hAll : (l.map Prod.fst).all (fun x => decide (lo ≤ x ∧ x < hi)) = true) (hOut : k < lo ∨ hi ≤ k) :
    MlKemV5BufSim.lookupNat l k = none := by
  refine lookupNat_none_of_forall fun p hp => ?_
  have h1 := List.all_eq_true.mp hAll p.1 (List.mem_map_of_mem hp); simp only [decide_eq_true_eq] at h1; omega

private theorem stackChunk16_poly {stack : List (BitVec 8)} {p : Poly16} {baseK k : Nat}
    (hLen : stack.length = 29968) (hk : k < 32) (hbnd : 16 * baseK + 512 ≤ 29968)
    (hPoly : (stack.drop (16 * baseK)).take 512 = poly16VecBytes p) :
    stackChunk16 stack (baseK + k) = PolyVec128 p ⟨k, hk⟩ := by
  have h1 : leBytes128 (stackChunk16 stack (baseK + k)) = (stack.drop (16 * (baseK + k))).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have h2 : (stack.drop (16 * (baseK + k))).take 16 = leBytes128 (PolyVec128 p ⟨k, hk⟩) := by
    rw [show 16 * (baseK + k) = 16 * baseK + 16 * k by omega, ← poly16VecBytes_chunk16 p k hk, ← hPoly,
        List.drop_take, List.take_take, List.drop_drop, show min 16 (512 - 16 * k) = 16 by omega]
  have h3 := congrArg (fun bs => AsmCore.word128OfBytesLE bs 0) (h1.trans h2)
  simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using h3

private theorem symBuf_preserves_slice16 {base : BitVec 64} {sb : SymBuf} {stack0 stack1 : List (BitVec 8)}
    {off len16 : Nat} (hM : sb.Matches (.init base .full stack1)) (hLen0 : stack0.length = 29968)
    (hSbLen : sb.len = 29968) (hCh : sb.chunk16 = some (stackChunk16 stack0))
    (hOff : off % 16 = 0) (hBnd : off + 16 * len16 ≤ 29968)
    (hMiss : ∀ k < len16, MlKemV5BufSim.lookupNat sb.cache16 (off + 16 * k) = none) :
    (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16) := by
  rcases hM with ⟨bs, hEq, hBsLen, _, _, _, _, hCh16⟩; injection hEq with _ _ hBsEq; subst hBsEq
  refine slice_eq_of_chunks16 (len := len16) (by rw [List.length_take, List.length_drop, hBsLen, hSbLen]; omega)
    (by rw [List.length_take, List.length_drop, hLen0]; omega) fun k hk => ?_
  rw [List.drop_take, List.take_take, List.drop_drop, List.drop_take, List.take_take, List.drop_drop,
      show min 16 (16 * len16 - 16 * k) = 16 by omega]
  have hIdx : off + 16 * k = 16 * (off / 16 + k) := by omega
  rw [hIdx, hCh16 (stackChunk16 stack0) (off / 16 + k) hCh (by rw [← hIdx]; exact hMiss k hk) (by rw [hSbLen]; omega)]
  simp only [Val.encodeLE, Val.as128, stackChunk16]
  exact AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)

private theorem symBuf_poly_eq_of_cache16 {base : BitVec 64} {sb : SymBuf} {stack1 : List (BitVec 8)}
    {dst : Nat} {p : Poly16} (hM : sb.Matches (.init base .full stack1)) (hSbLen : sb.len = 29968)
    (hBnd : dst + 512 ≤ 29968)
    (hC : ∀ k (hk : k < 32), MlKemV5BufSim.lookupNat sb.cache16 (dst + 16 * k) = some (PolyVec128 p ⟨k, hk⟩)) :
    (stack1.drop dst).take 512 = poly16VecBytes p := by
  rcases hM with ⟨bs, hEq, hBsLen, _, _, hC16, _, _⟩; injection hEq with _ _ hBsEq; subst hBsEq
  refine slice_eq_of_chunks16 (len := 32) (by rw [List.length_take, List.length_drop, hBsLen, hSbLen]; omega)
    (by rw [poly16VecBytes_length]) fun k hk => ?_
  rw [List.drop_take, List.take_take, List.drop_drop, show min 16 (512 - 16 * k) = 16 by omega, poly16VecBytes_chunk16 p k hk]
  exact (hC16 (dst + 16 * k) (PolyVec128 p ⟨k, hk⟩) (hC k hk)).2.2

private def b207Args (base zetaBase x29 : BitVec 64) (r col : Nat) : List Val :=
  [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 (BitVec.ofNat 64 (512 * col)),
   .int .w64 (BitVec.ofNat 64 (16 + 512 * r)), .int .w64 x29, .v128 0#128,
   .int .w64 (BitVec.ofNat 64 (1536 * (r + 2))), .v128 kC4000, .v128 kCf2ff,
   .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r)), .int .w64 (zetaBase + 134#64),
   .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64, .int .w64 (base + 0x2730#64),
   .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
   .int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * r)), .int .w64 (BitVec.ofNat 64 (1536 * (r + 1) + 512 * col))]

private def b216Args (base zetaBase x29 : BitVec 64) (r : Nat) : List Val :=
  [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 (BitVec.ofNat 64 (16 + 512 * r)),
   .int .w64 x29, .v128 0#128, .int .w64 (BitVec.ofNat 64 (1536 * (r + 2))), .v128 kC4000, .v128 kCf2ff,
   .v128 (dup8x16 3329#16), .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r)),
   .int .w64 (zetaBase + 134#64), .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64,
   .int .w64 (base + 0x2730#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64]

private def b218Args (base zetaBase x29 : BitVec 64) (r : Nat) : List Val :=
  [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 (BitVec.ofNat 64 (16 + 512 * r)),
   .int .w64 x29, .v128 0#128, .int .w64 (BitVec.ofNat 64 (1536 * (r + 2))), .v128 kC4000, .v128 kCf2ff,
   .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r)), .int .w64 (zetaBase + 134#64),
   .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64, .int .w64 (base + 0x2730#64),
   .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64]

set_option maxRecDepth 4096 in
private theorem partA_acc_add {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base zetaBase x29 : BitVec 64} {r col : Nat} {prod acc : Poly16} {stack0 : List (BitVec 8)}
    (hAlign : base.toNat % 16 = 0) (hAb0 : ab 0 = base) (hr : r < 3) (hcol : col < 3)
    (hLen0 : stack0.length = 29968)
    (hProd : (stack0.drop 0x2730).take 512 = poly16VecBytes prod)
    (hAcc : (stack0.drop (0x08d0 + 512 * r)).take 512 = poly16VecBytes acc)
    (hNext : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop (0x08d0 + 512 * r)).take 512 = poly16VecBytes (polyAdd16 prod acc) →
      (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
        (off + 16 * len16 ≤ 0x08d0 + 512 * r ∨ 0x08d0 + 512 * (r + 1) ≤ off) →
        (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)) →
      if col + 1 < 3 then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 207
          (b207Args base zetaBase x29 r (col + 1)) rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 216
          (b216Args base zetaBase x29 r) rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
      (b214Args base zetaBase x29 r col) rs [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => base | 1 => zetaBase | _ => 0#64
  let sb0 : SymBuf := { base := base, len := 29968, dq := .full, chunk16 := some (stackChunk16 stack0) }
  let sbZ : SymBuf := { base := zetaBase, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes }
  have hM0 : SymBufsMatch [sb0, sbZ] [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] :=
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_stackChunk16 base stack0 hLen0)
      (MlKemV5BufSim.symBufsMatch_cons (by
        have hZL := LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.zetaAtom_bytes_len
        simpa [sbZ, hZL] using SymBuf.Matches.init_constBytes (base := zetaBase) (dq := .discarded) (bs := zetaAtom.bytes) (by rw [hZL]; decide))
        MlKemV5BufSim.symBufsMatch_nil)
  have hBases : ∀ i sb, ([sb0, sbZ] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi; rcases i with _ | _ | i <;> simp [sb0, sbZ] at hi <;> subst hi <;> rfl
  let aMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  have hAlloca : ∀ slot sv, aMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hs; cases slot with | zero => cases hs; simp [SymVal.eval, bases, hAb0] | succ _ => cases hs
  have hCondEq : (!((BitVec.ofNat 64 (512 * (col + 1)) - 1536#64) == 0#64)) = decide (col + 1 < 3) :=
    (show ∀ c' < 3, (!((BitVec.ofNat 64 (512 * (c' + 1)) - 1536#64) == 0#64)) = decide (c' + 1 < 3) from
      fun c' hc' => by interval_cases c' <;> decide) col hcol
  have hPCh : ∀ k (hk : k < 32), stackChunk16 stack0 (627 + k) = PolyVec128 prod ⟨k, hk⟩ := fun k hk =>
    stackChunk16_poly (baseK := 627) hLen0 hk (by decide) hProd
  have hPtr : ∀ i o, (SymVal.ptr i o).eval bases = .int .w64 (bases i + BitVec.ofNat 64 o) := fun i o => by cases o <;> simp [SymVal.eval]
  have hSArgs : ∀ r' : Nat, ([.val (.int .w64 6144#64), .val (.int .w64 (BitVec.ofNat 64 (r' + 1))),
      .val (.int .w64 (BitVec.ofNat 64 (512 * (col + 1)))), .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * r'))),
      .val (.int .w64 x29), .val (.v128 0#128), .val (.int .w64 (BitVec.ofNat 64 (1536 * (r' + 2)))),
      .val (.v128 kC4000), .val (.v128 kCf2ff), .val (.v128 (dup8x16 3329#16)),
      .ptr 0 (0x4420 + 512 * r'), .ptr 1 134, .ptr 0 0x08d0, .val (.int .w64 62209#64),
      .val (.int .w64 3329#64), .ptr 0 0x2730, .val (.int .w64 20553#64), .val (.int .w64 1353#64),
      .val (.int .w64 20159#64), .ptr 0 (0x08d0 + 512 * r'),
      .val (.int .w64 (BitVec.ofNat 64 (1536 * (r' + 1) + 512 * col)))] : List SymVal).map (SymVal.eval bases) =
      b214Args base zetaBase x29 r' col := fun r' => by
    simp only [List.map, hPtr]; simp only [b214Args, SymVal.eval, bases]
  have hFinish : ∀ {r' : Nat} {sb' : SymBuf} {m2 : BufMem} (hr' : r' < 3),
      (stack0.drop (0x08d0 + 512 * r')).take 512 = poly16VecBytes acc →
      SymBufsMatch [sb', sbZ] m2 → sb'.base = base → sb'.len = 29968 → sb'.dq = .full →
      sb'.chunk16 = some (stackChunk16 stack0) →
      (sb'.cache16.map Prod.fst).all (fun x => decide (16 * (141 + 32 * r') ≤ x ∧ x < 16 * (141 + 32 * r') + 512)) = true →
      (∀ k (hk : k < 32), MlKemV5BufSim.lookupNat sb'.cache16 (16 * (141 + 32 * r') + 16 * k) =
        some (simdAdd8h (stackChunk16 stack0 (627 + k)) (stackChunk16 stack0 (141 + 32 * r' + k)))) →
      ∃ stack1 : List (BitVec 8), m2 = [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] ∧
        stack1.length = 29968 ∧
        (stack1.drop (0x08d0 + 512 * r')).take 512 = poly16VecBytes (polyAdd16 prod acc) ∧
        (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
          (off + 16 * len16 ≤ 0x08d0 + 512 * r' ∨ 0x08d0 + 512 * (r' + 1) ≤ off) →
          (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)) := by
    intro r' sb' m2 hr' hAcc' hM2 hB' hL' hDq' hCh' hKeys hAdd
    have hDstEq : 0x08d0 + 512 * r' = 16 * (141 + 32 * r') := by omega
    have hDstBnd : 16 * (141 + 32 * r') + 512 ≤ 29968 := by omega
    rcases MlKemV5BufSim.symBufsMatch_cons_elim hM2 with ⟨c0, r1, rfl, hMc0, hMr1⟩
    rcases MlKemV5BufSim.symBufsMatch_cons_elim hMr1 with ⟨c1, r2, rfl, hMc1, hMr2⟩
    have hr2 := MlKemV5BufSim.symBufsMatch_nil_elim hMr2; subst hr2
    have hM0' := hMc0
    rcases hMc0 with ⟨stack1, rfl, hS1Len, _, _, _, _, _⟩
    rcases hMc1 with ⟨zbs, rfl, _, _, hZcb, _, _, _⟩
    have hzEq : zbs = zetaAtom.bytes := hZcb zetaAtom.bytes rfl; subst hzEq
    rw [hB', hDq'] at hM0' ⊢; rw [hL'] at hS1Len
    have hACh : ∀ k (hk : k < 32), stackChunk16 stack0 (141 + 32 * r' + k) = PolyVec128 acc ⟨k, hk⟩ := fun k hk =>
      stackChunk16_poly (baseK := 141 + 32 * r') hLen0 hk hDstBnd (by rw [← hDstEq]; exact hAcc')
    refine ⟨stack1, rfl, hS1Len, ?_, fun off len16 hOff hBnd hDisj =>
      symBuf_preserves_slice16 hM0' hLen0 hL' hCh' hOff hBnd fun k hk =>
        lookupNat_none_of_keys_in hKeys (by rcases hDisj with h | h <;> [left; right] <;> omega)⟩
    rw [hDstEq]; refine symBuf_poly_eq_of_cache16 hM0' hL' hDstBnd fun k hk => ?_
    rw [hAdd k hk, hPCh k hk, hACh k hk, FromSeedPolyBase.polyVec128_polyAdd16]
  have hAddOff : ∀ a : Nat, BitVec.ofNat 64 a + 512#64 = BitVec.ofNat 64 (a + 512) := fun a => (BitVec.ofNat_add a 512).symm
  interval_cases r
  all_goals
    rw [← hSArgs _]
    refine bufReaches_br_of_stepExtOpsFast (b := 214) (symMap := fun _ => none) rfl hAlign hBases (fun _ _ h => by cases h) hAlloca rfl hM0 fun m1 hM1 => ?_
    refine bufReaches_condBr_of_stepExtOpsFast (b := 215) (symMap := fun _ => none) (cond := decide (col + 1 < 3)) rfl hAlign
      (by intro i sb hi; rcases i with _ | _ | i <;> simp at hi <;> subst hi <;> rfl) (fun _ _ h => by cases h) hAlloca rfl
      (by simp only [SymVal.eval, evalCorePureOp, evalBinOp, evalCmpPred, Val.asInt, Val.asBool, argAt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte, hCondEq]) hM1 fun m2 hM2 => ?_
    obtain ⟨stack1, rfl, hS1Len, hAdd1, hPres1⟩ := hFinish (by decide) hAcc hM2 rfl rfl rfl rfl rfl
      (fun k hk => by interval_cases k <;> rfl)
    have hN := hNext stack1 hS1Len hAdd1 hPres1
    by_cases hlt : col + 1 < 3
    · simp only [hlt, decide_true, ↓reduceIte] at hN ⊢
      simpa only [List.map, SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD, ↓reduceDIte, bases, b207Args, hAddOff,
        show 512 * (col + 1) = 512 * col + 512 by omega,
        show 1536 + 512 * col + 512 = 1536 + 512 * (col + 1) by omega,
        show 3072 + 512 * col + 512 = 3072 + 512 * (col + 1) by omega,
        show 4608 + 512 * col + 512 = 4608 + 512 * (col + 1) by omega] using hN
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hN ⊢
      simpa only [List.map, SymVal.eval, bases, b216Args] using hN

private def b217Args (base zetaBase x29 : BitVec 64) (r c : Nat) : List Val :=
  [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r + 32 * c)),
   .int .w64 (BitVec.ofNat 64 (16 + 512 * r)), .int .w64 x29, .v128 0#128,
   .int .w64 (BitVec.ofNat 64 (1536 * (r + 2))), .v128 kC4000, .v128 kCf2ff, .v128 (dup8x16 3329#16),
   .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r)), .int .w64 (zetaBase + 134#64),
   .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64, .int .w64 (base + 0x2730#64),
   .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
   .int .w64 (BitVec.ofNat 64 (16 + 512 * r + 32 * c)), .int .w64 (BitVec.ofNat 64 (16 - c))]

private theorem partA_barrett_loop {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base zetaBase x29 : BitVec 64} {r : Nat} {dot ePoly : Poly16} {stack0 : List (BitVec 8)}
    (hr : r < 3) (hDotSz : dot.size = 256) (hLen0 : stack0.length = 29968)
    (hDot : (stack0.drop (0x08d0 + 512 * r)).take 512 = poly16VecBytes dot)
    (hE : (stack0.drop (0x4410 + 512 * r)).take 512 = poly16VecBytes ePoly)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop (0x08d0 + 512 * r)).take 512 = poly16VecBytes (FromSeedMulBase.neonToStdAddBarrett16 dot ePoly) →
      (∀ o n, o + n ≤ 0x08d0 + 512 * r ∨ 0x08d0 + 512 * (r + 1) ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 218
        (b218Args base zetaBase x29 r) rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 216
      (b216Args base zetaBase x29 r) rs [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) (b := 216) rfl (promoteBlock_empty_ops 216 _) ?_
  have hAppNil : ∀ ops : List Op, ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] := fun _ => (List.append_nil _).symm
  rw [hAppNil]
  refine bufFuncMReaches_of_stepValLogOps (hadWrite := false) (ws := []) (loads := []) rfl (by intro _ _ h; cases h) rfl ?_
  dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, b216Args, List.reverse, List.reverseAux]
  have hOr0 : ∀ x : BitVec 64, 0#64 ||| x = x := fun x => by bv_solve
  rw [hOr0, hOr0, show BitVec.zeroExtend 64 16#32 = 16#64 from rfl]
  refine .ret ?_
  let out := FromSeedMulBase.neonToStdAddBarrett16 dot ePoly
  let dst := 0x08d0 + 512 * r
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun rem args r' m =>
    ∃ c stack, rem + c = 16 ∧ ∃ (hc : c < 16), args = b217Args base zetaBase x29 r c ∧ r' = rs ∧
      m = [.init base .full stack, .init zetaBase .discarded zetaAtom.bytes] ∧ stack.length = 29968 ∧
      (∀ k (hk : k < 2 * c), (stack.drop (dst + 16 * k)).take 16 = leBytes128 (PolyVec128 out ⟨k, by omega⟩)) ∧
      (∀ k (hk : 2 * c ≤ k ∧ k < 32), (stack.drop (dst + 16 * k)).take 16 = leBytes128 (PolyVec128 dot ⟨k, by omega⟩)) ∧
      (∀ o n, o + n ≤ dst ∨ dst + 512 ≤ o → (stack.drop o).take n = (stack0.drop o).take n)
  refine BufReaches.loop_nat (pfn := promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) 217 Inv Stop ?_ 16
    _ rs [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes]
    ⟨0, stack0, rfl, ⟨by decide, by simp only [b217Args, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]; rfl, rfl, rfl, hLen0,
      fun _ hk => by omega,
      fun k hk => by rw [← poly16VecBytes_chunk16 dot k hk.2, ← hDot, List.drop_take, List.take_take, List.drop_drop,
        show min 16 (512 - 16 * k) = 16 by omega],
      fun _ _ _ => rfl⟩⟩
  intro rem args r' m ih ⟨c, stack, hrem, ⟨hc, hargs, hr', hm, hSLen, hPref, hSuff, hPres⟩⟩
  subst hargs; subst hr'; subst hm
  let vD0 := PolyVec128 dot ⟨2 * c, by omega⟩; let vD1 := PolyVec128 dot ⟨2 * c + 1, by omega⟩
  let vE0 := PolyVec128 ePoly ⟨2 * c, by omega⟩; let vE1 := PolyVec128 ePoly ⟨2 * c + 1, by omega⟩
  have hRdD : ∀ j (hj : j < 2),
      (BufCell.init base .full stack).read (base + BitVec.ofNat 64 (dst + 32 * c + 16 * j)) .w128 =
        some (.v128 (PolyVec128 dot ⟨2 * c + j, by omega⟩)) := fun j hj => by
    rw [BufCell.read_init_at _ _ _ _ _ (by rw [hSLen]; decide) (by rw [hSLen]; change _ + 16 ≤ 29968; dsimp only [dst]; omega),
        show dst + 32 * c + 16 * j = dst + 16 * (2 * c + j) by omega, hSuff (2 * c + j) (by omega), val_decodeLE_w128_leBytes128]
  have hE' : (stack.drop (0x4410 + 512 * r)).take 512 = poly16VecBytes ePoly :=
    (hPres _ _ (Or.inr (by dsimp only [dst]; omega))).trans hE
  have hVecEq : ∀ vD vE,
      simdMla8h (simdAdd8h vE (simdSub8h (simdSshr8h (simdSqdmulh8h vD (dup8x16 ((1353#64).truncate 16))) 1)
          (simdSshr8h (simdSqdmulh8h (simdMul8h vD (dup8x16 ((20553#64).truncate 16))) (dup8x16 3329#16)) 1)))
        (simdSshr8h (simdAdd8h (simdSqdmulh8h
          (simdAdd8h vE (simdSub8h (simdSshr8h (simdSqdmulh8h vD (dup8x16 ((1353#64).truncate 16))) 1)
            (simdSshr8h (simdSqdmulh8h (simdMul8h vD (dup8x16 ((20553#64).truncate 16))) (dup8x16 3329#16)) 1)))
          (dup8x16 ((20159#64).truncate 16))) kC4000) 11) kCf2ff =
      FromSeedMulBase.vecToStdAddBarrett vD vE := fun vD vE => by
    have h1 : (1353#64).truncate 16 = 0x0549#16 := rfl
    have h2 : (20553#64).truncate 16 = 0x5049#16 := rfl
    have h3 : (20159#64).truncate 16 = 0x4ebf#16 := rfl
    have h4 : kC4000 = dup8x16 0x0400#16 := rfl
    have h5 : kCf2ff = dup8x16 0xf2ff#16 := rfl
    rw [h1, h2, h3, h4, h5]; rfl
  let stack1 := updateBytes (updateBytes stack (dst + 32 * c) (leBytes128 (PolyVec128 out ⟨2 * c, by omega⟩)))
    (dst + 32 * c + 16) (leBytes128 (PolyVec128 out ⟨2 * c + 1, by omega⟩))
  have hCondEq : (!((BitVec.ofNat 64 (16 - c) - 1#64) == 0#64)) = decide (c + 1 < 16) :=
    (show ∀ c' < 16, (!((BitVec.ofNat 64 (16 - c') - 1#64) == 0#64)) = decide (c' + 1 < 16) from
      fun c' hc' => by interval_cases c' <;> decide) c hc
  have hDAddr0 : base + 0x08d0#64 + BitVec.ofNat 64 (16 + 512 * r + 32 * c) + 18446744073709551600#64 =
      base + BitVec.ofNat 64 (dst + 32 * c) := by
    rw [BitVec.add_assoc (base + 0x08d0#64),
        show (18446744073709551600#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        bv64_add_neg_ofNat _ 16 (by omega) (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; dsimp only [dst]; omega
  have hDAddr1 : base + 0x08d0#64 + BitVec.ofNat 64 (16 + 512 * r + 32 * c) + 18446744073709551600#64 + 16#64 =
      base + BitVec.ofNat 64 (dst + 32 * c + 16) := by
    rw [hDAddr0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEAddr0 : base + BitVec.ofNat 64 (0x4420 + 512 * r + 32 * c) + 18446744073709551600#64 =
      base + BitVec.ofNat 64 (0x4410 + 512 * r + 16 * (2 * c)) := by
    rw [BitVec.add_assoc, show (18446744073709551600#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        bv64_add_neg_ofNat _ 16 (by omega) (by decide)]; congr 2; omega
  have hEAddr1 : base + BitVec.ofNat 64 (0x4420 + 512 * r + 32 * c) + 18446744073709551600#64 + 16#64 =
      base + BitVec.ofNat 64 (0x4410 + 512 * r + 16 * (2 * c + 1)) := by
    rw [hEAddr0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  refine bufReaches_condBr_of_stepValLog (b := 217) (cond := decide (c + 1 < 16))
    (m' := [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes])
    (loads := [.v128 vD0, .v128 vD1, .v128 vE0, .v128 vE1]) rfl rfl ?_ ?_ (congrArg Val.bool hCondEq) ?_
  · rintro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> refine ⟨0, _, rfl, ?_⟩ <;> dsimp only [Val.as64]
    · rw [hDAddr0, show dst + 32 * c = dst + 32 * c + 16 * 0 by omega]; exact hRdD 0 (by omega)
    · rw [hDAddr1]; exact hRdD 1 (by omega)
    · rw [hEAddr0]; exact read_poly_chunk16 hSLen (by omega) (by omega) hE'
    · rw [hEAddr1]; exact read_poly_chunk16 hSLen (by omega) (by omega) hE'
  · rw [hDAddr0, BitVec.add_assoc base, ← BitVec.ofNat_add, hVecEq, hVecEq,
        FromSeedMulBase.vecToStdAddBarrett_eq dot ePoly hDotSz ⟨2 * c, by omega⟩,
        FromSeedMulBase.vecToStdAddBarrett_eq dot ePoly hDotSz ⟨2 * c + 1, by omega⟩]
    exact applyWritesCell0_w128_2 base stack _ _ _ _ _ hSLen (by omega) (by omega)
  obtain ⟨hS1Len, hPref1, hPres1⟩ := updateBytes_pair16_spec hSLen hc (by omega) hPref hPres
  have hSuff1 : ∀ k (hk : 2 * (c + 1) ≤ k ∧ k < 32), (stack1.drop (dst + 16 * k)).take 16 = leBytes128 (PolyVec128 dot ⟨k, by omega⟩) := by
    intro k hk
    have hl128 : ∀ v, (leBytes128 v).length = 16 := fun _ => by simp
    have hL1 : (updateBytes stack (dst + 32 * c) (leBytes128 (PolyVec128 out ⟨2 * c, by omega⟩))).length = 29968 := by
      rw [updateBytes_length _ _ _ (by rw [hl128, hSLen]; omega), hSLen]
    rw [show stack1 = updateBytes _ (dst + 32 * c + 16) _ from rfl,
        drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hl128, hL1]; omega) (Or.inr (by rw [hl128]; omega)),
        drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hl128, hSLen]; omega) (Or.inr (by rw [hl128]; omega))]
    exact hSuff k (by omega)
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true, ↓reduceIte]
    refine ih (rem - 1) (by omega) _ _ _ ⟨c + 1, stack1, by omega, ⟨hlt, ?_, rfl, rfl, hS1Len, hPref1, hSuff1, hPres1⟩⟩
    have hSub : BitVec.ofNat 64 (16 - c) - 1#64 = BitVec.ofNat 64 (16 - (c + 1)) := by
      rw [show BitVec.ofNat 64 (16 - c) = BitVec.ofNat 64 (16 - (c + 1)) + 1#64 from by rw [← BitVec.ofNat_add]; congr 1; omega]; bv_solve
    simp only [b217Args, BitVec.add_assoc, ← BitVec.ofNat_add, hSub,
      show 0x4420 + 512 * r + 32 * c + 32 = 0x4420 + 512 * r + 32 * (c + 1) by omega,
      show 16 + 512 * r + 32 * c + 32 = 16 + 512 * r + 32 * (c + 1) by omega]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hOutEq : (stack1.drop (0x08d0 + 512 * r)).take 512 = poly16VecBytes out := by
      refine slice_eq_of_chunks16 (len := 32) (by rw [List.length_take, List.length_drop, show stack1.length = 29968 from hS1Len]; omega)
        (by rw [FromSeedDefs.poly16VecBytes_length]) fun k hk => ?_
      rw [List.drop_take, List.take_take, List.drop_drop, show min 16 (512 - 16 * k) = 16 by omega,
          poly16VecBytes_chunk16 out k hk]; exact hPref1 k (by omega)
    have hPres1' : ∀ o n, o + n ≤ 0x08d0 + 512 * r ∨ 0x08d0 + 512 * (r + 1) ≤ o →
        (stack1.drop o).take n = (stack0.drop o).take n := fun o n h => hPres1 o n (by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by dsimp only [dst]; rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at h; exact h))
    exact hExit stack1 hS1Len hOutEq hPres1'

private def b206Args (base zetaBase x29 : BitVec 64) (r : Nat) : List Val :=
  [.int .w64 6144#64, .int .w64 (BitVec.ofNat 64 r), .int .w64 (BitVec.ofNat 64 (16 + 512 * r)),
   .int .w64 x29, .v128 0#128, .int .w64 (BitVec.ofNat 64 (1536 * (r + 1))), .v128 kC4000, .v128 kCf2ff,
   .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r)), .int .w64 (zetaBase + 134#64),
   .int .w64 (base + 0x08d0#64), .int .w64 62209#64, .int .w64 3329#64, .int .w64 (base + 0x2730#64),
   .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64]

private theorem polyVec128_zeroPoly16 (k : Fin 32) : PolyVec128 FromSeedMulBase.zeroPoly16 k = 0#128 := by
  unfold FromSeedMulBase.zeroPoly16
  exact congrFun (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.polyVec128_vec128ToPoly16 (fun _ => 0#128)) k

private theorem bufReaches_args_eq {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs₁ vs₂ : List Val}
    {rs : RegEnv} {m : BufMem} {raw : BufRawSem}
    (hEq : vs₁ = vs₂) (h : BufReaches pfn symAddr ab tls Stop b vs₂ rs m raw) :
    BufReaches pfn symAddr ab tls Stop b vs₁ rs m raw := hEq ▸ h

set_option maxRecDepth 4096 in
private theorem partA_col_step {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base zetaBase x29 : BitVec 64} {r col : Nat} {aPoly sPoly acc : Poly16} {stack0 : List (BitVec 8)}
    (hAlign : base.toNat % 16 = 0) (hAb0 : ab 0 = base) (hr : r < 3) (hcol : col < 3) (hLen0 : stack0.length = 29968)
    (hA : (stack0.drop (0x0ed0 + 1536 * r + 512 * col)).take 512 = poly16VecBytes aPoly)
    (hS : (stack0.drop (0x2110 + 512 * col)).take 512 = poly16VecBytes sPoly)
    (hAcc : (stack0.drop (0x08d0 + 512 * r)).take 512 = poly16VecBytes acc)
    (hNext : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop (0x08d0 + 512 * r)).take 512 = poly16VecBytes (polyAdd16 (neonPolyNttMul16 aPoly sPoly) acc) →
      (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
        (off + 16 * len16 ≤ 0x08d0 + 512 * r ∨ 0x08d0 + 512 * (r + 1) ≤ off) →
        (off + 16 * len16 ≤ 0x2730 ∨ 0x2930 ≤ off) →
        (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)) →
      if col + 1 < 3 then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 207
          (b207Args base zetaBase x29 r (col + 1)) rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 216
          (b216Args base zetaBase x29 r) rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 207
      (b207Args base zetaBase x29 r col) rs [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => base | 1 => zetaBase | _ => 0#64
  let sb0 : SymBuf := { base := base, len := 29968, dq := .full, chunk16 := some (stackChunk16 stack0) }
  let sbZ : SymBuf := { base := zetaBase, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes }
  have hM0 : SymBufsMatch [sb0, sbZ] [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] :=
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_stackChunk16 base stack0 hLen0)
      (MlKemV5BufSim.symBufsMatch_cons (by
        have hZL := LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.zetaAtom_bytes_len
        simpa [sbZ, hZL] using SymBuf.Matches.init_constBytes (base := zetaBase) (dq := .discarded) (bs := zetaAtom.bytes) (by rw [hZL]; decide))
        MlKemV5BufSim.symBufsMatch_nil)
  have hBases : ∀ i sb, ([sb0, sbZ] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi; rcases i with _ | _ | i <;> simp [sb0, sbZ] at hi <;> subst hi <;> rfl
  let aMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  have hAlloca : ∀ slot sv, aMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hs; cases slot with | zero => cases hs; simp [SymVal.eval, bases, hAb0] | succ _ => cases hs
  have hS207 : ([.val (.int .w64 6144#64), .val (.int .w64 (BitVec.ofNat 64 (r + 1))),
      .val (.int .w64 (BitVec.ofNat 64 (512 * col))), .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * r))),
      .val (.int .w64 x29), .val (.v128 0#128), .val (.int .w64 (BitVec.ofNat 64 (1536 * (r + 2)))),
      .val (.v128 kC4000), .val (.v128 kCf2ff), .val (.int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * r))),
      .val (.int .w64 (zetaBase + 134#64)), .val (.int .w64 (base + 0x08d0#64)), .val (.int .w64 62209#64),
      .val (.int .w64 3329#64), .ptr 0 0x2730, .val (.int .w64 20553#64), .val (.int .w64 1353#64),
      .val (.int .w64 20159#64), .val (.int .w64 (base + BitVec.ofNat 64 (0x08d0 + 512 * r))),
      .val (.int .w64 (BitVec.ofNat 64 (1536 * (r + 1) + 512 * col)))] : List SymVal).map (SymVal.eval bases) =
      b207Args base zetaBase x29 r col := by simp only [List.map, SymVal.eval, bases, b207Args]
  rw [← hS207]
  refine bufReaches_br_of_stepExtOpsFast (b := 207) (symMap := fun _ => none) rfl hAlign hBases
    (fun _ _ h => by cases h) hAlloca rfl hM0 fun m1 hM1 => ?_
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM1 with ⟨c0, r1, rfl, hMc0, hMr1⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hMr1 with ⟨c1, r2, rfl, hMc1, hMr2⟩
  have hr2 := MlKemV5BufSim.symBufsMatch_nil_elim hMr2; subst hr2
  have hM0' := hMc0; rcases hMc0 with ⟨stack1, rfl, hS1Len, _, _, _, _, _⟩
  rcases hMc1 with ⟨zbs, rfl, _, _, hZcb, _, _, _⟩; have hzEq : zbs = zetaAtom.bytes := hZcb zetaAtom.bytes rfl; subst hzEq
  have hPres01 : ∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
      (off + 16 * len16 ≤ 0x2730 ∨ 0x2930 ≤ off) → (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16) :=
    fun off len16 hOff hBnd hDisj => symBuf_preserves_slice16 hM0' hLen0 rfl rfl hOff hBnd fun k hk =>
      lookupNat_none_of_keys_in (lo := 0x2730) (hi := 0x2930) rfl (by clear * - hk hDisj; rcases hDisj with h | h <;> [left; right] <;> omega)
  have hS1Len' : stack1.length = 29968 := hS1Len
  have hOr0 : ∀ x : BitVec 64, 0#64 ||| x = x := fun x => by bv_solve
  have hAdd1 : BitVec.ofNat 64 (512 * col) + 512#64 = BitVec.ofNat 64 (512 * (col + 1)) := by rw [← BitVec.ofNat_add]; congr 1
  have hAdd2 : base + 0x08d0#64 + BitVec.ofNat 64 (512 * col) = base + BitVec.ofNat 64 (0x08d0 + 512 * col) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAdd3 : base + 0x08d0#64 + BitVec.ofNat 64 (1536 * (r + 1) + 512 * col) = base + BitVec.ofNat 64 (0x0ed0 + 1536 * r + 512 * col) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; clear * -; omega
  refine bufReaches_args_eq (vs₂ := b208Args base zetaBase x29 r col 0) ?_ ?_
  · simp only [List.map, SymVal.eval, bases, evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte, hOr0, hAdd1, hAdd2, hAdd3, b208Args,
      Nat.mul_zero, Nat.add_zero]
  refine partA_nttMul_loop hr hcol hS1Len' ((hPres01 _ 32 (by clear * -; omega) (by clear * - hr hcol; omega) (Or.inl (by clear * - hr hcol; omega))).trans hA)
    ((hPres01 _ 32 (by clear * -; omega) (by clear * - hcol; omega) (Or.inl (by clear * - hcol; omega))).trans hS) fun stack2 hS2Len hProd2 hPres12 => ?_
  refine partA_acc_add hAlign hAb0 hr hcol hS2Len hProd2
    ((hPres12 _ _ (Or.inl (by clear * - hr; omega))).trans ((hPres01 _ 32 (by clear * -; omega) (by clear * - hr; omega) (Or.inl (by clear * - hr; omega))).trans hAcc))
    fun stack3 hS3Len hAcc3 hPres23 => hNext stack3 hS3Len hAcc3 fun off len16 hOff hBnd hD1 hD2 =>
      (hPres23 off len16 hOff hBnd hD1).trans ((hPres12 off (16 * len16) hD2).trans (hPres01 off len16 hOff hBnd hD2))

set_option maxRecDepth 4096 in
private theorem partA_row_step {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base zetaBase x29 : BitVec 64} {r : Nat} {a0 a1 a2 s0 s1 s2 ePoly : Poly16} {stack0 : List (BitVec 8)}
    (hAlign : base.toNat % 16 = 0) (hAb0 : ab 0 = base) (hr : r < 3) (hLen0 : stack0.length = 29968)
    (hA0 : (stack0.drop (0x0ed0 + 1536 * r)).take 512 = poly16VecBytes a0)
    (hA1 : (stack0.drop (0x0ed0 + 1536 * r + 512)).take 512 = poly16VecBytes a1)
    (hA2 : (stack0.drop (0x0ed0 + 1536 * r + 1024)).take 512 = poly16VecBytes a2)
    (hS0 : (stack0.drop 0x2110).take 512 = poly16VecBytes s0)
    (hS1 : (stack0.drop 0x2310).take 512 = poly16VecBytes s1)
    (hS2 : (stack0.drop 0x2510).take 512 = poly16VecBytes s2)
    (hE : (stack0.drop (0x4410 + 512 * r)).take 512 = poly16VecBytes ePoly)
    (hNext : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop (0x08d0 + 512 * r)).take 512 =
        poly16VecBytes (FromSeedMulBase.neonToStdAddBarrett16 (FromSeedMulBase.neonDot3Poly16 a0 a1 a2 s0 s1 s2) ePoly) →
      (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
        (off + 16 * len16 ≤ 0x08d0 + 512 * r ∨ 0x08d0 + 512 * (r + 1) ≤ off) →
        (off + 16 * len16 ≤ 0x2730 ∨ 0x2930 ≤ off) →
        (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)) →
      if r + 1 < 3 then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 206
          (b206Args base zetaBase x29 (r + 1)) rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 219
          [.int .w64 x29] rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 206
      (b206Args base zetaBase x29 r) rs [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => base | 1 => zetaBase | _ => 0#64
  let sb0 : SymBuf := { base := base, len := 29968, dq := .full, chunk16 := some (stackChunk16 stack0) }
  let sbZ : SymBuf := { base := zetaBase, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes }
  have hM0 : SymBufsMatch [sb0, sbZ] [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] :=
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_stackChunk16 base stack0 hLen0)
      (MlKemV5BufSim.symBufsMatch_cons (by
        have hZL := LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.zetaAtom_bytes_len
        simpa [sbZ, hZL] using SymBuf.Matches.init_constBytes (base := zetaBase) (dq := .discarded) (bs := zetaAtom.bytes) (by rw [hZL]; decide))
        MlKemV5BufSim.symBufsMatch_nil)
  have hBases : ∀ i sb, ([sb0, sbZ] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi; rcases i with _ | _ | i <;> simp [sb0, sbZ] at hi <;> subst hi <;> rfl
  let aMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  have hAlloca : ∀ slot sv, aMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hs; cases slot with | zero => cases hs; simp [SymVal.eval, bases, hAb0] | succ _ => cases hs
  have hPtr : ∀ i o, (SymVal.ptr i o).eval bases = .int .w64 (bases i + BitVec.ofNat 64 o) := fun i o => by cases o <;> simp [SymVal.eval]
  have hS206 : ∀ r' : Nat, ([.val (.int .w64 6144#64), .val (.int .w64 (BitVec.ofNat 64 r')),
      .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * r'))), .val (.int .w64 x29), .val (.v128 0#128),
      .val (.int .w64 (BitVec.ofNat 64 (1536 * (r' + 1)))), .val (.v128 kC4000), .val (.v128 kCf2ff),
      .ptr 0 (0x4420 + 512 * r'), .ptr 1 134, .ptr 0 0x08d0, .val (.int .w64 62209#64),
      .val (.int .w64 3329#64), .ptr 0 0x2730, .val (.int .w64 20553#64), .val (.int .w64 1353#64),
      .val (.int .w64 20159#64)] : List SymVal).map (SymVal.eval bases) =
      b206Args base zetaBase x29 r' := fun r' => by simp only [List.map, hPtr]; simp only [b206Args, SymVal.eval, bases]
  have hAfter206 : ∀ {r' : Nat} (hr' : r' < 3) {stack1 : List (BitVec 8)}, stack1.length = 29968 →
      (stack1.drop (0x08d0 + 512 * r')).take 512 = poly16VecBytes FromSeedMulBase.zeroPoly16 →
      (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
        (off + 16 * len16 ≤ 0x08d0 + 512 * r' ∨ 0x08d0 + 512 * (r' + 1) ≤ off) →
        (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)) →
      (stack0.drop (0x0ed0 + 1536 * r')).take 512 = poly16VecBytes a0 →
      (stack0.drop (0x0ed0 + 1536 * r' + 512)).take 512 = poly16VecBytes a1 →
      (stack0.drop (0x0ed0 + 1536 * r' + 1024)).take 512 = poly16VecBytes a2 →
      (stack0.drop (0x4410 + 512 * r')).take 512 = poly16VecBytes ePoly →
      (∀ stackF : List (BitVec 8), stackF.length = 29968 →
        (stackF.drop (0x08d0 + 512 * r')).take 512 =
          poly16VecBytes (FromSeedMulBase.neonToStdAddBarrett16 (FromSeedMulBase.neonDot3Poly16 a0 a1 a2 s0 s1 s2) ePoly) →
        (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
          (off + 16 * len16 ≤ 0x08d0 + 512 * r' ∨ 0x08d0 + 512 * (r' + 1) ≤ off) →
          (off + 16 * len16 ≤ 0x2730 ∨ 0x2930 ≤ off) →
          (stackF.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)) →
        if r' + 1 < 3 then BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 206
            (b206Args base zetaBase x29 (r' + 1)) rs [.init base .full stackF, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem
        else BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 219
            [.int .w64 x29] rs [.init base .full stackF, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 207
        (b207Args base zetaBase x29 r' 0) rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
    intro r' hr' stack1 hL1 hZ1 hP1 hA0' hA1' hA2' hE' hN'
    refine partA_col_step (col := 0) hAlign hAb0 hr' (by decide) hL1
      ((hP1 _ 32 (by omega) (by omega) (Or.inr (by omega))).trans (by simpa using hA0'))
      ((hP1 _ 32 (by omega) (by omega) (Or.inr (by omega))).trans (by simpa using hS0)) hZ1
      fun stack2 hL2 hAcc2 hP2 => ?_
    simp only [show (0 : Nat) + 1 < 3 by decide, ↓reduceIte]
    refine partA_col_step (col := 1) hAlign hAb0 hr' (by decide) hL2
      ((hP2 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans ((hP1 _ 32 (by omega) (by omega) (Or.inr (by omega))).trans (by simpa using hA1')))
      ((hP2 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans ((hP1 _ 32 (by omega) (by omega) (Or.inr (by omega))).trans (by simpa using hS1))) hAcc2
      fun stack3 hL3 hAcc3 hP3 => ?_
    simp only [show (1 : Nat) + 1 < 3 by decide, ↓reduceIte]
    refine partA_col_step (col := 2) hAlign hAb0 hr' (by decide) hL3
      ((hP3 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans ((hP2 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans ((hP1 _ 32 (by omega) (by omega) (Or.inr (by omega))).trans (by simpa using hA2'))))
      ((hP3 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans ((hP2 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans ((hP1 _ 32 (by omega) (by omega) (Or.inr (by omega))).trans (by simpa using hS2)))) hAcc3
      fun stack4 hL4 hAcc4 hP4 => ?_
    simp only [show ¬((2 : Nat) + 1 < 3) by decide, ↓reduceIte]
    rw [FromSeedMulBase.dot3_accum_from_zero] at hAcc4
    have hDotSz : (FromSeedMulBase.neonDot3Poly16 a0 a1 a2 s0 s1 s2).size = 256 := by simp [FromSeedMulBase.neonDot3Poly16, polyAdd16]
    refine partA_barrett_loop hr' hDotSz hL4 hAcc4
      ((hP4 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans
        ((hP3 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans
          ((hP2 _ 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans
            ((hP1 _ 32 (by omega) (by omega) (Or.inr (by omega))).trans hE'))))
      fun stack5 hL5 hOut5 hP5 => ?_
    have hCond218 : (!((BitVec.ofNat 64 (1536 * (r' + 2)) - 6144#64) == 0#64)) = decide (r' + 1 < 3) :=
      (show ∀ r0 < 3, (!((BitVec.ofNat 64 (1536 * (r0 + 2)) - 6144#64) == 0#64)) = decide (r0 + 1 < 3) from
        fun r0 hr0 => by interval_cases r0 <;> decide) r' hr'
    refine bufReaches_condBr_of_stepValLog (b := 218) (cond := decide (r' + 1 < 3))
      (m' := [.init base .full stack5, .init zetaBase .discarded zetaAtom.bytes]) (loads := []) rfl rfl
      (by intro _ h; cases h) rfl (congrArg Val.bool hCond218) ?_
    have hPresF : ∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
        (off + 16 * len16 ≤ 0x08d0 + 512 * r' ∨ 0x08d0 + 512 * (r' + 1) ≤ off) →
        (off + 16 * len16 ≤ 0x2730 ∨ 0x2930 ≤ off) →
        (stack5.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16) := fun off len16 hOff hBnd hD1 hD2 =>
      (hP5 off (16 * len16) hD1).trans ((hP4 off len16 hOff hBnd hD1 hD2).trans
        ((hP3 off len16 hOff hBnd hD1 hD2).trans ((hP2 off len16 hOff hBnd hD1 hD2).trans (hP1 off len16 hOff hBnd hD1))))
    have hNF := hN' stack5 hL5 hOut5 hPresF
    by_cases hlt : r' + 1 < 3
    · simp only [hlt, decide_true, ↓reduceIte] at hNF ⊢
      simpa only [b206Args, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 16 + 512 * r' + 512 = 16 + 512 * (r' + 1) by omega,
        show 0x4420 + 512 * r' + 512 = 0x4420 + 512 * (r' + 1) by omega,
        show 1536 * (r' + 2) = 1536 * (r' + 1 + 1) by omega] using hNF
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hNF ⊢; exact hNF
  have hStep206 : ∀ (r' : Nat) (lo hi : Nat), r' < 3 →
      lo = 0x08d0 + 512 * r' → hi = 0x08d0 + 512 * (r' + 1) →
      ∀ (sb' : SymBuf) (nvs : List SymVal) (m1 : BufMem),
      SymBufsMatch [sb', sbZ] m1 →
      nvs.map (SymVal.eval bases) = b207Args base zetaBase x29 r' 0 →
      (∀ k (hk : k < 32), MlKemV5BufSim.lookupNat sb'.cache16 (lo + 16 * k) = some (PolyVec128 FromSeedMulBase.zeroPoly16 ⟨k, hk⟩)) →
      (sb'.cache16.map Prod.fst).all (fun o => decide (lo ≤ o ∧ o < hi)) = true →
      sb'.base = base → sb'.len = 29968 → sb'.dq = .full → sb'.chunk16 = some (stackChunk16 stack0) →
      (stack0.drop (0x0ed0 + 1536 * r')).take 512 = poly16VecBytes a0 →
      (stack0.drop (0x0ed0 + 1536 * r' + 512)).take 512 = poly16VecBytes a1 →
      (stack0.drop (0x0ed0 + 1536 * r' + 1024)).take 512 = poly16VecBytes a2 →
      (stack0.drop (0x4410 + 512 * r')).take 512 = poly16VecBytes ePoly →
      (∀ stackF : List (BitVec 8), stackF.length = 29968 →
        (stackF.drop (0x08d0 + 512 * r')).take 512 =
          poly16VecBytes (FromSeedMulBase.neonToStdAddBarrett16 (FromSeedMulBase.neonDot3Poly16 a0 a1 a2 s0 s1 s2) ePoly) →
        (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
          (off + 16 * len16 ≤ 0x08d0 + 512 * r' ∨ 0x08d0 + 512 * (r' + 1) ≤ off) →
          (off + 16 * len16 ≤ 0x2730 ∨ 0x2930 ≤ off) →
          (stackF.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)) →
        if r' + 1 < 3 then BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 206
            (b206Args base zetaBase x29 (r' + 1)) rs [.init base .full stackF, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem
        else BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 219
            [.int .w64 x29] rs [.init base .full stackF, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 207
        (nvs.map (SymVal.eval bases)) rs m1 arm64BufRawSem := by
    intro r' lo hi hr' hlo hhi sb' nvs m1 hM1 hNvs hZero hKeys hBase' hLen' hDq' hCh' hA0' hA1' hA2' hE' hN'
    rcases MlKemV5BufSim.symBufsMatch_cons_elim hM1 with ⟨c0, r1, rfl, hMc0, hMr1⟩
    rcases MlKemV5BufSim.symBufsMatch_cons_elim hMr1 with ⟨c1, r2, rfl, hMc1, hMr2⟩
    have hr2 := MlKemV5BufSim.symBufsMatch_nil_elim hMr2; subst hr2
    have hM0' := hMc0; rcases hMc0 with ⟨stack1, rfl, hS1Len, _, _, _, _, _⟩
    rcases hMc1 with ⟨zbs, rfl, _, _, hZcb, _, _, _⟩; have hzEq : zbs = zetaAtom.bytes := hZcb zetaAtom.bytes rfl; subst hzEq
    rw [hBase', hDq'] at hM0' ⊢; rw [hLen'] at hS1Len; rw [hNvs]
    have hZ1 : (stack1.drop (0x08d0 + 512 * r')).take 512 = poly16VecBytes FromSeedMulBase.zeroPoly16 := by
      rw [← hlo]
      exact symBuf_poly_eq_of_cache16 hM0' hLen' (by clear * - hr' hlo; omega) hZero
    have hP1 : ∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
        (off + 16 * len16 ≤ 0x08d0 + 512 * r' ∨ 0x08d0 + 512 * (r' + 1) ≤ off) →
        (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16) :=
      fun off len16 hOff hBnd hDisj => symBuf_preserves_slice16 hM0' hLen0 hLen' hCh' hOff hBnd fun k hk =>
        lookupNat_none_of_keys_in (lo := lo) (hi := hi) hKeys (by clear * - hk hDisj hlo hhi; rcases hDisj with h | h <;> [left; right] <;> omega)
    exact hAfter206 hr' hS1Len hZ1 hP1 hA0' hA1' hA2' hE' hN'
  interval_cases r
  · rw [← hS206 0]
    refine bufReaches_br_of_stepExtOpsFast (b := 206) (symMap := fun _ => none) rfl hAlign hBases
      (fun _ _ h => by cases h) hAlloca rfl hM0 fun m1 hM1 =>
      hStep206 0 0x08d0 0x0ad0 (by decide) rfl rfl _ _ m1 hM1
        (by simp only [List.map, SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte, bases, b207Args]; rfl)
        (fun k hk => by rw [polyVec128_zeroPoly16]; interval_cases k <;> rfl) rfl rfl rfl rfl rfl hA0 hA1 hA2 hE hNext
  · rw [← hS206 1]
    refine bufReaches_br_of_stepExtOpsFast (b := 206) (symMap := fun _ => none) rfl hAlign hBases
      (fun _ _ h => by cases h) hAlloca rfl hM0 fun m1 hM1 =>
      hStep206 1 0x0ad0 0x0cd0 (by decide) rfl rfl _ _ m1 hM1
        (by simp only [List.map, SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte, bases, b207Args]; rfl)
        (fun k hk => by rw [polyVec128_zeroPoly16]; interval_cases k <;> rfl) rfl rfl rfl rfl rfl hA0 hA1 hA2 hE hNext
  · rw [← hS206 2]
    refine bufReaches_br_of_stepExtOpsFast (b := 206) (symMap := fun _ => none) rfl hAlign hBases
      (fun _ _ h => by cases h) hAlloca rfl hM0 fun m1 hM1 =>
      hStep206 2 0x0cd0 0x0ed0 (by decide) rfl rfl _ _ m1 hM1
        (by simp only [List.map, SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte, bases, b207Args]; rfl)
        (fun k hk => by rw [polyVec128_zeroPoly16]; interval_cases k <;> rfl) rfl rfl rfl rfl rfl hA0 hA1 hA2 hE hNext

private theorem genKpV5_dot_b205_to_b219 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base zetaBase x29 : BitVec 64} {aMat : Fin 3 → Fin 3 → Poly16} {sHat eHat : Fin 3 → Poly16}
    {stack0 : List (BitVec 8)}
    (hAlign : base.toNat % 16 = 0) (hAb0 : ab 0 = base) (hSym35 : symAddr 35 = zetaBase + 134#64)
    (hLen0 : stack0.length = 29968)
    (hA : ∀ r c : Fin 3, (stack0.drop (0x0ed0 + 1536 * r.1 + 512 * c.1)).take 512 = poly16VecBytes (aMat r c))
    (hS : ∀ c : Fin 3, (stack0.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c))
    (hE : ∀ r : Fin 3, (stack0.drop (0x4410 + 512 * r.1)).take 512 = poly16VecBytes (eHat r))
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (∀ r : Fin 3, (stack1.drop (0x08d0 + 512 * r.1)).take 512 =
        poly16VecBytes (FromSeedMulBase.neonToStdAddBarrett16
          (FromSeedMulBase.neonDot3Poly16 (aMat r 0) (aMat r 1) (aMat r 2) (sHat 0) (sHat 1) (sHat 2)) (eHat r))) →
      (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
        (off + 16 * len16 ≤ 0x08d0 ∨ 0x0ed0 ≤ off) → (off + 16 * len16 ≤ 0x2730 ∨ 0x2930 ≤ off) →
        (stack1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 219
        [.int .w64 x29] rs [.init base .full stack1, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 205
      [.int .w64 x29] rs [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => base | 1 => zetaBase | _ => 0#64
  let sb0 : SymBuf := { base := base, len := 29968, dq := .full, chunk16 := some (stackChunk16 stack0) }
  let sbZ : SymBuf := { base := zetaBase, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes }
  have hM0 : SymBufsMatch [sb0, sbZ] [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] :=
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_stackChunk16 base stack0 hLen0)
      (MlKemV5BufSim.symBufsMatch_cons (by
        have hZL := LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.zetaAtom_bytes_len
        simpa [sbZ, hZL] using SymBuf.Matches.init_constBytes (base := zetaBase) (dq := .discarded) (bs := zetaAtom.bytes) (by rw [hZL]; decide))
        MlKemV5BufSim.symBufsMatch_nil)
  have hBases : ∀ i sb, ([sb0, sbZ] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi; rcases i with _ | _ | i <;> simp [sb0, sbZ] at hi <;> subst hi <;> rfl
  let aMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  let sMap : SymId → Option SymVal := fun | 35 => some (.ptr 1 134) | _ => none
  have hAlloca : ∀ slot sv, aMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hs; cases slot with | zero => cases hs; simp [SymVal.eval, bases, hAb0] | succ _ => cases hs
  have hSym : ∀ s sv, sMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv hs; dsimp only [sMap] at hs; split at hs
    · cases hs; simp [SymVal.eval, bases, hSym35]
    · cases hs
  rw [show [.int .w64 x29] = ([.val (.int .w64 x29)] : List SymVal).map (SymVal.eval bases) from rfl]
  refine bufReaches_br_of_stepExtOpsFast (b := 205) (symMap := sMap) (allocaMap := aMap) rfl hAlign hBases hSym hAlloca rfl hM0 fun m1 hM1 => ?_
  have hEqM : m1 = [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes] := by
    rcases MlKemV5BufSim.symBufsMatch_cons_elim hM1 with ⟨c0, r1, rfl, hMc0, hMr1⟩
    rcases MlKemV5BufSim.symBufsMatch_cons_elim hMr1 with ⟨c1, r2, rfl, hMc1, hMr2⟩
    have hr2 := MlKemV5BufSim.symBufsMatch_nil_elim hMr2; subst hr2
    rcases hMc0 with ⟨s1, rfl, hS1L, _, _, _, _, hCh16⟩
    rcases hMc1 with ⟨zbs, rfl, _, _, hZcb, _, _, _⟩; have hzEq : zbs = zetaAtom.bytes := hZcb zetaAtom.bytes rfl; subst hzEq
    have hsEq : s1 = stack0 := slice_eq_of_chunks16 (len := 1873) hS1L hLen0 fun k hk => by
      have := hCh16 (stackChunk16 stack0) k rfl rfl (by change 16 * k + 16 ≤ 29968; omega)
      simp only [Val.encodeLE, Val.as128, stackChunk16] at this
      exact this.trans (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega))
    subst hsEq; rfl
  rw [hEqM]
  refine bufReaches_args_eq (vs₂ := b206Args base zetaBase x29 0) ?_ ?_
  · simp only [List.map, SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte, bases, b206Args]; rfl
  refine partA_row_step (r := 0) hAlign hAb0 (by decide) hLen0 (by simpa using hA 0 0) (by simpa using hA 0 1)
    (by simpa using hA 0 2) (by simpa using hS 0) (by simpa using hS 1) (by simpa using hS 2) (by simpa using hE 0)
    fun s1 hL1 hT0 hP1 => ?_
  simp only [show (0 : Nat) + 1 < 3 by decide, ↓reduceIte]
  refine partA_row_step (r := 1) hAlign hAb0 (by decide) hL1
    ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hA 1 0))
    ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hA 1 1))
    ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hA 1 2))
    ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hS 0))
    ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hS 1))
    ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hS 2))
    ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))).trans (by simpa using hE 1))
    fun s2 hL2 hT1 hP2 => ?_
  simp only [show (1 : Nat) + 1 < 3 by decide, ↓reduceIte]
  refine partA_row_step (r := 2) hAlign hAb0 (by decide) hL2
    ((hP2 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hA 2 0)))
    ((hP2 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hA 2 1)))
    ((hP2 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hA 2 2)))
    ((hP2 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hS 0)))
    ((hP2 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hS 1)))
    ((hP2 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans (by simpa using hS 2)))
    ((hP2 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))).trans ((hP1 _ 32 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))).trans (by simpa using hE 2)))
    fun s3 hL3 hT2 hP3 => ?_
  simp only [show ¬((2 : Nat) + 1 < 3) by decide, ↓reduceIte]
  refine hExit s3 hL3 (fun r => by
    fin_cases r
    · exact (hP3 _ 32 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))).trans
        ((hP2 _ 32 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))).trans hT0)
    · exact (hP3 _ 32 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))).trans hT1
    · exact hT2) fun off len16 hOff hBnd hD1 hD2 =>
      (hP3 off len16 hOff hBnd (by rcases hD1 with h | h <;> [left; right] <;> omega) hD2).trans
        ((hP2 off len16 hOff hBnd (by rcases hD1 with h | h <;> [left; right] <;> omega) hD2).trans
          (hP1 off len16 hOff hBnd (by rcases hD1 with h | h <;> [left; right] <;> omega) hD2))

/-! ## 5. Parametric Serialize12 Loop (`b221, 223, 225, 228, 230, 232, 234, 236, 238`) -/

private theorem updateBytes_getElem (bs ws : List (BitVec 8)) (off i : Nat)
    (hb : off + ws.length ≤ bs.length) (hi : i < (updateBytes bs off ws).length) :
    (updateBytes bs off ws)[i] =
      if h : off ≤ i ∧ i < off + ws.length then ws[i - off]'(by omega)
      else bs[i]'(by rw [updateBytes_length _ _ _ hb] at hi; exact hi) := by
  have hi' : i < bs.length := by rwa [updateBytes_length _ _ _ hb] at hi
  have ht : (bs.take off).length = off := by rw [List.length_take]; omega
  have htw : (bs.take off ++ ws).length = off + ws.length := by rw [List.length_append, ht]
  simp only [updateBytes, List.getElem_append, List.getElem_take, List.getElem_drop, ht, htw]
  split
  · split
    · split <;> first | rfl | omega
    · split <;> first | rfl | omega
  · split <;> first | omega | (congr 1; omega)

private theorem updateBytes_comm (bs w1 w2 : List (BitVec 8)) (o1 o2 : Nat)
    (hb1 : o1 + w1.length ≤ bs.length) (hb2 : o2 + w2.length ≤ bs.length)
    (hDisj : o1 + w1.length ≤ o2 ∨ o2 + w2.length ≤ o1) :
    updateBytes (updateBytes bs o1 w1) o2 w2 = updateBytes (updateBytes bs o2 w2) o1 w1 := by
  have hl1 : (updateBytes bs o1 w1).length = bs.length := updateBytes_length _ _ _ hb1
  have hl2 : (updateBytes bs o2 w2).length = bs.length := updateBytes_length _ _ _ hb2
  have hl12 : (updateBytes (updateBytes bs o1 w1) o2 w2).length = bs.length := by rw [updateBytes_length _ _ _ (by omega), hl1]
  have hl21 : (updateBytes (updateBytes bs o2 w2) o1 w1).length = bs.length := by rw [updateBytes_length _ _ _ (by omega), hl2]
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  rw [updateBytes_getElem _ _ _ _ (by omega) hi1, updateBytes_getElem _ _ _ _ (by omega) hi2]
  split
  · split
    · omega
    · rw [updateBytes_getElem _ _ _ _ hb2]
      split
      · rfl
      · omega
  · split
    · rw [updateBytes_getElem _ _ _ _ hb1]
      split
      · rfl
      · omega
    · rw [updateBytes_getElem _ _ _ _ hb1, updateBytes_getElem _ _ _ _ hb2]
      split
      · omega
      · rfl

private theorem updateBytes_adjacent (bs w1 w2 : List (BitVec 8)) (o : Nat)
    (hb : o + (w1 ++ w2).length ≤ bs.length) :
    updateBytes (updateBytes bs o w1) (o + w1.length) w2 = updateBytes bs o (w1 ++ w2) := by
  have hba : o + w1.length + w2.length ≤ bs.length := by simpa [List.length_append, Nat.add_assoc] using hb
  have hl1 : (updateBytes bs o w1).length = bs.length := updateBytes_length _ _ _ (by omega)
  have hlL : (updateBytes (updateBytes bs o w1) (o + w1.length) w2).length = bs.length := by rw [updateBytes_length _ _ _ (by omega), hl1]
  have hlR : (updateBytes bs o (w1 ++ w2)).length = bs.length := updateBytes_length _ _ _ hb
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  rw [updateBytes_getElem _ _ _ _ (by omega) hi1, updateBytes_getElem _ _ _ _ hb hi2]
  split
  · rename_i h2; split
    · rw [List.getElem_append_right (by omega)]; congr 1; omega
    · rw [List.length_append] at *; omega
  · rename_i h2; rw [updateBytes_getElem _ _ _ _ (by omega)]
    split
    · rename_i h1; split
      · rw [List.getElem_append_left (by omega)]
      · rw [List.length_append] at *; omega
    · rename_i h1; split
      · rw [List.length_append] at *; omega
      · rfl

private theorem updateBytes_8parts (stack b0 b4 b6 b10 b12 b16 b18 b22 : List (BitVec 8)) (off : Nat)
    (hSLen : stack.length = 29968) (hOff : off + 24 ≤ 29968)
    (h0 : b0.length = 4) (h4 : b4.length = 2) (h6 : b6.length = 4) (h10 : b10.length = 2)
    (h12 : b12.length = 4) (h16 : b16.length = 2) (h18 : b18.length = 4) (h22 : b22.length = 2) :
    updateBytes (updateBytes (updateBytes (updateBytes (updateBytes (updateBytes (updateBytes (updateBytes stack
      off b0) (off + 12) b12) (off + 6) b6) (off + 4) b4) (off + 16) b16) (off + 18) b18) (off + 10) b10) (off + 22) b22 =
      updateBytes stack off (b0 ++ b4 ++ b6 ++ b10 ++ b12 ++ b16 ++ b18 ++ b22) := by
  have uLen : ∀ (s w : List (BitVec 8)) (o : Nat), s.length = 29968 → o + w.length ≤ 29968 → (updateBytes s o w).length = 29968 :=
    fun s w o hs ho => by rw [updateBytes_length _ _ _ (by omega), hs]
  have hl0 : (updateBytes stack off b0).length = 29968 := uLen _ _ _ hSLen (by omega)
  have hl0_12 : (updateBytes (updateBytes stack off b0) (off + 12) b12).length = 29968 := uLen _ _ _ hl0 (by omega)
  rw [updateBytes_comm (updateBytes (updateBytes stack off b0) (off + 12) b12) b6 b4 (off + 6) (off + 4) (by omega) (by omega) (Or.inr (by omega))]
  rw [updateBytes_comm (updateBytes stack off b0) b12 b4 (off + 12) (off + 4) (by omega) (by omega) (Or.inr (by omega))]
  rw [show off + 4 = off + b0.length by omega, updateBytes_adjacent stack b0 b4 off (by simp only [List.length_append, hSLen, h0, h4]; omega)]
  have hl04 : (updateBytes stack off (b0 ++ b4)).length = 29968 := uLen _ _ _ hSLen (by simp only [List.length_append, h0, h4]; omega)
  rw [updateBytes_comm (updateBytes stack off (b0 ++ b4)) b12 b6 (off + 12) (off + 6) (by omega) (by omega) (Or.inr (by omega))]
  rw [show off + 6 = off + (b0 ++ b4).length by simp only [List.length_append, h0, h4],
      updateBytes_adjacent stack (b0 ++ b4) b6 off (by simp only [List.length_append, hSLen, h0, h4, h6]; omega)]
  have hl046 : (updateBytes stack off (b0 ++ b4 ++ b6)).length = 29968 := uLen _ _ _ hSLen (by simp only [List.length_append, h0, h4, h6]; omega)
  rw [show off + 16 = (off + 12) + b12.length by omega, updateBytes_adjacent _ b12 b16 (off + 12) (by simp only [List.length_append, hl046, h12, h16]; omega)]
  rw [show off + 18 = (off + 12) + (b12 ++ b16).length by simp only [List.length_append, h12, h16],
      updateBytes_adjacent _ (b12 ++ b16) b18 (off + 12) (by simp only [List.length_append, hl046, h12, h16, h18]; omega)]
  rw [updateBytes_comm (updateBytes stack off (b0 ++ b4 ++ b6)) (b12 ++ b16 ++ b18) b10 (off + 12) (off + 10)
      (by simp only [List.length_append, hl046, h12, h16, h18]; omega) (by omega) (Or.inr (by omega))]
  rw [show off + 10 = off + (b0 ++ b4 ++ b6).length by simp only [List.length_append, h0, h4, h6],
      updateBytes_adjacent stack (b0 ++ b4 ++ b6) b10 off (by simp only [List.length_append, hSLen, h0, h4, h6, h10]; omega)]
  rw [show off + 12 = off + (b0 ++ b4 ++ b6 ++ b10).length by simp only [List.length_append, h0, h4, h6, h10],
      updateBytes_adjacent stack (b0 ++ b4 ++ b6 ++ b10) (b12 ++ b16 ++ b18) off (by simp only [List.length_append, hSLen, h0, h4, h6, h10, h12, h16, h18]; omega)]
  rw [show off + 22 = off + (b0 ++ b4 ++ b6 ++ b10 ++ (b12 ++ b16 ++ b18)).length by simp only [List.length_append, h0, h4, h6, h10, h12, h16, h18],
      updateBytes_adjacent stack _ b22 off (by simp only [List.length_append, hSLen, h0, h4, h6, h10, h12, h16, h18, h22]; omega)]
  simp only [List.append_assoc]

private theorem bv16_zext128_trunc16 (x : BitVec 16) : (x.zeroExtend 128).truncate 16 = x := by bv_solve

private theorem applyWritesCell0_ser12_raw (base : BitVec 64) (stack : List (BitVec 8)) (rest : BufMem)
    (off : Nat) (w0 w6 w12 w18 : BitVec 32) (h4 h10 h16 h22 : BitVec 16)
    (hSLen : stack.length = 29968) (hOff : off + 24 ≤ 29968) :
    applyWritesCell0 (.init base .full stack :: rest)
      [(.w32, .int .w64 (base + BitVec.ofNat 64 off), .int .w32 w0),
       (.w32, .int .w64 (base + BitVec.ofNat 64 (off + 12)), .int .w32 w12),
       (.w32, .int .w64 (base + BitVec.ofNat 64 (off + 6)), .int .w32 w6),
       (.w16, .int .w64 (base + BitVec.ofNat 64 (off + 4)), .int .w16 h4),
       (.w16, .int .w64 (base + BitVec.ofNat 64 (off + 16)), .int .w16 h16),
       (.w32, .int .w64 (base + BitVec.ofNat 64 (off + 18)), .int .w32 w18),
       (.w16, .int .w64 (base + BitVec.ofNat 64 (off + 10)), .int .w16 h10),
       (.w16, .int .w64 (base + BitVec.ofNat 64 (off + 22)), .int .w16 h22)] =
      some (.init base .full (updateBytes stack off
        (leBytes32 w0 ++ leBytes16 h4 ++ leBytes32 w6 ++ leBytes16 h10 ++
         leBytes32 w12 ++ leBytes16 h16 ++ leBytes32 w18 ++ leBytes16 h22)) :: rest) := by
  have step32 : ∀ (s : List (BitVec 8)) (o : Nat) (w : BitVec 32) (tl : MemLog),
      s.length = 29968 → o + 4 ≤ 29968 →
      applyWritesCell0 (.init base .full s :: rest) ((.w32, .int .w64 (base + BitVec.ofNat 64 o), .int .w32 w) :: tl) =
        applyWritesCell0 (.init base .full (updateBytes s o (leBytes32 w)) :: rest) tl ∧
      (updateBytes s o (leBytes32 w)).length = 29968 := fun s o w tl hL ho => by
    refine ⟨?_, by rw [updateBytes_length _ _ _ (by simp [hL]; omega), hL]⟩
    have hWr := BufCell.write_init_at base s o .w32 (.int .w32 w) (by rw [hL]; decide) (by rw [hL]; change o + 4 ≤ 29968; exact ho)
    simp only [applyWritesCell0, List.getElem?_cons_zero, Option.bind_some, Val.as64, hWr,
      BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append]
    rfl
  have step16 : ∀ (s : List (BitVec 8)) (o : Nat) (h : BitVec 16) (tl : MemLog),
      s.length = 29968 → o + 2 ≤ 29968 →
      applyWritesCell0 (.init base .full s :: rest) ((.w16, .int .w64 (base + BitVec.ofNat 64 o), .int .w16 h) :: tl) =
        applyWritesCell0 (.init base .full (updateBytes s o (leBytes16 h)) :: rest) tl ∧
      (updateBytes s o (leBytes16 h)).length = 29968 := fun s o h tl hL ho => by
    refine ⟨?_, by rw [updateBytes_length _ _ _ (by simp [hL]; omega), hL]⟩
    have hWr := BufCell.write_init_at base s o .w16 (.int .w16 h) (by rw [hL]; decide) (by rw [hL]; change o + 2 ≤ 29968; exact ho)
    simp only [applyWritesCell0, List.getElem?_cons_zero, Option.bind_some, Val.as64, hWr,
      BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append]
    rfl
  obtain ⟨hw1, hl1⟩ := step32 stack off w0 _ hSLen (by omega)
  obtain ⟨hw2, hl2⟩ := step32 _ (off + 12) w12 _ hl1 (by omega)
  obtain ⟨hw3, hl3⟩ := step32 _ (off + 6) w6 _ hl2 (by omega)
  obtain ⟨hw4, hl4⟩ := step16 _ (off + 4) h4 _ hl3 (by omega)
  obtain ⟨hw5, hl5⟩ := step16 _ (off + 16) h16 _ hl4 (by omega)
  obtain ⟨hw6, hl6⟩ := step32 _ (off + 18) w18 _ hl5 (by omega)
  obtain ⟨hw7, hl7⟩ := step16 _ (off + 10) h10 _ hl6 (by omega)
  obtain ⟨hw8, hl8⟩ := step16 _ (off + 22) h22 _ hl7 (by omega)
  rw [hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]; dsimp only [applyWritesCell0]
  exact congrArg (fun bs => some (.init base .full bs :: rest))
    (updateBytes_8parts stack (leBytes32 w0) (leBytes16 h4) (leBytes32 w6) (leBytes16 h10)
      (leBytes32 w12) (leBytes16 h16) (leBytes32 w18) (leBytes16 h22) off hSLen hOff
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))

private theorem applyWritesCell0_ser12 (base : BitVec 64) (stack : List (BitVec 8)) (rest : BufMem)
    (off : Nat) (v0 v1 : BitVec 128) (hSLen : stack.length = 29968) (hOff : off + 24 ≤ 29968) :
    let m0 := FromSeedSerBase.ser12VecPipe v0
    let m0Hi := simdExt16b m0 m0 8
    let m1 := FromSeedSerBase.ser12VecPipe v1
    let m1Hi := simdExt16b m1 m1 8
    applyWritesCell0 (.init base .full stack :: rest)
      [(.w32, .int .w64 (base + BitVec.ofNat 64 off), .int .w32 (m0.truncate 32)),
       (.w32, .int .w64 (base + BitVec.ofNat 64 (off + 12)), .int .w32 (m1.truncate 32)),
       (.w32, .int .w64 (base + BitVec.ofNat 64 (off + 6)), .int .w32 (m0Hi.truncate 32)),
       (.w16, .int .w64 (base + BitVec.ofNat 64 (off + 4)), .int .w16 (((lane16 m0 2).zeroExtend 128).truncate 16)),
       (.w16, .int .w64 (base + BitVec.ofNat 64 (off + 16)), .int .w16 (((lane16 m1 2).zeroExtend 128).truncate 16)),
       (.w32, .int .w64 (base + BitVec.ofNat 64 (off + 18)), .int .w32 (m1Hi.truncate 32)),
       (.w16, .int .w64 (base + BitVec.ofNat 64 (off + 10)), .int .w16 (((lane16 m0Hi 2).zeroExtend 128).truncate 16)),
       (.w16, .int .w64 (base + BitVec.ofNat 64 (off + 22)), .int .w16 (((lane16 m1Hi 2).zeroExtend 128).truncate 16))] =
      some (.init base .full (updateBytes stack off (FromSeedSerBase.ser12PairBytes v0 v1)) :: rest) := by
  intro m0 m0Hi m1 m1Hi
  simp only [bv16_zext128_trunc16]
  have h := applyWritesCell0_ser12_raw base stack rest off (m0.truncate 32) (m0Hi.truncate 32)
    (m1.truncate 32) (m1Hi.truncate 32) (lane16 m0 2) (lane16 m0Hi 2) (lane16 m1 2) (lane16 m1Hi 2) hSLen hOff
  simpa only [FromSeedSerBase.ser12PairBytes, m0, m0Hi, m1, m1Hi, List.append_assoc] using h

private theorem slice_eq_of_chunks24 {xs ys : List (BitVec 8)} {len : Nat}
    (hx : xs.length = 24 * len) (hy : ys.length = 24 * len)
    (h : ∀ k < len, (xs.drop (24 * k)).take 24 = (ys.drop (24 * k)).take 24) : xs = ys := by
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  have hk : i / 24 < len := by omega
  have hmod : i % 24 < 24 := Nat.mod_lt i (by decide)
  have heq := h (i / 24) hk
  have h1 : ((xs.drop (24 * (i / 24))).take 24)[i % 24]'(by rw [List.length_take, List.length_drop]; omega) = xs[i]'hi1 := by
    rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  have h2 : ((ys.drop (24 * (i / 24))).take 24)[i % 24]'(by rw [List.length_take, List.length_drop]; omega) = ys[i]'hi2 := by
    rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  rw [← h1, ← h2]; exact congrArg (fun l => l[i % 24]?) heq |> fun hp => by
    rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega),
        List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega)] at hp
    exact Option.some.inj hp

private theorem ser12_result_eq {stack : List (BitVec 8)} {dstOff : Nat} {p16 : Poly16} {f : Poly} {B : Int}
    (hLen : stack.length = 29968) (hDst : dstOff + 384 ≤ 29968)
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f) (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hChunks : ∀ c (hc : c < 16), (stack.drop (dstOff + 24 * c)).take 24 =
      FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)) :
    (stack.drop dstOff).take 384 = byteEncode 12 f := by
  refine slice_eq_of_chunks24 (len := 16) (by rw [List.length_take, List.length_drop, hLen]; omega)
    (by rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncode_length]) fun c hc => ?_
  rw [List.drop_take, List.take_take, List.drop_drop, show min 24 (384 - 24 * c) = 24 by omega,
      hChunks c hc, FromSeedSerBase.ser12Signed_eq_slice hb hB hr hcanon hc]; rfl

private theorem ser12_loop_generic {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base : BitVec 64} {rest : BufMem} {srcOff dstOff : Nat} {p16 : Poly16} {stack0 : List (BitVec 8)}
    {loopBlk exitBlk : BlockId} {loopArgs : Nat → List Val} {exitArgs : List Val}
    (hLen0 : stack0.length = 29968) (hDstBnd : dstOff + 384 ≤ 29968)
    (hDisj : dstOff + 384 ≤ srcOff ∨ srcOff + 512 ≤ dstOff)
    (hSrc : (stack0.drop srcOff).take 512 = poly16VecBytes p16)
    (hIter : ∀ (c : Nat) (hc : c < 16) (stack : List (BitVec 8)),
      stack.length = 29968 → (stack.drop srcOff).take 512 = poly16VecBytes p16 →
      (if c + 1 < 16 then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop loopBlk (loopArgs (c + 1)) rs
          (.init base .full (updateBytes stack (dstOff + 24 * c)
            (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))) :: rest) arm64BufRawSem
       else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop exitBlk exitArgs rs
          (.init base .full (updateBytes stack (dstOff + 24 * c)
            (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))) :: rest) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop loopBlk (loopArgs c) rs (.init base .full stack :: rest) arm64BufRawSem)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (∀ c (hc : c < 16), (stack1.drop (dstOff + 24 * c)).take 24 =
        FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)) →
      (∀ o n, o + n ≤ dstOff ∨ dstOff + 384 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop exitBlk exitArgs rs (.init base .full stack1 :: rest) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop loopBlk (loopArgs 0) rs (.init base .full stack0 :: rest) arm64BufRawSem := by
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun rem args r' m =>
    ∃ (c : Nat) (stack : List (BitVec 8)), rem + c = 16 ∧ ∃ (hc : c < 16),
      args = loopArgs c ∧ r' = rs ∧ m = .init base .full stack :: rest ∧ stack.length = 29968 ∧
      (∀ k (hk : k < c), (stack.drop (dstOff + 24 * k)).take 24 =
        FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * k, by omega⟩) (PolyVec128 p16 ⟨2 * k + 1, by omega⟩)) ∧
      (∀ o n, o + n ≤ dstOff ∨ dstOff + 384 ≤ o → (stack.drop o).take n = (stack0.drop o).take n)
  refine BufReaches.loop_nat (pfn := promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) loopBlk Inv Stop ?_ 16
    (loopArgs 0) rs (.init base .full stack0 :: rest) ⟨0, stack0, rfl, ⟨by decide, rfl, rfl, rfl, hLen0, fun _ hk => by omega, fun _ _ _ => rfl⟩⟩
  intro rem args r' m ih ⟨c, stack, hrem, ⟨hc, hargs, hr', hm, hSLen, hPref, hPres⟩⟩
  subst hargs; subst hr'; subst hm
  have hSrc' : (stack.drop srcOff).take 512 = poly16VecBytes p16 := (hPres srcOff 512 hDisj.symm).trans hSrc
  refine hIter c hc stack hSLen hSrc' ?_
  have hPLen : (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)).length = 24 :=
    FromSeedSerBase.ser12PairBytes_length _ _
  have hBnd : dstOff + 24 * c + (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)).length ≤ stack.length := by
    rw [hSLen, hPLen]; omega
  let stack1 := updateBytes stack (dstOff + 24 * c)
    (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))
  have hS1Len : stack1.length = 29968 := by rw [show stack1 = updateBytes _ _ _ from rfl, updateBytes_length _ _ _ hBnd, hSLen]
  have hPref1 : ∀ k (hk : k < c + 1), (stack1.drop (dstOff + 24 * k)).take 24 =
      FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * k, by omega⟩) (PolyVec128 p16 ⟨2 * k + 1, by omega⟩) := fun k hk => by
    by_cases hkc : k = c
    · subst hkc; have h := drop_take_updateBytes_eq stack _ (dstOff + 24 * k) hBnd; rwa [hPLen] at h
    · rw [show stack1 = updateBytes _ _ _ from rfl,
          drop_take_updateBytes_disjoint _ _ _ _ _ hBnd (Or.inl (by omega))]
      exact hPref k (by omega)
  have hPres1 : ∀ o n, o + n ≤ dstOff ∨ dstOff + 384 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n := fun o n hd => by
    rw [show stack1 = updateBytes _ _ _ from rfl,
        drop_take_updateBytes_disjoint _ _ _ _ _ hBnd (by rw [hPLen]; rcases hd with h | h <;> [left; right] <;> omega)]
    exact hPres o n hd
  by_cases hlt : c + 1 < 16
  · simp only [hlt, ↓reduceIte]
    exact ih (rem - 1) (by omega) _ _ _ ⟨c + 1, stack1, by omega, ⟨hlt, rfl, rfl, rfl, hS1Len, hPref1, hPres1⟩⟩
  · simp only [hlt, ↓reduceIte]
    exact hExit stack1 hS1Len (fun k hk => hPref1 k (by omega)) hPres1

private theorem ser12_neg12_addrs (base : BitVec 64) (off : Nat) (hOff : off + 24 ≤ 29968) :
    let p := base + BitVec.ofNat 64 (off + 12)
    p + 18446744073709551604#64 = base + BitVec.ofNat 64 off ∧
    p = base + BitVec.ofNat 64 (off + 12) ∧
    p + 18446744073709551610#64 = base + BitVec.ofNat 64 (off + 6) ∧
    p + 18446744073709551608#64 = base + BitVec.ofNat 64 (off + 4) ∧
    p + 4#64 = base + BitVec.ofNat 64 (off + 16) ∧
    p + 6#64 = base + BitVec.ofNat 64 (off + 18) ∧
    p + 18446744073709551614#64 = base + BitVec.ofNat 64 (off + 10) ∧
    p + 10#64 = base + BitVec.ofNat 64 (off + 22) := by
  intro p
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p]; rw [BitVec.add_assoc, show (18446744073709551604#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 12) from rfl,
      bv64_add_neg_ofNat _ 12 (by omega) (by decide)]; congr 2
  · dsimp only [p]; rw [BitVec.add_assoc, show (18446744073709551610#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 6) from rfl,
      bv64_add_neg_ofNat _ 6 (by omega) (by decide)]; congr 2
  · dsimp only [p]; rw [BitVec.add_assoc, show (18446744073709551608#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
      bv64_add_neg_ofNat _ 8 (by omega) (by decide)]; congr 2
  · dsimp only [p]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · dsimp only [p]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · dsimp only [p]; rw [BitVec.add_assoc, show (18446744073709551614#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 2) from rfl,
      bv64_add_neg_ofNat _ 2 (by omega) (by decide)]; congr 2
  · dsimp only [p]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ser12_pos_addrs (base : BitVec 64) (dst off : Nat) :
    let p := base + BitVec.ofNat 64 dst + BitVec.ofNat 64 off
    p = base + BitVec.ofNat 64 (dst + off) ∧
    p + 12#64 = base + BitVec.ofNat 64 (dst + off + 12) ∧
    p + 6#64 = base + BitVec.ofNat 64 (dst + off + 6) ∧
    p + 4#64 = base + BitVec.ofNat 64 (dst + off + 4) ∧
    p + 16#64 = base + BitVec.ofNat 64 (dst + off + 16) ∧
    p + 18#64 = base + BitVec.ofNat 64 (dst + off + 18) ∧
    p + 10#64 = base + BitVec.ofNat 64 (dst + off + 10) ∧
    p + 22#64 = base + BitVec.ofNat 64 (dst + off + 22) := by
  intro p
  have hp : p = base + BitVec.ofNat 64 (dst + off) := by dsimp only [p]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hp, BitVec.add_assoc, ← BitVec.ofNat_add])

private theorem ser12_b221 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base rhoP x29 : BitVec 64} {rest : BufMem} {p16 : Poly16} {stack0 : List (BitVec 8)}
    (hLen0 : stack0.length = 29968) (hSrc : (stack0.drop 0x08d0).take 512 = poly16VecBytes p16)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (∀ c (hc : c < 16), (stack1.drop (0x6cf0 + 24 * c)).take 24 =
        FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)) →
      (∀ o n, o + n ≤ 0x6cf0 ∨ 0x6e70 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 222
        [.int .w64 rhoP, .int .w64 x29] rs (.init base .full stack1 :: rest) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 221
      [.int .w64 0#64, .int .w64 rhoP, .int .w64 (base + 0x08d0#64), .int .w64 x29,
       .v128 (dup8x16 3329#16), .int .w64 (base + 0x6cfc#64)] rs (.init base .full stack0 :: rest) arm64BufRawSem := by
  let lArgs : Nat → List Val := fun c =>
    [.int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 rhoP, .int .w64 (base + 0x08d0#64), .int .w64 x29,
     .v128 (dup8x16 3329#16), .int .w64 (base + BitVec.ofNat 64 (0x6cfc + 24 * c))]
  refine ser12_loop_generic (srcOff := 0x08d0) (dstOff := 0x6cf0) (loopBlk := 221) (exitBlk := 222)
    (loopArgs := lArgs) (exitArgs := [.int .w64 rhoP, .int .w64 x29])
    hLen0 (by decide) (Or.inr (by decide)) hSrc ?_ hExit
  intro c hc stack hSLen hSrc' hCont
  have hCond : (!(BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64)) = decide (c + 1 < 16) :=
    (show ∀ c' < 16, (!(BitVec.ofNat 64 (32 * c') + 32#64 - 512#64 == 0#64)) = decide (c' + 1 < 16) from
      fun c' hc' => by interval_cases c' <;> decide) c hc
  obtain ⟨ha0, ha12, ha6, ha4, ha16, ha18, ha10, ha22⟩ := ser12_neg12_addrs base (0x6cf0 + 24 * c) (by omega)
  have hpEq : base + BitVec.ofNat 64 (0x6cfc + 24 * c) = base + BitVec.ofNat 64 (0x6cf0 + 24 * c + 12) := by
    congr 2; omega
  have hS0 : base + 0x08d0#64 + BitVec.ofNat 64 (32 * c) = base + BitVec.ofNat 64 (0x08d0 + 16 * (2 * c)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hS1 : base + 0x08d0#64 + BitVec.ofNat 64 (32 * c) + 16#64 = base + BitVec.ofNat 64 (0x08d0 + 16 * (2 * c + 1)) := by
    rw [hS0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  dsimp only [lArgs]
  refine bufReaches_condBr_of_stepValLog (b := 221) (cond := decide (c + 1 < 16))
    (m' := .init base .full (updateBytes stack (0x6cf0 + 24 * c)
      (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))) :: rest)
    (loads := [.v128 (PolyVec128 p16 ⟨2 * c, by omega⟩), .v128 (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)])
    rfl rfl ?_ ?_ (congrArg Val.bool hCond) ?_
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS0]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
    · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS1]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
  · rw [hpEq, ha0, ha6, ha4, ha16, ha18, ha10, ha22]
    exact applyWritesCell0_ser12 base stack rest (0x6cf0 + 24 * c) _ _ hSLen (by omega)
  · by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true, ↓reduceIte] at hCont ⊢
      refine bufReaches_args_eq (vs₂ := lArgs (c + 1)) ?_ hCont
      simp only [lArgs, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * c + 32 = 32 * (c + 1) by omega, show 0x6cfc + 24 * c + 24 = 0x6cfc + 24 * (c + 1) by omega]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢; exact hCont

private theorem ser12_b223_b225 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base rhoP x29 : BitVec 64} {rest : BufMem} {idx : Nat} {p16 : Poly16} {stack0 : List (BitVec 8)}
    (hIdx : idx = 1 ∨ idx = 2)
    (hLen0 : stack0.length = 29968) (hSrc : (stack0.drop (0x08d0 + 512 * idx)).take 512 = poly16VecBytes p16)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (∀ c (hc : c < 16), (stack1.drop (0x6cf0 + 24 * c)).take 24 =
        FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)) →
      (∀ o n, o + n ≤ 0x6cf0 ∨ 0x6e70 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop (if idx = 1 then 224 else 226)
        [.int .w64 rhoP, .int .w64 x29] rs (.init base .full stack1 :: rest) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop (if idx = 1 then 223 else 225)
      [.int .w64 (base + 0x6cfc#64), .int .w64 rhoP, .int .w64 x29, .v128 (dup8x16 3329#16),
       .int .w64 (BitVec.ofNat 64 (512 * idx)), .int .w64 (base + 0x08d0#64)] rs (.init base .full stack0 :: rest) arm64BufRawSem := by
  let lArgs : Nat → List Val := fun c =>
    [.int .w64 (base + BitVec.ofNat 64 (0x6cfc + 24 * c)), .int .w64 rhoP, .int .w64 x29,
     .v128 (dup8x16 3329#16), .int .w64 (BitVec.ofNat 64 (512 * idx + 32 * c)), .int .w64 (base + 0x08d0#64)]
  refine ser12_loop_generic (srcOff := 0x08d0 + 512 * idx) (dstOff := 0x6cf0)
    (loopBlk := if idx = 1 then 223 else 225) (exitBlk := if idx = 1 then 224 else 226)
    (loopArgs := lArgs) (exitArgs := [.int .w64 rhoP, .int .w64 x29])
    hLen0 (by decide) (Or.inr (by rcases hIdx with rfl | rfl <;> decide)) hSrc ?_ hExit
  intro c hc stack hSLen hSrc' hCont
  obtain ⟨ha0, ha12, ha6, ha4, ha16, ha18, ha10, ha22⟩ := ser12_neg12_addrs base (0x6cf0 + 24 * c) (by omega)
  have hpEq : base + BitVec.ofNat 64 (0x6cfc + 24 * c) = base + BitVec.ofNat 64 (0x6cf0 + 24 * c + 12) := by congr 2; omega
  have hS0 : base + 0x08d0#64 + BitVec.ofNat 64 (512 * idx + 32 * c) = base + BitVec.ofNat 64 (0x08d0 + 512 * idx + 16 * (2 * c)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hS1 : base + 0x08d0#64 + BitVec.ofNat 64 (512 * idx + 32 * c) + 16#64 = base + BitVec.ofNat 64 (0x08d0 + 512 * idx + 16 * (2 * c + 1)) := by
    rw [hS0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  have hCond : (!(BitVec.ofNat 64 (512 * idx + 32 * c) + 32#64 - BitVec.ofNat 64 (512 * (idx + 1)) == 0#64)) = decide (c + 1 < 16) :=
    (show ∀ k, k = 1 ∨ k = 2 → ∀ c' < 16, (!(BitVec.ofNat 64 (512 * k + 32 * c') + 32#64 - BitVec.ofNat 64 (512 * (k + 1)) == 0#64)) = decide (c' + 1 < 16) from
      fun k hk c' hc' => by rcases hk with rfl | rfl <;> (interval_cases c' <;> decide)) idx hIdx c hc
  rcases hIdx with rfl | rfl
  all_goals
    simp only [↓reduceIte, show ¬(2 = 1) by decide] at hCont ⊢
    dsimp only [lArgs]
    refine bufReaches_condBr_of_stepValLog (cond := decide (c + 1 < 16))
      (m' := .init base .full (updateBytes stack (0x6cf0 + 24 * c)
        (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))) :: rest)
      (loads := [.v128 (PolyVec128 p16 ⟨2 * c, by omega⟩), .v128 (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)])
      rfl rfl ?_ ?_ (congrArg Val.bool hCond) ?_
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS0]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
      · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS1]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
    · rw [hpEq, ha0, ha6, ha4, ha16, ha18, ha10, ha22]
      exact applyWritesCell0_ser12 base stack rest (0x6cf0 + 24 * c) _ _ hSLen (by omega)
    · by_cases hlt : c + 1 < 16
      · simp only [hlt, decide_true, ↓reduceIte] at hCont ⊢
        refine bufReaches_args_eq (vs₂ := lArgs (c + 1)) ?_ hCont
        simp only [lArgs, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 0x6cfc + 24 * c + 24 = 0x6cfc + 24 * (c + 1) by omega,
          show 512 * 1 + 32 * c + 32 = 512 * 1 + 32 * (c + 1) by omega,
          show 512 * 2 + 32 * c + 32 = 512 * 2 + 32 * (c + 1) by omega]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢; exact hCont

private theorem ser12_b228 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base : BitVec 64} {rest : BufMem} {p16 : Poly16} {stack0 : List (BitVec 8)}
    (hLen0 : stack0.length = 29968) (hSrc : (stack0.drop 0x4410).take 512 = poly16VecBytes p16)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (∀ c (hc : c < 16), (stack1.drop (0x2730 + 24 * c)).take 24 =
        FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)) →
      (∀ o n, o + n ≤ 0x2730 ∨ 0x28b0 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 229
        [] rs (.init base .full stack1 :: rest) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 228
      [.int .w64 (base + 0x4420#64), .int .w64 (base + 0x2730#64), .v128 (dup8x16 3329#16),
       .int .w64 18446744073709551232#64] rs (.init base .full stack0 :: rest) arm64BufRawSem := by
  let lArgs : Nat → List Val := fun c =>
    [.int .w64 (base + BitVec.ofNat 64 (0x4420 + 32 * c)), .int .w64 (base + 0x2730#64),
     .v128 (dup8x16 3329#16), .int .w64 (BitVec.ofNat 64 (2 ^ 64 - (384 - 24 * c)))]
  refine ser12_loop_generic (srcOff := 0x4410) (dstOff := 0x2730) (loopBlk := 228) (exitBlk := 229)
    (loopArgs := lArgs) (exitArgs := []) hLen0 (by decide) (Or.inl (by decide)) hSrc ?_ hExit
  intro c hc stack hSLen hSrc' hCont
  have hCond : (!(BitVec.ofNat 64 (2 ^ 64 - (384 - 24 * c)) + 24#64 == 0#64)) = decide (c + 1 < 16) :=
    (show ∀ c' < 16, (!(BitVec.ofNat 64 (2 ^ 64 - (384 - 24 * c')) + 24#64 == 0#64)) = decide (c' + 1 < 16) from
      fun c' hc' => by interval_cases c' <;> decide) c hc
  have hS0 : base + BitVec.ofNat 64 (0x4420 + 32 * c) + 18446744073709551600#64 = base + BitVec.ofNat 64 (0x4410 + 16 * (2 * c)) := by
    rw [BitVec.add_assoc, show (18446744073709551600#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        bv64_add_neg_ofNat _ 16 (by omega) (by decide)]; congr 2; omega
  have hS1 : base + BitVec.ofNat 64 (0x4420 + 32 * c) + 18446744073709551600#64 + 16#64 = base + BitVec.ofNat 64 (0x4410 + 16 * (2 * c + 1)) := by
    rw [hS0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  have hD : ∀ d : Nat, base + 0x2730#64 + BitVec.ofNat 64 (2 ^ 64 - (384 - 24 * c)) + BitVec.ofNat 64 (384 + d) =
      base + BitVec.ofNat 64 (0x2730 + 24 * c + d) := fun d => by
    have hNeg : BitVec.ofNat 64 (2 ^ 64 - (384 - 24 * c)) + BitVec.ofNat 64 (384 + d) = BitVec.ofNat 64 (24 * c + d) := by
      rw [BitVec.add_comm, bv64_add_neg_ofNat (384 + d) (384 - 24 * c) (by omega) (by omega)]; congr 1; omega
    rw [BitVec.add_assoc (base + 0x2730#64), hNeg, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  dsimp only [lArgs]
  refine bufReaches_condBr_of_stepValLog (b := 228) (cond := decide (c + 1 < 16))
    (m' := .init base .full (updateBytes stack (0x2730 + 24 * c)
      (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))) :: rest)
    (loads := [.v128 (PolyVec128 p16 ⟨2 * c, by omega⟩), .v128 (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)])
    rfl rfl ?_ ?_ (congrArg Val.bool hCond) ?_
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS0]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
    · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS1]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
  · have hD0 := hD 0; have hD4 := hD 4; have hD6 := hD 6; have hD10 := hD 10
    have hD12 := hD 12; have hD16 := hD 16; have hD18 := hD 18; have hD22 := hD 22
    simp only [Nat.add_zero] at hD0
    rw [show (384#64 : BitVec 64) = BitVec.ofNat 64 (384 + 0) from rfl,
        show (396#64 : BitVec 64) = BitVec.ofNat 64 (384 + 12) from rfl,
        show (390#64 : BitVec 64) = BitVec.ofNat 64 (384 + 6) from rfl,
        show (388#64 : BitVec 64) = BitVec.ofNat 64 (384 + 4) from rfl,
        show (400#64 : BitVec 64) = BitVec.ofNat 64 (384 + 16) from rfl,
        show (402#64 : BitVec 64) = BitVec.ofNat 64 (384 + 18) from rfl,
        show (394#64 : BitVec 64) = BitVec.ofNat 64 (384 + 10) from rfl,
        show (406#64 : BitVec 64) = BitVec.ofNat 64 (384 + 22) from rfl,
        hD0, hD12, hD6, hD4, hD16, hD18, hD10, hD22]
    exact applyWritesCell0_ser12 base stack rest (0x2730 + 24 * c) _ _ hSLen (by omega)
  · by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true, ↓reduceIte] at hCont ⊢
      have hCnt : BitVec.ofNat 64 (2 ^ 64 - (384 - 24 * c)) + 24#64 = BitVec.ofNat 64 (2 ^ 64 - (384 - 24 * (c + 1))) := by
        rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]; congr 1; omega
      refine bufReaches_args_eq (vs₂ := lArgs (c + 1)) ?_ hCont
      simp only [lArgs, hCnt, BitVec.add_assoc, ← BitVec.ofNat_add, show 0x4420 + 32 * c + 32 = 0x4420 + 32 * (c + 1) by omega]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢; exact hCont

private theorem ser12_b230_b232 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base outPtr : BitVec 64} {rest : BufMem} {idx : Nat} {p16 : Poly16} {stack0 : List (BitVec 8)}
    (hIdx : idx = 1 ∨ idx = 2)
    (hLen0 : stack0.length = 29968) (hSrc : (stack0.drop (0x4410 + 512 * idx)).take 512 = poly16VecBytes p16)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (∀ c (hc : c < 16), (stack1.drop (0x2730 + 24 * c)).take 24 =
        FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)) →
      (∀ o n, o + n ≤ 0x2730 ∨ 0x28b0 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop (if idx = 1 then 231 else 233)
        [.int .w64 outPtr] rs (.init base .full stack1 :: rest) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop (if idx = 1 then 230 else 232)
      [.int .w64 0#64, .int .w64 (base + 0x2730#64), .v128 (dup8x16 3329#16), .int .w64 outPtr,
       .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * idx))] rs (.init base .full stack0 :: rest) arm64BufRawSem := by
  let lArgs : Nat → List Val := fun c =>
    [.int .w64 (BitVec.ofNat 64 (24 * c)), .int .w64 (base + 0x2730#64), .v128 (dup8x16 3329#16),
     .int .w64 outPtr, .int .w64 (base + BitVec.ofNat 64 (0x4420 + 512 * idx + 32 * c))]
  refine ser12_loop_generic (srcOff := 0x4410 + 512 * idx) (dstOff := 0x2730)
    (loopBlk := if idx = 1 then 230 else 232) (exitBlk := if idx = 1 then 231 else 233)
    (loopArgs := lArgs) (exitArgs := [.int .w64 outPtr])
    hLen0 (by decide) (Or.inl (by rcases hIdx with rfl | rfl <;> decide)) hSrc ?_ hExit
  intro c hc stack hSLen hSrc' hCont
  have hCond : (!(BitVec.ofNat 64 (24 * c) + 24#64 - 384#64 == 0#64)) = decide (c + 1 < 16) :=
    (show ∀ c' < 16, (!(BitVec.ofNat 64 (24 * c') + 24#64 - 384#64 == 0#64)) = decide (c' + 1 < 16) from
      fun c' hc' => by interval_cases c' <;> decide) c hc
  have hS0 : base + BitVec.ofNat 64 (0x4420 + 512 * idx + 32 * c) + 18446744073709551600#64 = base + BitVec.ofNat 64 (0x4410 + 512 * idx + 16 * (2 * c)) := by
    rw [BitVec.add_assoc, show (18446744073709551600#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        bv64_add_neg_ofNat _ 16 (by omega) (by decide)]; congr 2; omega
  have hS1 : base + BitVec.ofNat 64 (0x4420 + 512 * idx + 32 * c) + 18446744073709551600#64 + 16#64 = base + BitVec.ofNat 64 (0x4410 + 512 * idx + 16 * (2 * c + 1)) := by
    rw [hS0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  obtain ⟨ha0, ha12, ha6, ha4, ha16, ha18, ha10, ha22⟩ := ser12_pos_addrs base 0x2730 (24 * c)
  rcases hIdx with rfl | rfl
  all_goals
    simp only [↓reduceIte, show ¬(2 = 1) by decide] at hCont ⊢
    dsimp only [lArgs]
    refine bufReaches_condBr_of_stepValLog (cond := decide (c + 1 < 16))
      (m' := .init base .full (updateBytes stack (0x2730 + 24 * c)
        (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))) :: rest)
      (loads := [.v128 (PolyVec128 p16 ⟨2 * c, by omega⟩), .v128 (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)])
      rfl rfl ?_ ?_ (congrArg Val.bool hCond) ?_
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS0]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
      · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS1]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
    · rw [ha12, ha6, ha4, ha16, ha18, ha10, ha22, ha0]
      exact applyWritesCell0_ser12 base stack rest (0x2730 + 24 * c) _ _ hSLen (by omega)
    · by_cases hlt : c + 1 < 16
      · simp only [hlt, decide_true, ↓reduceIte] at hCont ⊢
        refine bufReaches_args_eq (vs₂ := lArgs (c + 1)) ?_ hCont
        simp only [lArgs, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 24 * c + 24 = 24 * (c + 1) by omega,
          show 0x4420 + 512 * 1 + 32 * c + 32 = 0x4420 + 512 * 1 + 32 * (c + 1) by omega,
          show 0x4420 + 512 * 2 + 32 * c + 32 = 0x4420 + 512 * 2 + 32 * (c + 1) by omega]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢; exact hCont

private theorem ser12_b234 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base rhoP outPtr : BitVec 64} {rest : BufMem} {p16 : Poly16} {stack0 : List (BitVec 8)}
    (hLen0 : stack0.length = 29968) (hSrc : (stack0.drop 0x3df0).take 512 = poly16VecBytes p16)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (∀ c (hc : c < 16), (stack1.drop (0x4410 + 24 * c)).take 24 =
        FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)) →
      (∀ o n, o + n ≤ 0x4410 ∨ 0x4590 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 235
        [.int .w64 rhoP, .int .w64 outPtr] rs (.init base .full stack1 :: rest) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 234
      [.int .w64 0#64, .int .w64 rhoP, .v128 (dup8x16 3329#16), .int .w64 outPtr,
       .int .w64 (base + 0x3e00#64), .int .w64 (base + 0x4410#64)] rs (.init base .full stack0 :: rest) arm64BufRawSem := by
  let lArgs : Nat → List Val := fun c =>
    [.int .w64 (BitVec.ofNat 64 (24 * c)), .int .w64 rhoP, .v128 (dup8x16 3329#16), .int .w64 outPtr,
     .int .w64 (base + BitVec.ofNat 64 (0x3e00 + 32 * c)), .int .w64 (base + 0x4410#64)]
  refine ser12_loop_generic (srcOff := 0x3df0) (dstOff := 0x4410) (loopBlk := 234) (exitBlk := 235)
    (loopArgs := lArgs) (exitArgs := [.int .w64 rhoP, .int .w64 outPtr]) hLen0 (by decide) (Or.inr (by decide)) hSrc ?_ hExit
  intro c hc stack hSLen hSrc' hCont
  have hCond : (!(BitVec.ofNat 64 (24 * c) + 24#64 - 384#64 == 0#64)) = decide (c + 1 < 16) :=
    (show ∀ c' < 16, (!(BitVec.ofNat 64 (24 * c') + 24#64 - 384#64 == 0#64)) = decide (c' + 1 < 16) from
      fun c' hc' => by interval_cases c' <;> decide) c hc
  have hS0 : base + BitVec.ofNat 64 (0x3e00 + 32 * c) + 18446744073709551600#64 = base + BitVec.ofNat 64 (0x3df0 + 16 * (2 * c)) := by
    rw [BitVec.add_assoc, show (18446744073709551600#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        bv64_add_neg_ofNat _ 16 (by omega) (by decide)]; congr 2; omega
  have hS1 : base + BitVec.ofNat 64 (0x3e00 + 32 * c) + 18446744073709551600#64 + 16#64 = base + BitVec.ofNat 64 (0x3df0 + 16 * (2 * c + 1)) := by
    rw [hS0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  obtain ⟨ha0, ha12, ha6, ha4, ha16, ha18, ha10, ha22⟩ := ser12_pos_addrs base 0x4410 (24 * c)
  dsimp only [lArgs]
  refine bufReaches_condBr_of_stepValLog (b := 234) (cond := decide (c + 1 < 16))
    (m' := .init base .full (updateBytes stack (0x4410 + 24 * c)
      (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))) :: rest)
    (loads := [.v128 (PolyVec128 p16 ⟨2 * c, by omega⟩), .v128 (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)])
    rfl rfl ?_ ?_ (congrArg Val.bool hCond) ?_
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS0]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
    · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS1]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
  · rw [ha12, ha6, ha4, ha16, ha18, ha10, ha22, ha0]
    exact applyWritesCell0_ser12 base stack rest (0x4410 + 24 * c) _ _ hSLen (by omega)
  · by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true, ↓reduceIte] at hCont ⊢
      refine bufReaches_args_eq (vs₂ := lArgs (c + 1)) ?_ hCont
      simp only [lArgs, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * c + 24 = 24 * (c + 1) by omega, show 0x3e00 + 32 * c + 32 = 0x3e00 + 32 * (c + 1) by omega]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢; exact hCont

private theorem ser12_b236_b238 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base rhoP outPtr : BitVec 64} {rest : BufMem} {idx : Nat} {p16 : Poly16} {stack0 : List (BitVec 8)}
    (hIdx : idx = 1 ∨ idx = 2)
    (hLen0 : stack0.length = 29968) (hSrc : (stack0.drop (0x3df0 + 512 * idx)).take 512 = poly16VecBytes p16)
    (hExit : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (∀ c (hc : c < 16), (stack1.drop (0x4410 + 24 * c)).take 24 =
        FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)) →
      (∀ o n, o + n ≤ 0x4410 ∨ 0x4590 ≤ o → (stack1.drop o).take n = (stack0.drop o).take n) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop (if idx = 1 then 237 else 239)
        [.int .w64 rhoP, .int .w64 outPtr] rs (.init base .full stack1 :: rest) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop (if idx = 1 then 236 else 238)
      [.int .w64 0#64, .int .w64 rhoP, .int .w64 (base + 0x4410#64), .v128 (dup8x16 3329#16),
       .int .w64 outPtr, .int .w64 (base + BitVec.ofNat 64 (0x3e00 + 512 * idx))] rs (.init base .full stack0 :: rest) arm64BufRawSem := by
  let lArgs : Nat → List Val := fun c =>
    [.int .w64 (BitVec.ofNat 64 (24 * c)), .int .w64 rhoP, .int .w64 (base + 0x4410#64), .v128 (dup8x16 3329#16),
     .int .w64 outPtr, .int .w64 (base + BitVec.ofNat 64 (0x3e00 + 512 * idx + 32 * c))]
  refine ser12_loop_generic (srcOff := 0x3df0 + 512 * idx) (dstOff := 0x4410)
    (loopBlk := if idx = 1 then 236 else 238) (exitBlk := if idx = 1 then 237 else 239)
    (loopArgs := lArgs) (exitArgs := [.int .w64 rhoP, .int .w64 outPtr])
    hLen0 (by decide) (Or.inr (by rcases hIdx with rfl | rfl <;> decide)) hSrc ?_ hExit
  intro c hc stack hSLen hSrc' hCont
  have hCond : (!(BitVec.ofNat 64 (24 * c) + 24#64 - 384#64 == 0#64)) = decide (c + 1 < 16) :=
    (show ∀ c' < 16, (!(BitVec.ofNat 64 (24 * c') + 24#64 - 384#64 == 0#64)) = decide (c' + 1 < 16) from
      fun c' hc' => by interval_cases c' <;> decide) c hc
  have hS0 : base + BitVec.ofNat 64 (0x3e00 + 512 * idx + 32 * c) + 18446744073709551600#64 = base + BitVec.ofNat 64 (0x3df0 + 512 * idx + 16 * (2 * c)) := by
    rw [BitVec.add_assoc, show (18446744073709551600#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        bv64_add_neg_ofNat _ 16 (by omega) (by decide)]; congr 2; omega
  have hS1 : base + BitVec.ofNat 64 (0x3e00 + 512 * idx + 32 * c) + 18446744073709551600#64 + 16#64 = base + BitVec.ofNat 64 (0x3df0 + 512 * idx + 16 * (2 * c + 1)) := by
    rw [hS0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  obtain ⟨ha0, ha12, ha6, ha4, ha16, ha18, ha10, ha22⟩ := ser12_pos_addrs base 0x4410 (24 * c)
  rcases hIdx with rfl | rfl
  all_goals
    simp only [↓reduceIte, show ¬(2 = 1) by decide] at hCont ⊢
    dsimp only [lArgs]
    refine bufReaches_condBr_of_stepValLog (cond := decide (c + 1 < 16))
      (m' := .init base .full (updateBytes stack (0x4410 + 24 * c)
        (FromSeedSerBase.ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩))) :: rest)
      (loads := [.v128 (PolyVec128 p16 ⟨2 * c, by omega⟩), .v128 (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)])
      rfl rfl ?_ ?_ (congrArg Val.bool hCond) ?_
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS0]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
      · exact ⟨0, _, rfl, by dsimp only [Val.as64]; rw [hS1]; exact read_poly_chunk16 hSLen (by omega) (by decide) hSrc'⟩
    · rw [ha12, ha6, ha4, ha16, ha18, ha10, ha22, ha0]
      exact applyWritesCell0_ser12 base stack rest (0x4410 + 24 * c) _ _ hSLen (by omega)
    · by_cases hlt : c + 1 < 16
      · simp only [hlt, decide_true, ↓reduceIte] at hCont ⊢
        refine bufReaches_args_eq (vs₂ := lArgs (c + 1)) ?_ hCont
        simp only [lArgs, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 24 * c + 24 = 24 * (c + 1) by omega,
          show 0x3e00 + 512 * 1 + 32 * c + 32 = 0x3e00 + 512 * 1 + 32 * (c + 1) by omega,
          show 0x3e00 + 512 * 2 + 32 * c + 32 = 0x3e00 + 512 * 2 + 32 * (c + 1) by omega]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢; exact hCont

/-! ## 6. Part B (`b219..b239 -> ret`) — Event-Log Stepper, Pure ML-KEM Assembly, & Headline Theorem -/

private inductive EvVal where
  | val (v : Val)
  | ptr (off : BitVec 64)

private def EvVal.eval (base : BitVec 64) : EvVal → Val
  | .val v => v
  | .ptr o => .int .w64 (base + o)

private def evEnvGet (env : List EvVal) (idx : VarId) : EvVal :=
  env.getD idx (.val (.int .w64 0#64))

private theorem evEnvGet_eval (base : BitVec 64) (env : List EvVal) (idx : VarId) :
    (evEnvGet env idx).eval base = envGet (env.map (EvVal.eval base)) idx := by
  simp only [evEnvGet, envGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[idx]? <;> rfl

private theorem evEnvGetList_eval (base : BitVec 64) (env : List EvVal) :
    ∀ args : List VarId, (args.map (evEnvGet env)).map (EvVal.eval base) = envGetList (env.map (EvVal.eval base)) args
  | [] => rfl
  | a :: rest => by simp only [List.map, envGetList, evEnvGet_eval, evEnvGetList_eval]

private def strictEvVal {β : Type} (v : EvVal) (k : EvVal → β) : β :=
  match v with | .val x => k (.val x) | .ptr o => k (.ptr o)

private theorem strictEvVal_id {β : Type} (v : EvVal) (k : EvVal → β) : strictEvVal v k = k v := by
  cases v <;> rfl

private def evExtractVals : List EvVal → List VarId → Option (List Val)
  | _, [] => some []
  | env, a :: rest => match evEnvGet env a with
      | .val v => (evExtractVals env rest).map (v :: ·)
      | .ptr _ => none

private theorem evExtractVals_sound (base : BitVec 64) (env : List EvVal) :
    ∀ {args : List VarId} {vs : List Val}, evExtractVals env args = some vs →
      envGetList (env.map (EvVal.eval base)) args = vs
  | [], _, h => by cases h; rfl
  | a :: rest, vs, h => by
      dsimp only [evExtractVals] at h
      cases ha : evEnvGet env a with
      | ptr _ => rw [ha] at h; cases h
      | val v =>
          rw [ha] at h; simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨vs', hRest, rfl⟩
          simp only [envGetList, List.map, ← evEnvGet_eval, ha, EvVal.eval]
          exact congrArg (v :: ·) (evExtractVals_sound base env hRest)

private def evalEvPure (p : CorePureOp) (env : List EvVal) (args : List VarId) : Option EvVal :=
  match p, args with
  | .allocaAddr 0 off, [] => some (.ptr (BitVec.ofInt 64 off))
  | .const w v, [] => some (.val (.int w v))
  | .const128 v, [] => some (.val (.v128 v))
  | .constBool b, [] => some (.val (.bool b))
  | .bin .add .w64, [a, b] => match evEnvGet env a, evEnvGet env b with
      | .ptr o, .val (.int .w64 c) => some (.ptr (o + c))
      | .val (.int .w64 c), .ptr o => some (.ptr (o + c))
      | .val (.int .w64 x), .val (.int .w64 y) => some (.val (.int .w64 (x + y)))
      | _, _ => none
  | .bin .sub .w64, [a, b] => match evEnvGet env a, evEnvGet env b with
      | .ptr o, .val (.int .w64 c) => some (.ptr (o - c))
      | .val (.int .w64 x), .val (.int .w64 y) => some (.val (.int .w64 (x - y)))
      | _, _ => none
  | .bin .or .w64, [a, b] => match evEnvGet env a, evEnvGet env b with
      | .ptr o, .val (.int .w64 c) =>
          if c == 0#64 then some (.ptr o)
          else if c == 12#64 && o.toNat % 16 == 0 then some (.ptr (o + 12#64))
          else none
      | .val (.int .w64 c), .ptr o =>
          if c == 0#64 then some (.ptr o)
          else if c == 12#64 && o.toNat % 16 == 0 then some (.ptr (o + 12#64))
          else none
      | .val (.int .w64 x), .val (.int .w64 y) =>
          if x == 0#64 then some (.val (.int .w64 y))
          else if y == 0#64 then some (.val (.int .w64 x))
          else some (.val (.int .w64 (x ||| y)))
      | _, _ => none
  | .bin .or .w32, [a, b] => match evEnvGet env a, evEnvGet env b with
      | .val (.int .w32 x), .val (.int .w32 y) => some (.val (.int .w32 (x ||| y)))
      | _, _ => none
  | .zext .w32 .w64, [a] => match evEnvGet env a with
      | .val (.int .w32 x) => some (.val (.int .w64 (x.zeroExtend 64)))
      | _ => none
  | p, args => if isAddrIndepPure p then
      (evExtractVals env args).map fun vs => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vs)
    else none

private theorem bv64_or_12_aligned {base o : BitVec 64}
    (hAlign : base.toNat % 16 = 0) (ho : o.toNat % 16 = 0) :
    (base + o) ||| 12#64 = base + (o + 12#64) := by
  have hMod : (base + o).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]; omega
  rw [FromSeedSerBase.orr_0xc_eq_add hMod, BitVec.add_assoc]

private theorem evalEvPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {base : BitVec 64} (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    {p : CorePureOp} {env : List EvVal} {args : List VarId} {v : EvVal}
    (h : evalEvPure p env args = some v) :
    evalCorePureOp symAddr ab tls p (envGetList (env.map (EvVal.eval base)) args) = v.eval base := by
  unfold evalEvPure at h
  split at h
  · cases h; simp [evalCorePureOp, EvVal.eval, hAb0]
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h
    · rename_i o c h1 h2
      simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
        Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte, BitVec.add_assoc]
    · rename_i c o h1 h2
      simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
        Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
      congr 1; bv_solve
    · rename_i x y h1 h2
      simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
        Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
  · split at h <;> cases h
    · rename_i o c h1 h2
      simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
        Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
      congr 1; bv_solve
    · rename_i x y h1 h2
      simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
        Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
  · split at h
    · rename_i o c h1 h2
      simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
        Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
      split at h
      · rename_i hc; cases h; have hc' : c = 0#64 := eq_of_beq hc; subst hc'; simp only [BitVec.or_zero]
      · split at h
        · rename_i hcond; cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, ho⟩; exact congrArg (Val.int .w64) (bv64_or_12_aligned hAlign ho)
        · cases h
    · rename_i c o h1 h2
      simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
        Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
      split at h
      · rename_i hc; cases h; have hc' : c = 0#64 := eq_of_beq hc; subst hc'; simp only [BitVec.zero_or]
      · split at h
        · rename_i hcond; cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, ho⟩; rw [BitVec.or_comm]; exact congrArg (Val.int .w64) (bv64_or_12_aligned hAlign ho)
        · cases h
    · rename_i x y h1 h2
      simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
        Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
      split at h
      · rename_i hx; cases h; have hx' : x = 0#64 := eq_of_beq hx; subst hx'; simp only [BitVec.zero_or]
      · split at h
        · rename_i hy; cases h; have hy' : y = 0#64 := eq_of_beq hy; subst hy'; simp only [BitVec.or_zero]
        · cases h; rfl
    · cases h
  · split at h <;> cases h
    rename_i x y h1 h2
    simp only [envGetList, List.map, ← evEnvGet_eval, h1, h2, EvVal.eval, evalCorePureOp, evalBinOp,
      Val.asInt, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
  · split at h <;> cases h
    rename_i x h1
    simp only [envGetList, List.map, ← evEnvGet_eval, h1, EvVal.eval, evalCorePureOp,
      Val.asInt, argAt, List.getD, List.getElem?_cons_zero, Option.getD, ↓reduceDIte]
  · split at h
    · rename_i hp; simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨vs, hEx, rfl⟩
      rw [evExtractVals_sound base env hEx]; exact evalCorePureOp_of_addrIndep symAddr ab tls hp vs
    · cases h

private inductive MemEv where
  | load (w : MemW) (addr val : EvVal)
  | store (w : MemW) (addr val : EvVal)

private def stepEvOps : List Op → List EvVal → List EvVal → Option (List EvVal × List MemEv)
  | [], env, [] => some (env, [])
  | [], _, _ :: _ => none
  | op :: rest, env, loads =>
      match op with
      | .load w a => match loads with
          | v :: loads' => strictEvVal (evEnvGet env a) fun a' =>
              match stepEvOps rest (v :: env) loads' with
              | none => none
              | some (e1, evs) => some (e1, .load w a' v :: evs)
          | [] => none
      | .store w a v => strictEvVal (evEnvGet env a) fun a' => strictEvVal (evEnvGet env v) fun v' =>
          match stepEvOps rest env loads with
          | none => none
          | some (e1, evs) => some (e1, .store w a' v' :: evs)
      | .pure p args => match evalEvPure p env args with
          | none => none
          | some v' => strictEvVal v' fun v'' => stepEvOps rest (v'' :: env) loads
      | .isaRaw id args => match evExtractVals env args with
          | none => none
          | some vs => match evalMlKemRaw id vs with
              | some [out] => stepEvOps rest (.val out :: env) loads
              | _ => none
      | _ => none

private inductive ExecMemEvs (base : BitVec 64) : BufMem → List MemEv → BufMem → Prop
  | nil {m} : ExecMemEvs base m [] m
  | load {m m' : BufMem} {i : Nat} {c : BufCell} {w : MemW} {a v : EvVal} {rest : List MemEv} :
      m[i]? = some c → c.read (a.eval base).as64 w = some (v.eval base) →
      ExecMemEvs base m rest m' → ExecMemEvs base m (.load w a v :: rest) m'
  | store {m m' : BufMem} {i : Nat} {c : BufCell} {cs' : List BufCell} {w : MemW} {a v : EvVal} {rest : List MemEv} :
      m[i]? = some c → c.write (a.eval base).as64 w (v.eval base) = some cs' →
      ExecMemEvs base (BufMem.replaceAt m i cs') rest m' → ExecMemEvs base m (.store w a v :: rest) m'

private theorem bufFuncMReaches_of_stepEvOps {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls base : BitVec 64} (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0) :
    ∀ {ops : List Op} {rest : List PromotedOp} {env env' loads : List EvVal} {evs : List MemEv}
      {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m m' : BufMem},
      stepEvOps ops env loads = some (env', evs) →
      ExecMemEvs base m evs m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (env'.map (EvVal.eval base)) regs k) Q arm64BufRawSem →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map PromotedOp.orig ++ rest) (env.map (EvVal.eval base)) regs k) Q arm64BufRawSem
  | [], _, _, _, [], _, _, _, _, m, m', hStep, hEx, hCont => by cases hStep; cases hEx; exact hCont
  | [], _, _, _, _ :: _, _, _, _, _, _, _, hStep, _, _ => by cases hStep
  | op :: ops, rest, env, env', loads, evs, regs, k, Q, m, m', hStep, hEx, hCont => by
      simp only [List.map_cons, List.cons_append]
      cases op with
      | load w a =>
          dsimp only [stepEvOps] at hStep
          cases loads with
          | nil => cases hStep
          | cons v loads' =>
              dsimp only at hStep; rw [strictEvVal_id] at hStep
              cases hRest : stepEvOps ops (v :: env) loads' with
              | none => rw [hRest] at hStep; cases hStep
              | some p =>
                  rcases p with ⟨e1, evs1⟩; rw [hRest] at hStep; cases hStep
                  cases hEx with
                  | load hCell hRead hEx1 =>
                      rw [evEnvGet_eval] at hRead
                      exact .load_at (v := v.eval base) hCell hRead
                        (bufFuncMReaches_of_stepEvOps hAb0 hAlign hRest hEx1 hCont)
      | store w a v =>
          dsimp only [stepEvOps] at hStep; rw [strictEvVal_id, strictEvVal_id] at hStep
          cases hRest : stepEvOps ops env loads with
          | none => rw [hRest] at hStep; cases hStep
          | some p =>
              rcases p with ⟨e1, evs1⟩; rw [hRest] at hStep; cases hStep
              cases hEx with
              | store hCell hWr hEx1 =>
                  rw [evEnvGet_eval, evEnvGet_eval] at hWr
                  exact .store_at (cs' := _) hCell hWr
                    (bufFuncMReaches_of_stepEvOps hAb0 hAlign hRest hEx1 hCont)
      | pure p args =>
          dsimp only [stepEvOps] at hStep
          cases hv : evalEvPure p env args with
          | none => rw [hv] at hStep; cases hStep
          | some v' =>
              rw [hv] at hStep; dsimp only at hStep; rw [strictEvVal_id] at hStep
              dsimp only [evalPromotedOps]; rw [evalEvPure_sound hAb0 hAlign hv]
              exact bufFuncMReaches_of_stepEvOps hAb0 hAlign hStep hEx hCont
      | isaRaw id args =>
          dsimp only [stepEvOps] at hStep
          cases hExv : evExtractVals env args with
          | none => rw [hExv] at hStep; cases hStep
          | some vs =>
              rw [hExv] at hStep; dsimp only at hStep
              cases hRaw : evalMlKemRaw id vs with
              | none => rw [hRaw] at hStep; cases hStep
              | some outs =>
                  rw [hRaw] at hStep
                  cases outs with
                  | nil => cases hStep
                  | cons out restO =>
                      cases restO with
                      | cons _ _ => cases hStep
                      | nil =>
                          dsimp only [evalPromotedOps]
                          rw [evExtractVals_sound base env hExv]
                          rcases evalMlKemRaw_sound id vs [out] hRaw with ⟨eff, timing, retTys, hTab, hDet⟩
                          refine .isaRaw (eff := eff) (timing := timing) (retTys := retTys) hTab fun outs' hRel _ => ?_
                          rcases hRel with ⟨c, hR⟩; have hEq := hDet c _ hR; subst hEq
                          exact bufFuncMReaches_of_stepEvOps hAb0 hAlign hStep hEx hCont
      | _ => cases hStep

private theorem arm64WpFuncM_of_stepEvOps {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {rest : List PromotedOp} {env env' loads : List EvVal} {evs : List MemEv}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {m m' : BufMem} {F : SepProp}
    (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hStep : stepEvOps ops env loads = some (env', evs)) (hEx : ExecMemEvs base m evs m')
    (hCont : (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (env'.map (EvVal.eval base)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (env.map (EvVal.eval base)) regs k) := by
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail]
  have hReach : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ []) (env.map (EvVal.eval base)) regs (fun e r => .ret (e, r)))
      (fun p m1 => p = (env'.map (EvVal.eval base), regs) ∧ m1 = m') arm64BufRawSem :=
    bufFuncMReaches_of_stepEvOps hAb0 hAlign hStep hEx (.ret ⟨rfl, rfl⟩)
  rw [List.append_nil] at hReach
  exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun p m1 ⟨hp, hm1⟩ => by subst hp; subst hm1; exact hCont

private theorem arm64WpFuncM_of_stepEvOps_pure {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {rest : List PromotedOp} {env env' : List EvVal}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {P : SepProp}
    (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hStep : stepEvOps ops env [] = some (env', []))
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (env'.map (EvVal.eval base)) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (env.map (EvVal.eval base)) regs k) := by
  have h := arm64WpFuncM_of_stepEvOps (m := []) (m' := []) (F := P) hAb0 hAlign hStep .nil
    (by rw [interpBufMem_arm64_nil, AtomSep.emp_sepConj]; exact hCont)
  rwa [interpBufMem_arm64_nil, AtomSep.emp_sepConj] at h

private def stepEvEnv (ops : List Op) (env loads : List EvVal) : List EvVal :=
  match stepEvOps ops env loads with | some (e', _) => e' | none => []

private theorem arm64WpFuncM_of_stepEv {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {rest : List PromotedOp} {env loads : List EvVal} {evs : List MemEv}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {m m' : BufMem} {F : SepProp}
    (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hEvs : (stepEvOps ops env loads).map Prod.snd = some evs) (hEx : ExecMemEvs base m evs m')
    (hCont : (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest ((stepEvEnv ops env loads).map (EvVal.eval base)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (env.map (EvVal.eval base)) regs k) := by
  cases hSt : stepEvOps ops env loads with
  | none => rw [hSt] at hEvs; cases hEvs
  | some p =>
      rcases p with ⟨e', evs'⟩; rw [hSt] at hEvs; cases hEvs
      have hEnv : stepEvEnv ops env loads = e' := by simp [stepEvEnv, hSt]
      rw [hEnv] at hCont
      exact arm64WpFuncM_of_stepEvOps hAb0 hAlign hSt hEx hCont

private def checkRangeStore128Evs (lo hi : Nat) : List MemEv → Bool
  | [] => true
  | .store .w128 (.ptr off) (.val (.v128 _)) :: rest =>
      decide (lo ≤ off.toNat ∧ off.toNat + 16 ≤ hi) && checkRangeStore128Evs lo hi rest
  | _ => false

private theorem val_decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v := by
  have h := Val.decodeLE_encodeLE (w := .w64) (v := .int .w64 v) rfl
  simpa only [Val.encodeLE, Val.as64] using h

private theorem bufCell_read_init_w64 (base : BitVec 64) {dq : Dfrac} (bs : List (BitVec 8))
    (off : Nat) (x : BitVec 64) (hOff : off + 8 ≤ bs.length) (hB : bs.length ≤ 2 ^ 64)
    (hSlice : (bs.drop off).take 8 = leBytes64 x) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w64 = some (.int .w64 x) := by
  rw [BufCell.read_init_at base dq bs off .w64 hB (by change off + 8 ≤ bs.length; exact hOff)]
  change some (Val.decodeLE .w64 ((bs.drop off).take 8)) = some (.int .w64 x)
  rw [hSlice, val_decodeLE_w64_leBytes64]

private theorem bufCell_read_init_w128 (base : BitVec 64) {dq : Dfrac} (bs : List (BitVec 8))
    (off : Nat) (x : BitVec 128) (hOff : off + 16 ≤ bs.length) (hB : bs.length ≤ 2 ^ 64)
    (hSlice : (bs.drop off).take 16 = leBytes128 x) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w128 = some (.v128 x) := by
  rw [BufCell.read_init_at base dq bs off .w128 hB (by change off + 16 ≤ bs.length; exact hOff)]
  change some (Val.decodeLE .w128 ((bs.drop off).take 16)) = some (.v128 x)
  rw [hSlice, val_decodeLE_w128_leBytes128]

private theorem bufCell_write_init_w (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (w : MemW) (v : Val) (hOff : off + w.bytes ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) w v =
      some [.init base .full (updateBytes bs off (Val.encodeLE w v))] :=
  BufCell.write_init_at base bs off w v hB hOff

private theorem execMemEvs_rangeStore128 {base : BitVec 64} {rest : BufMem} {lo hi : Nat}
    (hHi : hi ≤ 29968) :
    ∀ {evs : List MemEv}, checkRangeStore128Evs lo hi evs = true →
      ∀ stack : List (BitVec 8), stack.length = 29968 →
      ∃ stack' : List (BitVec 8), stack'.length = 29968 ∧
        (∀ o n, o + n ≤ lo ∨ hi ≤ o → (stack'.drop o).take n = (stack.drop o).take n) ∧
        ExecMemEvs base (.init base .full stack :: rest) evs (.init base .full stack' :: rest)
  | [], _, stack, hLen => ⟨stack, hLen, fun _ _ _ => rfl, .nil⟩
  | ev :: evs, hCheck, stack, hLen => by
      cases ev with
      | load _ _ _ => cases hCheck
      | store w a v =>
          cases w <;> try cases hCheck
          cases a <;> try cases hCheck
          cases v with
          | ptr _ => cases hCheck
          | val vv =>
              cases vv <;> try cases hCheck
              rename_i off x
              simp only [checkRangeStore128Evs, Bool.and_eq_true, decide_eq_true_eq] at hCheck
              rcases hCheck with ⟨⟨hLo, hUp⟩, hRest⟩
              have hWr : (BufCell.init base .full stack).write (base + off) .w128 (.v128 x) =
                  some [.init base .full (updateBytes stack off.toNat (leBytes128 x))] := by
                have ho : BitVec.ofNat 64 off.toNat = off := by simp [BitVec.ofNat_toNat]
                simpa [ho, Val.encodeLE, Val.as128] using
                  bufCell_write_init_w base stack off.toNat .w128 (.v128 x) (by rw [hLen]; change off.toNat + 16 ≤ 29968; omega) (by rw [hLen]; decide)
              have h16 : (leBytes128 x).length = 16 := by simp [leBytes128]
              have hL1 : (updateBytes stack off.toNat (leBytes128 x)).length = 29968 :=
                (updateBytes_length _ _ _ (by rw [h16, hLen]; omega)).trans hLen
              obtain ⟨stack', hL', hPres', hEx'⟩ := execMemEvs_rangeStore128 hHi hRest _ hL1
              refine ⟨stack', hL', fun o n hd => (hPres' o n hd).trans ?_, .store (i := 0) rfl hWr hEx'⟩
              exact drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [h16, hLen]; omega)
                (by rw [h16]; omega)

private theorem arm64WpPromotedBlock_of_bufReaches_kept {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp} {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hReach : BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop b vs rs m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost nb nvs nrs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post vals)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost b vs rs :=
  arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp (bufReaches_keptAllocaPlan hReach) hJump hRet

private theorem arm64WpPromotedBlock_step_blk_kept {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {bid : BlockId} {blk : V4Block} {args : List Val} {regs : RegEnv} {P : SepProp}
    (hBlk : mlkemV5GenKp_l1.blocks[bid]? = some blk)
    (hBody : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) args.reverse regs (fun e r => evalPromotedTerm blk.term e r))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost bid args regs := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_genKp)
  have hStepEq : evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) envCtx.symAddr ab cfg.tlsBase bid args regs =
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) args.reverse regs (fun e r => evalPromotedTerm blk.term e r) := by
    have hEq0 : evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) envCtx.symAddr ab cfg.tlsBase bid args regs =
        evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase bid args regs := by
      simp only [evalPromotedBlockStep, ← MlKemV5BufSim.promoteFn_keptAllocaPlan_blocks]
    rw [hEq0, evalPromotedBlockStep_of_eq _ _ _ _ _ bid hBlk, promoteBlock_empty_ops]
  rw [hStepEq]; exact hBody

private theorem planKeptRes_genKp {ab : AllocaId → BitVec 64} {base : BitVec 64} {stack : List (BitVec 8)} {P : SepProp}
    (hAb0 : ab 0 = base) (hLen : stack.length = 29968) :
    (ptsTo base .full stack ∗ P) ⊢ |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ P) := by
  have hPlan : planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab = ptsToUninit base 29968 := by
    have hAl : mlkemV5GenKp_l1.allocas = [{ size := 29968, align := 16 }] := rfl
    have hPart : allSlotPartitions [{ size := 29968, align := 16 }] (keptAllocaPlan 29968) =
        [(0, [SlotPiece.kept 0 0 29968])] := rfl
    simp only [planKeptRes, hAl, hPart, List.foldr, slotKeptRes, hAb0, BitVec.add_zero]
    change (ptsToUninit base 29968 ∗ emp) ∗ emp = ptsToUninit base 29968
    rw [AtomSep.sepConj_emp, AtomSep.sepConj_emp]
  rw [hPlan]
  exact Entails.trans (AtomSep.sepConj_mono_left P (by rw [← hLen]; exact AtomSep.IPM.ptsTo_to_uninit (L := arm64V4Arch.logic) base stack))
    (AtomSep.bupd_frame_r _ _)

private theorem keypair_bytes_eq (seed : List.Vector (BitVec 8) 64)
    {aMat : Fin 3 → Fin 3 → Poly16} {sHat eHat : Fin 3 → Poly16}
    (haMat : MatRepresents aMat (sampleMatrixWith sampleNtt 3 ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) true))
    (hsHat : Vec3Represents 1664 sHat ((sampleVecCbd2 3 (((sha3_512List (seed.toList.take 32 ++ [3#8])).drop 32).take 32) 0).map polyNtt))
    (heHat : Vec3Represents 1664 eHat ((sampleVecCbd2 3 (((sha3_512List (seed.toList.take 32 ++ [3#8])).drop 32).take 32) 3).map polyNtt)) :
    let g := sha3_512List (seed.toList.take 32 ++ [3#8])
    let rho := g.take 32
    let sigma := (g.drop 32).take 32
    let aMatF := sampleMatrixWith sampleNtt 3 rho true
    let sHatF := (sampleVecCbd2 3 sigma 0).map polyNtt
    let eHatF := (sampleVecCbd2 3 sigma 3).map polyNtt
    let tHat16 : Fin 3 → Poly16 := fun r =>
      FromSeedMulBase.neonToStdAddBarrett16
        (FromSeedMulBase.neonDot3Poly16 (aMat r 0) (aMat r 1) (aMat r 2) (sHat 0) (sHat 1) (sHat 2)) (eHat r)
    let tHatF : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
      polyAdd (vecDotNtt 3 (aMatF.getD i #[]) sHatF) (eHatF.getD i zeroPoly)
    (∀ r : Fin 3, PolyBounded16 1664 (tHat16 r) ∧ PolyRepresents (tHat16 r) (tHatF.getD r.1 zeroPoly) ∧
      ∀ idx < 256, (tHatF.getD r.1 zeroPoly).getD idx 0 < mlkemQ) ∧
    (∀ c : Fin 3, ∀ idx < 256, (sHatF.getD c.1 zeroPoly).getD idx 0 < mlkemQ) ∧
    (byteEncode 12 (sHatF.getD 0 zeroPoly) ++ byteEncode 12 (sHatF.getD 1 zeroPoly) ++ byteEncode 12 (sHatF.getD 2 zeroPoly) ++
     (byteEncode 12 (tHatF.getD 0 zeroPoly) ++ byteEncode 12 (tHatF.getD 1 zeroPoly) ++ byteEncode 12 (tHatF.getD 2 zeroPoly)) ++
     rho ++ sha3_256List ((byteEncode 12 (tHatF.getD 0 zeroPoly) ++ byteEncode 12 (tHatF.getD 1 zeroPoly) ++ byteEncode 12 (tHatF.getD 2 zeroPoly)) ++ rho) ++
     (seed.toList.drop 32).take 32 = (mlkem768Incremental.keyPair seed).toList) := by
  intro g rho sigma aMatF sHatF eHatF tHat16 tHatF
  have htGet : ∀ r : Fin 3, tHatF.getD r.1 zeroPoly =
      polyAdd (vecDotNtt 3 (aMatF.getD r.1 #[]) sHatF) (eHatF.getD r.1 zeroPoly) := fun r => by
    simp [tHatF, Array.getD, r.2]
  refine ⟨fun r => ?_, fun c idx hidx => FromSeedSerBase.sampleVecCbd2_polyNtt_lt sigma 0 c.1 c.2 idx hidx, ?_⟩
  · rw [htGet r]
    have hRow := FromSeedMulBase.neonThatRow_spec
      (polyBounded16_mono (by decide) (haMat r 0).1) (polyBounded16_mono (by decide) (haMat r 1).1) (polyBounded16_mono (by decide) (haMat r 2).1)
      (polyBounded16_mono (by decide) (hsHat 0).1) (polyBounded16_mono (by decide) (hsHat 1).1) (polyBounded16_mono (by decide) (hsHat 2).1)
      (heHat r).1 (haMat r 0).2 (haMat r 1).2 (haMat r 2).2 (hsHat 0).2 (hsHat 1).2 (hsHat 2).2 (heHat r).2
    exact ⟨hRow.1, hRow.2, fun idx hidx => FromSeedSerBase.polyAdd_getD_lt_mlkemQ _ _ hidx⟩
  · rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.mlkem768Incremental_keyPair_toList]
    unfold mlkem768KeyPairWith
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc]
    rfl

private def lo128 (bs : List (BitVec 8)) : BitVec 128 := AsmCore.word128OfBytesLE bs 0
private def hi128 (bs : List (BitVec 8)) : BitVec 128 := AsmCore.word128OfBytesLE bs 16

private theorem interpBufMem_init1 (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init a dq bs] = ptsTo a dq bs := by
  change ptsTo a dq bs ∗ emp = ptsTo a dq bs; exact AtomSep.sepConj_emp _

private theorem interpBufMem_init2 (a1 : BitVec 64) (dq1 : Dfrac) (bs1 : List (BitVec 8))
    (a2 : BitVec 64) (dq2 : Dfrac) (bs2 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init a1 dq1 bs1, .init a2 dq2 bs2] = ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2 := by
  change ptsTo a1 dq1 bs1 ∗ (ptsTo a2 dq2 bs2 ∗ emp) = ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2
  rw [AtomSep.sepConj_emp]

private theorem leBytes128_lo_hi {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (lo128 bs) = bs.take 16 ∧ leBytes128 (hi128 bs) = (bs.drop 16).take 16 ∧
    leBytes128 (lo128 bs) ++ leBytes128 (hi128 bs) = bs := by
  have h1 : leBytes128 (lo128 bs) = bs.take 16 := by
    have h0 : leBytes128 (AsmCore.word128OfBytesLE bs 0) = (bs.drop 0).take 16 :=
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
    simpa only [lo128, List.drop_zero] using h0
  have h2 : leBytes128 (hi128 bs) = (bs.drop 16).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by rw [List.length_drop, h]),
      List.take_append_drop]

private theorem drop_take_memcpy_disjoint {s : List (BitVec 8)} {d src n o m : Nat}
    (hL : s.length = 29968) (hd : d + n ≤ 29968) (hs : src + n ≤ 29968) (hDisj : o + m ≤ d ∨ d + n ≤ o) :
    ((updateBytes s d ((s.drop src).take n)).drop o).take m = (s.drop o).take m := by
  have hpn : ((s.drop src).take n).length = n := by rw [List.length_take, List.length_drop, hL]; omega
  exact drop_take_updateBytes_disjoint _ _ _ _ _ (by omega) (by omega)

private theorem updateBytes_pair16 (bs : List (BitVec 8)) (off : Nat) (x : List (BitVec 8))
    (hL : bs.length = 29968) (hx : x.length = 32) (hOff : off + 32 ≤ 29968) :
    updateBytes (updateBytes bs off (leBytes128 (lo128 x))) (off + 16) (leBytes128 (hi128 x)) =
      updateBytes bs off x := by
  obtain ⟨hlo, _, hcat⟩ := leBytes128_lo_hi hx
  have h16 : (leBytes128 (lo128 x)).length = 16 := by rw [hlo, List.length_take, hx]; decide
  have h := updateBytes_adjacent bs (leBytes128 (lo128 x)) (leBytes128 (hi128 x)) off (by rw [hcat, hx, hL]; exact hOff)
  rwa [h16, hcat] at h

private theorem updateBytes_pair8 (bs : List (BitVec 8)) (off : Nat) (a b : List (BitVec 8))
    (ha : a.length = 8) (hb : b.length = 8) (hOff : off + 16 ≤ bs.length) :
    updateBytes (updateBytes bs off a) (off + 8) b = updateBytes bs off (a ++ b) := by
  have h := updateBytes_adjacent bs a b off (by rw [List.length_append, ha, hb]; exact hOff)
  rwa [ha] at h

private theorem updateBytes_pair16_raw (bs : List (BitVec 8)) (off : Nat) (a b : List (BitVec 8))
    (ha : a.length = 16) (hb : b.length = 16) (hOff : off + 32 ≤ bs.length) :
    updateBytes (updateBytes bs off a) (off + 16) b = updateBytes bs off (a ++ b) := by
  have h := updateBytes_adjacent bs a b off (by rw [List.length_append, ha, hb]; exact hOff)
  rwa [ha] at h

private theorem drop_take_subslice {bs slice : List (BitVec 8)} {off sub len n : Nat}
    (h : (bs.drop off).take len = slice) (hSub : sub + n ≤ len) :
    (bs.drop (off + sub)).take n = (slice.drop sub).take n := by
  rw [← h, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

private theorem drop_take_concat {bs a b : List (BitVec 8)} {off m n : Nat}
    (h1 : (bs.drop off).take m = a) (h2 : (bs.drop (off + m)).take n = b) :
    (bs.drop off).take (m + n) = a ++ b := by
  rw [← h1, ← h2, List.take_add, List.drop_drop]

private theorem map_orig_split {ops : List Op} {i : Nat} {op : Op} (h : ops[i]? = some op) :
    ops.map PromotedOp.orig = (ops.take i).map .orig ++ PromotedOp.orig op :: (ops.drop (i + 1)).map .orig := by
  have hlt : i < ops.length := (List.getElem?_eq_some_iff.mp h).1
  have heq : ops[i] = op := by rw [List.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
  conv_lhs => rw [← List.take_append_drop i ops, List.drop_eq_getElem_cons hlt, heq]
  simp only [List.map_append, List.map_cons]

private def checkPureCall (ops : List Op) (i sym cc : Nat) (env : List EvVal) :
    Option (List EvVal × List EvVal) :=
  match ops[i]? with
  | some (.call s c cargs) =>
      if s == sym && c == cc then
        match stepEvOps (ops.take i) env [] with
        | some (env', []) => some (env', cargs.map (evEnvGet env'))
        | _ => none
      else none
  | _ => none

private theorem checkPureCall_elim {ops : List Op} {i sym cc : Nat} {env env' args' : List EvVal}
    (h : checkPureCall ops i sym cc env = some (env', args')) :
    ∃ cargs, ops[i]? = some (.call sym cc cargs) ∧ stepEvOps (ops.take i) env [] = some (env', []) ∧
      cargs.map (evEnvGet env') = args' := by
  unfold checkPureCall at h
  cases hAt : ops[i]? with
  | none => rw [hAt] at h; cases h
  | some op =>
      cases op with
      | call s c cargs =>
          rw [hAt] at h; dsimp only at h
          split at h
          · rename_i hsc; simp only [Bool.and_eq_true, beq_iff_eq] at hsc; rcases hsc with ⟨rfl, rfl⟩
            cases hSt : stepEvOps (ops.take i) env [] with
            | none => rw [hSt] at h; cases h
            | some p =>
                rcases p with ⟨e1, evs⟩; rw [hSt] at h; cases evs with
                | nil => dsimp only at h; cases h; exact ⟨cargs, rfl, rfl, rfl⟩
                | cons _ _ => cases h
          · cases h
      | _ => rw [hAt] at h; cases h

private def checkEvCall (ops : List Op) (i sym cc : Nat) (env loads : List EvVal) :
    Option (List EvVal × List MemEv × List EvVal) :=
  match ops[i]? with
  | some (.call s c cargs) =>
      if s == sym && c == cc then
        match stepEvOps (ops.take i) env loads with
        | some (env', evs) => some (env', evs, cargs.map (evEnvGet env'))
        | none => none
      else none
  | _ => none

private theorem checkEvCall_elim {ops : List Op} {i sym cc : Nat}
    {env env' loads args' : List EvVal} {evs : List MemEv}
    (h : checkEvCall ops i sym cc env loads = some (env', evs, args')) :
    ∃ cargs, ops[i]? = some (.call sym cc cargs) ∧ stepEvOps (ops.take i) env loads = some (env', evs) ∧
      cargs.map (evEnvGet env') = args' := by
  unfold checkEvCall at h
  cases hAt : ops[i]? with
  | none => rw [hAt] at h; cases h
  | some op =>
      cases op with
      | call s c cargs =>
          rw [hAt] at h; dsimp only at h
          split at h
          · rename_i hsc; simp only [Bool.and_eq_true, beq_iff_eq] at hsc; rcases hsc with ⟨rfl, rfl⟩
            cases hSt : stepEvOps (ops.take i) env loads with
            | none => rw [hSt] at h; cases h
            | some p =>
                rcases p with ⟨e1, evs1⟩; rw [hSt] at h; dsimp only at h; cases h
                exact ⟨cargs, rfl, rfl, rfl⟩
          · cases h
      | _ => rw [hAt] at h; cases h

private theorem step_ev_call_3 {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {i sym cc : Nat}
    {env env' loads : List EvVal} {evs : List MemEv} {a0 a1 a2 : EvVal}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {m m' : BufMem} {F : SepProp}
    (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hCheck : checkEvCall ops i sym cc env loads = some (env', evs, [a0, a1, a2]))
    (hEx : ExecMemEvs base m evs m')
    (hCont : (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call sym cc [a0.eval base, a1.eval base, a2.eval base] fun rets =>
          evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((ops.drop (i + 1)).map .orig)
            (rets.reverse ++ env'.map (EvVal.eval base)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) (env.map (EvVal.eval base)) regs k) := by
  obtain ⟨cargs, hAt, hStep, hArgs⟩ := checkEvCall_elim hCheck
  rw [map_orig_split hAt]
  refine arm64WpFuncM_of_stepEvOps hAb0 hAlign hStep hEx ?_
  dsimp only [evalPromotedOps]
  rw [← evEnvGetList_eval, hArgs]
  exact hCont

private theorem step_pure_memcpy_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {i dstOff srcOff n : Nat}
    {env env' : List EvVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {stack : List (BitVec 8)} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hLen : stack.length = 29968)
    (hCheck : checkPureCall ops i 1 1 env =
      some (env', [.ptr (BitVec.ofNat 64 dstOff), .ptr (BitVec.ofNat 64 srcOff), .val (.int .w64 (BitVec.ofNat 64 n))]))
    (hDst : dstOff + n ≤ 29968) (hSrc : srcOff + n ≤ 29968) (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hCont : (ptsTo base .full (updateBytes stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((ops.drop (i + 1)).map .orig)
          ((.ptr (BitVec.ofNat 64 dstOff) :: env').map (EvVal.eval base)) regs k)) :
    (ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) (env.map (EvVal.eval base)) regs k) := by
  obtain ⟨cargs, hAt, hStep, hArgs⟩ := checkPureCall_elim hCheck
  rw [map_orig_split hAt]
  refine arm64WpFuncM_of_stepEvOps_pure hAb0 hAlign hStep ?_
  dsimp only [evalPromotedOps]
  rw [← evEnvGetList_eval, hArgs]
  dsimp only [List.map, EvVal.eval]
  exact arm64WpFuncM_call_memcpy_stack hCalls (by rw [hLen]; exact hBase) (by rw [hLen]; decide)
    (by rw [hLen]; exact hDst) (by rw [hLen]; exact hSrc) hDisj hCont

private theorem step_pure_memset_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {i dstOff n : Nat}
    {env env' : List EvVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {stack : List (BitVec 8)} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hLen : stack.length = 29968)
    (hCheck : checkPureCall ops i 0 1 env =
      some (env', [.ptr (BitVec.ofNat 64 dstOff), .val (.int .w64 0#64), .val (.int .w64 (BitVec.ofNat 64 n))]))
    (hDst : dstOff + n ≤ 29968)
    (hCont : (ptsTo base .full (updateBytes stack dstOff (List.replicate n 0#8)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((ops.drop (i + 1)).map .orig)
          ((.ptr (BitVec.ofNat 64 dstOff) :: env').map (EvVal.eval base)) regs k)) :
    (ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) (env.map (EvVal.eval base)) regs k) := by
  obtain ⟨cargs, hAt, hStep, hArgs⟩ := checkPureCall_elim hCheck
  rw [map_orig_split hAt]
  refine arm64WpFuncM_of_stepEvOps_pure hAb0 hAlign hStep ?_
  dsimp only [evalPromotedOps]
  rw [← evEnvGetList_eval, hArgs]
  dsimp only [List.map, EvVal.eval]
  exact arm64WpFuncM_call_memset_stack hCalls (by rw [hLen]; exact hBase) (by rw [hLen]; decide)
    (by rw [hLen]; exact hDst) hCont

private theorem step_pure_memcpy_uninit {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {outDst base : BitVec 64} {ops : List Op} {i srcOff n : Nat}
    {env env' : List EvVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {stack : List (BitVec 8)} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hOut : outDst.toNat + n ≤ 2 ^ 64) (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hLen : stack.length = 29968)
    (hCheck : checkPureCall ops i 1 1 env =
      some (env', [.val (.int .w64 outDst), .ptr (BitVec.ofNat 64 srcOff), .val (.int .w64 (BitVec.ofNat 64 n))]))
    (hSrc : srcOff + n ≤ 29968)
    (hCont : (ptsTo outDst .full ((stack.drop srcOff).take n) ∗ ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((ops.drop (i + 1)).map .orig)
          ((.val (.int .w64 outDst) :: env').map (EvVal.eval base)) regs k)) :
    (ptsToUninit outDst n ∗ ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) (env.map (EvVal.eval base)) regs k) := by
  obtain ⟨cargs, hAt, hStep, hArgs⟩ := checkPureCall_elim hCheck
  rw [map_orig_split hAt]
  refine arm64WpFuncM_of_stepEvOps_pure hAb0 hAlign hStep ?_
  dsimp only [evalPromotedOps]
  rw [← evEnvGetList_eval, hArgs]
  dsimp only [List.map, EvVal.eval]
  exact arm64WpFuncM_call_memcpy_uninit hCalls hOut (by rw [hLen]; exact hBase) (by rw [hLen]; decide)
    (by rw [hLen]; exact hSrc) hCont

private theorem step_pure_br {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {env env' : List EvVal} {regs : RegEnv}
    {tgt : BlockId} {targs : List VarId} {outArgs : List EvVal} {P : SepProp}
    (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hStep : stepEvOps ops env [] = some (env', []))
    (hOut : targs.map (evEnvGet env') = outArgs)
    (hNext : P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost
      tgt (outArgs.map (EvVal.eval base)) regs) :
    P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) (env.map (EvVal.eval base)) regs
        (fun e r => evalPromotedTerm (.br tgt targs) e r)) := by
  rw [show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepEvOps_pure hAb0 hAlign hStep ?_
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret, ← evEnvGetList_eval, hOut]
  exact hNext

private theorem step_zero_br {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {env env' : List EvVal} {evs : List MemEv} {regs : RegEnv}
    {tgt : BlockId} {targs : List VarId} {outArgs : List EvVal} {lo hi : Nat}
    {stack : List (BitVec 8)} {F : SepProp}
    (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0) (hLen : stack.length = 29968) (hHi : hi ≤ 29968)
    (hStep : stepEvOps ops env [] = some (env', evs))
    (hCheck : checkRangeStore128Evs lo hi evs = true)
    (hOut : targs.map (evEnvGet env') = outArgs)
    (hNext : ∀ stack' : List (BitVec 8), stack'.length = 29968 →
      (∀ o n, o + n ≤ lo ∨ hi ≤ o → (stack'.drop o).take n = (stack.drop o).take n) →
      (ptsTo base .full stack' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost
        tgt (outArgs.map (EvVal.eval base)) regs) :
    (ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) (env.map (EvVal.eval base)) regs
        (fun e r => evalPromotedTerm (.br tgt targs) e r)) := by
  obtain ⟨stack', hL', hPres', hEx⟩ := execMemEvs_rangeStore128 (base := base) (rest := []) hHi hCheck stack hLen
  rw [show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine Entails.trans (by change ptsTo base .full stack ∗ F ⊢ (ptsTo base .full stack ∗ emp) ∗ F; rw [AtomSep.sepConj_emp]; exact Entails.refl _)
    (arm64WpFuncM_of_stepEvOps (m := [.init base .full stack]) (m' := [.init base .full stack']) (F := F) hAb0 hAlign hStep hEx ?_)
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret, ← evEnvGetList_eval, hOut]
  refine Entails.trans (by change (ptsTo base .full stack' ∗ emp) ∗ F ⊢ ptsTo base .full stack' ∗ F; rw [AtomSep.sepConj_emp]; exact Entails.refl _)
    (hNext stack' hL' hPres')

private theorem step_ev_prefix_zero_br {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {env loads : List EvVal} {prefixEvs : List MemEv} {regs : RegEnv}
    {tgt : BlockId} {targs : List VarId} {outArgs : List EvVal} {lo hi : Nat}
    {stack stackMid : List (BitVec 8)} {F : SepProp}
    (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hMidLen : stackMid.length = 29968) (hHi : hi ≤ 29968)
    (hPref : (stepEvOps ops env loads).map (fun p => p.2.take prefixEvs.length) = some prefixEvs)
    (hTail : (stepEvOps ops env loads).map (fun p => checkRangeStore128Evs lo hi (p.2.drop prefixEvs.length)) = some true)
    (hOut : (stepEvOps ops env loads).map (fun p => targs.map (evEnvGet p.1)) = some outArgs)
    (hExPref : ∀ tailEvs m', ExecMemEvs base [.init base .full stackMid] tailEvs m' →
      ExecMemEvs base [.init base .full stack] (prefixEvs ++ tailEvs) m')
    (hNext : ∀ stack' : List (BitVec 8), stack'.length = 29968 →
      (∀ o n, o + n ≤ lo ∨ hi ≤ o → (stack'.drop o).take n = (stackMid.drop o).take n) →
      (ptsTo base .full stack' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost
        tgt (outArgs.map (EvVal.eval base)) regs) :
    (ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) (env.map (EvVal.eval base)) regs
        (fun e r => evalPromotedTerm (.br tgt targs) e r)) := by
  cases hSt : stepEvOps ops env loads with
  | none => rw [hSt] at hPref; cases hPref
  | some p =>
      rcases p with ⟨e', evs⟩; rw [hSt] at hPref hTail hOut
      simp only [Option.map_some, Option.some.injEq] at hPref hTail hOut
      obtain ⟨stack', hL', hPres', hExTail⟩ := execMemEvs_rangeStore128 (base := base) (rest := []) hHi hTail stackMid hMidLen
      have hEvSplit : evs = evs.take prefixEvs.length ++ evs.drop prefixEvs.length := (List.take_append_drop _ _).symm
      have hExAll : ExecMemEvs base [.init base .full stack] evs [.init base .full stack'] := by
        rw [hEvSplit, hPref]; exact hExPref _ _ hExTail
      rw [← interpBufMem_init1, show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
      refine arm64WpFuncM_of_stepEvOps (m := [.init base .full stack]) (m' := [.init base .full stack']) (F := F)
        hAb0 hAlign hSt hExAll ?_
      simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret, ← evEnvGetList_eval, hOut, interpBufMem_init1]
      exact hNext stack' hL' hPres'

private theorem step_ev_ret {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base : BitVec 64} {ops : List Op} {env loads : List EvVal} {evs : List MemEv} {regs : RegEnv}
    {rvars : List VarId} {retEvs : List EvVal} {m m' : BufMem} {F : SepProp}
    (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hEvs : (stepEvOps ops env loads).map Prod.snd = some evs)
    (hRet : (stepEvOps ops env loads).map (fun p => rvars.map (evEnvGet p.1)) = some retEvs)
    (hEx : ExecMemEvs base m evs m')
    (hFinish : (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
      |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post (retEvs.map (EvVal.eval base)))) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) (env.map (EvVal.eval base)) regs
        (fun e r => evalPromotedTerm (.ret rvars) e r)) := by
  cases hSt : stepEvOps ops env loads with
  | none => rw [hSt] at hEvs; cases hEvs
  | some p =>
      rcases p with ⟨e', evs'⟩; rw [hSt] at hEvs hRet; cases hEvs; cases hRet
      rw [show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
      refine arm64WpFuncM_of_stepEvOps (m := m) (m' := m') (F := F) hAb0 hAlign hSt hEx ?_
      simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret, ← evEnvGetList_eval]
      exact hFinish

private theorem partB_b219 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base seedPtr outPtr : BitVec 64} {rho : List (BitVec 8)} {tHat sHat : Fin 3 → Poly16}
    {stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hLen0 : stack0.length = 29968) (hRhoLen : rho.length = 32)
    (hRho0 : (stack0.drop 0).take 32 = rho)
    (hSeedP : (stack0.drop 40).take 8 = leBytes64 seedPtr)
    (hOutP : (stack0.drop 48).take 8 = leBytes64 outPtr)
    (hAPtr : (stack0.drop 56).take 8 = leBytes64 (base + 0x0ed0#64))
    (hT : ∀ r : Fin 3, (stack0.drop (0x08d0 + 512 * r.1)).take 512 = poly16VecBytes (tHat r))
    (hS : ∀ c : Fin 3, (stack0.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c))
    (hNext : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop 40).take 8 = leBytes64 seedPtr →
      (stack1.drop 48).take 8 = leBytes64 outPtr →
      (stack1.drop 8400).take 32 = rho →
      (∀ r : Fin 3, (stack1.drop (0x08d0 + 512 * r.1)).take 512 = poly16VecBytes (tHat r)) →
      (∀ c : Fin 3, (stack1.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c)) →
      (ptsTo base .full stack1 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 220
        [.int .w64 0#64, .int .w64 (base + 8400#64), .int .w64 (base + 2256#64), .int .w64 (base + 30032#64),
         .v128 (dup8x16 3329#16), .v128 0#128] regs) :
    (ptsTo base .full stack0 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 219
      [.int .w64 (base + 30032#64)] regs := by
  refine arm64WpPromotedBlock_step_blk_kept (bid := 219) rfl ?_
  rw [show [.int .w64 (base + 30032#64)].reverse = ([.ptr 30032#64] : List EvVal).map (EvVal.eval base) from rfl,
      map_orig_split (i := 25) (op := .call 1 1 [10, 5, 8]) rfl]
  obtain ⟨hRlo, hRhi, hRcat⟩ := leBytes128_lo_hi hRhoLen
  have hEx0 : ExecMemEvs base [.init base .full stack0]
      [.load .w128 (.ptr 0#64) (.val (.v128 (lo128 rho))),
       .load .w128 (.ptr 16#64) (.val (.v128 (hi128 rho))),
       .load .w64 (.ptr 56#64) (.ptr 3792#64),
       .store .w128 (.ptr 8400#64) (.val (.v128 (lo128 rho))),
       .store .w128 (.ptr 8416#64) (.val (.v128 (hi128 rho)))]
      [.init base .full (updateBytes stack0 8400 rho)] := by
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base stack0 0 (lo128 rho) (by rw [hLen0]; decide) (by rw [hLen0]; decide) (by rw [hRlo]; simpa using drop_take_subslice (sub := 0) (n := 16) hRho0 (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base stack0 16 (hi128 rho) (by rw [hLen0]; decide) (by rw [hLen0]; decide) (by rw [hRhi]; exact drop_take_subslice (sub := 16) (n := 16) hRho0 (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w64 base stack0 56 (base + 0x0ed0#64) (by rw [hLen0]; decide) (by rw [hLen0]; decide) hAPtr) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base stack0 8400 .w128 (.v128 (lo128 rho)) (by rw [hLen0]; decide) (by rw [hLen0]; decide)) ?_
    have hL1 : (updateBytes stack0 8400 (leBytes128 (lo128 rho))).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRlo, List.length_take, hRhoLen, hLen0]; decide), hLen0]
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base _ 8416 .w128 (.v128 (hi128 rho)) (by rw [hL1]; decide) (by rw [hL1]; decide)) ?_
    rw [show BufMem.replaceAt _ 0 _ = [.init base .full (updateBytes stack0 8400 rho)] from by
      simp only [BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append]
      exact congrArg (fun bs => [BufCell.init base .full bs]) (updateBytes_pair16 stack0 8400 rho hLen0 hRhoLen (by decide))]
    exact .nil
  rw [← interpBufMem_init1]
  refine arm64WpFuncM_of_stepEv (m := [.init base .full stack0]) (m' := [.init base .full (updateBytes stack0 8400 rho)])
      (F := F) hAb0 hAlign (loads := [.val (.v128 (lo128 rho)), .val (.v128 (hi128 rho)), .ptr 3792#64]) (by rfl) hEx0 ?_
  rw [interpBufMem_init1]; dsimp only [evalPromotedOps]; rw [← evEnvGetList_eval]; dsimp only [List.map, EvVal.eval]
  have hLenA : (updateBytes stack0 8400 rho).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRhoLen, hLen0]; decide), hLen0]
  -- Helper: track invariant across stack-to-stack memcpy/memset outside the 5 preserved regions
  let Inv : List (BitVec 8) → Prop := fun s =>
    s.length = 29968 ∧ (s.drop 40).take 8 = leBytes64 seedPtr ∧ (s.drop 48).take 8 = leBytes64 outPtr ∧
    (s.drop 8400).take 32 = rho ∧ (∀ r : Fin 3, (s.drop (0x08d0 + 512 * r.1)).take 512 = poly16VecBytes (tHat r)) ∧
    (∀ c : Fin 3, (s.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c))
  have hInv0 : Inv (updateBytes stack0 8400 rho) := ⟨hLenA,
    (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hLen0]; decide) (Or.inl (by decide))).trans hSeedP,
    (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hLen0]; decide) (Or.inl (by decide))).trans hOutP,
    by have := drop_take_updateBytes_eq stack0 rho 8400 (by rw [hRhoLen, hLen0]; decide); rwa [hRhoLen] at this,
    fun r => (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hLen0]; decide) (Or.inl (by omega))).trans (hT r),
    fun c => (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hLen0]; decide) (Or.inr (by rw [hRhoLen]; omega))).trans (hS c)⟩
  have hPres : ∀ (s patch : List (BitVec 8)) (d n : Nat), Inv s → patch.length = n → d + n ≤ 29968 →
      (d + n ≤ 40 ∨ 56 ≤ d) → (d + n ≤ 2256 ∨ 3792 ≤ d) → (d + n ≤ 8400 ∨ 8432 ≤ d) → (d + n ≤ 8464 ∨ 10000 ≤ d) →
      Inv (updateBytes s d patch) := fun s patch d n ⟨hL, h40, h48, h84, ht, hs⟩ hpL hd h1 h2 h3 h4 =>
    ⟨by rw [updateBytes_length _ _ _ (by omega), hL],
     (drop_take_updateBytes_disjoint _ _ _ _ _ (by omega) (by omega)).trans h40,
     (drop_take_updateBytes_disjoint _ _ _ _ _ (by omega) (by omega)).trans h48,
     (drop_take_updateBytes_disjoint _ _ _ _ _ (by omega) (by omega)).trans h84,
     fun r => (drop_take_updateBytes_disjoint _ _ _ _ _ (by omega) (by omega)).trans (ht r),
     fun c => (drop_take_updateBytes_disjoint _ _ _ _ _ (by omega) (by omega)).trans (hs c)⟩
  have hMcPres : ∀ (s : List (BitVec 8)) (d src n : Nat), Inv s → d + n ≤ 29968 → src + n ≤ 29968 →
      (d + n ≤ 40 ∨ 56 ≤ d) → (d + n ≤ 2256 ∨ 3792 ≤ d) → (d + n ≤ 8400 ∨ 8432 ≤ d) → (d + n ≤ 8464 ∨ 10000 ≤ d) →
      Inv (updateBytes s d ((s.drop src).take n)) := fun s d src n hI hd hs h1 h2 h3 h4 =>
    hPres s _ d n hI (by rw [List.length_take, List.length_drop, hI.1]; omega) hd h1 h2 h3 h4
  refine arm64WpFuncM_call_memcpy_stack (dstOff := 17424) (srcOff := 3792) (n := 512) hCalls (by rw [hLenA]; exact hBase)
    (by rw [hLenA]; decide) (by rw [hLenA]; decide) (by rw [hLenA]; decide) (Or.inr (by decide)) ?_
  rw [show ([.int .w64 (base + BitVec.ofNat 64 17424)] : List Val).reverse ++ _ = (.ptr 17424#64 :: _).map (EvVal.eval base) from rfl]
  have hI1 := hMcPres _ 17424 3792 512 hInv0 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 6) (dstOff := 17936) (srcOff := 5328) (n := 512) hCalls hAb0 hAlign hBase hI1.1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hI2 := hMcPres _ 17936 5328 512 hI1 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 7) (dstOff := 18448) (srcOff := 6864) (n := 512) hCalls hAb0 hAlign hBase hI2.1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hI3 := hMcPres _ 18448 6864 512 hI2 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 6) (dstOff := 18960) (srcOff := 4304) (n := 512) hCalls hAb0 hAlign hBase hI3.1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hI4 := hMcPres _ 18960 4304 512 hI3 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 6) (dstOff := 19472) (srcOff := 5840) (n := 512) hCalls hAb0 hAlign hBase hI4.1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hI5 := hMcPres _ 19472 5840 512 hI4 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 7) (dstOff := 19984) (srcOff := 7376) (n := 512) hCalls hAb0 hAlign hBase hI5.1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hI6 := hMcPres _ 19984 7376 512 hI5 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 6) (dstOff := 20496) (srcOff := 4816) (n := 512) hCalls hAb0 hAlign hBase hI6.1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hI7 := hMcPres _ 20496 4816 512 hI6 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 6) (dstOff := 21008) (srcOff := 6352) (n := 512) hCalls hAb0 hAlign hBase hI7.1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hI8 := hMcPres _ 21008 6352 512 hI7 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 7) (dstOff := 21520) (srcOff := 7888) (n := 512) hCalls hAb0 hAlign hBase hI8.1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hI9 := hMcPres _ 21520 7888 512 hI8 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_memcpy_stack (i := 7) (dstOff := 3792) (srcOff := 17424) (n := 4608) hCalls hAb0 hAlign hBase hI9.1 (by rfl) (by decide) (by decide) (Or.inl (by decide)) ?_
  have hI10 := hMcPres _ 3792 17424 4608 hI9 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  refine step_pure_memset_stack (i := 11) (dstOff := 10416) (n := 800) hCalls hAb0 hAlign hBase hI10.1 (by rfl) (by decide) ?_
  have hI11 := hPres _ (List.replicate 800 0#8) 10416 800 hI10 List.length_replicate (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  refine step_pure_br hAb0 hAlign (by rfl) (by rfl) ?_
  exact hNext _ hI11.1 hI11.2.1 hI11.2.2.1 hI11.2.2.2.1 hI11.2.2.2.2.1 hI11.2.2.2.2.2

private theorem partB_b226_to_b227 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dqSeed : Dfrac} {base seedPtr outPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64}
    {pk2_0 pk2_1 pk2_2 rho : List (BitVec 8)} {tHat sHat : Fin 3 → Poly16}
    {stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hLen0 : stack0.length = 29968)
    (hPk0L : pk2_0.length = 384) (hPk1L : pk2_1.length = 384) (hPk2L : pk2_2.length = 384)
    (hRhoLen : rho.length = 32)
    (hSeedP : (stack0.drop 40).take 8 = leBytes64 seedPtr)
    (hOutP : (stack0.drop 48).take 8 = leBytes64 outPtr)
    (hRho : (stack0.drop 8400).take 32 = rho)
    (hT : ∀ r : Fin 3, (stack0.drop (0x08d0 + 512 * r.1)).take 512 = poly16VecBytes (tHat r))
    (hS : ∀ c : Fin 3, (stack0.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c))
    (hPk0 : (stack0.drop 10032).take 384 = pk2_0)
    (hPk1 : (stack0.drop 10416).take 384 = pk2_1)
    (hPk2 : (stack0.drop 27888).take 384 = pk2_2)
    (hNext : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop 48).take 8 = leBytes64 outPtr →
      (stack1.drop 10000).take 32 = (seed.toList.drop 32).take 32 →
      (stack1.drop 29072).take 32 = rho →
      (stack1.drop 29104).take 32 = sha3_256List ((pk2_0 ++ pk2_1 ++ pk2_2) ++ rho) →
      (∀ r : Fin 3, (stack1.drop (0x4410 + 512 * r.1)).take 512 = poly16VecBytes (tHat r)) →
      (∀ c : Fin 3, (stack1.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c)) →
      (ptsTo base .full stack1 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 227
          [.int .w64 (base + 17424#64), .int .w64 (base + 10032#64)] regs) :
    (ptsTo base .full stack0 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 226
        [.int .w64 (base + 8400#64), .int .w64 (base + 30032#64)] regs := by
  let pk := (pk2_0 ++ pk2_1 ++ pk2_2) ++ rho
  let hPk := sha3_256List pk
  let z := (seed.toList.drop 32).take 32
  have hSeedLen : seed.toList.length = 64 := seed.2
  have hZLen : z.length = 32 := by rw [List.length_take, List.length_drop, hSeedLen]; decide
  have hPkLen : pk.length = 1184 := by simp only [pk, List.length_append, hPk0L, hPk1L, hPk2L, hRhoLen]
  have hHPkLen : hPk.length = 32 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_256List_length pk
  refine arm64WpPromotedBlock_step_blk_kept (bid := 226) rfl ?_
  rw [show ([.int .w64 (base + 8400#64), .int .w64 (base + 30032#64)] : List Val).reverse =
      ([.ptr 30032#64, .ptr 8400#64] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 8) (dstOff := 29072) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign hBase hLen0 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hL5a : (updateBytes stack0 29072 ((stack0.drop 27888).take 384)).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hLen0]; decide), hLen0]
  refine step_pure_memcpy_stack (i := 10) (dstOff := 10800) (srcOff := 29072) (n := 384) hCalls hAb0 hAlign hBase hL5a (by rfl) (by decide) (by decide) (Or.inl (by decide)) ?_
  set s6 := updateBytes (updateBytes stack0 29072 ((stack0.drop 27888).take 384)) 10800 (((updateBytes stack0 29072 ((stack0.drop 27888).take 384)).drop 29072).take 384)
  have hL6 : s6.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL5a]; decide), hL5a]
  have h6_pres0 : ∀ o n, o + n ≤ 10800 → (s6.drop o).take n = (stack0.drop o).take n := fun o n ho =>
    (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL5a]; decide) (Or.inl (by omega))).trans
      (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hLen0]; decide) (Or.inl (by omega)))
  have h6_pk0 : (s6.drop 10032).take 384 = pk2_0 := (h6_pres0 _ _ (by decide)).trans hPk0
  have h6_pk1 : (s6.drop 10416).take 384 = pk2_1 := (h6_pres0 _ _ (by decide)).trans hPk1
  have h6_pk2 : (s6.drop 10800).take 384 = pk2_2 := by
    have ha := drop_take_updateBytes_eq (updateBytes stack0 29072 ((stack0.drop 27888).take 384))
      (((updateBytes stack0 29072 ((stack0.drop 27888).take 384)).drop 29072).take 384) 10800
      (by rw [List.length_take, List.length_drop, hL5a]; decide)
    rw [List.length_take, List.length_drop, hL5a, Nat.min_eq_left (by decide)] at ha
    have hb := drop_take_updateBytes_eq stack0 ((stack0.drop 27888).take 384) 29072 (by rw [List.length_take, List.length_drop, hLen0]; decide)
    rw [List.length_take, List.length_drop, hLen0, Nat.min_eq_left (by decide)] at hb
    exact ha.trans (hb.trans hPk2)
  have h6_rho : (s6.drop 8400).take 32 = rho := (h6_pres0 8400 32 (by decide)).trans hRho
  -- ops 20..40: copy rho (8400..8432 -> 11184..11216) then @41 memcpy(27888, 10032, 1184)
  obtain ⟨hRlo, hRhi, hRcat⟩ := leBytes128_lo_hi hRhoLen
  have hEx6 : ExecMemEvs base [.init base .full s6]
      [.load .w128 (.ptr 8400#64) (.val (.v128 (lo128 rho))),
       .load .w128 (.ptr 8416#64) (.val (.v128 (hi128 rho))),
       .store .w128 (.ptr 11184#64) (.val (.v128 (lo128 rho))),
       .store .w128 (.ptr 11200#64) (.val (.v128 (hi128 rho)))]
      [.init base .full (updateBytes s6 11184 rho)] := by
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s6 8400 (lo128 rho) (by rw [hL6]; decide) (by rw [hL6]; decide) (by rw [hRlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h6_rho (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s6 8416 (hi128 rho) (by rw [hL6]; decide) (by rw [hL6]; decide) (by rw [hRhi]; exact drop_take_subslice (sub := 16) (n := 16) h6_rho (by decide))) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s6 11184 .w128 (.v128 (lo128 rho)) (by rw [hL6]; decide) (by rw [hL6]; decide)) ?_
    have hL6a : (updateBytes s6 11184 (leBytes128 (lo128 rho))).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRlo, List.length_take, hRhoLen, hL6]; decide), hL6]
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base _ 11200 .w128 (.v128 (hi128 rho)) (by rw [hL6a]; decide) (by rw [hL6a]; decide)) ?_
    rw [show BufMem.replaceAt _ 0 _ = [.init base .full (updateBytes s6 11184 rho)] from by
      simp only [BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append]
      exact congrArg (fun bs => [BufCell.init base .full bs]) (updateBytes_pair16 s6 11184 rho hL6 hRhoLen (by decide))]
    exact .nil
  rw [← interpBufMem_init1]
  refine step_ev_call_3 (i := 21) (sym := 1) (cc := 1)
      (loads := [.val (.v128 (lo128 rho)), .val (.v128 (hi128 rho))])
      (a0 := .ptr 27888#64) (a1 := .ptr 10032#64) (a2 := .val (.int .w64 1184#64))
      (m := [.init base .full s6]) (m' := [.init base .full (updateBytes s6 11184 rho)])
      (F := ptsTo seedPtr dqSeed seed.toList ∗ F) hAb0 hAlign (by rfl) hEx6 ?_
  dsimp only [EvVal.eval]; rw [interpBufMem_init1]
  set s7 := updateBytes s6 11184 rho
  have hL7 : s7.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRhoLen, hL6]; decide), hL6]
  have h7_pk : (s7.drop 10032).take 1184 = pk := by
    have h0 : (s7.drop 10032).take 384 = pk2_0 := (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hL6]; decide) (Or.inl (by decide))).trans h6_pk0
    have h1 : (s7.drop 10416).take 384 = pk2_1 := (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hL6]; decide) (Or.inl (by decide))).trans h6_pk1
    have h2 : (s7.drop 10800).take 384 = pk2_2 := (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hL6]; decide) (Or.inl (by decide))).trans h6_pk2
    have h3 : (s7.drop 11184).take 32 = rho := by have := drop_take_updateBytes_eq s6 rho 11184 (by rw [hRhoLen, hL6]; decide); rwa [hRhoLen] at this
    exact drop_take_concat (drop_take_concat (drop_take_concat h0 h1) h2) h3
  refine arm64WpFuncM_call_memcpy_stack (dstOff := 27888) (srcOff := 10032) (n := 1184) hCalls (by rw [hL7]; exact hBase)
    (by rw [hL7]; decide) (by rw [hL7]; decide) (by rw [hL7]; decide) (Or.inr (by decide)) ?_
  rw [show ([.int .w64 (base + BitVec.ofNat 64 27888)] : List Val).reverse ++ _ = (.ptr 27888#64 :: _).map (EvVal.eval base) from rfl]
  set s8 := updateBytes s7 27888 ((s7.drop 10032).take 1184)
  have hL8 : s8.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL7]; decide), hL7]
  -- ops 42..64: write keccakSlicePairBytes @ 10032..10064 & zero 29920..29952, then @65 keccak06
  let descBs := keccakSlicePairBytes (base + 0x6cf0#64) 1184 (base + 0x6cf0#64) 1184
  have hDescL : descBs.length = 32 := KeccakNeonSpec.keccakSlicePairBytes_length _ _ _ _
  let s9 := updateBytes (updateBytes s8 10032 descBs) 29920 (List.replicate 32 0#8)
  have hL9 : s9.length = 29968 := by
    have hL8a : (updateBytes s8 10032 descBs).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hDescL, hL8]; decide), hL8]
    rw [updateBytes_length _ _ _ (by rw [List.length_replicate, hL8a]; decide), hL8a]
  have hEx8 : ExecMemEvs base [.init base .full s8]
      [.store .w64 (.ptr 10032#64) (.ptr 27888#64),
       .store .w64 (.ptr 10040#64) (.val (.int .w64 1184#64)),
       .store .w128 (.ptr 29920#64) (.val (.v128 0#128)),
       .store .w128 (.ptr 29936#64) (.val (.v128 0#128)),
       .store .w64 (.ptr 10048#64) (.ptr 27888#64),
       .store .w64 (.ptr 10056#64) (.val (.int .w64 1184#64))]
      [.init base .full s9] := by
    have h8a : (leBytes64 (base + 27888#64)).length = 8 := by simp [leBytes64]
    have h8b : (leBytes64 1184#64).length = 8 := by simp [leBytes64]
    have h16z : (leBytes128 0#128).length = 16 := by simp [leBytes128]
    let s8_1 := updateBytes s8 10032 (leBytes64 (base + 27888#64))
    let s8_2 := updateBytes s8_1 10040 (leBytes64 1184#64)
    let s8_3 := updateBytes s8_2 29920 (leBytes128 0#128)
    let s8_4 := updateBytes s8_3 29936 (leBytes128 0#128)
    let s8_5 := updateBytes s8_4 10048 (leBytes64 (base + 27888#64))
    have hl1 : s8_1.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [h8a, hL8]; decide), hL8]
    have hl2 : s8_2.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [h8b, hl1]; decide), hl1]
    have hl3 : s8_3.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [h16z, hl2]; decide), hl2]
    have hl4 : s8_4.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [h16z, hl3]; decide), hl3]
    have hl5 : s8_5.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [h8a, hl4]; decide), hl4]
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as64] using bufCell_write_init_w base s8 10032 .w64 (.int .w64 (base + 27888#64)) (by rw [hL8]; decide) (by rw [hL8]; decide)) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as64] using bufCell_write_init_w base s8_1 10040 .w64 (.int .w64 1184#64) (by rw [hl1]; decide) (by rw [hl1]; decide)) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s8_2 29920 .w128 (.v128 0#128) (by rw [hl2]; decide) (by rw [hl2]; decide)) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s8_3 29936 .w128 (.v128 0#128) (by rw [hl3]; decide) (by rw [hl3]; decide)) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as64] using bufCell_write_init_w base s8_4 10048 .w64 (.int .w64 (base + 27888#64)) (by rw [hl4]; decide) (by rw [hl4]; decide)) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as64] using bufCell_write_init_w base s8_5 10056 .w64 (.int .w64 1184#64) (by rw [hl5]; decide) (by rw [hl5]; decide)) ?_
    simp only [BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append]
    rw [show updateBytes s8_5 10056 (leBytes64 1184#64) = s9 from by
      dsimp only [s8_5, s8_4, s8_3, s8_2, s8_1]
      have h01 := updateBytes_pair8 s8 10032 (leBytes64 (base + 27888#64)) (leBytes64 1184#64) h8a h8b (by rw [hL8]; decide)
      have hzz : leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 := by decide
      have hL23 : (updateBytes s8 10032 (leBytes64 (base + 27888#64) ++ leBytes64 1184#64)).length = 29968 := by rw [updateBytes_length _ _ _ (by simp [h8a, h8b, hL8]), hL8]
      have h23 := updateBytes_pair16_raw (updateBytes s8 10032 (leBytes64 (base + 27888#64) ++ leBytes64 1184#64)) 29920 (leBytes128 0#128) (leBytes128 0#128) h16z h16z (by rw [hL23]; decide)
      rw [h01, h23, hzz]
      rw [updateBytes_comm _ _ _ 29920 10048 (by rw [List.length_replicate, hL23]; decide) (by rw [h8a, hL23]; decide) (Or.inr (by rw [h8a]; decide))]
      have hL24 : (updateBytes (updateBytes s8 10032 (leBytes64 (base + 27888#64) ++ leBytes64 1184#64)) 10048 (leBytes64 (base + 27888#64))).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [h8a, hL23]; decide), hL23]
      rw [updateBytes_comm _ _ _ 29920 10056 (by rw [List.length_replicate, hL24]; decide) (by rw [h8b, hL24]; decide) (Or.inr (by rw [h8b]; decide))]
      have h45 := updateBytes_pair8 (updateBytes s8 10032 (leBytes64 (base + 27888#64) ++ leBytes64 1184#64)) 10048 (leBytes64 (base + 27888#64)) (leBytes64 1184#64) h8a h8b (by rw [hL23]; decide)
      rw [h45]
      have hAll := updateBytes_pair16_raw s8 10032 (leBytes64 (base + 27888#64) ++ leBytes64 1184#64) (leBytes64 (base + 27888#64) ++ leBytes64 1184#64) (by simp [h8a, h8b]) (by simp [h8a, h8b]) (by rw [hL8]; decide)
      rw [hAll]
      have hDescEq : (leBytes64 (base + 27888#64) ++ leBytes64 1184#64) ++ (leBytes64 (base + 27888#64) ++ leBytes64 1184#64) = descBs := by
        simp only [descBs, keccakSlicePairBytes, List.append_assoc]
      rw [hDescEq]]
    exact .nil
  rw [← interpBufMem_init1]
  refine step_ev_call_3 (i := 23) (sym := 36) (cc := 1) (loads := [])
      (a0 := .ptr 10032#64) (a1 := .ptr 29920#64) (a2 := .ptr 29072#64)
      (m := [.init base .full s8]) (m' := [.init base .full s9])
      (F := ptsTo seedPtr dqSeed seed.toList ∗ F) hAb0 hAlign (by rfl) hEx8 ?_
  dsimp only [EvVal.eval]; rw [interpBufMem_init1]
  have h9_desc : (s9.drop 0x2730).take 32 = descBs := by
    rw [drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_replicate, updateBytes_length _ _ _ (by rw [hDescL, hL8]; decide), hL8]; decide) (Or.inl (by decide))]
    have h := drop_take_updateBytes_eq s8 descBs 10032 (by rw [hDescL, hL8]; decide); rwa [hDescL] at h
  have h9_pk : (s9.drop 0x6cf0).take 1184 = pk := by
    rw [drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_replicate, updateBytes_length _ _ _ (by rw [hDescL, hL8]; decide), hL8]; decide) (Or.inl (by decide))]
    rw [drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hDescL, hL8]; decide) (Or.inr (by rw [hDescL]; decide))]
    have h := drop_take_updateBytes_eq s7 ((s7.drop 10032).take 1184) 27888 (by rw [List.length_take, List.length_drop, hL7]; decide)
    rw [List.length_take, List.length_drop, hL7, Nat.min_eq_left (by decide)] at h; exact h.trans h7_pk
  refine arm64WpFuncM_call_keccak06_b226 hCalls hBase hL9 hPkLen h9_desc h9_pk fun rv => ?_
  set s10 := updateBytes (updateBytes s9 0x7190 hPk) 0x74e0 hPk
  have hL10 : s10.length = 29968 := by
    have hl : (updateBytes s9 0x7190 hPk).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHPkLen, hL9]; decide), hL9]
    rw [updateBytes_length _ _ _ (by rw [hHPkLen, hl]; decide), hl]
  have h10_pres0 : ∀ o n, o + n ≤ 10032 → (s10.drop o).take n = (stack0.drop o).take n := fun o n ho =>
    (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hHPkLen, updateBytes_length _ _ _ (by rw [hHPkLen, hL9]; decide), hL9]; decide) (Or.inl (by omega))).trans
      ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hHPkLen, hL9]; decide) (Or.inl (by omega))).trans
        ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_replicate, updateBytes_length _ _ _ (by rw [hDescL, hL8]; decide), hL8]; decide) (Or.inl (by omega))).trans
          ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hDescL, hL8]; decide) (Or.inl (by omega))).trans
            ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL7]; decide) (Or.inl (by omega))).trans
              ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hL6]; decide) (Or.inl (by omega))).trans
                (h6_pres0 o n (by omega)))))))
  have h10_hPk : (s10.drop 29920).take 32 = hPk := by
    have h := drop_take_updateBytes_eq (updateBytes s9 0x7190 hPk) hPk 0x74e0 (by rw [hHPkLen, updateBytes_length _ _ _ (by rw [hHPkLen, hL9]; decide), hL9]; decide)
    rwa [hHPkLen] at h
  -- ops 66..96: load hPk@29920, seedPtr@40, z@seedPtr+32; store hPk->8432, z->10000; then @97 memcpy(17424,2256,7776)
  rw [show [rv].reverse ++ _ = ((.val rv) :: _).map (EvVal.eval base) from rfl]
  obtain ⟨hHlo, hHhi, hHcat⟩ := leBytes128_lo_hi hHPkLen
  obtain ⟨hZlo, hZhi, hZcat⟩ := leBytes128_lo_hi hZLen
  let s11 := updateBytes (updateBytes s10 8432 hPk) 10000 z
  have hL11 : s11.length = 29968 := by
    have hl : (updateBytes s10 8432 hPk).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHPkLen, hL10]; decide), hL10]
    rw [updateBytes_length _ _ _ (by rw [hZLen, hl]; decide), hl]
  have hEx10 : ExecMemEvs base [.init base .full s10, .init seedPtr dqSeed seed.toList]
      [.load .w128 (.ptr 29920#64) (.val (.v128 (lo128 hPk))),
       .load .w128 (.ptr 29936#64) (.val (.v128 (hi128 hPk))),
       .load .w64 (.ptr 40#64) (.val (.int .w64 seedPtr)),
       .store .w128 (.ptr 8432#64) (.val (.v128 (lo128 hPk))),
       .load .w128 (.val (.int .w64 (seedPtr + 32#64))) (.val (.v128 (lo128 z))),
       .load .w128 (.val (.int .w64 (seedPtr + 32#64 + 16#64))) (.val (.v128 (hi128 z))),
       .store .w128 (.ptr 8448#64) (.val (.v128 (hi128 hPk))),
       .store .w128 (.ptr 10000#64) (.val (.v128 (lo128 z))),
       .store .w128 (.ptr 10016#64) (.val (.v128 (hi128 z)))]
      [.init base .full s11, .init seedPtr dqSeed seed.toList] := by
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s10 29920 (lo128 hPk) (by rw [hL10]; decide) (by rw [hL10]; decide) (by rw [hHlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h10_hPk (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s10 29936 (hi128 hPk) (by rw [hL10]; decide) (by rw [hL10]; decide) (by rw [hHhi]; exact drop_take_subslice (sub := 16) (n := 16) h10_hPk (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w64 base s10 40 seedPtr (by rw [hL10]; decide) (by rw [hL10]; decide) ((h10_pres0 40 8 (by decide)).trans hSeedP)) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s10 8432 .w128 (.v128 (lo128 hPk)) (by rw [hL10]; decide) (by rw [hL10]; decide)) ?_
    have hZ0 : (seed.toList.drop 32).take 16 = leBytes128 (lo128 z) := by rw [hZlo, List.take_take, show min 16 32 = 16 by decide]
    have hZ1 : (seed.toList.drop 48).take 16 = leBytes128 (hi128 z) := by rw [hZhi, List.drop_take, List.take_take, List.drop_drop, show min 16 (32 - 16) = 16 by decide]
    refine .load (i := 1) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 seedPtr seed.toList 32 (lo128 z) (by rw [hSeedLen]; decide) (by rw [hSeedLen]; decide) hZ0) ?_
    refine .load (i := 1) rfl (by
      have ha48 : seedPtr + 32#64 + 16#64 = seedPtr + BitVec.ofNat 64 48 := by bv_solve
      simpa [EvVal.eval, ha48] using bufCell_read_init_w128 seedPtr seed.toList 48 (hi128 z) (by rw [hSeedLen]) (by rw [hSeedLen]; decide) hZ1) ?_
    let s10_1 := updateBytes s10 8432 (leBytes128 (lo128 hPk))
    let s10_2 := updateBytes s10_1 8448 (leBytes128 (hi128 hPk))
    let s10_3 := updateBytes s10_2 10000 (leBytes128 (lo128 z))
    have hl1 : s10_1.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHlo, List.length_take, hHPkLen, hL10]; decide), hL10]
    have hl2 : s10_2.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHhi, List.length_take, List.length_drop, hHPkLen, hl1]; decide), hl1]
    have hl3 : s10_3.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hZlo, List.length_take, hZLen, hl2]; decide), hl2]
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s10_1 8448 .w128 (.v128 (hi128 hPk)) (by rw [hl1]; decide) (by rw [hl1]; decide)) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s10_2 10000 .w128 (.v128 (lo128 z)) (by rw [hl2]; decide) (by rw [hl2]; decide)) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s10_3 10016 .w128 (.v128 (hi128 z)) (by rw [hl3]; decide) (by rw [hl3]; decide)) ?_
    simp only [BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append]
    rw [show updateBytes s10_3 10016 (leBytes128 (hi128 z)) = s11 from by
      dsimp only [s10_3, s10_2, s10_1]
      rw [updateBytes_pair16 s10 8432 hPk hL10 hHPkLen (by decide)]
      have hlA : (updateBytes s10 8432 hPk).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHPkLen, hL10]; decide), hL10]
      exact updateBytes_pair16 (updateBytes s10 8432 hPk) 10000 z hlA hZLen (by decide)]
    exact .nil
  rw [← AtomSep.sepConj_assoc, ← interpBufMem_init2]
  refine step_ev_call_3 (i := 31) (sym := 1) (cc := 1)
      (loads := [.val (.v128 (lo128 hPk)), .val (.v128 (hi128 hPk)), .val (.int .w64 seedPtr), .val (.v128 (lo128 z)), .val (.v128 (hi128 z))])
      (a0 := .ptr 17424#64) (a1 := .ptr 2256#64) (a2 := .val (.int .w64 7776#64))
      (m := [.init base .full s10, .init seedPtr dqSeed seed.toList])
      (m' := [.init base .full s11, .init seedPtr dqSeed seed.toList]) (F := F) hAb0 hAlign (by rfl) hEx10 ?_
  dsimp only [EvVal.eval]; rw [interpBufMem_init2, AtomSep.sepConj_assoc]
  refine arm64WpFuncM_call_memcpy_stack (dstOff := 17424) (srcOff := 2256) (n := 7776) hCalls
    (by rw [hL11]; exact hBase) (by rw [hL11]; decide) (by rw [hL11]; decide) (by rw [hL11]; decide) (Or.inr (by decide)) ?_
  rw [show ([.int .w64 (base + BitVec.ofNat 64 17424)] : List Val).reverse ++ _ = (.ptr 17424#64 :: _).map (EvVal.eval base) from rfl]
  set s12 := updateBytes s11 17424 ((s11.drop 2256).take 7776)
  have hL12 : s12.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL11]; decide), hL11]
  have h12_pres10 : ∀ o n, (o + n ≤ 8432 ∨ (8464 ≤ o ∧ o + n ≤ 10000) ∨ 25200 ≤ o) → (s12.drop o).take n = (s10.drop o).take n := fun o n hd => by
    have hL10a : (updateBytes s10 8432 hPk).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHPkLen, hL10]; decide), hL10]
    rw [drop_take_memcpy_disjoint hL11 (by decide) (by decide) (by omega),
        drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hZLen, hL10a]; decide) (by rw [hZLen]; omega),
        drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hHPkLen, hL10]; decide) (by rw [hHPkLen]; omega)]
  have h12_rho : (s12.drop 8400).take 32 = rho := (h12_pres10 8400 32 (Or.inl (by decide))).trans ((h10_pres0 8400 32 (by decide)).trans hRho)
  have h12_hPk : (s12.drop 29920).take 32 = hPk := (h12_pres10 29920 32 (Or.inr (Or.inr (by decide)))).trans h10_hPk
  -- ops 98..126: copy rho -> 29072, hPk -> 29104; then @127 memset(27120, 0, 768) -> b227
  let s13 := updateBytes (updateBytes s12 29072 rho) 29104 hPk
  have hL13 : s13.length = 29968 := by
    have hl : (updateBytes s12 29072 rho).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRhoLen, hL12]; decide), hL12]
    rw [updateBytes_length _ _ _ (by rw [hHPkLen, hl]; decide), hl]
  have hEx12 : ExecMemEvs base [.init base .full s12]
      [.load .w128 (.ptr 8400#64) (.val (.v128 (lo128 rho))),
       .load .w128 (.ptr 8416#64) (.val (.v128 (hi128 rho))),
       .store .w128 (.ptr 29072#64) (.val (.v128 (lo128 rho))),
       .load .w128 (.ptr 29920#64) (.val (.v128 (lo128 hPk))),
       .load .w128 (.ptr 29936#64) (.val (.v128 (hi128 hPk))),
       .store .w128 (.ptr 29088#64) (.val (.v128 (hi128 rho))),
       .store .w128 (.ptr 29104#64) (.val (.v128 (lo128 hPk))),
       .store .w128 (.ptr 29120#64) (.val (.v128 (hi128 hPk)))]
      [.init base .full s13] := by
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s12 8400 (lo128 rho) (by rw [hL12]; decide) (by rw [hL12]; decide) (by rw [hRlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h12_rho (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s12 8416 (hi128 rho) (by rw [hL12]; decide) (by rw [hL12]; decide) (by rw [hRhi]; exact drop_take_subslice (sub := 16) (n := 16) h12_rho (by decide))) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s12 29072 .w128 (.v128 (lo128 rho)) (by rw [hL12]; decide) (by rw [hL12]; decide)) ?_
    let s12_1 := updateBytes s12 29072 (leBytes128 (lo128 rho))
    let s12_2 := updateBytes s12_1 29088 (leBytes128 (hi128 rho))
    let s12_3 := updateBytes s12_2 29104 (leBytes128 (lo128 hPk))
    have hl1 : s12_1.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRlo, List.length_take, hRhoLen, hL12]; decide), hL12]
    have h12a_hPk : (s12_1.drop 29920).take 32 = hPk :=
      (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRlo, List.length_take, hRhoLen, hL12]; decide) (Or.inr (by rw [hRlo, List.length_take, hRhoLen]; decide))).trans h12_hPk
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s12_1 29920 (lo128 hPk) (by rw [hl1]; decide) (by rw [hl1]; decide) (by rw [hHlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h12a_hPk (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s12_1 29936 (hi128 hPk) (by rw [hl1]; decide) (by rw [hl1]; decide) (by rw [hHhi]; exact drop_take_subslice (sub := 16) (n := 16) h12a_hPk (by decide))) ?_
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s12_1 29088 .w128 (.v128 (hi128 rho)) (by rw [hl1]; decide) (by rw [hl1]; decide)) ?_
    have hl2 : s12_2.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRhi, List.length_take, List.length_drop, hRhoLen, hl1]; decide), hl1]
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s12_2 29104 .w128 (.v128 (lo128 hPk)) (by rw [hl2]; decide) (by rw [hl2]; decide)) ?_
    have hl3 : s12_3.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHlo, List.length_take, hHPkLen, hl2]; decide), hl2]
    refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s12_3 29120 .w128 (.v128 (hi128 hPk)) (by rw [hl3]; decide) (by rw [hl3]; decide)) ?_
    simp only [BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append]
    rw [show updateBytes s12_3 29120 (leBytes128 (hi128 hPk)) = s13 from by
      dsimp only [s12_3, s12_2, s12_1]
      rw [updateBytes_pair16 s12 29072 rho hL12 hRhoLen (by decide)]
      have hlA : (updateBytes s12 29072 rho).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRhoLen, hL12]; decide), hL12]
      exact updateBytes_pair16 (updateBytes s12 29072 rho) 29104 hPk hlA hHPkLen (by decide)]
    exact .nil
  rw [← interpBufMem_init1]
  refine step_ev_call_3 (i := 29) (sym := 0) (cc := 1)
      (loads := [.val (.v128 (lo128 rho)), .val (.v128 (hi128 rho)), .val (.v128 (lo128 hPk)), .val (.v128 (hi128 hPk))])
      (a0 := .ptr 27120#64) (a1 := .val (.int .w64 0#64)) (a2 := .val (.int .w64 768#64))
      (m := [.init base .full s12]) (m' := [.init base .full s13])
      (F := ptsTo seedPtr dqSeed seed.toList ∗ F) hAb0 hAlign (by rfl) hEx12 ?_
  dsimp only [EvVal.eval]; rw [interpBufMem_init1]
  refine arm64WpFuncM_call_memset_stack (dstOff := 27120) (n := 768) hCalls (by rw [hL13]; exact hBase) (by rw [hL13]; decide) (by rw [hL13]; decide) ?_
  rw [show ([.int .w64 (base + BitVec.ofNat 64 27120)] : List Val).reverse ++ _ = (.ptr 27120#64 :: _).map (EvVal.eval base) from rfl]
  set s14 := updateBytes s13 27120 (List.replicate 768 0#8)
  have hL14 : s14.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_replicate, hL13]; decide), hL13]
  have hL12a : (updateBytes s12 29072 rho).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRhoLen, hL12]; decide), hL12]
  have h14_pres12 : ∀ o n, o + n ≤ 27120 → (s14.drop o).take n = (s12.drop o).take n := fun o n ho =>
    (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_replicate, hL13]; decide) (Or.inl (by omega))).trans
      ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hHPkLen, hL12a]; decide) (Or.inl (by omega))).trans
        (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hL12]; decide) (Or.inl (by omega))))
  refine step_pure_br hAb0 hAlign (by rfl) (by rfl) ?_
  refine hNext s14 hL14
    ((h14_pres12 48 8 (by decide)).trans ((h12_pres10 48 8 (Or.inl (by decide))).trans ((h10_pres0 48 8 (by decide)).trans hOutP)))
    ((h14_pres12 10000 32 (by decide)).trans ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL11]; decide) (Or.inl (by decide))).trans (by
      have h := drop_take_updateBytes_eq (updateBytes s10 8432 hPk) z 10000 (by rw [hZLen, updateBytes_length _ _ _ (by rw [hHPkLen, hL10]; decide), hL10]; decide); rwa [hZLen] at h)))
    ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_replicate, hL13]; decide) (Or.inr (by rw [List.length_replicate]; decide))).trans
      ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hHPkLen, hL12a]; decide) (Or.inl (by decide))).trans (by
        have h := drop_take_updateBytes_eq s12 rho 29072 (by rw [hRhoLen, hL12]; decide); rwa [hRhoLen] at h)))
    ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_replicate, hL13]; decide) (Or.inr (by rw [List.length_replicate]; decide))).trans (by
      have h := drop_take_updateBytes_eq (updateBytes s12 29072 rho) hPk 29104 (by rw [hHPkLen, hL12a]; decide); rwa [hHPkLen] at h))
    (fun r => (h14_pres12 _ _ (by omega)).trans (by
      have hMc := drop_take_updateBytes_eq s11 ((s11.drop 2256).take 7776) 17424 (by rw [List.length_take, List.length_drop, hL11]; decide)
      rw [List.length_take, List.length_drop, hL11, Nat.min_eq_left (by decide)] at hMc
      have hSub := drop_take_subslice hMc (sub := 512 * r.1) (n := 512) (by omega)
      rw [show 17424 + 512 * r.1 = 0x4410 + 512 * r.1 from rfl] at hSub
      rw [hSub, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
      have hL10a : (updateBytes s10 8432 hPk).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHPkLen, hL10]; decide), hL10]
      rw [drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hZLen, hL10a]; decide) (Or.inl (by omega)),
          drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hHPkLen, hL10]; decide) (Or.inl (by omega))]
      exact (h10_pres0 _ _ (by omega)).trans (hT r)))
    (fun c => (h14_pres12 _ _ (by omega)).trans ((h12_pres10 _ _ (Or.inr (Or.inl (by omega)))).trans ((h10_pres0 _ _ (by omega)).trans (hS c))))

private theorem partB_grp1_b220_to_b227 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dqSeed : Dfrac} {base seedPtr outPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64}
    {rho : List (BitVec 8)} {tHat sHat : Fin 3 → Poly16} {tHatF : Array Poly}
    {stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hLen0 : stack0.length = 29968) (hRhoLen : rho.length = 32)
    (hSeedP : (stack0.drop 40).take 8 = leBytes64 seedPtr)
    (hOutP : (stack0.drop 48).take 8 = leBytes64 outPtr)
    (hRho : (stack0.drop 8400).take 32 = rho)
    (hT : ∀ r : Fin 3, (stack0.drop (0x08d0 + 512 * r.1)).take 512 = poly16VecBytes (tHat r))
    (hS : ∀ c : Fin 3, (stack0.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c))
    (hTMath : ∀ r : Fin 3, PolyBounded16 1664 (tHat r) ∧ PolyRepresents (tHat r) (tHatF.getD r.1 zeroPoly) ∧
      ∀ idx < 256, (tHatF.getD r.1 zeroPoly).getD idx 0 < mlkemQ)
    (hNext : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop 48).take 8 = leBytes64 outPtr →
      (stack1.drop 10000).take 32 = (seed.toList.drop 32).take 32 →
      (stack1.drop 29072).take 32 = rho →
      (stack1.drop 29104).take 32 = sha3_256List ((byteEncode 12 (tHatF.getD 0 zeroPoly) ++
        byteEncode 12 (tHatF.getD 1 zeroPoly) ++ byteEncode 12 (tHatF.getD 2 zeroPoly)) ++ rho) →
      (∀ r : Fin 3, (stack1.drop (0x4410 + 512 * r.1)).take 512 = poly16VecBytes (tHat r)) →
      (∀ c : Fin 3, (stack1.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c)) →
      (ptsTo base .full stack1 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 227
          [.int .w64 (base + 17424#64), .int .w64 (base + 10032#64)] regs) :
    (ptsTo base .full stack0 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 220
        [.int .w64 0#64, .int .w64 (base + 8400#64), .int .w64 (base + 2256#64), .int .w64 (base + 30032#64),
         .v128 (dup8x16 3329#16), .v128 0#128] regs := by
  let pk2_0 := byteEncode 12 (tHatF.getD 0 zeroPoly)
  let pk2_1 := byteEncode 12 (tHatF.getD 1 zeroPoly)
  let pk2_2 := byteEncode 12 (tHatF.getD 2 zeroPoly)
  have hPk0L : pk2_0.length = 384 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncode_length 12 _
  have hPk1L : pk2_1.length = 384 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncode_length 12 _
  have hPk2L : pk2_2.length = 384 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncode_length 12 _
  -- b220: zero [27888..28272) -> b221
  refine arm64WpPromotedBlock_step_blk_kept (bid := 220) rfl ?_
  rw [show ([.int .w64 0#64, .int .w64 (base + 8400#64), .int .w64 (base + 2256#64), .int .w64 (base + 30032#64),
        .v128 (dup8x16 3329#16), .v128 0#128] : List Val).reverse =
      ([.val (.v128 0#128), .val (.v128 (dup8x16 3329#16)), .ptr 30032#64, .ptr 2256#64, .ptr 8400#64, .val (.int .w64 0#64)] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_zero_br (lo := 27888) (hi := 28272)
    (outArgs := [.val (.int .w64 0#64), .ptr 8400#64, .ptr 2256#64, .ptr 30032#64, .val (.v128 (dup8x16 3329#16)), .ptr 27900#64])
    hAb0 hAlign hLen0 (by decide) (by rfl) (by decide) (by rfl) fun s0 hL0 hP0 => ?_
  dsimp only [List.map, EvVal.eval]
  -- b221 -> b222 (ser12 tHat 0)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full s0]) (F := ptsTo seedPtr dqSeed seed.toList ∗ F)
      (Stop := fun out m' => ∃ s1, out = .jump 222 [.int .w64 (base + 8400#64), .int .w64 (base + 30032#64)] regs ∧
        m' = [.init base .full s1] ∧ s1.length = 29968 ∧ (s1.drop 0x6cf0).take 384 = pk2_0 ∧
        (∀ o n, o + n ≤ 0x6cf0 ∨ 0x6e70 ≤ o → (s1.drop o).take n = (s0.drop o).take n))
      (ser12_b221 hL0 ((hP0 _ _ (Or.inl (by decide))).trans (by simpa using hT 0)) fun s1 hL1 hCh1 hP1 =>
        .done _ _ _ _ ⟨s1, rfl, rfl, hL1, ser12_result_eq hL1 (by decide) (hTMath 0).1 (by decide) (hTMath 0).2.1 (hTMath 0).2.2 hCh1, hP1⟩)
      (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s1, hEq, rfl, hL1, hEnc0, hP1⟩; cases hEq
  rw [interpBufMem_init1]
  -- b222: memcpy(29072, 27888, 384), memcpy(10032, 29072, 384), zero [27888..28272) -> b223
  refine arm64WpPromotedBlock_step_blk_kept (bid := 222) rfl ?_
  rw [show ([.int .w64 (base + 8400#64), .int .w64 (base + 30032#64)] : List Val).reverse =
      ([.ptr 30032#64, .ptr 8400#64] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 11) (dstOff := 29072) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign hBase hL1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hL1a : (updateBytes s1 29072 ((s1.drop 27888).take 384)).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL1]; decide), hL1]
  refine step_pure_memcpy_stack (i := 8) (dstOff := 10032) (srcOff := 29072) (n := 384) hCalls hAb0 hAlign hBase hL1a (by rfl) (by decide) (by decide) (Or.inl (by decide)) ?_
  have hL1b : (updateBytes (updateBytes s1 29072 ((s1.drop 27888).take 384)) 10032 (((updateBytes s1 29072 ((s1.drop 27888).take 384)).drop 29072).take 384)).length = 29968 := by
    rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL1a]; decide), hL1a]
  refine step_zero_br (lo := 27888) (hi := 28272)
    (outArgs := [.ptr 27900#64, .ptr 8400#64, .ptr 30032#64, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 512#64), .ptr 2256#64])
    hAb0 hAlign hL1b (by decide) (by rfl) (by decide) (by rfl) fun s2 hL2 hP2 => ?_
  dsimp only [List.map, EvVal.eval]
  have h2_pres : ∀ o n, o + n ≤ 10032 → (s2.drop o).take n = (stack0.drop o).take n := fun o n ho =>
    (hP2 o n (Or.inl (by omega))).trans ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL1a]; decide) (Or.inl (by omega))).trans
      ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL1]; decide) (Or.inl (by omega))).trans
        ((hP1 o n (Or.inl (by omega))).trans (hP0 o n (Or.inl (by omega))))))
  have h2_pk0 : (s2.drop 10032).take 384 = pk2_0 := by
    rw [hP2 10032 384 (Or.inl (by decide))]
    have ha := drop_take_updateBytes_eq (updateBytes s1 29072 ((s1.drop 27888).take 384))
      (((updateBytes s1 29072 ((s1.drop 27888).take 384)).drop 29072).take 384) 10032
      (by rw [List.length_take, List.length_drop, hL1a]; decide)
    rw [List.length_take, List.length_drop, hL1a, Nat.min_eq_left (by decide)] at ha
    rw [ha]
    have hb := drop_take_updateBytes_eq s1 ((s1.drop 27888).take 384) 29072 (by rw [List.length_take, List.length_drop, hL1]; decide)
    rw [List.length_take, List.length_drop, hL1, Nat.min_eq_left (by decide)] at hb
    rw [hb, hEnc0]
  -- b223 -> b224 (ser12 tHat 1)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full s2]) (F := ptsTo seedPtr dqSeed seed.toList ∗ F)
      (Stop := fun out m' => ∃ s3, out = .jump 224 [.int .w64 (base + 8400#64), .int .w64 (base + 30032#64)] regs ∧
        m' = [.init base .full s3] ∧ s3.length = 29968 ∧ (s3.drop 0x6cf0).take 384 = pk2_1 ∧
        (∀ o n, o + n ≤ 0x6cf0 ∨ 0x6e70 ≤ o → (s3.drop o).take n = (s2.drop o).take n))
      (by simpa only [↓reduceIte] using (ser12_b223_b225 (idx := 1) (Or.inl rfl) hL2
        ((h2_pres _ _ (by decide)).trans (by simpa using hT 1)) fun s3 hL3 hCh3 hP3 =>
        .done _ _ _ _ ⟨s3, rfl, rfl, hL3, ser12_result_eq hL3 (by decide) (hTMath 1).1 (by decide) (hTMath 1).2.1 (hTMath 1).2.2 hCh3, hP3⟩))
      (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s3, hEq, rfl, hL3, hEnc1, hP3⟩; cases hEq
  rw [interpBufMem_init1]
  -- b224: memcpy(29072, 27888, 384), memcpy(10416, 29072, 384), zero [27888..28272) -> b225
  refine arm64WpPromotedBlock_step_blk_kept (bid := 224) rfl ?_
  rw [show ([.int .w64 (base + 8400#64), .int .w64 (base + 30032#64)] : List Val).reverse =
      ([.ptr 30032#64, .ptr 8400#64] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 8) (dstOff := 29072) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign hBase hL3 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hL3a : (updateBytes s3 29072 ((s3.drop 27888).take 384)).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL3]; decide), hL3]
  refine step_pure_memcpy_stack (i := 10) (dstOff := 10416) (srcOff := 29072) (n := 384) hCalls hAb0 hAlign hBase hL3a (by rfl) (by decide) (by decide) (Or.inl (by decide)) ?_
  have hL3b : (updateBytes (updateBytes s3 29072 ((s3.drop 27888).take 384)) 10416 (((updateBytes s3 29072 ((s3.drop 27888).take 384)).drop 29072).take 384)).length = 29968 := by
    rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL3a]; decide), hL3a]
  refine step_zero_br (lo := 27888) (hi := 28272)
    (outArgs := [.ptr 27900#64, .ptr 8400#64, .ptr 30032#64, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 1024#64), .ptr 2256#64])
    hAb0 hAlign hL3b (by decide) (by rfl) (by decide) (by rfl) fun s4 hL4 hP4 => ?_
  dsimp only [List.map, EvVal.eval]
  have h4_pres2 : ∀ o n, o + n ≤ 10416 → (s4.drop o).take n = (s2.drop o).take n := fun o n ho =>
    (hP4 o n (Or.inl (by omega))).trans ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL3a]; decide) (Or.inl (by omega))).trans
      ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL3]; decide) (Or.inl (by omega))).trans
        (hP3 o n (Or.inl (by omega)))))
  have h4_pk1 : (s4.drop 10416).take 384 = pk2_1 := by
    rw [hP4 10416 384 (Or.inl (by decide))]
    have ha := drop_take_updateBytes_eq (updateBytes s3 29072 ((s3.drop 27888).take 384))
      (((updateBytes s3 29072 ((s3.drop 27888).take 384)).drop 29072).take 384) 10416
      (by rw [List.length_take, List.length_drop, hL3a]; decide)
    rw [List.length_take, List.length_drop, hL3a, Nat.min_eq_left (by decide)] at ha; rw [ha]
    have hb := drop_take_updateBytes_eq s3 ((s3.drop 27888).take 384) 29072 (by rw [List.length_take, List.length_drop, hL3]; decide)
    rw [List.length_take, List.length_drop, hL3, Nat.min_eq_left (by decide)] at hb; rw [hb, hEnc1]
  -- b225 -> b226 (ser12 tHat 2)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full s4]) (F := ptsTo seedPtr dqSeed seed.toList ∗ F)
      (Stop := fun out m' => ∃ s5, out = .jump 226 [.int .w64 (base + 8400#64), .int .w64 (base + 30032#64)] regs ∧
        m' = [.init base .full s5] ∧ s5.length = 29968 ∧ (s5.drop 0x6cf0).take 384 = pk2_2 ∧
        (∀ o n, o + n ≤ 0x6cf0 ∨ 0x6e70 ≤ o → (s5.drop o).take n = (s4.drop o).take n))
      (by simpa only [show ¬(2 = 1) by decide, ↓reduceIte] using (ser12_b223_b225 (idx := 2) (Or.inr rfl) hL4
        ((h4_pres2 _ _ (by decide)).trans ((h2_pres _ _ (by decide)).trans (by simpa using hT 2))) fun s5 hL5 hCh5 hP5 =>
        .done _ _ _ _ ⟨s5, rfl, rfl, hL5, ser12_result_eq hL5 (by decide) (hTMath 2).1 (by decide) (hTMath 2).2.1 (hTMath 2).2.2 hCh5, hP5⟩))
      (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s5, hEq, rfl, hL5, hEnc2, hP5⟩; cases hEq
  rw [interpBufMem_init1]
  have h5_pres0 : ∀ o n, o + n ≤ 10032 → (s5.drop o).take n = (stack0.drop o).take n := fun o n ho =>
    (hP5 o n (Or.inl (by omega))).trans ((h4_pres2 o n (by omega)).trans (h2_pres o n ho))
  exact partB_b226_to_b227 hCalls hAb0 hAlign hBase hL5 hPk0L hPk1L hPk2L hRhoLen
    ((h5_pres0 40 8 (by decide)).trans hSeedP)
    ((h5_pres0 48 8 (by decide)).trans hOutP)
    ((h5_pres0 8400 32 (by decide)).trans hRho)
    (fun r => (h5_pres0 _ _ (by omega)).trans (hT r))
    (fun c => (h5_pres0 _ _ (by omega)).trans (hS c))
    ((hP5 _ _ (Or.inl (by decide))).trans ((h4_pres2 _ _ (by decide)).trans h2_pk0))
    ((hP5 _ _ (Or.inl (by decide))).trans h4_pk1)
    hEnc2 hNext

private theorem partB_grp2_b227_to_b234 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base outPtr : BitVec 64} {rho hPk z : List (BitVec 8)} {tHat sHat : Fin 3 → Poly16} {tHatF : Array Poly}
    {stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hLen0 : stack0.length = 29968)
    (hRhoLen : rho.length = 32) (hHPkLen : hPk.length = 32)
    (hOutP : (stack0.drop 48).take 8 = leBytes64 outPtr)
    (hZ : (stack0.drop 10000).take 32 = z)
    (hRho : (stack0.drop 29072).take 32 = rho)
    (hHPk : (stack0.drop 29104).take 32 = hPk)
    (hT : ∀ r : Fin 3, (stack0.drop (0x4410 + 512 * r.1)).take 512 = poly16VecBytes (tHat r))
    (hS : ∀ c : Fin 3, (stack0.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c))
    (hTMath : ∀ r : Fin 3, PolyBounded16 1664 (tHat r) ∧ PolyRepresents (tHat r) (tHatF.getD r.1 zeroPoly) ∧
      ∀ idx < 256, (tHatF.getD r.1 zeroPoly).getD idx 0 < mlkemQ)
    (hNext : ∀ stack1 : List (BitVec 8), stack1.length = 29968 →
      (stack1.drop 10000).take 32 = z →
      (stack1.drop 15792).take 32 = rho →
      (stack1.drop 15824).take 32 = hPk →
      (∀ c : Fin 3, (stack1.drop (0x3df0 + 512 * c.1)).take 512 = poly16VecBytes (sHat c)) →
      (stack1.drop 26736).take 1152 =
        byteEncode 12 (tHatF.getD 0 zeroPoly) ++ byteEncode 12 (tHatF.getD 1 zeroPoly) ++ byteEncode 12 (tHatF.getD 2 zeroPoly) →
      (ptsTo base .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 234
          [.int .w64 0#64, .int .w64 (base + 15792#64), .v128 (dup8x16 3329#16), .int .w64 outPtr,
           .int .w64 (base + 15872#64), .int .w64 (base + 17424#64)] regs) :
    (ptsTo base .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 227
        [.int .w64 (base + 17424#64), .int .w64 (base + 10032#64)] regs := by
  let pk2_0 := byteEncode 12 (tHatF.getD 0 zeroPoly)
  let pk2_1 := byteEncode 12 (tHatF.getD 1 zeroPoly)
  let pk2_2 := byteEncode 12 (tHatF.getD 2 zeroPoly)
  -- b227: zero [10032..10416) -> b228
  refine arm64WpPromotedBlock_step_blk_kept (bid := 227) rfl ?_
  rw [show ([.int .w64 (base + 17424#64), .int .w64 (base + 10032#64)] : List Val).reverse =
      ([.ptr 10032#64, .ptr 17424#64] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_zero_br (lo := 10032) (hi := 10416)
    (outArgs := [.ptr 17440#64, .ptr 10032#64, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 18446744073709551232#64)])
    hAb0 hAlign hLen0 (by decide) (by rfl) (by decide) (by rfl) fun s0 hL0 hP0 => ?_
  dsimp only [List.map, EvVal.eval]
  -- b228 -> b229 (ser12 tHat 0: 0x4410 -> 0x2730)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full s0]) (F := F)
    (Stop := fun out m' => ∃ s1, out = .jump 229 [] regs ∧ m' = [.init base .full s1] ∧ s1.length = 29968 ∧
      (s1.drop 0x2730).take 384 = pk2_0 ∧
      (∀ o n, o + n ≤ 0x2730 ∨ 0x28b0 ≤ o → (s1.drop o).take n = (s0.drop o).take n))
    (ser12_b228 hL0 ((hP0 _ _ (Or.inr (by decide))).trans (by simpa using hT 0)) fun s1 hL1 hCh1 hP1 =>
      .done _ _ _ _ ⟨s1, rfl, rfl, hL1, ser12_result_eq hL1 (by decide) (hTMath 0).1 (by decide) (hTMath 0).2.1 (hTMath 0).2.2 hCh1, hP1⟩)
    (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s1, hEq, rfl, hL1, hEnc0, hP1⟩; cases hEq
  rw [interpBufMem_init1]
  -- b229: memcpy(27888, 10032, 384), memcpy(26736, 27888, 384), load outPtr@48 + zero [10032..10416) -> b230
  refine arm64WpPromotedBlock_step_blk_kept (bid := 229) rfl ?_
  rw [show ([] : List Val).reverse = ([] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 11) (dstOff := 27888) (srcOff := 10032) (n := 384) hCalls hAb0 hAlign hBase hL1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hL1a : (updateBytes s1 27888 ((s1.drop 10032).take 384)).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL1]; decide), hL1]
  refine step_pure_memcpy_stack (i := 8) (dstOff := 26736) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign hBase hL1a (by rfl) (by decide) (by decide) (Or.inl (by decide)) ?_
  set s1b := updateBytes (updateBytes s1 27888 ((s1.drop 10032).take 384)) 26736 (((updateBytes s1 27888 ((s1.drop 10032).take 384)).drop 27888).take 384)
  have hL1b : s1b.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL1a]; decide), hL1a]
  have h1b_pres0 : ∀ o n, (o + n ≤ 10032 ∨ (10416 ≤ o ∧ o + n ≤ 26736) ∨ 28272 ≤ o) → (s1b.drop o).take n = (stack0.drop o).take n := fun o n hd =>
    (drop_take_memcpy_disjoint hL1a (by decide) (by decide) (by omega)).trans
      ((drop_take_memcpy_disjoint hL1 (by decide) (by decide) (by omega)).trans
        ((hP1 o n (by omega)).trans (hP0 o n (by omega))))
  refine step_ev_prefix_zero_br (lo := 10032) (hi := 10416) (stackMid := s1b)
    (loads := [.val (.int .w64 outPtr)])
    (prefixEvs := [.load .w64 (.ptr 48#64) (.val (.int .w64 outPtr))])
    (outArgs := [.val (.int .w64 0#64), .ptr 10032#64, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 outPtr), .ptr 17952#64])
    hAb0 hAlign hL1b (by decide) (by rfl) (by rfl) (by rfl)
    (fun _ _ hTail => .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w64 base s1b 48 outPtr (by rw [hL1b]; decide) (by rw [hL1b]; decide) ((h1b_pres0 48 8 (Or.inl (by decide))).trans hOutP)) hTail)
    fun s2 hL2 hP2 => ?_
  dsimp only [List.map, EvVal.eval]
  have h2_pres0 : ∀ o n, (o + n ≤ 10032 ∨ (10416 ≤ o ∧ o + n ≤ 26736) ∨ 28272 ≤ o) → (s2.drop o).take n = (stack0.drop o).take n := fun o n hd =>
    (hP2 o n (by omega)).trans (h1b_pres0 o n hd)
  have h2_pk0 : (s2.drop 26736).take 384 = pk2_0 := by
    rw [hP2 26736 384 (Or.inr (by decide))]
    have ha := drop_take_updateBytes_eq (updateBytes s1 27888 ((s1.drop 10032).take 384))
      (((updateBytes s1 27888 ((s1.drop 10032).take 384)).drop 27888).take 384) 26736 (by rw [List.length_take, List.length_drop, hL1a]; decide)
    rw [List.length_take, List.length_drop, hL1a, Nat.min_eq_left (by decide)] at ha
    have hb := drop_take_updateBytes_eq s1 ((s1.drop 10032).take 384) 27888 (by rw [List.length_take, List.length_drop, hL1]; decide)
    rw [List.length_take, List.length_drop, hL1, Nat.min_eq_left (by decide)] at hb
    exact ha.trans (hb.trans hEnc0)
  -- b230 -> b231 (ser12 tHat 1: 0x4610 -> 0x2730)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full s2]) (F := F)
    (Stop := fun out m' => ∃ s3, out = .jump 231 [.int .w64 outPtr] regs ∧ m' = [.init base .full s3] ∧ s3.length = 29968 ∧
      (s3.drop 0x2730).take 384 = pk2_1 ∧
      (∀ o n, o + n ≤ 0x2730 ∨ 0x28b0 ≤ o → (s3.drop o).take n = (s2.drop o).take n))
    (by simpa only [↓reduceIte] using (ser12_b230_b232 (idx := 1) (Or.inl rfl) hL2
      ((h2_pres0 _ _ (Or.inr (Or.inl (by decide)))).trans (by simpa using hT 1)) fun s3 hL3 hCh3 hP3 =>
      .done _ _ _ _ ⟨s3, rfl, rfl, hL3, ser12_result_eq hL3 (by decide) (hTMath 1).1 (by decide) (hTMath 1).2.1 (hTMath 1).2.2 hCh3, hP3⟩))
    (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s3, hEq, rfl, hL3, hEnc1, hP3⟩; cases hEq
  rw [interpBufMem_init1]
  -- b231: memcpy(27888, 10032, 384), memcpy(27120, 27888, 384), zero [10032..10416) -> b232
  refine arm64WpPromotedBlock_step_blk_kept (bid := 231) rfl ?_
  rw [show ([.int .w64 outPtr] : List Val).reverse = ([.val (.int .w64 outPtr)] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 11) (dstOff := 27888) (srcOff := 10032) (n := 384) hCalls hAb0 hAlign hBase hL3 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hL3a : (updateBytes s3 27888 ((s3.drop 10032).take 384)).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL3]; decide), hL3]
  refine step_pure_memcpy_stack (i := 10) (dstOff := 27120) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign hBase hL3a (by rfl) (by decide) (by decide) (Or.inl (by decide)) ?_
  have hL3b : (updateBytes (updateBytes s3 27888 ((s3.drop 10032).take 384)) 27120 (((updateBytes s3 27888 ((s3.drop 10032).take 384)).drop 27888).take 384)).length = 29968 := by
    rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL3a]; decide), hL3a]
  refine step_zero_br (lo := 10032) (hi := 10416)
    (outArgs := [.val (.int .w64 0#64), .ptr 10032#64, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 outPtr), .ptr 18464#64])
    hAb0 hAlign hL3b (by decide) (by rfl) (by decide) (by rfl) fun s4 hL4 hP4 => ?_
  dsimp only [List.map, EvVal.eval]
  have h4_pres2 : ∀ o n, (o + n ≤ 10032 ∨ (10416 ≤ o ∧ o + n ≤ 27120) ∨ 28272 ≤ o) → (s4.drop o).take n = (s2.drop o).take n := fun o n hd =>
    (hP4 o n (by omega)).trans ((drop_take_memcpy_disjoint hL3a (by decide) (by decide) (by omega)).trans
      ((drop_take_memcpy_disjoint hL3 (by decide) (by decide) (by omega)).trans
        (hP3 o n (by omega))))
  have h4_pk1 : (s4.drop 27120).take 384 = pk2_1 := by
    rw [hP4 27120 384 (Or.inr (by decide))]
    have ha := drop_take_updateBytes_eq (updateBytes s3 27888 ((s3.drop 10032).take 384))
      (((updateBytes s3 27888 ((s3.drop 10032).take 384)).drop 27888).take 384) 27120 (by rw [List.length_take, List.length_drop, hL3a]; decide)
    rw [List.length_take, List.length_drop, hL3a, Nat.min_eq_left (by decide)] at ha
    have hb := drop_take_updateBytes_eq s3 ((s3.drop 10032).take 384) 27888 (by rw [List.length_take, List.length_drop, hL3]; decide)
    rw [List.length_take, List.length_drop, hL3, Nat.min_eq_left (by decide)] at hb
    exact ha.trans (hb.trans hEnc1)
  -- b232 -> b233 (ser12 tHat 2: 0x4810 -> 0x2730)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full s4]) (F := F)
    (Stop := fun out m' => ∃ s5, out = .jump 233 [.int .w64 outPtr] regs ∧ m' = [.init base .full s5] ∧ s5.length = 29968 ∧
      (s5.drop 0x2730).take 384 = pk2_2 ∧
      (∀ o n, o + n ≤ 0x2730 ∨ 0x28b0 ≤ o → (s5.drop o).take n = (s4.drop o).take n))
    (by simpa only [show ¬(2 = 1) by decide, ↓reduceIte] using (ser12_b230_b232 (idx := 2) (Or.inr rfl) hL4
      ((h4_pres2 _ _ (Or.inr (Or.inl (by decide)))).trans ((h2_pres0 _ _ (Or.inr (Or.inl (by decide)))).trans (by simpa using hT 2))) fun s5 hL5 hCh5 hP5 =>
      .done _ _ _ _ ⟨s5, rfl, rfl, hL5, ser12_result_eq hL5 (by decide) (hTMath 2).1 (by decide) (hTMath 2).2.1 (hTMath 2).2.2 hCh5, hP5⟩))
    (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s5, hEq, rfl, hL5, hEnc2, hP5⟩; cases hEq
  rw [interpBufMem_init1]
  -- b233: memcpy(27888,10032,384), memcpy(27504,27888,384), memcpy(15856,8464,1568),
  --       copy rho->15792 & hPk->15824, zero [17424..17808) -> b234
  refine arm64WpPromotedBlock_step_blk_kept (bid := 233) rfl ?_
  rw [show ([.int .w64 outPtr] : List Val).reverse = ([.val (.int .w64 outPtr)] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 11) (dstOff := 27888) (srcOff := 10032) (n := 384) hCalls hAb0 hAlign hBase hL5 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  have hL5a : (updateBytes s5 27888 ((s5.drop 10032).take 384)).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL5]; decide), hL5]
  refine step_pure_memcpy_stack (i := 10) (dstOff := 27504) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign hBase hL5a (by rfl) (by decide) (by decide) (Or.inl (by decide)) ?_
  set s5b := updateBytes (updateBytes s5 27888 ((s5.drop 10032).take 384)) 27504 (((updateBytes s5 27888 ((s5.drop 10032).take 384)).drop 27888).take 384)
  have hL5b : s5b.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL5a]; decide), hL5a]
  refine step_pure_memcpy_stack (i := 9) (dstOff := 15856) (srcOff := 8464) (n := 1568) hCalls hAb0 hAlign hBase hL5b (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  set s6 := updateBytes s5b 15856 ((s5b.drop 8464).take 1568)
  have hL6 : s6.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL5b]; decide), hL5b]
  have h6_pres4 : ∀ o n, (o + n ≤ 10032 ∨ (10416 ≤ o ∧ o + n ≤ 15856) ∨ (17424 ≤ o ∧ o + n ≤ 27504) ∨ 28272 ≤ o) → (s6.drop o).take n = (s4.drop o).take n := fun o n hd =>
    (drop_take_memcpy_disjoint hL5b (by decide) (by decide) (by omega)).trans
      ((drop_take_memcpy_disjoint hL5a (by decide) (by decide) (by omega)).trans
        ((drop_take_memcpy_disjoint hL5 (by decide) (by decide) (by omega)).trans
          (hP5 o n (by omega))))
  have h6_rho : (s6.drop 29072).take 32 = rho := (h6_pres4 29072 32 (Or.inr (Or.inr (Or.inr (by decide))))).trans ((h4_pres2 29072 32 (Or.inr (Or.inr (by decide)))).trans ((h2_pres0 29072 32 (Or.inr (Or.inr (by decide)))).trans hRho))
  have h6_hPk : (s6.drop 29104).take 32 = hPk := (h6_pres4 29104 32 (Or.inr (Or.inr (Or.inr (by decide))))).trans ((h4_pres2 29104 32 (Or.inr (Or.inr (by decide)))).trans ((h2_pres0 29104 32 (Or.inr (Or.inr (by decide)))).trans hHPk))
  obtain ⟨hRlo, hRhi, hRcat⟩ := leBytes128_lo_hi hRhoLen
  obtain ⟨hHlo, hHhi, hHcat⟩ := leBytes128_lo_hi hHPkLen
  let s7 := updateBytes (updateBytes s6 15792 rho) 15824 hPk
  have hL6a : (updateBytes s6 15792 rho).length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRhoLen, hL6]; decide), hL6]
  have hL7 : s7.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHPkLen, hL6a]; decide), hL6a]
  refine step_ev_prefix_zero_br (lo := 17424) (hi := 17808) (stackMid := s7)
    (loads := [.val (.v128 (lo128 rho)), .val (.v128 (hi128 rho)), .val (.v128 (lo128 hPk)), .val (.v128 (hi128 hPk))])
    (prefixEvs :=
      [.load .w128 (.ptr 29072#64) (.val (.v128 (lo128 rho))),
       .load .w128 (.ptr 29088#64) (.val (.v128 (hi128 rho))),
       .load .w128 (.ptr 29104#64) (.val (.v128 (lo128 hPk))),
       .store .w128 (.ptr 15792#64) (.val (.v128 (lo128 rho))),
       .load .w128 (.ptr 29120#64) (.val (.v128 (hi128 hPk))),
       .store .w128 (.ptr 15808#64) (.val (.v128 (hi128 rho))),
       .store .w128 (.ptr 15840#64) (.val (.v128 (hi128 hPk))),
       .store .w128 (.ptr 15824#64) (.val (.v128 (lo128 hPk)))])
    (outArgs := [.val (.int .w64 0#64), .ptr 15792#64, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 outPtr), .ptr 15872#64, .ptr 17424#64])
    hAb0 hAlign hL7 (by decide) (by rfl) (by rfl) (by rfl) (fun tailEvs m' hTail => by
      dsimp only [List.cons_append, List.nil_append]
      refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s6 29072 (lo128 rho) (by rw [hL6]; decide) (by rw [hL6]; decide) (by rw [hRlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h6_rho (by decide))) ?_
      refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s6 29088 (hi128 rho) (by rw [hL6]; decide) (by rw [hL6]; decide) (by rw [hRhi]; exact drop_take_subslice (sub := 16) (n := 16) h6_rho (by decide))) ?_
      refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s6 29104 (lo128 hPk) (by rw [hL6]; decide) (by rw [hL6]; decide) (by rw [hHlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h6_hPk (by decide))) ?_
      refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s6 15792 .w128 (.v128 (lo128 rho)) (by rw [hL6]; decide) (by rw [hL6]; decide)) ?_
      let s6_1 := updateBytes s6 15792 (leBytes128 (lo128 rho))
      let s6_2 := updateBytes s6_1 15808 (leBytes128 (hi128 rho))
      let s6_3 := updateBytes s6_2 15840 (leBytes128 (hi128 hPk))
      have hl1 : s6_1.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRlo, List.length_take, hRhoLen, hL6]; decide), hL6]
      have h6a_hPk : (s6_1.drop 29104).take 32 = hPk :=
        (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRlo, List.length_take, hRhoLen, hL6]; decide) (Or.inr (by rw [hRlo, List.length_take, hRhoLen]; decide))).trans h6_hPk
      refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s6_1 29120 (hi128 hPk) (by rw [hl1]; decide) (by rw [hl1]; decide) (by rw [hHhi]; exact drop_take_subslice (sub := 16) (n := 16) h6a_hPk (by decide))) ?_
      refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s6_1 15808 .w128 (.v128 (hi128 rho)) (by rw [hl1]; decide) (by rw [hl1]; decide)) ?_
      have hl2 : s6_2.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hRhi, List.length_take, List.length_drop, hRhoLen, hl1]; decide), hl1]
      refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s6_2 15840 .w128 (.v128 (hi128 hPk)) (by rw [hl2]; decide) (by rw [hl2]; decide)) ?_
      have hl3 : s6_3.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [hHhi, List.length_take, List.length_drop, hHPkLen, hl2]; decide), hl2]
      refine .store (i := 0) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using bufCell_write_init_w base s6_3 15824 .w128 (.v128 (lo128 hPk)) (by rw [hl3]; decide) (by rw [hl3]; decide)) ?_
      simp only [BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append]
      rw [show updateBytes s6_3 15824 (leBytes128 (lo128 hPk)) = s7 from by
        dsimp only [s6_3, s6_2, s6_1]
        rw [updateBytes_pair16 s6 15792 rho hL6 hRhoLen (by decide)]
        rw [updateBytes_comm (updateBytes s6 15792 rho) _ _ 15840 15824 (by rw [hHhi, List.length_take, List.length_drop, hHPkLen, hL6a]; decide) (by rw [hHlo, List.length_take, hHPkLen, hL6a]; decide) (Or.inr (by rw [hHlo, List.length_take, hHPkLen]; decide))]
        exact updateBytes_pair16 (updateBytes s6 15792 rho) 15824 hPk hL6a hHPkLen (by decide)]
      exact hTail)
    fun s8 hL8 hP8 => ?_
  dsimp only [List.map, EvVal.eval]
  have h8_pres6 : ∀ o n, (o + n ≤ 15792 ∨ (15856 ≤ o ∧ o + n ≤ 17424) ∨ 17808 ≤ o) → (s8.drop o).take n = (s6.drop o).take n := fun o n hd =>
    (hP8 o n (by omega)).trans ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hHPkLen, hL6a]; decide) (by rw [hHPkLen]; omega)).trans
      (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hRhoLen, hL6]; decide) (by rw [hRhoLen]; omega)))
  refine hNext s8 hL8
    ((h8_pres6 10000 32 (Or.inl (by decide))).trans ((h6_pres4 10000 32 (Or.inl (by decide))).trans ((h4_pres2 10000 32 (Or.inl (by decide))).trans ((h2_pres0 10000 32 (Or.inl (by decide))).trans hZ))))
    ((hP8 15792 32 (Or.inl (by decide))).trans ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [hHPkLen, hL6a]; decide) (Or.inl (by decide))).trans (by
      have h := drop_take_updateBytes_eq s6 rho 15792 (by rw [hRhoLen, hL6]; decide); rwa [hRhoLen] at h)))
    ((hP8 15824 32 (Or.inl (by decide))).trans (by
      have h := drop_take_updateBytes_eq (updateBytes s6 15792 rho) hPk 15824 (by rw [hHPkLen, hL6a]; decide); rwa [hHPkLen] at h))
    (fun c => (h8_pres6 _ _ (Or.inr (Or.inl (by omega)))).trans (by
      have hMc := drop_take_updateBytes_eq s5b ((s5b.drop 8464).take 1568) 15856 (by rw [List.length_take, List.length_drop, hL5b]; decide)
      rw [List.length_take, List.length_drop, hL5b, Nat.min_eq_left (by decide)] at hMc
      have hSub := drop_take_subslice hMc (sub := 512 * c.1) (n := 512) (by omega)
      rw [show 15856 + 512 * c.1 = 0x3df0 + 512 * c.1 from rfl] at hSub
      rw [hSub, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
      have h5b_pres : (s5b.drop (8464 + 512 * c.1)).take 512 = (stack0.drop (0x2110 + 512 * c.1)).take 512 :=
        (drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL5a]; decide) (Or.inl (by omega))).trans
          ((drop_take_updateBytes_disjoint _ _ _ _ _ (by rw [List.length_take, List.length_drop, hL5]; decide) (Or.inl (by omega))).trans
            ((hP5 _ _ (Or.inl (by omega))).trans ((h4_pres2 _ _ (Or.inl (by omega))).trans (h2_pres0 _ _ (Or.inl (by omega))))))
      exact h5b_pres.trans (hS c)))
    (by
      have hp0 : (s8.drop 26736).take 384 = pk2_0 :=
        (h8_pres6 _ _ (Or.inr (Or.inr (by decide)))).trans ((h6_pres4 _ _ (Or.inr (Or.inr (Or.inl (by decide))))).trans ((h4_pres2 _ _ (Or.inr (Or.inl (by decide)))).trans h2_pk0))
      have hp1 : (s8.drop 27120).take 384 = pk2_1 :=
        (h8_pres6 _ _ (Or.inr (Or.inr (by decide)))).trans ((h6_pres4 _ _ (Or.inr (Or.inr (Or.inl (by decide))))).trans h4_pk1)
      have hp2 : (s8.drop 27504).take 384 = pk2_2 := by
        rw [h8_pres6 _ _ (Or.inr (Or.inr (by decide))),
            drop_take_memcpy_disjoint hL5b (by decide) (by decide) (Or.inr (by decide))]
        have ha := drop_take_updateBytes_eq (updateBytes s5 27888 ((s5.drop 10032).take 384))
          (((updateBytes s5 27888 ((s5.drop 10032).take 384)).drop 27888).take 384) 27504 (by rw [List.length_take, List.length_drop, hL5a]; decide)
        rw [List.length_take, List.length_drop, hL5a, Nat.min_eq_left (by decide)] at ha
        have hb := drop_take_updateBytes_eq s5 ((s5.drop 10032).take 384) 27888 (by rw [List.length_take, List.length_drop, hL5]; decide)
        rw [List.length_take, List.length_drop, hL5, Nat.min_eq_left (by decide)] at hb
        exact ha.trans (hb.trans hEnc2)
      exact drop_take_concat (drop_take_concat hp0 hp1) hp2)

private theorem ptsTo_merge_keypair_out (outPtr : BitVec 64)
    (dk0 dk1 dk2 pk2 rho hPk z : List (BitVec 8))
    (hDk0 : dk0.length = 384) (hDk1 : dk1.length = 384) (hDk2 : dk2.length = 384)
    (hPk2 : pk2.length = 1152) (hRho : rho.length = 32) (hHPk : hPk.length = 32) (hZ : z.length = 32) :
    (ptsTo outPtr .full dk0 ∗ ptsTo (outPtr + 384#64) .full dk1 ∗ ptsTo (outPtr + 768#64) .full dk2 ∗
     ptsTo (outPtr + 1152#64) .full pk2 ∗
     ptsTo (outPtr + 2304#64) .full (leBytes128 (lo128 rho)) ∗ ptsTo (outPtr + 2320#64) .full (leBytes128 (hi128 rho)) ∗
     ptsTo (outPtr + 2336#64) .full (leBytes128 (lo128 hPk)) ∗ ptsTo (outPtr + 2352#64) .full (leBytes128 (hi128 hPk)) ∗
     ptsTo (outPtr + 2368#64) .full (leBytes128 (lo128 z)) ∗ ptsTo (outPtr + 2384#64) .full (leBytes128 (hi128 z))) =
    ptsTo outPtr .full (dk0 ++ dk1 ++ dk2 ++ pk2 ++ rho ++ hPk ++ z) := by
  obtain ⟨hRlo, hRhi, hRcat⟩ := leBytes128_lo_hi hRho
  obtain ⟨hHlo, hHhi, hHcat⟩ := leBytes128_lo_hi hHPk
  obtain ⟨hZlo, hZhi, hZcat⟩ := leBytes128_lo_hi hZ
  have h16R0 : (leBytes128 (lo128 rho)).length = 16 := by rw [hRlo, List.length_take, hRho]; decide
  have h16R1 : (leBytes128 (hi128 rho)).length = 16 := by rw [hRhi, List.length_take, List.length_drop, hRho]; decide
  have h16H0 : (leBytes128 (lo128 hPk)).length = 16 := by rw [hHlo, List.length_take, hHPk]; decide
  have h16H1 : (leBytes128 (hi128 hPk)).length = 16 := by rw [hHhi, List.length_take, List.length_drop, hHPk]; decide
  have h16Z0 : (leBytes128 (lo128 z)).length = 16 := by rw [hZlo, List.length_take, hZ]; decide
  have h16Z1 : (leBytes128 (hi128 z)).length = 16 := by rw [hZhi, List.length_take, List.length_drop, hZ]; decide
  have hR : ptsTo (outPtr + 2304#64) .full (leBytes128 (lo128 rho)) ∗ ptsTo (outPtr + 2320#64) .full (leBytes128 (hi128 rho)) =
      ptsTo (outPtr + 2304#64) .full rho := by
    have h := AtomSep.ptsTo_append (addr := outPtr + 2304#64) (dq := .full)
      (bs1 := leBytes128 (lo128 rho)) (bs2 := leBytes128 (hi128 rho)) (by rw [h16R0, h16R1]; decide)
    rw [hRcat, h16R0, BitVec.add_assoc] at h; exact h.symm
  have hH : ptsTo (outPtr + 2336#64) .full (leBytes128 (lo128 hPk)) ∗ ptsTo (outPtr + 2352#64) .full (leBytes128 (hi128 hPk)) =
      ptsTo (outPtr + 2336#64) .full hPk := by
    have h := AtomSep.ptsTo_append (addr := outPtr + 2336#64) (dq := .full)
      (bs1 := leBytes128 (lo128 hPk)) (bs2 := leBytes128 (hi128 hPk)) (by rw [h16H0, h16H1]; decide)
    rw [hHcat, h16H0, BitVec.add_assoc] at h; exact h.symm
  have hZm : ptsTo (outPtr + 2368#64) .full (leBytes128 (lo128 z)) ∗ ptsTo (outPtr + 2384#64) .full (leBytes128 (hi128 z)) =
      ptsTo (outPtr + 2368#64) .full z := by
    have h := AtomSep.ptsTo_append (addr := outPtr + 2368#64) (dq := .full)
      (bs1 := leBytes128 (lo128 z)) (bs2 := leBytes128 (hi128 z)) (by rw [h16Z0, h16Z1]; decide)
    rw [hZcat, h16Z0, BitVec.add_assoc] at h; exact h.symm
  have hFull : ptsTo outPtr .full (dk0 ++ dk1 ++ dk2 ++ pk2 ++ rho ++ hPk ++ z) =
      (ptsTo outPtr .full dk0 ∗ ptsTo (outPtr + 384#64) .full dk1 ∗ ptsTo (outPtr + 768#64) .full dk2 ∗
       ptsTo (outPtr + 1152#64) .full pk2 ∗ ptsTo (outPtr + 2304#64) .full rho ∗
       ptsTo (outPtr + 2336#64) .full hPk ∗ ptsTo (outPtr + 2368#64) .full z) := by
    simp only [List.append_assoc]
    rw [AtomSep.ptsTo_append (by simp only [List.length_append, hDk0, hDk1, hDk2, hPk2, hRho, hHPk, hZ]; decide), hDk0]
    rw [AtomSep.ptsTo_append (by simp only [List.length_append, hDk1, hDk2, hPk2, hRho, hHPk, hZ]; decide), hDk1]
    rw [AtomSep.ptsTo_append (by simp only [List.length_append, hDk2, hPk2, hRho, hHPk, hZ]; decide), hDk2]
    rw [AtomSep.ptsTo_append (by simp only [List.length_append, hPk2, hRho, hHPk, hZ]; decide), hPk2]
    rw [AtomSep.ptsTo_append (by simp only [List.length_append, hRho, hHPk, hZ]; decide), hRho]
    rw [AtomSep.ptsTo_append (by simp only [hHPk, hZ]; decide), hHPk]
    simp only [BitVec.add_assoc]; rfl
  rw [hFull, ← hR, ← hH, ← hZm]
  simp only [AtomSep.sepConj_assoc]

private theorem partB_grp3_b234_to_ret {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base outPtr : BitVec 64} {pk2 rho hPk z : List (BitVec 8)} {sHat : Fin 3 → Poly16} {sHatF : Array Poly}
    {stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx) (hAb0 : ab 0 = base) (hAlign : base.toNat % 16 = 0)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hOutBnd : outPtr.toNat + 2400 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 29968) (hPk2Len : pk2.length = 1152)
    (hRhoLen : rho.length = 32) (hHPkLen : hPk.length = 32) (hZLen : z.length = 32)
    (hZ : (stack0.drop 10000).take 32 = z)
    (hRho : (stack0.drop 15792).take 32 = rho)
    (hHPk : (stack0.drop 15824).take 32 = hPk)
    (hS : ∀ c : Fin 3, (stack0.drop (0x3df0 + 512 * c.1)).take 512 = poly16VecBytes (sHat c))
    (hPk2 : (stack0.drop 26736).take 1152 = pk2)
    (hSMath : ∀ c : Fin 3, PolyBounded16 1664 (sHat c) ∧ PolyRepresents (sHat c) (sHatF.getD c.1 zeroPoly) ∧
      ∀ idx < 256, (sHatF.getD c.1 zeroPoly).getD idx 0 < mlkemQ)
    (hPost : (ptsTo outPtr .full (byteEncode 12 (sHatF.getD 0 zeroPoly) ++
        byteEncode 12 (sHatF.getD 1 zeroPoly) ++ byteEncode 12 (sHatF.getD 2 zeroPoly) ++
        pk2 ++ rho ++ hPk ++ z) ∗ F) ⊢ post [.int .w64 (outPtr + 1152#64)]) :
    (ptsTo base .full stack0 ∗ ptsToUninit outPtr 2400 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 234
        [.int .w64 0#64, .int .w64 (base + 15792#64), .v128 (dup8x16 3329#16), .int .w64 outPtr,
         .int .w64 (base + 15872#64), .int .w64 (base + 17424#64)] regs := by
  let dk0 := byteEncode 12 (sHatF.getD 0 zeroPoly)
  let dk1 := byteEncode 12 (sHatF.getD 1 zeroPoly)
  let dk2 := byteEncode 12 (sHatF.getD 2 zeroPoly)
  have hDk0L : dk0.length = 384 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncode_length 12 _
  have hDk1L : dk1.length = 384 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncode_length 12 _
  have hDk2L : dk2.length = 384 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncode_length 12 _
  -- Split ptsToUninit outPtr 2400 into 4 memcpyUninit chunks + 6 × 16B tail cells
  let tailOut := ptsToUninit (outPtr + 2304#64) 16 ∗ ptsToUninit (outPtr + 2320#64) 16 ∗
    ptsToUninit (outPtr + 2336#64) 16 ∗ ptsToUninit (outPtr + 2352#64) 16 ∗
    ptsToUninit (outPtr + 2368#64) 16 ∗ ptsToUninit (outPtr + 2384#64) 16
  have hSplitOut : ptsToUninit outPtr 2400 =
      (ptsToUninit outPtr 384 ∗ ptsToUninit (outPtr + 384#64) 384 ∗
       ptsToUninit (outPtr + 768#64) 384 ∗ ptsToUninit (outPtr + 1152#64) 1152 ∗ tailOut) := by
    rw [show (2400 : Nat) = 384 + (384 + (384 + (1152 + (16 + (16 + (16 + (16 + (16 + 16)))))))) from rfl]
    repeat rw [AtomSep.ptsToUninit_split _ _ _ (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hSplitOut]
  -- b234 -> b235 (ser12 sHat 0: 0x3df0 -> 0x4410)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full stack0])
    (Stop := fun out m' => ∃ s1, out = .jump 235 [.int .w64 (base + 15792#64), .int .w64 outPtr] regs ∧
      m' = [.init base .full s1] ∧ s1.length = 29968 ∧ (s1.drop 0x4410).take 384 = dk0 ∧
      (∀ o n, o + n ≤ 0x4410 ∨ 0x4590 ≤ o → (s1.drop o).take n = (stack0.drop o).take n))
    (ser12_b234 hLen0 (by simpa using hS 0) fun s1 hL1 hCh1 hP1 =>
      .done _ _ _ _ ⟨s1, rfl, rfl, hL1, ser12_result_eq hL1 (by decide) (hSMath 0).1 (by decide) (hSMath 0).2.1 (hSMath 0).2.2 hCh1, hP1⟩)
    (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s1, hEq, rfl, hL1, hEnc0, hP1⟩; cases hEq
  rw [interpBufMem_init1]
  -- b235: memcpy(27888, 17424, 384), memcpyUninit(outPtr, 27888, 384), zero [17424..17808) -> b236
  refine arm64WpPromotedBlock_step_blk_kept (bid := 235) rfl ?_
  rw [show ([.int .w64 (base + 15792#64), .int .w64 outPtr] : List Val).reverse =
      ([.val (.int .w64 outPtr), .ptr 15792#64] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 11) (dstOff := 27888) (srcOff := 17424) (n := 384) hCalls hAb0 hAlign hBase hL1 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  set s1a := updateBytes s1 27888 ((s1.drop 17424).take 384)
  have hL1a : s1a.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL1]; decide), hL1]
  have h1a_dk0 : (s1a.drop 27888).take 384 = dk0 := by
    have h := drop_take_updateBytes_eq s1 ((s1.drop 17424).take 384) 27888 (by rw [List.length_take, List.length_drop, hL1]; decide)
    rw [List.length_take, List.length_drop, hL1, Nat.min_eq_left (by decide)] at h; exact h.trans hEnc0
  let F235 := ptsToUninit (outPtr + 384#64) 384 ∗ ptsToUninit (outPtr + 768#64) 384 ∗ ptsToUninit (outPtr + 1152#64) 1152 ∗ tailOut ∗ F
  refine Entails.trans (Q := ptsToUninit outPtr 384 ∗ ptsTo base .full s1a ∗ F235) (by dsimp only [F235]; sep_perm)
    (step_pure_memcpy_uninit (outDst := outPtr) (F := F235) (i := 7) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign (by omega) hBase hL1a (by rfl) (by decide) ?_)
  rw [h1a_dk0]
  refine Entails.trans (Q := ptsTo base .full s1a ∗ (ptsTo outPtr .full dk0 ∗ F235)) (by sep_perm)
    (step_zero_br (F := ptsTo outPtr .full dk0 ∗ F235) (lo := 17424) (hi := 17808)
      (outArgs := [.val (.int .w64 0#64), .ptr 15792#64, .ptr 17424#64, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 outPtr), .ptr 16384#64])
      hAb0 hAlign hL1a (by decide) (by rfl) (by decide) (by rfl) fun s2 hL2 hP2 => ?_)
  dsimp only [List.map, EvVal.eval]
  have h2_pres0 : ∀ o n, (o + n ≤ 17424 ∨ (17808 ≤ o ∧ o + n ≤ 27888)) → (s2.drop o).take n = (stack0.drop o).take n := fun o n hd =>
    (hP2 o n (by omega)).trans ((drop_take_memcpy_disjoint hL1 (by decide) (by decide) (by omega)).trans
      (hP1 o n (by omega)))
  -- b236 -> b237 (ser12 sHat 1: 0x3ff0 -> 0x4410)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full s2])
    (Stop := fun out m' => ∃ s3, out = .jump 237 [.int .w64 (base + 15792#64), .int .w64 outPtr] regs ∧
      m' = [.init base .full s3] ∧ s3.length = 29968 ∧ (s3.drop 0x4410).take 384 = dk1 ∧
      (∀ o n, o + n ≤ 0x4410 ∨ 0x4590 ≤ o → (s3.drop o).take n = (s2.drop o).take n))
    (by simpa only [↓reduceIte] using (ser12_b236_b238 (idx := 1) (Or.inl rfl) hL2
      ((h2_pres0 _ _ (Or.inl (by decide))).trans (by simpa using hS 1)) fun s3 hL3 hCh3 hP3 =>
      .done _ _ _ _ ⟨s3, rfl, rfl, hL3, ser12_result_eq hL3 (by decide) (hSMath 1).1 (by decide) (hSMath 1).2.1 (hSMath 1).2.2 hCh3, hP3⟩))
    (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s3, hEq, rfl, hL3, hEnc1, hP3⟩; cases hEq
  rw [interpBufMem_init1]
  -- b237: memcpy(27888, 17424, 384), memcpyUninit(outPtr+384, 27888, 384), zero [17424..17808) -> b238
  refine arm64WpPromotedBlock_step_blk_kept (bid := 237) rfl ?_
  rw [show ([.int .w64 (base + 15792#64), .int .w64 outPtr] : List Val).reverse =
      ([.val (.int .w64 outPtr), .ptr 15792#64] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 11) (dstOff := 27888) (srcOff := 17424) (n := 384) hCalls hAb0 hAlign hBase hL3 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  set s3a := updateBytes s3 27888 ((s3.drop 17424).take 384)
  have hL3a : s3a.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL3]; decide), hL3]
  have h3a_dk1 : (s3a.drop 27888).take 384 = dk1 := by
    have h := drop_take_updateBytes_eq s3 ((s3.drop 17424).take 384) 27888 (by rw [List.length_take, List.length_drop, hL3]; decide)
    rw [List.length_take, List.length_drop, hL3, Nat.min_eq_left (by decide)] at h; exact h.trans hEnc1
  let F237 := ptsTo outPtr .full dk0 ∗ ptsToUninit (outPtr + 768#64) 384 ∗ ptsToUninit (outPtr + 1152#64) 1152 ∗ tailOut ∗ F
  refine Entails.trans (Q := ptsToUninit (outPtr + 384#64) 384 ∗ ptsTo base .full s3a ∗ F237) (by dsimp only [F237, F235]; sep_perm)
    (step_pure_memcpy_uninit (outDst := outPtr + 384#64) (F := F237) (i := 7) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign
      (bv64_add_toNat_le hOutBnd (by decide)) hBase hL3a (by rfl) (by decide) ?_)
  rw [h3a_dk1]
  refine Entails.trans (Q := ptsTo base .full s3a ∗ (ptsTo (outPtr + 384#64) .full dk1 ∗ F237)) (by sep_perm)
    (step_zero_br (F := ptsTo (outPtr + 384#64) .full dk1 ∗ F237) (lo := 17424) (hi := 17808)
      (outArgs := [.val (.int .w64 0#64), .ptr 15792#64, .ptr 17424#64, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 outPtr), .ptr 16896#64])
      hAb0 hAlign hL3a (by decide) (by rfl) (by decide) (by rfl) fun s4 hL4 hP4 => ?_)
  dsimp only [List.map, EvVal.eval]
  have h4_pres0 : ∀ o n, (o + n ≤ 17424 ∨ (17808 ≤ o ∧ o + n ≤ 27888)) → (s4.drop o).take n = (stack0.drop o).take n := fun o n hd =>
    (hP4 o n (by omega)).trans ((drop_take_memcpy_disjoint hL3 (by decide) (by decide) (by omega)).trans
      ((hP3 o n (by omega)).trans (h2_pres0 o n hd)))
  -- b238 -> b239 (ser12 sHat 2: 0x41f0 -> 0x4410)
  rw [← interpBufMem_init1]
  refine arm64WpPromotedBlock_of_bufReaches_kept (m := [.init base .full s4])
    (Stop := fun out m' => ∃ s5, out = .jump 239 [.int .w64 (base + 15792#64), .int .w64 outPtr] regs ∧
      m' = [.init base .full s5] ∧ s5.length = 29968 ∧ (s5.drop 0x4410).take 384 = dk2 ∧
      (∀ o n, o + n ≤ 0x4410 ∨ 0x4590 ≤ o → (s5.drop o).take n = (s4.drop o).take n))
    (by simpa only [show ¬(2 = 1) by decide, ↓reduceIte] using (ser12_b236_b238 (idx := 2) (Or.inr rfl) hL4
      ((h4_pres0 _ _ (Or.inl (by decide))).trans (by simpa using hS 2)) fun s5 hL5 hCh5 hP5 =>
      .done _ _ _ _ ⟨s5, rfl, rfl, hL5, ser12_result_eq hL5 (by decide) (hSMath 2).1 (by decide) (hSMath 2).2.1 (hSMath 2).2.2 hCh5, hP5⟩))
    (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s5, hEq, rfl, hL5, hEnc2, hP5⟩; cases hEq
  rw [interpBufMem_init1]
  -- b239: memcpy(27888,17424,384), memcpyUninit(outPtr+768,27888,384), memcpyUninit(outPtr+1152,26736,1152),
  --       6× w128 stores (rho, hPk, z) -> outPtr+2304..2400, Term.ret [24]
  refine arm64WpPromotedBlock_step_blk_kept (bid := 239) rfl ?_
  rw [show ([.int .w64 (base + 15792#64), .int .w64 outPtr] : List Val).reverse =
      ([.val (.int .w64 outPtr), .ptr 15792#64] : List EvVal).map (EvVal.eval base) from rfl]
  refine step_pure_memcpy_stack (i := 8) (dstOff := 27888) (srcOff := 17424) (n := 384) hCalls hAb0 hAlign hBase hL5 (by rfl) (by decide) (by decide) (Or.inr (by decide)) ?_
  set s5a := updateBytes s5 27888 ((s5.drop 17424).take 384)
  have hL5a : s5a.length = 29968 := by rw [updateBytes_length _ _ _ (by rw [List.length_take, List.length_drop, hL5]; decide), hL5]
  have h5a_dk2 : (s5a.drop 27888).take 384 = dk2 := by
    have h := drop_take_updateBytes_eq s5 ((s5.drop 17424).take 384) 27888 (by rw [List.length_take, List.length_drop, hL5]; decide)
    rw [List.length_take, List.length_drop, hL5, Nat.min_eq_left (by decide)] at h; exact h.trans hEnc2
  have h5a_pres0 : ∀ o n, (o + n ≤ 17424 ∨ (17808 ≤ o ∧ o + n ≤ 27888)) → (s5a.drop o).take n = (stack0.drop o).take n := fun o n hd =>
    (drop_take_memcpy_disjoint hL5 (by decide) (by decide) (by omega)).trans
      ((hP5 o n (by omega)).trans (h4_pres0 o n hd))
  let F239a := ptsTo outPtr .full dk0 ∗ ptsTo (outPtr + 384#64) .full dk1 ∗ ptsToUninit (outPtr + 1152#64) 1152 ∗ tailOut ∗ F
  refine Entails.trans (Q := ptsToUninit (outPtr + 768#64) 384 ∗ ptsTo base .full s5a ∗ F239a) (by dsimp only [F239a, F237]; sep_perm)
    (step_pure_memcpy_uninit (outDst := outPtr + 768#64) (F := F239a) (i := 7) (srcOff := 27888) (n := 384) hCalls hAb0 hAlign
      (bv64_add_toNat_le hOutBnd (by decide)) hBase hL5a (by rfl) (by decide) ?_)
  rw [h5a_dk2]
  let F239b := ptsTo outPtr .full dk0 ∗ ptsTo (outPtr + 384#64) .full dk1 ∗ ptsTo (outPtr + 768#64) .full dk2 ∗ tailOut ∗ F
  refine Entails.trans (Q := ptsToUninit (outPtr + 1152#64) 1152 ∗ ptsTo base .full s5a ∗ F239b) (by dsimp only [F239b, F239a]; sep_perm)
    (step_pure_memcpy_uninit (outDst := outPtr + 1152#64) (F := F239b) (i := 7) (srcOff := 26736) (n := 1152) hCalls hAb0 hAlign
      (bv64_add_toNat_le hOutBnd (by decide)) hBase hL5a (by rfl) (by decide) ?_)
  rw [(h5a_pres0 26736 1152 (Or.inr (by decide))).trans hPk2]
  -- ops 25..54: 6 w128 loads from s5a, 6 w128 stores to outPtr+2304..2384, Term.ret [24]
  obtain ⟨hRlo, hRhi, hRcat⟩ := leBytes128_lo_hi hRhoLen
  obtain ⟨hHlo, hHhi, hHcat⟩ := leBytes128_lo_hi hHPkLen
  obtain ⟨hZlo, hZhi, hZcat⟩ := leBytes128_lo_hi hZLen
  let m0 : BufMem :=
    [.init base .full s5a,
     .uninit (outPtr + 2304#64) 16, .uninit (outPtr + 2320#64) 16,
     .uninit (outPtr + 2336#64) 16, .uninit (outPtr + 2352#64) 16,
     .uninit (outPtr + 2368#64) 16, .uninit (outPtr + 2384#64) 16]
  let m1 : BufMem :=
    [.init base .full s5a,
     .init (outPtr + 2304#64) .full (leBytes128 (lo128 rho)), .init (outPtr + 2320#64) .full (leBytes128 (hi128 rho)),
     .init (outPtr + 2336#64) .full (leBytes128 (lo128 hPk)), .init (outPtr + 2352#64) .full (leBytes128 (hi128 hPk)),
     .init (outPtr + 2368#64) .full (leBytes128 (lo128 z)), .init (outPtr + 2384#64) .full (leBytes128 (hi128 z))]
  have h5a_rho := (h5a_pres0 15792 32 (Or.inl (by decide))).trans hRho
  have h5a_hPk := (h5a_pres0 15824 32 (Or.inl (by decide))).trans hHPk
  have h5a_z := (h5a_pres0 10000 32 (Or.inl (by decide))).trans hZ
  have hEx239 : ExecMemEvs base m0
      [.load .w128 (.ptr 15792#64) (.val (.v128 (lo128 rho))),
       .load .w128 (.ptr 15808#64) (.val (.v128 (hi128 rho))),
       .load .w128 (.ptr 15824#64) (.val (.v128 (lo128 hPk))),
       .store .w128 (.val (.int .w64 (outPtr + 2336#64))) (.val (.v128 (lo128 hPk))),
       .store .w128 (.val (.int .w64 (outPtr + 2304#64))) (.val (.v128 (lo128 rho))),
       .load .w128 (.ptr 15840#64) (.val (.v128 (hi128 hPk))),
       .store .w128 (.val (.int .w64 (outPtr + 2320#64))) (.val (.v128 (hi128 rho))),
       .load .w128 (.ptr 10000#64) (.val (.v128 (lo128 z))),
       .store .w128 (.val (.int .w64 (outPtr + 2352#64))) (.val (.v128 (hi128 hPk))),
       .load .w128 (.ptr 10016#64) (.val (.v128 (hi128 z))),
       .store .w128 (.val (.int .w64 (outPtr + 2368#64))) (.val (.v128 (lo128 z))),
       .store .w128 (.val (.int .w64 (outPtr + 2384#64))) (.val (.v128 (hi128 z)))] m1 := by
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s5a 15792 (lo128 rho) (by rw [hL5a]; decide) (by rw [hL5a]; decide) (by rw [hRlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h5a_rho (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s5a 15808 (hi128 rho) (by rw [hL5a]; decide) (by rw [hL5a]; decide) (by rw [hRhi]; exact drop_take_subslice (sub := 16) (n := 16) h5a_rho (by decide))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s5a 15824 (lo128 hPk) (by rw [hL5a]; decide) (by rw [hL5a]; decide) (by rw [hHlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h5a_hPk (by decide))) ?_
    refine .store (i := 3) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using BufCell.write_uninit_zero_eq (outPtr + 2336#64) .w128 (.v128 (lo128 hPk))) ?_
    refine .store (i := 1) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using BufCell.write_uninit_zero_eq (outPtr + 2304#64) .w128 (.v128 (lo128 rho))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s5a 15840 (hi128 hPk) (by rw [hL5a]; decide) (by rw [hL5a]; decide) (by rw [hHhi]; exact drop_take_subslice (sub := 16) (n := 16) h5a_hPk (by decide))) ?_
    refine .store (i := 2) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using BufCell.write_uninit_zero_eq (outPtr + 2320#64) .w128 (.v128 (hi128 rho))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s5a 10000 (lo128 z) (by rw [hL5a]; decide) (by rw [hL5a]; decide) (by rw [hZlo]; simpa using drop_take_subslice (sub := 0) (n := 16) h5a_z (by decide))) ?_
    refine .store (i := 4) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using BufCell.write_uninit_zero_eq (outPtr + 2352#64) .w128 (.v128 (hi128 hPk))) ?_
    refine .load (i := 0) rfl (by simpa [EvVal.eval] using bufCell_read_init_w128 base s5a 10016 (hi128 z) (by rw [hL5a]; decide) (by rw [hL5a]; decide) (by rw [hZhi]; exact drop_take_subslice (sub := 16) (n := 16) h5a_z (by decide))) ?_
    refine .store (i := 5) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using BufCell.write_uninit_zero_eq (outPtr + 2368#64) .w128 (.v128 (lo128 z))) ?_
    refine .store (i := 6) rfl (by simpa [EvVal.eval, Val.encodeLE, Val.as128] using BufCell.write_uninit_zero_eq (outPtr + 2384#64) .w128 (.v128 (hi128 z))) ?_
    exact .nil
  let Ftail := ptsTo outPtr .full dk0 ∗ ptsTo (outPtr + 384#64) .full dk1 ∗
    ptsTo (outPtr + 768#64) .full dk2 ∗ ptsTo (outPtr + 1152#64) .full pk2 ∗ F
  have hM0Eq : interpBufMem arm64V4Arch.logic m0 =
      (ptsTo base .full s5a ∗ ptsToUninit (outPtr + 2304#64) 16 ∗ ptsToUninit (outPtr + 2320#64) 16 ∗
       ptsToUninit (outPtr + 2336#64) 16 ∗ ptsToUninit (outPtr + 2352#64) 16 ∗
       ptsToUninit (outPtr + 2368#64) 16 ∗ ptsToUninit (outPtr + 2384#64) 16) := by
    change ptsTo base .full s5a ∗ (ptsToUninit (outPtr + 2304#64) 16 ∗ (ptsToUninit (outPtr + 2320#64) 16 ∗
      (ptsToUninit (outPtr + 2336#64) 16 ∗ (ptsToUninit (outPtr + 2352#64) 16 ∗
      (ptsToUninit (outPtr + 2368#64) 16 ∗ (ptsToUninit (outPtr + 2384#64) 16 ∗ emp)))))) = _
    rw [AtomSep.sepConj_emp]
  have hM1Eq : interpBufMem arm64V4Arch.logic m1 =
      (ptsTo base .full s5a ∗ ptsTo (outPtr + 2304#64) .full (leBytes128 (lo128 rho)) ∗
       ptsTo (outPtr + 2320#64) .full (leBytes128 (hi128 rho)) ∗
       ptsTo (outPtr + 2336#64) .full (leBytes128 (lo128 hPk)) ∗
       ptsTo (outPtr + 2352#64) .full (leBytes128 (hi128 hPk)) ∗
       ptsTo (outPtr + 2368#64) .full (leBytes128 (lo128 z)) ∗
       ptsTo (outPtr + 2384#64) .full (leBytes128 (hi128 z))) := by
    change ptsTo base .full s5a ∗ (ptsTo (outPtr + 2304#64) .full _ ∗ (ptsTo (outPtr + 2320#64) .full _ ∗
      (ptsTo (outPtr + 2336#64) .full _ ∗ (ptsTo (outPtr + 2352#64) .full _ ∗
      (ptsTo (outPtr + 2368#64) .full _ ∗ (ptsTo (outPtr + 2384#64) .full _ ∗ emp)))))) = _
    rw [AtomSep.sepConj_emp]
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic m0 ∗ Ftail)
    (by rw [hM0Eq]; dsimp only [Ftail, F239b, tailOut]; sep_perm) ?_
  refine step_ev_ret (m := m0) (m' := m1) (F := Ftail)
    (loads := [.val (.v128 (lo128 rho)), .val (.v128 (hi128 rho)), .val (.v128 (lo128 hPk)),
               .val (.v128 (hi128 hPk)), .val (.v128 (lo128 z)), .val (.v128 (hi128 z))])
    (retEvs := [.val (.int .w64 (outPtr + 1152#64))]) hAb0 hAlign (by rfl) (by rfl) hEx239 ?_
  dsimp only [List.map, EvVal.eval]
  rw [hM1Eq]
  have hMergeOut := ptsTo_merge_keypair_out outPtr dk0 dk1 dk2 pk2 rho hPk z hDk0L hDk1L hDk2L hPk2Len hRhoLen hHPkLen hZLen
  refine Entails.trans (Q := ptsTo base .full s5a ∗ (ptsTo outPtr .full (dk0 ++ dk1 ++ dk2 ++ pk2 ++ rho ++ hPk ++ z) ∗ F))
    (by rw [← hMergeOut]; dsimp only [Ftail]; sep_perm)
    (Entails.trans (planKeptRes_genKp hAb0 hL5a)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono_right _ hPost)))

/-- Wave 4B Phases 4+5 (`b205..b239 -> ret`) of `generate_keypair_compressed` on ProofLib V5
    under `keptAllocaPlan 29968`.

    Reads the `b205` stack frame (`[0..32) = rho`, `[40..48) = seedPtr`, `[48..56) = outPtr`,
    `[56..64) = base + 0x0ed0`, `[0x0ed0..0x20d0) = A`, `[0x2110..0x2710) = sHat`,
    `[0x4410..0x4a10) = eHat`), computes `tHat = barrett(toStd(A ◦ sHat) + eHat)`, transposes `A`,
    serializes `tHat` (`×2`) and `sHat`, hashes `H(pk) = SHA3-256(pk2 ++ rho)`, writes the exact
    `2400`-byte compressed keypair `(mlkem768Incremental.keyPair seed).toList` to `outPtr`,
    preserves `ptsTo seedPtr dqSeed seed.toList` and `ptsTo zetaBase .discarded zetaAtom.bytes`,
    and reclaims `planKeptRes` (`ptsToUninit (ab 0) 29968`) at `b239` (`Term.ret`). -/
theorem genKpV5_dotSer_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {dqSeed : Dfrac} {base zetaBase seedPtr outPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64}
    {aMat : Fin 3 → Fin 3 → Poly16} {sHat eHat : Fin 3 → Poly16}
    {stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpDotSerCallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hAlign : base.toNat % 16 = 0)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hOutBnd : outPtr.toNat + 2400 ≤ 2 ^ 64)
    (hSym35 : envCtx.symAddr 35 = zetaBase + 134#64)
    (hLen0 : stack0.length = 29968)
    (hRho0 : (stack0.drop 0).take 32 = (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32)
    (hSeedP : (stack0.drop 40).take 8 = leBytes64 seedPtr)
    (hOutP : (stack0.drop 48).take 8 = leBytes64 outPtr)
    (hAPtr : (stack0.drop 56).take 8 = leBytes64 (base + 0x0ed0#64))
    (hA : ∀ r c : Fin 3, (stack0.drop (0x0ed0 + 1536 * r.1 + 512 * c.1)).take 512 = poly16VecBytes (aMat r c))
    (hS : ∀ c : Fin 3, (stack0.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c))
    (hE : ∀ r : Fin 3, (stack0.drop (0x4410 + 512 * r.1)).take 512 = poly16VecBytes (eHat r))
    (haMat : MatRepresents aMat (sampleMatrixWith sampleNtt 3 ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) true))
    (hsHat : Vec3Represents 1664 sHat ((sampleVecCbd2 3 (((sha3_512List (seed.toList.take 32 ++ [3#8])).drop 32).take 32) 0).map polyNtt))
    (heHat : Vec3Represents 1664 eHat ((sampleVecCbd2 3 (((sha3_512List (seed.toList.take 32 ++ [3#8])).drop 32).take 32) 3).map polyNtt))
    (hPost : (ptsTo seedPtr dqSeed seed.toList ∗
              ptsTo outPtr .full (mlkem768Incremental.keyPair seed).toList ∗
              ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      post [.int .w64 (outPtr + 1152#64)]) :
    (ptsTo base .full stack0 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗
     ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 205
        [.int .w64 (base + 30032#64)] regs := by
  let g := sha3_512List (seed.toList.take 32 ++ [3#8])
  let rho := g.take 32
  let sigma := (g.drop 32).take 32
  let aMatF := sampleMatrixWith sampleNtt 3 rho true
  let sHatF := (sampleVecCbd2 3 sigma 0).map polyNtt
  let eHatF := (sampleVecCbd2 3 sigma 3).map polyNtt
  let tHat16 : Fin 3 → Poly16 := fun r =>
    FromSeedMulBase.neonToStdAddBarrett16
      (FromSeedMulBase.neonDot3Poly16 (aMat r 0) (aMat r 1) (aMat r 2) (sHat 0) (sHat 1) (sHat 2)) (eHat r)
  let tHatF : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (vecDotNtt 3 (aMatF.getD i #[]) sHatF) (eHatF.getD i zeroPoly)
  obtain ⟨hTMath, hSCanon, hKpEq⟩ := keypair_bytes_eq seed haMat hsHat heHat
  have hRhoLen : rho.length = 32 := by
    rw [List.length_take, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_512List_length]; decide
  have hZLen : ((seed.toList.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, show seed.toList.length = 64 from seed.2]; decide
  -- Phase 4: b205..b218 -> b219 (pure Tier-1 BufReaches)
  rw [← AtomSep.sepConj_assoc, ← interpBufMem_init2]
  refine arm64WpPromotedBlock_of_bufReaches_kept
    (m := [.init base .full stack0, .init zetaBase .discarded zetaAtom.bytes])
    (F := ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗ F)
    (Stop := fun out m' => ∃ s1, out = .jump 219 [.int .w64 (base + 30032#64)] regs ∧
      m' = [.init base .full s1, .init zetaBase .discarded zetaAtom.bytes] ∧ s1.length = 29968 ∧
      (∀ r : Fin 3, (s1.drop (0x08d0 + 512 * r.1)).take 512 = poly16VecBytes (tHat16 r)) ∧
      (∀ off len16, off % 16 = 0 → off + 16 * len16 ≤ 29968 →
        (off + 16 * len16 ≤ 0x08d0 ∨ 0x0ed0 ≤ off) → (off + 16 * len16 ≤ 0x2730 ∨ 0x2930 ≤ off) →
        (s1.drop off).take (16 * len16) = (stack0.drop off).take (16 * len16)))
    (genKpV5_dot_b205_to_b219 hAlign hAb0 hSym35 hLen0 hA hS hE fun s1 hL1 hT1 hP1 =>
      .done _ _ _ _ ⟨s1, rfl, rfl, hL1, hT1, hP1⟩)
    (fun nb nvs nrs m' hStop => ?_) (fun _ _ _ hStop => by rcases hStop with ⟨_, h, _⟩; cases h)
  rcases hStop with ⟨s1, hEq, rfl, hL1, hT1, hP1⟩; cases hEq
  rw [interpBufMem_init2, AtomSep.sepConj_assoc]
  have h1_hd64 : (s1.drop 0).take 64 = (stack0.drop 0).take 64 :=
    hP1 0 4 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have h1_rho : (s1.drop 0).take 32 = rho := by
    simpa [List.drop_zero] using (drop_take_subslice (sub := 0) (n := 32) h1_hd64 (by decide)).trans (by rw [List.drop_zero, List.take_take, show min 32 64 = 32 by decide]; exact hRho0)
  have h1_seedP : (s1.drop 40).take 8 = leBytes64 seedPtr := by
    have h := drop_take_subslice (sub := 40) (n := 8) h1_hd64 (by decide)
    rw [Nat.zero_add] at h; rw [h, List.drop_take, List.take_take, List.drop_zero, show min 8 (64 - 40) = 8 by decide]; exact hSeedP
  have h1_outP : (s1.drop 48).take 8 = leBytes64 outPtr := by
    have h := drop_take_subslice (sub := 48) (n := 8) h1_hd64 (by decide)
    rw [Nat.zero_add] at h; rw [h, List.drop_take, List.take_take, List.drop_zero, show min 8 (64 - 48) = 8 by decide]; exact hOutP
  have h1_aPtr : (s1.drop 56).take 8 = leBytes64 (base + 0x0ed0#64) := by
    have h := drop_take_subslice (sub := 56) (n := 8) h1_hd64 (by decide)
    rw [Nat.zero_add] at h; rw [h, List.drop_take, List.take_take, List.drop_zero, show min 8 (64 - 56) = 8 by decide]; exact hAPtr
  have h1_sHat : ∀ c : Fin 3, (s1.drop (0x2110 + 512 * c.1)).take 512 = poly16VecBytes (sHat c) := fun c =>
    (hP1 (0x2110 + 512 * c.1) 32 (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans (hS c)
  -- Phase 5: b219 -> b220 -> b227 -> b234 -> ret
  refine partB_b219 hCalls hAb0 hAlign hBase hL1 hRhoLen h1_rho h1_seedP h1_outP h1_aPtr hT1 h1_sHat
    fun s2 hL2 h2_seedP h2_outP h2_rho h2_tHat h2_sHat => ?_
  refine Entails.trans (Q := ptsTo base .full s2 ∗ ptsTo seedPtr dqSeed seed.toList ∗ (ptsToUninit outPtr 2400 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)) (by sep_perm)
    (partB_grp1_b220_to_b227 (dqSeed := dqSeed) (seed := seed)
      (F := ptsToUninit outPtr 2400 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
      hCalls hAb0 hAlign hBase hL2 hRhoLen h2_seedP h2_outP h2_rho h2_tHat h2_sHat hTMath
      fun s3 hL3 h3_outP h3_z h3_rho h3_hPk h3_tHat h3_sHat => ?_)
  refine Entails.trans (Q := ptsTo base .full s3 ∗ (ptsToUninit outPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)) (by sep_perm)
    (partB_grp2_b227_to_b234 (F := ptsToUninit outPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
      hCalls hAb0 hAlign hBase hL3 hRhoLen
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_256List_length _)
      h3_outP h3_z h3_rho h3_hPk h3_tHat h3_sHat hTMath
      fun s4 hL4 h4_z h4_rho h4_hPk h4_sHat h4_pk2 => ?_)
  refine Entails.trans (Q := ptsTo base .full s4 ∗ ptsToUninit outPtr 2400 ∗ (ptsTo seedPtr dqSeed seed.toList ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)) (by sep_perm)
    (partB_grp3_b234_to_ret (F := ptsTo seedPtr dqSeed seed.toList ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
      hCalls hAb0 hAlign hBase hOutBnd hL4
      (by simp only [List.length_append, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncode_length])
      hRhoLen (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_256List_length _) hZLen
      h4_z h4_rho h4_hPk h4_sHat h4_pk2 (fun c => ⟨(hsHat c).1, (hsHat c).2, hSCanon c⟩) ?_)
  rw [hKpEq]
  exact Entails.trans (by sep_perm) hPost

end

end LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer
