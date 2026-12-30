/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.SepProp
public import ProofLib.Arm64.V5
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import GeneratedLean.VDec.MlKemV5KyberKgDecompShards.Meta -- proof-setup: allow-public-import

import ProofLib.Core.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Pure.Bytes
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Verification of `kyber_generate_keypair` Phases 4+5 (`b212..b234 -> ret`)

Verifies the tail of `GeneratedLean.VDec.MlKemV5KyberKgDecomp.mlkemV5KyberKg_l1`
under `keptAllocaPlan 25440`:
- **Part A (`b212..b224 -> b225`)**: Pure Tier-1 `BufReaches` for `tHat = A ◦ sHat + eHat`
  with Montgomery-to-standard conversion and Barrett reduction.
- **Part B (`b225..b228 -> b229`)**: `memset(0, 1536)` + rolled 4-poly `ByteEncode_12(tHat)`
  into `pk[0..1536)` at `ab 0 + 0x5250`, plus `rho` unswap into `ab 0 + 0x51d0`.
- **Part C (`b229..b232 -> b233`)**: Copy `rho` into `pk[1536..1568)` (`ab 0 + 0x5850`),
  `memset(0, 1536)` + rolled 4-poly `ByteEncode_12(sHat)` into `skPke` at `ab 0 + 0x5bd0`.
- **Part D (`b233..b234 -> ret`)**: `SHA3-256(pk)` via `keccak2_136_06` (`sym 36`, `ccId 1`),
  pack `sk = skPke ‖ pk ‖ H(pk) ‖ z` and `pk` into `outPtr` (`sk ‖ pk`), reclaim the
  `25440`-byte frame (`planKeptRes`), and return `outPtr` in `x0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5DotSer
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 Arm64.Process
open AtomSep (SepProp Dfrac ptsTo ptsToUninit Entails sepConj sepConj_mono_left sepConj_mono_right
  emp bupd_mono bupd_frame_l bupd_frame_r ptsTo_uninit_of_full ptsTo_append
  ptsToUninit_add)
open AtomSep.Pure (readSlice writeSlice writeSlice_length readSlice_writeSlice_same
  writeSlice_writeSlice_adjacent writeSlice_writeSlice_comm)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.MlKemV5KyberKgDecomp (mlkemV5KyberKg_l1)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly mlkemQ polyAdd vecDotNtt byteEncode
  sampleNtt sampleMatrixWith sampleVecCbd2 polyNtt kyber1024KeyPair kyber1024KeyPairWith
  neonPolyNttMul16 neonMontgomeryMul16 neonBarrettReduce16 toByteVec)
open CryptoGames.SHA3 (sha3_256List sha3_512List)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (Mat4Represents Vec4Represents)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (SymVal SymBuf SymBufsMatch lookupNat
  symBases symBases_agree symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim
  symBufsMatch_cons_elim symEnvGet stepMlKemOpsFast bufReaches_br_of_stepMlKemOpsFast
  bufReaches_condBr_of_stepMlKemOpsFast bufReaches_ret_of_stepMlKemOpsFast
  bufReaches_keptAllocaPlan keptAllocaPlan arm64WpFuncM_of_stepMlKemOpsFast)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (polyVec128_polyAdd16 simdAdd8h_comm)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (neonToStdAddBarrett16
  vecToStdAddBarrett vecToStdAddBarrett_eq polyAdd_comm_poly)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (ser12VecPipe ser12PairBytes
  ser12PairBytes_length ser12VecPipe_of_parts ser12Signed_eq_slice polyAdd_getD_lt_mlkemQ
  polyNtt_size_and_lt)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (nttMulNeonPairWithZ nttMulZLo nttMulZHi
  nttMulNeonPair_swap_eq neonPolyNttMul16_size)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16 lane16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdExt16b)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonBarrettReducePoly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents
  PolyRepresentsMontInv polyAdd16 polyAdd16_spec polyToStandardDomain_spec neonVecDotNtt4_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_256List_length
  sha3_512List_length)

public section

/-! ## 1. External Call Contracts & Plan Validity -/

/-- External `memset` contract at `(sym := 0, ccId := 1)` for 1536-byte zero-fills. -/
@[expose] def KyberKgMemset1536Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dstBs : List (BitVec 8)),
    dstBs.length = 1536 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 1536 ≤ 2 ^ 64 →
        ptsTo dst .full dstBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 1536#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 1536#64] rets ⊢
          ptsTo dst .full (List.replicate 1536 0#8) ∗ ⌜rets.length = 1⌝)

/-- External `memcpy` contract at `(sym := 1, ccId := 1)` for full-ownership copies
    (used at lengths `384`, `1536`, and `1568` inside the stack frame). -/
@[expose] def KyberKgMemcpyOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (n : Nat) (dstBs srcBs : List (BitVec 8)),
    n ≤ 3168 → dstBs.length = n → srcBs.length = n →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + n ≤ 2 ^ 64 → src.toNat + n ≤ 2 ^ 64 →
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝)

/-- External `memcpy` contract at `(sym := 1, ccId := 1)` writing into an uninitialized
    output buffer (`ptsToUninit dst n`, matching `VerifiedLibraries.Musl.memcpyUninitSpec`,
    used at lengths `1568` and `3168` to populate `outPtr`). -/
@[expose] def KyberKgMemcpyUninitOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (n : Nat) (srcBs : List (BitVec 8)),
    n ≤ 3168 → srcBs.length = n →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + n ≤ 2 ^ 64 → src.toNat + n ≤ 2 ^ 64 →
        (ptsToUninit dst n ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝)

/-- External `keccak2_136_06` contract at `(sym := 36, ccId := 1)` computing `SHA3-256(pk)`
    for a duplicated 1568-byte slice pair `[(&pk, 1568), (&pk, 1568)]`. -/
@[expose] def KyberKgKeccak256Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (pkPtr : BitVec 64) (pk out0Init out1Init : List (BitVec 8)),
    pk.length = 1568 → out0Init.length = 32 → out1Init.length = 32 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 36 1 spec ∧
      (∀ slicePtr out0Ptr out1Ptr : BitVec 64,
        let sliceBytes :=
          Val.encodeLE .w64 (.int .w64 pkPtr) ++ Val.encodeLE .w64 (.int .w64 1568#64) ++
          Val.encodeLE .w64 (.int .w64 pkPtr) ++ Val.encodeLE .w64 (.int .w64 1568#64)
        slicePtr.toNat + 32 ≤ 2 ^ 64 →
        pkPtr.toNat + 1568 ≤ 2 ^ 64 →
        out0Ptr.toNat + 32 ≤ 2 ^ 64 →
        out1Ptr.toNat + 32 ≤ 2 ^ 64 →
        (ptsTo slicePtr .full sliceBytes ∗
         ptsTo pkPtr .full pk ∗
         ptsTo out0Ptr .full out0Init ∗
         ptsTo out1Ptr .full out1Init) ⊢
          spec.pre [.int .w64 slicePtr, .int .w64 out0Ptr, .int .w64 out1Ptr]) ∧
      (∀ slicePtr out0Ptr out1Ptr : BitVec 64, ∀ rets : List Val,
        let sliceBytes :=
          Val.encodeLE .w64 (.int .w64 pkPtr) ++ Val.encodeLE .w64 (.int .w64 1568#64) ++
          Val.encodeLE .w64 (.int .w64 pkPtr) ++ Val.encodeLE .w64 (.int .w64 1568#64)
        spec.post [.int .w64 slicePtr, .int .w64 out0Ptr, .int .w64 out1Ptr] rets ⊢
          ∃ₛ out1Out : List (BitVec 8),
            ⌜out1Out.length = 32 ∧ rets.length = 1⌝ ∗
            ptsTo slicePtr .full sliceBytes ∗
            ptsTo pkPtr .full pk ∗
            ptsTo out0Ptr .full (sha3_256List pk) ∗
            ptsTo out1Ptr .full out1Out)

/-- Frame-only `Mem2RegPlan` keeping slot 0 (`25440` B = `0x6360` B) intact. -/
@[expose] def kyberKgPlan : Mem2RegPlan := keptAllocaPlan 25440

theorem kyberKgPlan_valid : checkMem2Reg mlkemV5KyberKg_l1 kyberKgPlan = true := by
  decide +kernel

end

/-! ## 2. Pure Math Helpers (4-Term Dot + Barrett + KeyPair Packing) -/

private def neonDot4Poly16 (a0 a1 a2 a3 s0 s1 s2 s3 : Poly16) : Poly16 :=
  polyAdd16
    (polyAdd16
      (polyAdd16 (neonPolyNttMul16 a0 s0) (neonPolyNttMul16 a1 s1))
      (neonPolyNttMul16 a2 s2))
    (neonPolyNttMul16 a3 s3)

private def neonThat4Row16 (a0 a1 a2 a3 s0 s1 s2 s3 e : Poly16) : Poly16 :=
  neonToStdAddBarrett16 (neonDot4Poly16 a0 a1 a2 a3 s0 s1 s2 s3) e

private theorem neonDot4Poly16_size (a0 a1 a2 a3 s0 s1 s2 s3 : Poly16) :
    (neonDot4Poly16 a0 a1 a2 a3 s0 s1 s2 s3).size = 256 := by
  simp [neonDot4Poly16, polyAdd16]

private theorem polyBounded16_mono {B1 B2 : Int} {p : Poly16} (h : PolyBounded16 B1 p)
    (hle : B1 ≤ B2) : PolyBounded16 B2 p := by
  refine ⟨h.1, fun i hi => ?_⟩
  have ⟨h1, h2⟩ := h.2 i hi
  omega

private theorem neonThat4Row16_spec
    {a0 a1 a2 a3 s0 s1 s2 s3 e : Poly16} {fa fs : Array Poly} {fe : Poly}
    (ha0_b : PolyBounded16 3328 a0) (ha1_b : PolyBounded16 3328 a1)
    (ha2_b : PolyBounded16 3328 a2) (ha3_b : PolyBounded16 3328 a3)
    (hs0_b : PolyBounded16 1664 s0) (hs1_b : PolyBounded16 1664 s1)
    (hs2_b : PolyBounded16 1664 s2) (hs3_b : PolyBounded16 1664 s3)
    (he_b : PolyBounded16 1664 e)
    (ha0_r : PolyRepresents a0 (fa.getD 0 zeroPoly))
    (ha1_r : PolyRepresents a1 (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents a2 (fa.getD 2 zeroPoly))
    (ha3_r : PolyRepresents a3 (fa.getD 3 zeroPoly))
    (hs0_r : PolyRepresents s0 (fs.getD 0 zeroPoly))
    (hs1_r : PolyRepresents s1 (fs.getD 1 zeroPoly))
    (hs2_r : PolyRepresents s2 (fs.getD 2 zeroPoly))
    (hs3_r : PolyRepresents s3 (fs.getD 3 zeroPoly))
    (he_r : PolyRepresents e fe) :
    PolyBounded16 1664 (neonThat4Row16 a0 a1 a2 a3 s0 s1 s2 s3 e) ∧
    PolyRepresents (neonThat4Row16 a0 a1 a2 a3 s0 s1 s2 s3 e)
      (polyAdd (vecDotNtt 4 fa fs) fe) := by
  have hdot := neonVecDotNtt4_spec
    (polyBounded16_mono ha0_b (by omega)) (polyBounded16_mono ha1_b (by omega))
    (polyBounded16_mono ha2_b (by omega)) (polyBounded16_mono ha3_b (by omega))
    (polyBounded16_mono hs0_b (by omega)) (polyBounded16_mono hs1_b (by omega))
    (polyBounded16_mono hs2_b (by omega)) (polyBounded16_mono hs3_b (by omega))
    ha0_r ha1_r ha2_r ha3_r hs0_r hs1_r hs2_r hs3_r
  dsimp only at hdot
  have hstd := polyToStandardDomain_spec hdot.2
  dsimp only at hstd
  have hadd := polyAdd16_spec he_b hstd.1 (by omega) he_r hstd.2
  have hbar := neonBarrettReducePoly16_spec hadd.2
  rw [polyAdd_comm_poly fe (vecDotNtt 4 fa fs)] at hbar
  exact hbar

private theorem toByteVec_toList_of_len {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (toByteVec n bs).toList = bs := by
  unfold toByteVec
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp [List.getD, List.getElem?_eq_getElem hi2]

private theorem kyber1024KeyPair_eq_parts (seed : List.Vector (BitVec 8) 64) :
    let g := sha3_512List (seed.toList.take 32)
    let rho := g.take 32
    let sigma := (g.drop 32).take 32
    let aMat := sampleMatrixWith sampleNtt 4 rho true
    let sHat := (sampleVecCbd2 4 sigma 0).map polyNtt
    let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
    let tHat : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      polyAdd (vecDotNtt 4 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
    let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
    let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
    let sk := skPke ++ pk ++ sha3_256List pk ++ (seed.toList.drop 32)
    kyber1024KeyPair seed.toList = (pk, sk) := by
  intro g rho sigma aMat sHat eHat tHat pk skPke sk
  have hseedLen : seed.toList.length = 64 := seed.2
  have hseedVec : (toByteVec 64 seed.toList).toList = seed.toList := toByteVec_toList_of_len hseedLen
  have hz : (seed.toList.drop 32).take 32 = seed.toList.drop 32 := by
    rw [List.take_of_length_le]; simp [hseedLen]
  have hrhoLen : rho.length = 32 := by
    simp [rho, g, sha3_512List_length]
  have hrange4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hpk2Len : (((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten).length = 1536 := by
    rw [hrange4]; simp [byteEncode_length]
  have hskPkeLen : skPke.length = 1536 := by
    simp only [skPke, hrange4]; simp [byteEncode_length]
  have hpkLen : pk.length = 1568 := by
    dsimp only [pk]; rw [List.length_append, hpk2Len, hrhoLen]
  have hskLen : sk.length = 3168 := by
    dsimp only [sk]; simp only [List.length_append, hskPkeLen, hpkLen, sha3_256List_length,
      List.length_drop, hseedLen]
  unfold kyber1024KeyPair
  rw [hseedVec]
  unfold kyber1024KeyPairWith
  dsimp only
  rw [hz]
  change ((toByteVec 1568 pk).toList, (toByteVec 3168 sk).toList) = (pk, sk)
  rw [toByteVec_toList_of_len hpkLen, toByteVec_toList_of_len hskLen]

/-! ## 3. Separation-Logic Slice & External-Call Stepping Helpers -/

private theorem pure_sep_elim_l {φ : Prop} {P Q : SepProp} (h : φ → P ⊢ Q) :
    (⌜φ⌝ ∗ P) ⊢ Q :=
  AtomSep.sepImp_elim (AtomSep.pure_elim fun hφ => AtomSep.sepImp_intro (by
    refine Entails.trans ?_ (h hφ); sep_perm))

private theorem sepConj_sepExists_left {α : Sort _} (P : SepProp) (Φ : α → SepProp) :
    (P ∗ ∃ₛ x, Φ x) ⊢ ∃ₛ x, (P ∗ Φ x) := by
  refine Entails.trans (by sep_perm : (P ∗ ∃ₛ x, Φ x) ⊢ ((∃ₛ x, Φ x) ∗ P)) ?_
  refine AtomSep.sepImp_elim (AtomSep.sepExists_elim fun x => AtomSep.sepImp_intro ?_)
  refine Entails.trans (by sep_perm : (Φ x ∗ P) ⊢ (P ∗ Φ x)) ?_
  exact AtomSep.sepExists_intro (Φ := fun y => P ∗ Φ y) x

private theorem readSlice_writeSlice_disj (bs patch : List (BitVec 8))
    (o1 o2 l2 : Nat)
    (h1 : o1 + patch.length ≤ bs.length) (_h2 : o2 + l2 ≤ bs.length)
    (hd : o2 + l2 ≤ o1 ∨ o1 + patch.length ≤ o2) :
    ((writeSlice bs o1 patch).drop o2).take l2 = (bs.drop o2).take l2 := by
  have hlenW : (writeSlice bs o1 patch).length = bs.length := writeSlice_length h1
  apply List.ext_getElem
  · simp [hlenW]
  · intro i hi1 hi2
    have hi : i < l2 := by simp [hlenW] at hi1; omega
    simp only [List.getElem_take, List.getElem_drop]
    have htLen : (bs.take o1).length = o1 := by simp [Nat.min_eq_left (by omega : o1 ≤ bs.length)]
    rcases hd with hlt | hgt
    · have hidx : o2 + i < (bs.take o1).length := by omega
      simp only [writeSlice]
      rw [List.getElem_append_left (by simp [htLen]; omega), List.getElem_append_left hidx,
          List.getElem_take]
    · simp only [writeSlice]
      rw [List.getElem_append_right (by simp [htLen]; omega)]
      simp only [List.length_append, htLen, List.getElem_drop]
      congr 1; omega

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hoff : off ≤ bs.length) (hsz : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) dq (bs.drop off)) := by
  have hlen : (bs.take off).length = off := by simp [Nat.min_eq_left hoff]
  have hlen' : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by simp; omega
  conv_lhs => rw [← List.take_append_drop off bs]
  rw [ptsTo_append hlen', hlen]

private theorem ptsTo_split_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (hbnd : off + len ≤ bs.length) (hsz : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
       (ptsTo base dq (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) := by
  have h1 := ptsTo_split_at base dq bs off (by omega) hsz
  have h2 := ptsTo_split_at (base + BitVec.ofNat 64 off) dq (bs.drop off) len (by simp; omega) (by simp; omega)
  rw [List.drop_drop] at h2
  have haddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
      base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [haddr] at h2
  rw [h1, h2]
  sep_perm

private theorem ptsTo_merge_slice (base : BitVec 64) (dq : Dfrac) (bs patch : List (BitVec 8))
    (off : Nat) (hbnd : off + patch.length ≤ bs.length) (hsz : bs.length ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) dq patch ∗
     (ptsTo base dq (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 (off + patch.length)) dq (bs.drop (off + patch.length)))) =
    ptsTo base dq (writeSlice bs off patch) := by
  have hlen : (writeSlice bs off patch).length = bs.length := writeSlice_length hbnd
  have hsp := ptsTo_split_slice base dq (writeSlice bs off patch) off patch.length (by omega) (by omega)
  have htake : (writeSlice bs off patch).take off = bs.take off := by
    simpa using readSlice_writeSlice_disj bs patch off 0 off hbnd (by omega) (by left; omega)
  have hmid : ((writeSlice bs off patch).drop off).take patch.length = patch := by
    exact readSlice_writeSlice_same hbnd
  have hdrop : (writeSlice bs off patch).drop (off + patch.length) = bs.drop (off + patch.length) := by
    have h1 := readSlice_writeSlice_disj bs patch off (off + patch.length) (bs.length - (off + patch.length))
      hbnd (by omega) (by right; omega)
    rwa [List.take_of_length_le (by simp [hlen]), List.take_of_length_le (by simp)] at h1
  rw [htake, hmid, hdrop] at hsp
  exact hsp.symm

private theorem ptsTo_split_two_slices (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off1 len1 off2 len2 : Nat)
    (hb1 : off1 + len1 ≤ bs.length) (hb2 : off2 + len2 ≤ bs.length) (hsz : bs.length ≤ 2 ^ 64)
    (hdisj : off1 + len1 ≤ off2 ∨ off2 + len2 ≤ off1) :
    ∃ R : SepProp,
      ptsTo base dq bs =
        (ptsTo (base + BitVec.ofNat 64 off1) dq ((bs.drop off1).take len1) ∗
         ptsTo (base + BitVec.ofNat 64 off2) dq ((bs.drop off2).take len2) ∗ R) ∧
      ∀ patch1 : List (BitVec 8), patch1.length = len1 →
        (ptsTo (base + BitVec.ofNat 64 off1) dq patch1 ∗
         ptsTo (base + BitVec.ofNat 64 off2) dq ((bs.drop off2).take len2) ∗ R) =
        ptsTo base dq (writeSlice bs off1 patch1) := by
  rcases hdisj with h12 | h21
  · refine ⟨ptsTo base dq (bs.take off1) ∗
            ptsTo (base + BitVec.ofNat 64 (off1 + len1)) dq ((bs.drop (off1 + len1)).take (off2 - (off1 + len1))) ∗
            ptsTo (base + BitVec.ofNat 64 (off2 + len2)) dq (bs.drop (off2 + len2)), ?_, ?_⟩
    · have hA := ptsTo_split_slice base dq bs off1 len1 hb1 hsz
      have hB := ptsTo_split_slice (base + BitVec.ofNat 64 (off1 + len1)) dq
        (bs.drop (off1 + len1)) (off2 - (off1 + len1)) len2 (by simp; omega) (by simp; omega)
      have ha1 : base + BitVec.ofNat 64 (off1 + len1) + BitVec.ofNat 64 (off2 - (off1 + len1)) =
          base + BitVec.ofNat 64 off2 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off1 + len1 + (off2 - (off1 + len1)) = off2 by omega]
      have ha2 : base + BitVec.ofNat 64 (off1 + len1) + BitVec.ofNat 64 (off2 - (off1 + len1) + len2) =
          base + BitVec.ofNat 64 (off2 + len2) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off1 + len1 + (off2 - (off1 + len1) + len2) = off2 + len2 by omega]
      rw [ha1, ha2, List.drop_drop, List.drop_drop,
          show off1 + len1 + (off2 - (off1 + len1)) = off2 by omega,
          show off1 + len1 + (off2 - (off1 + len1) + len2) = off2 + len2 by omega] at hB
      rw [hA, hB]; sep_perm
    · intro patch1 hp1
      have hB := ptsTo_split_slice (base + BitVec.ofNat 64 (off1 + len1)) dq
        (bs.drop (off1 + len1)) (off2 - (off1 + len1)) len2 (by simp; omega) (by simp; omega)
      have ha1 : base + BitVec.ofNat 64 (off1 + len1) + BitVec.ofNat 64 (off2 - (off1 + len1)) =
          base + BitVec.ofNat 64 off2 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off1 + len1 + (off2 - (off1 + len1)) = off2 by omega]
      have ha2 : base + BitVec.ofNat 64 (off1 + len1) + BitVec.ofNat 64 (off2 - (off1 + len1) + len2) =
          base + BitVec.ofNat 64 (off2 + len2) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off1 + len1 + (off2 - (off1 + len1) + len2) = off2 + len2 by omega]
      rw [ha1, ha2, List.drop_drop, List.drop_drop,
          show off1 + len1 + (off2 - (off1 + len1)) = off2 by omega,
          show off1 + len1 + (off2 - (off1 + len1) + len2) = off2 + len2 by omega] at hB
      have hM := ptsTo_merge_slice base dq bs patch1 off1 (by omega) hsz
      rw [hp1] at hM
      rw [← hM, hB]; sep_perm
  · refine ⟨ptsTo base dq (bs.take off2) ∗
            ptsTo (base + BitVec.ofNat 64 (off2 + len2)) dq ((bs.drop (off2 + len2)).take (off1 - (off2 + len2))) ∗
            ptsTo (base + BitVec.ofNat 64 (off1 + len1)) dq (bs.drop (off1 + len1)), ?_, ?_⟩
    · have hA := ptsTo_split_slice base dq bs off2 len2 hb2 hsz
      have hB := ptsTo_split_slice (base + BitVec.ofNat 64 (off2 + len2)) dq
        (bs.drop (off2 + len2)) (off1 - (off2 + len2)) len1 (by simp; omega) (by simp; omega)
      have ha1 : base + BitVec.ofNat 64 (off2 + len2) + BitVec.ofNat 64 (off1 - (off2 + len2)) =
          base + BitVec.ofNat 64 off1 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off2 + len2 + (off1 - (off2 + len2)) = off1 by omega]
      have ha2 : base + BitVec.ofNat 64 (off2 + len2) + BitVec.ofNat 64 (off1 - (off2 + len2) + len1) =
          base + BitVec.ofNat 64 (off1 + len1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off2 + len2 + (off1 - (off2 + len2) + len1) = off1 + len1 by omega]
      rw [ha1, ha2, List.drop_drop, List.drop_drop,
          show off2 + len2 + (off1 - (off2 + len2)) = off1 by omega,
          show off2 + len2 + (off1 - (off2 + len2) + len1) = off1 + len1 by omega] at hB
      rw [hA, hB]; sep_perm
    · intro patch1 hp1
      have hWlen : (writeSlice bs off1 patch1).length = bs.length := writeSlice_length (by omega)
      have hB := ptsTo_split_slice (base + BitVec.ofNat 64 (off2 + len2)) dq
        ((writeSlice bs off1 patch1).drop (off2 + len2)) (off1 - (off2 + len2)) len1
        (by rw [List.length_drop, hWlen]; omega) (by simp [hWlen]; omega)
      have ha1 : base + BitVec.ofNat 64 (off2 + len2) + BitVec.ofNat 64 (off1 - (off2 + len2)) =
          base + BitVec.ofNat 64 off1 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off2 + len2 + (off1 - (off2 + len2)) = off1 by omega]
      have ha2 : base + BitVec.ofNat 64 (off2 + len2) + BitVec.ofNat 64 (off1 - (off2 + len2) + len1) =
          base + BitVec.ofNat 64 (off1 + len1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off2 + len2 + (off1 - (off2 + len2) + len1) = off1 + len1 by omega]
      have hA := ptsTo_split_slice base dq (writeSlice bs off1 patch1) off2 len2
        (by omega) (by omega)
      have htake2 : (writeSlice bs off1 patch1).take off2 = bs.take off2 := by
        simpa using readSlice_writeSlice_disj bs patch1 off1 0 off2 (by omega) (by omega) (by left; omega)
      have hmid2 : ((writeSlice bs off1 patch1).drop off2).take len2 = (bs.drop off2).take len2 :=
        readSlice_writeSlice_disj bs patch1 off1 off2 len2 (by omega) (by omega) (by left; omega)
      have hgap : ((writeSlice bs off1 patch1).drop (off2 + len2)).take (off1 - (off2 + len2)) =
          (bs.drop (off2 + len2)).take (off1 - (off2 + len2)) :=
        readSlice_writeSlice_disj bs patch1 off1 (off2 + len2) (off1 - (off2 + len2)) (by omega) (by omega) (by left; omega)
      have hmid1 : ((writeSlice bs off1 patch1).drop off1).take len1 = patch1 := by
        rw [← hp1]; exact readSlice_writeSlice_same (by omega)
      have hdrop1 : (writeSlice bs off1 patch1).drop (off1 + len1) = bs.drop (off1 + len1) := by
        have h1 := readSlice_writeSlice_disj bs patch1 off1 (off1 + len1) (bs.length - (off1 + len1))
          (by omega) (by omega) (by right; omega)
        rwa [List.take_of_length_le (by simp [hWlen]), List.take_of_length_le (by simp)] at h1
      rw [ha1, ha2, List.drop_drop, List.drop_drop,
          show off2 + len2 + (off1 - (off2 + len2)) = off1 by omega,
          show off2 + len2 + (off1 - (off2 + len2) + len1) = off1 + len1 by omega,
          hgap, hmid1, hdrop1] at hB
      rw [htake2, hmid2, hB] at hA
      rw [hA]; sep_perm

private theorem add_ofNat_toNat_le {base : BitVec 64} {L off n : Nat}
    (hb : base.toNat + L ≤ 2 ^ 64) (h : off + n ≤ L) (hn0 : 0 < n) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt1 : off < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem arm64WpFuncM_call_memset_stack
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {stack : List (BitVec 8)} {off : Nat} {F : SepProp}
    {k : List Val → FuncM α}
    (hMemset : KyberKgMemset1536Ok envCtx)
    (hbase : base.toNat + 25440 ≤ 2 ^ 64) (hlen : stack.length = 25440) (hoff : off + 1536 ≤ 25440)
    (hCont : ∀ r0 : Val,
      (ptsTo base .full (writeSlice stack off (List.replicate 1536 0#8)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [r0])) :
    (ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 0 1 [.int .w64 (base + BitVec.ofNat 64 off), .int .w64 0#64, .int .w64 1536#64] k) := by
  obtain ⟨spec, hCall, hPre, hPost⟩ := hMemset ((stack.drop off).take 1536) (by simp [hlen]; omega)
  have hsp := ptsTo_split_slice base .full stack off 1536 (by omega) (by omega)
  have hmg := ptsTo_merge_slice base .full stack (List.replicate 1536 0#8) off
    (by rw [List.length_replicate, hlen]; omega) (by omega)
  simp only [List.length_replicate] at hmg
  let R := (ptsTo base .full (stack.take off) ∗
            ptsTo (base + BitVec.ofNat 64 (off + 1536)) .full (stack.drop (off + 1536))) ∗ F
  apply arm64WpFuncM_call spec (F := R) hCall
  · rw [hsp]
    refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ptsTo (base + BitVec.ofNat 64 off) .full ((stack.drop off).take 1536) ∗ R)
      (sepConj_mono_left R (hPre (base + BitVec.ofNat 64 off) (add_ofNat_toNat_le hbase hoff (by omega))))
  · intro rets
    refine Entails.trans (sepConj_mono_right R (hPost (base + BitVec.ofNat 64 off) rets)) ?_
    refine Entails.trans (show (_ ⊢ ⌜rets.length = 1⌝ ∗
      (ptsTo base .full (writeSlice stack off (List.replicate 1536 0#8)) ∗ F)) by
        rw [← hmg]; dsimp only [R]; sep_perm) ?_
    exact pure_sep_elim_l fun hrl => by
      match rets, hrl with
      | [r0], _ => exact hCont r0

private theorem arm64WpFuncM_call_memcpy_stack_self
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {stack : List (BitVec 8)} {dstOff srcOff n : Nat} {F : SepProp}
    {k : List Val → FuncM α}
    (hMemcpy : KyberKgMemcpyOk envCtx)
    (hbase : base.toNat + 25440 ≤ 2 ^ 64) (hlen : stack.length = 25440)
    (hn0 : 0 < n) (hn : n ≤ 3168) (hdst : dstOff + n ≤ 25440) (hsrc : srcOff + n ≤ 25440)
    (hdisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hCont :
      (ptsTo base .full (writeSlice stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (base + BitVec.ofNat 64 dstOff)])) :
    (ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 1 1 [.int .w64 (base + BitVec.ofNat 64 dstOff),
                    .int .w64 (base + BitVec.ofNat 64 srcOff),
                    .int .w64 (BitVec.ofNat 64 n)] k) := by
  obtain ⟨spec, hCall, hPre, hPost⟩ := hMemcpy n
    ((stack.drop dstOff).take n) ((stack.drop srcOff).take n)
    hn (by simp [hlen]; omega) (by simp [hlen]; omega)
  obtain ⟨R, hsp, hmg⟩ := ptsTo_split_two_slices base .full stack dstOff n srcOff n
    (by omega) (by omega) (by omega) hdisj
  let RF := R ∗ F
  apply arm64WpFuncM_call spec (F := RF) hCall
  · rw [hsp]
    refine Entails.trans (by dsimp only [RF]; sep_perm :
      _ ⊢ (ptsTo (base + BitVec.ofNat 64 dstOff) .full ((stack.drop dstOff).take n) ∗
           ptsTo (base + BitVec.ofNat 64 srcOff) .full ((stack.drop srcOff).take n)) ∗ RF)
      (sepConj_mono_left RF (hPre (base + BitVec.ofNat 64 dstOff) (base + BitVec.ofNat 64 srcOff)
        (add_ofNat_toNat_le hbase hdst hn0) (add_ofNat_toNat_le hbase hsrc hn0)))
  · intro rets
    refine Entails.trans (sepConj_mono_right RF (hPost (base + BitVec.ofNat 64 dstOff)
      (base + BitVec.ofNat 64 srcOff) rets)) ?_
    refine Entails.trans (show (_ ⊢ ⌜rets = [.int .w64 (base + BitVec.ofNat 64 dstOff)]⌝ ∗
      (ptsTo base .full (writeSlice stack dstOff ((stack.drop srcOff).take n)) ∗ F)) by
        rw [← hmg ((stack.drop srcOff).take n) (by simp [hlen]; omega)]
        dsimp only [RF]; sep_perm) ?_
    exact pure_sep_elim_l fun hrets => by subst hrets; exact hCont

private theorem arm64WpFuncM_call_memcpy_stack_to_uninit
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base dst : BitVec 64} {stack : List (BitVec 8)} {srcOff n : Nat} {F : SepProp}
    {k : List Val → FuncM α}
    (hMemcpyU : KyberKgMemcpyUninitOk envCtx)
    (hbase : base.toNat + 25440 ≤ 2 ^ 64) (hdst : dst.toNat + n ≤ 2 ^ 64)
    (hlenS : stack.length = 25440)
    (hn0 : 0 < n) (hn : n ≤ 3168) (hsrc : srcOff + n ≤ 25440)
    (hCont :
      (ptsTo base .full stack ∗
       ptsTo dst .full ((stack.drop srcOff).take n) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 dst])) :
    (ptsTo base .full stack ∗ ptsToUninit dst n ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 1 1 [.int .w64 dst,
                    .int .w64 (base + BitVec.ofNat 64 srcOff),
                    .int .w64 (BitVec.ofNat 64 n)] k) := by
  obtain ⟨spec, hCall, hPre, hPost⟩ := hMemcpyU n ((stack.drop srcOff).take n)
    hn (by simp [hlenS]; omega)
  have hspS := ptsTo_split_slice base .full stack srcOff n (by omega) (by omega)
  let RF := (ptsTo base .full (stack.take srcOff) ∗
             ptsTo (base + BitVec.ofNat 64 (srcOff + n)) .full (stack.drop (srcOff + n))) ∗ F
  apply arm64WpFuncM_call spec (F := RF) hCall
  · rw [hspS]
    refine Entails.trans (by dsimp only [RF]; sep_perm :
      _ ⊢ (ptsToUninit dst n ∗
           ptsTo (base + BitVec.ofNat 64 srcOff) .full ((stack.drop srcOff).take n)) ∗ RF)
      (sepConj_mono_left RF (hPre dst (base + BitVec.ofNat 64 srcOff)
        hdst (add_ofNat_toNat_le hbase hsrc hn0)))
  · intro rets
    refine Entails.trans (sepConj_mono_right RF (hPost dst (base + BitVec.ofNat 64 srcOff) rets)) ?_
    refine Entails.trans (show (_ ⊢ ⌜rets = [.int .w64 dst]⌝ ∗
      (ptsTo base .full stack ∗ ptsTo dst .full ((stack.drop srcOff).take n) ∗ F)) by
        rw [hspS]; dsimp only [RF]; sep_perm) ?_
    exact pure_sep_elim_l fun hrets => by subst hrets; exact hCont

private theorem map_orig_drop_split {ops : List Op} {i j : Nat} {op : Op}
    (hij : i ≤ j) (hop : ops[j]? = some op) :
    (ops.drop i).map PromotedOp.orig =
      ((ops.drop i).take (j - i)).map PromotedOp.orig ++
      PromotedOp.orig op :: (ops.drop (j + 1)).map PromotedOp.orig := by
  have hj : j < ops.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hop; cases hop
  have hget : ops[j]'hj = op := Option.some.inj (by rw [← List.getElem?_eq_getElem hj]; exact hop)
  rw [← List.map_cons, ← List.map_append]; congr 1
  have hd : (ops.drop i).drop (j - i) = op :: ops.drop (j + 1) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hij, ← hget]
    exact List.drop_eq_getElem_cons hj
  rw [← hd, List.take_append_drop]

private theorem arm64WpFuncM_pure_ops
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {P : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv [] = some (senv', []))
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map PromotedOp.orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  have hemp : interpBufMem arm64V4Arch.logic [] = emp := rfl
  refine Entails.trans (by rw [hemp]; sep_perm :
    P ⊢ interpBufMem arm64V4Arch.logic [] ∗ P) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases) (fun _ _ h => by simp at h) hSym hAlloca hStep
    symBufsMatch_nil fun m' hm' => ?_
  cases symBufsMatch_nil_elim hm'
  refine Entails.trans (by rw [hemp]; sep_perm :
    interpBufMem arm64V4Arch.logic [] ∗ P ⊢ P) hCont

private theorem arm64WpFuncM_step_to
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} (i j : Nat) {op : Op} {senv senv' : List SymVal}
    {P : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hij : i ≤ j) (hop : ops[j]? = some op)
    (hStep : stepMlKemOpsFast symMap allocaMap ((ops.drop i).take (j - i)) senv [] = some (senv', []))
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
        (PromotedOp.orig op :: (ops.drop (j + 1)).map PromotedOp.orig)
        (senv'.map (SymVal.eval bases)) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
        ((ops.drop i).map PromotedOp.orig) (senv.map (SymVal.eval bases)) regs k) := by
  rw [map_orig_drop_split hij hop]
  exact arm64WpFuncM_pure_ops hSym hAlloca hStep hCont

private theorem arm64WpFuncM_step_tail
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} (i : Nat) {senv senv' : List SymVal}
    {P : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap (ops.drop i) senv [] = some (senv', []))
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (k (senv'.map (SymVal.eval bases)) regs)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
        ((ops.drop i).map PromotedOp.orig) (senv.map (SymVal.eval bases)) regs k) := by
  rw [← List.append_nil ((ops.drop i).map PromotedOp.orig)]
  exact arm64WpFuncM_pure_ops hSym hAlloca hStep hCont

private theorem envGet_map_symVal (bases : Nat → BitVec 64) (senv : List SymVal) (v : VarId) :
    envGet (senv.map (SymVal.eval bases)) v = (symEnvGet senv v).eval bases := by
  dsimp only [envGet, symEnvGet]
  induction senv generalizing v with
  | nil => rfl
  | cons a t ih => cases v with | zero => rfl | succ n => exact ih n

private theorem evalPromotedOps_call_sym {α : Type}
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (bases : Nat → BitVec 64) (sym : SymId) (ccId : Nat) (args : List VarId)
    (argVals : List Val) (rest : List PromotedOp) (senv : List SymVal)
    (regs : RegEnv) (k : List Val → RegEnv → FuncM α)
    (hArgs : args.map (fun v => (symEnvGet senv v).eval bases) = argVals) :
    evalPromotedOps symAddr ab tls (PromotedOp.orig (.call sym ccId args) :: rest)
      (senv.map (SymVal.eval bases)) regs k =
    FuncM.call sym ccId argVals
      (fun rets => evalPromotedOps symAddr ab tls rest (rets.reverse ++ senv.map (SymVal.eval bases)) regs k) := by
  dsimp only [evalPromotedOps, envGetList]
  rw [← hArgs]
  congr 1; exact List.map_congr_left fun v _ => envGet_map_symVal bases senv v

private theorem readSlice_writeSlice_disj_trans {bs patch rhs : List (BitVec 8)}
    {o1 o2 l2 : Nat}
    (h1 : o1 + patch.length ≤ bs.length) (h2 : o2 + l2 ≤ bs.length)
    (hd : o2 + l2 ≤ o1 ∨ o1 + patch.length ≤ o2)
    (hrest : (bs.drop o2).take l2 = rhs) :
    ((writeSlice bs o1 patch).drop o2).take l2 = rhs :=
  (readSlice_writeSlice_disj bs patch o1 o2 l2 h1 h2 hd).trans hrest

private theorem writeSlice_len_eq {bs patch : List (BitVec 8)} {off n : Nat}
    (hbs : bs.length = n) (h : off + patch.length ≤ n) :
    (writeSlice bs off patch).length = n := by
  rw [writeSlice_length (by omega), hbs]

private theorem writeSlice_enc_len_eq {bs : List (BitVec 8)} {w : MemW} {v : Val} {off n : Nat}
    (hbs : bs.length = n) (h : off + w.bytes ≤ n) :
    (writeSlice bs off (Val.encodeLE w v)).length = n :=
  writeSlice_len_eq hbs (by rw [Val.encodeLE_length]; exact h)

private theorem readSlice_writeSlice_copy {bs patch : List (BitVec 8)} {off n : Nat}
    (hpatch : patch.length = n) (hbnd : off + n ≤ bs.length) :
    ((writeSlice bs off patch).drop off).take n = patch := by
  subst hpatch; exact readSlice_writeSlice_same hbnd

local macro "peel_one" : tactic =>
  `(tactic| (
    apply readSlice_writeSlice_disj_trans
    · (try simp only [List.length_take, List.length_drop, List.length_replicate, Val.encodeLE_length, MemW.bytes, sha3_256List_length]); omega
    · (try simp only [List.length_take, List.length_drop, List.length_replicate, Val.encodeLE_length, MemW.bytes, sha3_256List_length]); omega
    · first | (left; (try simp only [List.length_take, List.length_drop, List.length_replicate, Val.encodeLE_length, MemW.bytes, sha3_256List_length]); omega)
            | (right; (try simp only [List.length_take, List.length_drop, List.length_replicate, Val.encodeLE_length, MemW.bytes, sha3_256List_length]); omega)))

local syntax "peel_ws" ident : tactic
local macro_rules
  | `(tactic| peel_ws $x) =>
    `(tactic| ((first | rw [← $x:term] | rw [$x:term] | dsimp only [$x:term]); peel_one))

local syntax "simp_slice" "[" ident,* "]" : tactic
local macro_rules
  | `(tactic| simp_slice []) => `(tactic| try rfl)
  | `(tactic| simp_slice [$x]) => `(tactic| (peel_ws $x; try rfl))
  | `(tactic| simp_slice [$x, $xs,*]) => `(tactic| (peel_ws $x; simp_slice [$xs,*]))

private theorem push_sym_eq {bases : Nat → BitVec 64} {v : Val} (sv : SymVal) {senv : List SymVal}
    (hv : sv.eval bases = v) :
    [v].reverse ++ senv.map (SymVal.eval bases) = (sv :: senv).map (SymVal.eval bases) := by
  subst hv; rfl

local macro "push_sym" sv:term : tactic =>
  `(tactic| (rw [push_sym_eq $sv]; swap; rfl))

local macro "step_to" hSym:ident hAll:ident i:num j:num op:term : tactic =>
  `(tactic| (
    apply arm64WpFuncM_step_to $i $j (op := $op) $hSym $hAll (by omega)
    case hop => rfl
    case hStep => rfl))

private theorem arm64WpFuncM_store_slice
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {w : MemW} {addrVar valVar : VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : Val} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = v)
    (hOff : off + w.bytes ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (writeSlice bs off (Val.encodeLE w v)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env regs k)) :
    (ptsTo base .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (PromotedOp.orig (.store w addrVar valVar) :: rest) env regs k) := by
  have hsp := ptsTo_split_slice base .full bs off w.bytes hOff hBnd
  have hencLen : (Val.encodeLE w v).length = w.bytes := Val.encodeLE_length w v
  have hmg := ptsTo_merge_slice base .full bs (Val.encodeLE w v) off (by omega) hBnd
  rw [hencLen] at hmg
  dsimp only [evalPromotedOps, arm64WpFuncM]
  rw [hAddr, hVal]
  let RF := (ptsTo base .full (bs.take off) ∗
             ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) .full (bs.drop (off + w.bytes))) ∗ F
  refine Entails.trans (by rw [hsp]; dsimp only [RF]; sep_perm :
    _ ⊢ ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take w.bytes) ∗ RF) ?_
  refine wpFuncM_store_full arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (by rw [List.length_take, List.length_drop]; omega) ?_
  change (RF ∗ ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v)) ⊢ _
  refine Entails.trans ?_ hCont
  rw [← hmg]; dsimp only [RF]; sep_perm

private theorem arm64WpFuncM_load_slice
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {w : MemW} {addrVar : VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : Val} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hOff : off + w.bytes ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hDec : Val.decodeLE w ((bs.drop off).take w.bytes) = v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (v :: env) regs k)) :
    (ptsTo base dq bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (PromotedOp.orig (.load w addrVar) :: rest) env regs k) := by
  have hsp := ptsTo_split_slice base dq bs off w.bytes hOff hBnd
  dsimp only [evalPromotedOps, arm64WpFuncM]
  rw [hAddr]
  let RF := (ptsTo base dq (bs.take off) ∗
             ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) dq (bs.drop (off + w.bytes))) ∗ F
  refine Entails.trans (by rw [hsp]; dsimp only [RF]; sep_perm :
    _ ⊢ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take w.bytes) ∗ RF) ?_
  refine wpFuncM_load_ptsTo arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (by rw [List.length_take, List.length_drop]; omega) ?_
  rw [hDec]
  change (RF ∗ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take w.bytes)) ⊢ _
  refine Entails.trans ?_ hCont
  rw [hsp]; dsimp only [RF]; sep_perm

private theorem arm64WpFuncM_store_slice_sym
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {w : MemW} {addrVar valVar : VarId} {rest : List PromotedOp}
    {senv : List SymVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : Val} {F : SepProp}
    (hAddr : ((symEnvGet senv addrVar).eval bases).as64 = base + BitVec.ofNat 64 off)
    (hVal : (symEnvGet senv valVar).eval bases = v)
    (hOff : off + w.bytes ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (writeSlice bs off (Val.encodeLE w v)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv.map (SymVal.eval bases)) regs k)) :
    (ptsTo base .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (PromotedOp.orig (.store w addrVar valVar) :: rest) (senv.map (SymVal.eval bases)) regs k) :=
  arm64WpFuncM_store_slice (by rw [envGet_map_symVal]; exact hAddr) (by rw [envGet_map_symVal]; exact hVal) hOff hBnd hCont

private theorem arm64WpFuncM_load_slice_sym
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {w : MemW} {addrVar : VarId} {rest : List PromotedOp}
    {senv : List SymVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {sv : SymVal} {F : SepProp}
    (hAddr : ((symEnvGet senv addrVar).eval bases).as64 = base + BitVec.ofNat 64 off)
    (hOff : off + w.bytes ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hDec : Val.decodeLE w ((bs.drop off).take w.bytes) = sv.eval bases)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest ((sv :: senv).map (SymVal.eval bases)) regs k)) :
    (ptsTo base dq bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (PromotedOp.orig (.load w addrVar) :: rest) (senv.map (SymVal.eval bases)) regs k) :=
  arm64WpFuncM_load_slice (by rw [envGet_map_symVal]; exact hAddr) hOff hBnd hDec hCont

private theorem arm64WpFuncM_call_keccak_b233
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {stack pk : List (BitVec 8)} {F : SepProp}
    {k : List Val → FuncM α}
    (hKeccak : KyberKgKeccak256Ok envCtx)
    (hbase : base.toNat + 25440 ≤ 2 ^ 64) (hlen : stack.length = 25440)
    (hpkLen : pk.length = 1568)
    (hSlice : (stack.drop 2384).take 32 =
      Val.encodeLE .w64 (.int .w64 (base + 10704#64)) ++ Val.encodeLE .w64 (.int .w64 1568#64) ++
      Val.encodeLE .w64 (.int .w64 (base + 10704#64)) ++ Val.encodeLE .w64 (.int .w64 1568#64))
    (hPk : (stack.drop 10704).take 1568 = pk)
    (hCont : ∀ (r0 : Val) (out1Out : List (BitVec 8)), out1Out.length = 32 →
      (ptsTo base .full (writeSlice (writeSlice stack 23472 (sha3_256List pk)) 8656 out1Out) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [r0])) :
    (ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 36 1 [.int .w64 (base + 2384#64), .int .w64 (base + 23472#64), .int .w64 (base + 8656#64)] k) := by
  obtain ⟨spec, hCall, hPre, hPost⟩ := hKeccak (base + 10704#64) pk
    ((stack.drop 23472).take 32) ((stack.drop 8656).take 32)
    hpkLen (by simp [hlen]) (by simp [hlen])
  have hsplit : ∀ (s : List (BitVec 8)), s.length = 25440 →
      ptsTo base .full s =
        (ptsTo (base + 2384#64) .full ((s.drop 2384).take 32) ∗
         ptsTo (base + 10704#64) .full ((s.drop 10704).take 1568) ∗
         ptsTo (base + 23472#64) .full ((s.drop 23472).take 32) ∗
         ptsTo (base + 8656#64) .full ((s.drop 8656).take 32) ∗
         ptsTo base .full (s.take 2384) ∗
         ptsTo (base + 2416#64) .full ((s.drop 2416).take 6240) ∗
         ptsTo (base + 8688#64) .full ((s.drop 8688).take 2016) ∗
         ptsTo (base + 12272#64) .full ((s.drop 12272).take 11200) ∗
         ptsTo (base + 23504#64) .full (s.drop 23504)) := by
    intro s hs
    have p1 := ptsTo_split_slice base .full s 2384 32 (by omega) (by omega)
    have p2 := ptsTo_split_slice (base + 2416#64) .full (s.drop 2416) 6240 32 (by simp [hs]) (by simp [hs])
    have p3 := ptsTo_split_slice (base + 8688#64) .full (s.drop 8688) 2016 1568 (by simp [hs]) (by simp [hs])
    have p4 := ptsTo_split_slice (base + 12272#64) .full (s.drop 12272) 11200 32 (by simp [hs]) (by simp [hs])
    have a1 : base + 2416#64 + 6240#64 = base + 8656#64 := by rw [BitVec.add_assoc]; rfl
    have a2 : base + 2416#64 + 6272#64 = base + 8688#64 := by rw [BitVec.add_assoc]; rfl
    have a3 : base + 8688#64 + 2016#64 = base + 10704#64 := by rw [BitVec.add_assoc]; rfl
    have a4 : base + 8688#64 + 3584#64 = base + 12272#64 := by rw [BitVec.add_assoc]; rfl
    have a5 : base + 12272#64 + 11200#64 = base + 23472#64 := by rw [BitVec.add_assoc]; rfl
    have a6 : base + 12272#64 + 11232#64 = base + 23504#64 := by rw [BitVec.add_assoc]; rfl
    simp only [List.drop_drop] at p2 p3 p4
    rw [a1, a2] at p2; rw [a3, a4] at p3; rw [a5, a6] at p4
    rw [p1, p2, p3, p4]; sep_perm
  let RF := (ptsTo base .full (stack.take 2384) ∗
             ptsTo (base + 2416#64) .full ((stack.drop 2416).take 6240) ∗
             ptsTo (base + 8688#64) .full ((stack.drop 8688).take 2016) ∗
             ptsTo (base + 12272#64) .full ((stack.drop 12272).take 11200) ∗
             ptsTo (base + 23504#64) .full (stack.drop 23504)) ∗ F
  let sliceBytes :=
    Val.encodeLE .w64 (.int .w64 (base + 10704#64)) ++ Val.encodeLE .w64 (.int .w64 1568#64) ++
    Val.encodeLE .w64 (.int .w64 (base + 10704#64)) ++ Val.encodeLE .w64 (.int .w64 1568#64)
  apply arm64WpFuncM_call spec (F := RF) hCall
  · rw [hsplit stack hlen, hSlice, hPk]
    refine Entails.trans (by dsimp only [RF, sliceBytes]; sep_perm :
      _ ⊢ (ptsTo (base + 2384#64) .full sliceBytes ∗
           ptsTo (base + 10704#64) .full pk ∗
           ptsTo (base + 23472#64) .full ((stack.drop 23472).take 32) ∗
           ptsTo (base + 8656#64) .full ((stack.drop 8656).take 32)) ∗ RF)
      (sepConj_mono_left RF (hPre (base + 2384#64) (base + 23472#64) (base + 8656#64)
        (add_ofNat_toNat_le hbase (by omega) (by omega)) (add_ofNat_toNat_le hbase (by omega) (by omega))
        (add_ofNat_toNat_le hbase (by omega) (by omega)) (add_ofNat_toNat_le hbase (by omega) (by omega))))
  · intro rets
    refine Entails.trans (sepConj_mono_right RF (hPost (base + 2384#64) (base + 23472#64) (base + 8656#64) rets)) ?_
    refine Entails.trans (sepConj_sepExists_left RF _) ?_
    refine AtomSep.sepExists_elim fun out1Out => ?_
    refine Entails.trans (show (_ ⊢ ⌜out1Out.length = 32 ∧ rets.length = 1⌝ ∗
      (ptsTo (base + 2384#64) .full sliceBytes ∗
       ptsTo (base + 10704#64) .full pk ∗
       ptsTo (base + 23472#64) .full (sha3_256List pk) ∗
       ptsTo (base + 8656#64) .full out1Out ∗ RF)) by dsimp only [sliceBytes]; sep_perm) ?_
    refine pure_sep_elim_l fun ⟨hout1, hrl⟩ => ?_
    let s1 := writeSlice stack 23472 (sha3_256List pk)
    let s2 := writeSlice s1 8656 out1Out
    have hs1Len : s1.length = 25440 := writeSlice_len_eq hlen (by rw [sha3_256List_length]; omega)
    have hs2Len : s2.length = 25440 := writeSlice_len_eq hs1Len (by omega)
    have hEq :
        (ptsTo (base + 2384#64) .full ((stack.drop 2384).take 32) ∗
         ptsTo (base + 10704#64) .full pk ∗
         ptsTo (base + 23472#64) .full (sha3_256List pk) ∗
         ptsTo (base + 8656#64) .full out1Out ∗
         ptsTo base .full (stack.take 2384) ∗
         ptsTo (base + 2416#64) .full ((stack.drop 2416).take 6240) ∗
         ptsTo (base + 8688#64) .full ((stack.drop 8688).take 2016) ∗
         ptsTo (base + 12272#64) .full ((stack.drop 12272).take 11200) ∗
         ptsTo (base + 23504#64) .full (stack.drop 23504)) =
        ptsTo base .full s2 := by
      have hm := hsplit s2 hs2Len
      have h0 : (s2.drop 2384).take 32 = (stack.drop 2384).take 32 := by simp_slice [s2, s1]
      have h1 : (s2.drop 10704).take 1568 = pk := by simp_slice [s2, s1]; exact hPk
      have h2 : (s2.drop 23472).take 32 = sha3_256List pk := by
        simp_slice [s2]; dsimp only [s1]; rw [← sha3_256List_length pk]
        exact readSlice_writeSlice_same (bs := stack) (off := 23472) (by rw [sha3_256List_length]; omega)
      have h3 : (s2.drop 8656).take 32 = out1Out := by
        dsimp only [s2]; rw [← hout1]; exact readSlice_writeSlice_same (bs := s1) (off := 8656) (by omega)
      have h4 : s2.take 2384 = stack.take 2384 := by
        simpa using (show (s2.drop 0).take 2384 = (stack.drop 0).take 2384 by simp_slice [s2, s1])
      have h5 : (s2.drop 2416).take 6240 = (stack.drop 2416).take 6240 := by simp_slice [s2, s1]
      have h6 : (s2.drop 8688).take 2016 = (stack.drop 8688).take 2016 := by simp_slice [s2, s1]
      have h7 : (s2.drop 12272).take 11200 = (stack.drop 12272).take 11200 := by simp_slice [s2, s1]
      have h8 : s2.drop 23504 = stack.drop 23504 := by
        have h12 : (s2.drop 23504).take 1936 = (stack.drop 23504).take 1936 := by simp_slice [s2, s1]
        rwa [List.take_of_length_le (by simp [hs2Len]), List.take_of_length_le (by simp [hlen])] at h12
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8] at hm; exact hm.symm
    match rets, hrl with
    | [r0], _ =>
      refine Entails.trans ?_ (hCont r0 out1Out hout1)
      rw [← hEq]; dsimp only [RF, sliceBytes]; rw [← hSlice]; sep_perm

private theorem planKeptRes_reclaim_stack (ab : AllocaId → BitVec 64)
    (stack : List (BitVec 8)) (hlen : stack.length = 25440) (P : SepProp) :
    (ptsTo (ab 0) .full stack ∗ P) ⊢
      |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas kyberKgPlan ab ∗ P) := by
  have halloc : mlkemV5KyberKg_l1.allocas = [{ size := 25440, align := 16 }] := rfl
  have hkept : planKeptRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas kyberKgPlan ab =
      (ptsToUninit (ab 0) 25440 ∗ emp) := by
    rw [halloc]
    have hpart : allSlotPartitions [{ size := 25440, align := 16 }] kyberKgPlan =
        [(0, [SlotPiece.kept 0 0 25440])] := rfl
    dsimp only [planKeptRes]
    rw [hpart]
    simp [slotKeptRes, arm64V4Arch]
  rw [hkept]
  have hu := ptsTo_uninit_of_full (ab 0) stack
  rw [hlen] at hu
  refine Entails.trans (sepConj_mono_left _ hu) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  apply bupd_mono
  sep_perm

/-! ## 4. Part D (`b233..b234 -> ret`): `H(pk)` + Pack `sk ‖ pk` + Reclaim + Return `outPtr` -/

private theorem readSlice_append_slices (bs : List (BitVec 8)) (off l1 l2 : Nat) :
    (bs.drop off).take (l1 + l2) = (bs.drop off).take l1 ++ (bs.drop (off + l1)).take l2 := by
  have h1 := List.take_append_drop l1 ((bs.drop off).take (l1 + l2))
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
      show l1 + l2 - l1 = l2 by omega] at h1
  exact h1.symm

private theorem kyberKgV5_b234_ret
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {outPtr : BitVec 64} {stack : List (BitVec 8)} {P : SepProp}
    (hlen : stack.length = 25440)
    (hPost : P ⊢ post [.int .w64 outPtr]) :
    (ptsTo (ab 0) .full stack ∗ P) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost
        234 [.int .w64 outPtr] [] := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
  have hBlk : mlkemV5KyberKg_l1.blocks[234]? = some { params := [.int .w64], ops := [], term := .ret [0] } := rfl
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 234 hBlk]
  have hprom : (promoteBlock kyberKgPlan 234 { params := [.int .w64], ops := [], term := .ret [0] }).ops = [] := rfl
  rw [hprom]
  simp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.map, List.getD, arm64WpFuncM_ret]
  refine Entails.trans (planKeptRes_reclaim_stack ab stack hlen P) ?_
  exact bupd_mono (sepConj_mono_right _ hPost)

private theorem kyberKgV5_b233_to_ret
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {seedPtr outPtr : BitVec 64} {dqSeed : Dfrac}
    {stack seed pk skPke : List (BitVec 8)} {F : SepProp}
    (hMemcpy : KyberKgMemcpyOk envCtx)
    (hMemcpyU : KyberKgMemcpyUninitOk envCtx)
    (hKeccak : KyberKgKeccak256Ok envCtx)
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hout : outPtr.toNat + 4736 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25440)
    (hSeedLen : seed.length = 64)
    (hPkLen : pk.length = 1568)
    (hSkPkeLen : skPke.length = 1536)
    (hSeedPtr : (stack.drop 40).take 8 = Val.encodeLE .w64 (.int .w64 seedPtr))
    (hOutPtr : (stack.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr))
    (hPk : (stack.drop 21072).take 1568 = pk)
    (hSkPke : (stack.drop 23504).take 1536 = skPke)
    (hPost :
      let sk := skPke ++ pk ++ sha3_256List pk ++ seed.drop 32
      (ptsTo outPtr .full (sk ++ pk) ∗ ptsTo seedPtr dqSeed seed ∗ F) ⊢
        post [.int .w64 outPtr]) :
    (ptsTo (ab 0) .full stack ∗ ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost
        233 [] [] := by
  have houtSplit : ptsToUninit outPtr 4736 =
      (ptsToUninit outPtr 3168 ∗ ptsToUninit (outPtr + 3168#64) 1568) :=
    ptsToUninit_add (m := 3168) (n := 1568) (by omega)
  rw [houtSplit]
  refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
  have hBlk : mlkemV5KyberKg_l1.blocks[233]? = some (mlkemV5KyberKg_l1.blocks[233]'(by decide +kernel)) := rfl
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 233 hBlk]
  have hprom : (promoteBlock kyberKgPlan 233 (mlkemV5KyberKg_l1.blocks[233]'(by decide +kernel))).ops =
      ((mlkemV5KyberKg_l1.blocks[233]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig := rfl
  rw [hprom]
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => seedPtr | _ => outPtr
  let symMap : SymId → Option SymVal := fun _ => none
  let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro _ _ h; simp [symMap] at h
  have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
  have hnil : ([] : List Val) = (([] : List SymVal).map (SymVal.eval bases)) := rfl
  rw [List.reverse_nil, hnil]
  -- Op 7: memcpy(al+2384, al+23504, 1536)
  step_to hSym hAll 0 7 (.call 1 1 [5, 1, 3])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 2384#64), .int .w64 (ab 0 + 23504#64), .int .w64 1536#64]) (hArgs := rfl)]
  refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hStackLen (dstOff := 2384) (srcOff := 23504) (n := 1536)
    (by omega) (by omega) (by omega) (by omega) (by left; omega) ?_
  rw [hSkPke]; generalize hS1 : writeSlice stack 2384 skPke = stack1
  have hS1Len : stack1.length = 25440 := by rw [← hS1]; exact writeSlice_len_eq hStackLen (by omega)
  have hS1_sk : (stack1.drop 2384).take 1536 = skPke := by rw [← hS1]; exact readSlice_writeSlice_copy hSkPkeLen (by omega)
  have hS1_pk : (stack1.drop 21072).take 1568 = pk := by simp_slice [hS1]; exact hPk
  -- Op 17: memcpy(al+3920, al+21072, 1568)
  push_sym (.ptr 0 2384)
  step_to hSym hAll 8 17 (.call 1 1 [6, 2, 4])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 3920#64), .int .w64 (ab 0 + 21072#64), .int .w64 1568#64]) (hArgs := rfl)]
  refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hS1Len (dstOff := 3920) (srcOff := 21072) (n := 1568)
    (by omega) (by omega) (by omega) (by omega) (by left; omega) ?_
  rw [hS1_pk]; generalize hS2 : writeSlice stack1 3920 pk = stack2
  have hS2Len : stack2.length = 25440 := by rw [← hS2]; exact writeSlice_len_eq hS1Len (by omega)
  have hS2_pk : (stack2.drop 3920).take 1568 = pk := by rw [← hS2]; exact readSlice_writeSlice_copy hPkLen (by omega)
  have hS2_sk : (stack2.drop 2384).take 1536 = skPke := by simp_slice [hS2]; exact hS1_sk
  -- Op 27: memcpy(al+5488, al+2384, 1536)
  push_sym (.ptr 0 3920)
  step_to hSym hAll 18 27 (.call 1 1 [3, 7, 5])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 5488#64), .int .w64 (ab 0 + 2384#64), .int .w64 1536#64]) (hArgs := rfl)]
  refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hS2Len (dstOff := 5488) (srcOff := 2384) (n := 1536)
    (by omega) (by omega) (by omega) (by omega) (by right; omega) ?_
  rw [hS2_sk]; generalize hS3 : writeSlice stack2 5488 skPke = stack3
  have hS3Len : stack3.length = 25440 := by rw [← hS3]; exact writeSlice_len_eq hS2Len (by omega)
  have hS3_sk : (stack3.drop 5488).take 1536 = skPke := by rw [← hS3]; exact readSlice_writeSlice_copy hSkPkeLen (by omega)
  have hS3_pk : (stack3.drop 3920).take 1568 = pk := by simp_slice [hS3]; exact hS2_pk
  -- Op 38: memcpy(al+10704, al+3920, 1568)
  push_sym (.ptr 0 5488)
  step_to hSym hAll 28 38 (.call 1 1 [3, 7, 5])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 10704#64), .int .w64 (ab 0 + 3920#64), .int .w64 1568#64]) (hArgs := rfl)]
  refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hS3Len (dstOff := 10704) (srcOff := 3920) (n := 1568)
    (by omega) (by omega) (by omega) (by omega) (by right; omega) ?_
  rw [hS3_pk]; generalize hS4 : writeSlice stack3 10704 pk = stack4
  have hS4Len : stack4.length = 25440 := by rw [← hS4]; exact writeSlice_len_eq hS3Len (by omega)
  have hS4_pk : (stack4.drop 10704).take 1568 = pk := by rw [← hS4]; exact readSlice_writeSlice_copy hPkLen (by omega)
  -- Op 46: memcpy(al+7024, al+10704, 1568)
  push_sym (.ptr 0 10704)
  step_to hSym hAll 39 46 (.call 1 1 [4, 0, 2])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 7024#64), .int .w64 (ab 0 + 10704#64), .int .w64 1568#64]) (hArgs := rfl)]
  refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hS4Len (dstOff := 7024) (srcOff := 10704) (n := 1568)
    (by omega) (by omega) (by omega) (by omega) (by left; omega) ?_
  rw [hS4_pk]; generalize hS5 : writeSlice stack4 7024 pk = stack5
  have hS5Len : stack5.length = 25440 := by rw [← hS5]; exact writeSlice_len_eq hS4Len (by omega)
  have hS5_pk7024 : (stack5.drop 7024).take 1568 = pk := by rw [← hS5]; exact readSlice_writeSlice_copy hPkLen (by omega)
  -- Ops 47..67: 6 stores for keccak2_136_06 slice descriptor & output zeroing
  push_sym (.ptr 0 7024)
  step_to hSym hAll 47 56 (.store .w64 0 18)
  refine arm64WpFuncM_store_slice_sym (off := 2384) (v := .int .w64 (ab 0 + 10704#64)) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS5a : writeSlice stack5 2384 (Val.encodeLE .w64 (.int .w64 (ab 0 + 10704#64))) = stack5a
  have hS5aLen : stack5a.length = 25440 := by rw [← hS5a]; exact writeSlice_enc_len_eq hS5Len (by decide)
  step_to hSym hAll 57 58 (.store .w64 0 40)
  refine arm64WpFuncM_store_slice_sym (off := 2392) (v := .int .w64 1568#64) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS5b : writeSlice stack5a 2392 (Val.encodeLE .w64 (.int .w64 1568#64)) = stack5b
  have hS5bLen : stack5b.length = 25440 := by rw [← hS5b]; exact writeSlice_enc_len_eq hS5aLen (by decide)
  step_to hSym hAll 59 60 (.store .w128 0 10)
  refine arm64WpFuncM_store_slice_sym (off := 23472) (v := .v128 0#128) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS5c : writeSlice stack5b 23472 (Val.encodeLE .w128 (.v128 0#128)) = stack5c
  have hS5cLen : stack5c.length = 25440 := by rw [← hS5c]; exact writeSlice_enc_len_eq hS5bLen (by decide)
  step_to hSym hAll 61 62 (.store .w128 0 11)
  refine arm64WpFuncM_store_slice_sym (off := 23488) (v := .v128 0#128) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS5d : writeSlice stack5c 23488 (Val.encodeLE .w128 (.v128 0#128)) = stack5d
  have hS5dLen : stack5d.length = 25440 := by rw [← hS5d]; exact writeSlice_enc_len_eq hS5cLen (by decide)
  step_to hSym hAll 63 64 (.store .w64 0 22)
  refine arm64WpFuncM_store_slice_sym (off := 2400) (v := .int .w64 (ab 0 + 10704#64)) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS5e : writeSlice stack5d 2400 (Val.encodeLE .w64 (.int .w64 (ab 0 + 10704#64))) = stack5e
  have hS5eLen : stack5e.length = 25440 := by rw [← hS5e]; exact writeSlice_enc_len_eq hS5dLen (by decide)
  step_to hSym hAll 65 66 (.store .w64 0 44)
  refine arm64WpFuncM_store_slice_sym (off := 2408) (v := .int .w64 1568#64) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS5f : writeSlice stack5e 2408 (Val.encodeLE .w64 (.int .w64 1568#64)) = stack5f
  have hS5fLen : stack5f.length = 25440 := by rw [← hS5f]; exact writeSlice_enc_len_eq hS5eLen (by decide)
  have hS5f_pk10704 : (stack5f.drop 10704).take 1568 = pk := by
    simp_slice [hS5f, hS5e, hS5d, hS5c, hS5b, hS5a, hS5]; exact hS4_pk
  have hS5f_slice : (stack5f.drop 2384).take 32 =
      Val.encodeLE .w64 (.int .w64 (ab 0 + 10704#64)) ++ Val.encodeLE .w64 (.int .w64 1568#64) ++
      Val.encodeLE .w64 (.int .w64 (ab 0 + 10704#64)) ++ Val.encodeLE .w64 (.int .w64 1568#64) := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl,
        readSlice_append_slices, readSlice_append_slices, readSlice_append_slices]
    have c0 : (stack5f.drop 2384).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10704#64)) := by
      simp_slice [hS5f, hS5e, hS5d, hS5c, hS5b]; rw [← hS5a]
      exact readSlice_writeSlice_copy (Val.encodeLE_length .w64 _) (by omega)
    have c1 : (stack5f.drop 2392).take 8 = Val.encodeLE .w64 (.int .w64 1568#64) := by
      simp_slice [hS5f, hS5e, hS5d, hS5c]; rw [← hS5b]
      exact readSlice_writeSlice_copy (Val.encodeLE_length .w64 _) (by omega)
    have c2 : (stack5f.drop 2400).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10704#64)) := by
      simp_slice [hS5f]; rw [← hS5e]
      exact readSlice_writeSlice_copy (Val.encodeLE_length .w64 _) (by omega)
    have c3 : (stack5f.drop 2408).take 8 = Val.encodeLE .w64 (.int .w64 1568#64) := by
      rw [← hS5f]; exact readSlice_writeSlice_copy (Val.encodeLE_length .w64 _) (by omega)
    rw [c0, c1, c2, c3]; simp [List.append_assoc]
  -- Op 67: keccak2_136_06(al+2384, al+23472, al+8656)
  step_to hSym hAll 67 67 (.call 36 1 [10, 8, 6])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 2384#64), .int .w64 (ab 0 + 23472#64), .int .w64 (ab 0 + 8656#64)]) (hArgs := rfl)]
  refine arm64WpFuncM_call_keccak_b233 hKeccak hab hS5fLen hPkLen hS5f_slice hS5f_pk10704
    fun kr0 out1Out hout1 => ?_
  generalize hS5g : writeSlice stack5f 23472 (sha3_256List pk) = stack5g
  generalize hS6 : writeSlice stack5g 8656 out1Out = stack6
  have hS5gLen : stack5g.length = 25440 := by
    rw [← hS5g]; exact writeSlice_len_eq hS5fLen (by rw [sha3_256List_length]; omega)
  have hS6Len : stack6.length = 25440 := by rw [← hS6]; exact writeSlice_len_eq hS5gLen (by omega)
  have hdecSeed : Val.decodeLE .w64 ((stack6.drop 40).take 8) = .int .w64 seedPtr := by
    have h : (stack6.drop 40).take 8 = Val.encodeLE .w64 (.int .w64 seedPtr) := by
      simp_slice [hS6, hS5g, hS5f, hS5e, hS5d, hS5c, hS5b, hS5a, hS5, hS4, hS3, hS2, hS1]; exact hSeedPtr
    rw [h]; exact Val.decodeLE_encodeLE .w64 rfl
  have hdecOut : Val.decodeLE .w64 ((stack6.drop 48).take 8) = .int .w64 outPtr := by
    have h : (stack6.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr) := by
      simp_slice [hS6, hS5g, hS5f, hS5e, hS5d, hS5c, hS5b, hS5a, hS5, hS4, hS3, hS2, hS1]; exact hOutPtr
    rw [h]; exact Val.decodeLE_encodeLE .w64 rfl
  have hS6_hPk : (stack6.drop 23472).take 32 = sha3_256List pk := by
    simp_slice [hS6]; rw [← hS5g]
    exact readSlice_writeSlice_copy (sha3_256List_length pk) (by omega)
  let vH0 : Val := Val.decodeLE .w128 ((stack6.drop 23472).take 16)
  let vH1 : Val := Val.decodeLE .w128 ((stack6.drop 23488).take 16)
  let vZ0 : Val := Val.decodeLE .w128 ((seed.drop 32).take 16)
  let vZ1 : Val := Val.decodeLE .w128 ((seed.drop 48).take 16)
  have hEncH0 : Val.encodeLE .w128 vH0 = (sha3_256List pk).take 16 := by
    have h2 : (stack6.drop 23472).take 16 = (sha3_256List pk).take 16 := by
      have := congrArg (List.take 16) hS6_hPk; simpa [List.take_take] using this
    rw [show vH0 = Val.decodeLE .w128 ((sha3_256List pk).take 16) by simp [vH0, h2]]
    exact Val.encodeLE_decodeLE .w128 (by simp [sha3_256List_length])
  have hEncH1 : Val.encodeLE .w128 vH1 = (sha3_256List pk).drop 16 := by
    have h2 : (stack6.drop 23488).take 16 = (sha3_256List pk).drop 16 := by
      have := congrArg (List.drop 16) hS6_hPk; rw [List.drop_take, List.drop_drop] at this; simpa using this
    rw [show vH1 = Val.decodeLE .w128 ((sha3_256List pk).drop 16) by simp [vH1, h2]]
    exact Val.encodeLE_decodeLE .w128 (by simp [sha3_256List_length])
  have hEncZ0 : Val.encodeLE .w128 vZ0 = (seed.drop 32).take 16 := Val.encodeLE_decodeLE .w128 (by simp [hSeedLen])
  have hEncZ1 : Val.encodeLE .w128 vZ1 = (seed.drop 48).take 16 := Val.encodeLE_decodeLE .w128 (by simp [hSeedLen])
  -- Ops 68..98: loads of seedPtr, outPtr, H(pk), seed[32..64), stores into sk[3104..3168), memcpyUninit pk
  push_sym (.val kr0)
  step_to hSym hAll 68 69 (.load .w64 0)
  refine arm64WpFuncM_load_slice_sym (off := 40) (sv := .ptr 1 0) rfl (by dsimp [MemW.bytes]; omega) (by omega) hdecSeed ?_
  step_to hSym hAll 70 72 (.load .w64 0)
  refine arm64WpFuncM_load_slice_sym (off := 48) (sv := .val (.int .w64 outPtr)) rfl (by dsimp [MemW.bytes]; omega) (by omega) hdecOut ?_
  step_to hSym hAll 73 75 (.load .w128 0)
  refine arm64WpFuncM_load_slice_sym (off := 23472) (sv := .val vH0) rfl (by dsimp [MemW.bytes]; omega) (by omega) rfl ?_
  step_to hSym hAll 76 77 (.load .w128 0)
  refine arm64WpFuncM_load_slice_sym (off := 23488) (sv := .val vH1) rfl (by dsimp [MemW.bytes]; omega) (by omega) rfl ?_
  step_to hSym hAll 78 83 (.store .w128 0 7)
  refine arm64WpFuncM_store_slice_sym (off := 8592) (v := vH0) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS6a : writeSlice stack6 8592 (Val.encodeLE .w128 vH0) = stack6a
  have hS6aLen : stack6a.length = 25440 := by rw [← hS6a]; exact writeSlice_enc_len_eq hS6Len (by decide)
  step_to hSym hAll 84 86 (.load .w128 0)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo seedPtr dqSeed seed ∗ (ptsTo (ab 0) .full stack6a ∗ ptsToUninit outPtr 3168 ∗ ptsToUninit (outPtr + 3168#64) 1568 ∗ F)) ?_
  refine arm64WpFuncM_load_slice_sym (off := 32) (sv := .val vZ0) rfl (by dsimp [MemW.bytes]; omega) (by omega) rfl ?_
  step_to hSym hAll 87 89 (.load .w128 0)
  refine arm64WpFuncM_load_slice_sym (off := 48) (sv := .val vZ1) rfl (by dsimp [MemW.bytes]; omega) (by omega) rfl ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (ab 0) .full stack6a ∗ (ptsToUninit outPtr 3168 ∗ ptsToUninit (outPtr + 3168#64) 1568 ∗ ptsTo seedPtr dqSeed seed ∗ F)) ?_
  step_to hSym hAll 90 93 (.store .w128 0 14)
  refine arm64WpFuncM_store_slice_sym (off := 8608) (v := vH1) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS6b : writeSlice stack6a 8608 (Val.encodeLE .w128 vH1) = stack6b
  have hS6bLen : stack6b.length = 25440 := by rw [← hS6b]; exact writeSlice_enc_len_eq hS6aLen (by decide)
  step_to hSym hAll 94 95 (.store .w128 0 7)
  refine arm64WpFuncM_store_slice_sym (off := 8624) (v := vZ0) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS6c : writeSlice stack6b 8624 (Val.encodeLE .w128 vZ0) = stack6c
  have hS6cLen : stack6c.length = 25440 := by rw [← hS6c]; exact writeSlice_enc_len_eq hS6bLen (by decide)
  step_to hSym hAll 96 97 (.store .w128 0 5)
  refine arm64WpFuncM_store_slice_sym (off := 8640) (v := vZ1) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS7 : writeSlice stack6c 8640 (Val.encodeLE .w128 vZ1) = stack7
  have hS7Len : stack7.length = 25440 := by rw [← hS7]; exact writeSlice_enc_len_eq hS6cLen (by decide)
  -- Op 98: memcpyUninit(outPtr + 3168, al + 10704, 1568)
  step_to hSym hAll 98 98 (.call 1 1 [3, 14, 12])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (outPtr + 3168#64), .int .w64 (ab 0 + 10704#64), .int .w64 1568#64]) (hArgs := rfl)]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (ab 0) .full stack7 ∗ ptsToUninit (outPtr + 3168#64) 1568 ∗
        (ptsToUninit outPtr 3168 ∗ ptsTo seedPtr dqSeed seed ∗ F)) ?_
  refine arm64WpFuncM_call_memcpy_stack_to_uninit hMemcpyU hab
    (add_ofNat_toNat_le hout (by omega) (by omega)) hS7Len (srcOff := 10704) (n := 1568) (by omega) (by omega) (by omega) ?_
  -- Op 106: memcpyUninit(outPtr, al + 5488, 3168)
  push_sym (.val (.int .w64 (outPtr + 3168#64)))
  step_to hSym hAll 99 106 (.call 1 1 [4, 0, 2])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 outPtr, .int .w64 (ab 0 + 5488#64), .int .w64 3168#64])
    (hArgs := by change [Val.int .w64 (0#64 ||| outPtr), Val.int .w64 (ab 0 + 5488#64), Val.int .w64 3168#64] = _; rw [BitVec.zero_or])]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (ab 0) .full stack7 ∗ ptsToUninit outPtr 3168 ∗
        (ptsTo (outPtr + 3168#64) .full ((stack7.drop 10704).take 1568) ∗ ptsTo seedPtr dqSeed seed ∗ F)) ?_
  refine arm64WpFuncM_call_memcpy_stack_to_uninit hMemcpyU hab
    (by omega) hS7Len (srcOff := 5488) (n := 3168) (by omega) (by omega) (by omega) ?_
  -- Terminator: Term.br 234 [0]
  have hEmpty : ((mlkemV5KyberKg_l1.blocks[233]'(by decide +kernel)).ops.drop 107).map PromotedOp.orig = [] := rfl
  have hTerm233 : (mlkemV5KyberKg_l1.blocks[233]'(by decide +kernel)).term = .br 234 [0] := rfl
  rw [hEmpty, hTerm233]
  simp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.map, List.getD, arm64WpFuncM_ret]
  have hS7_pk : (stack7.drop 10704).take 1568 = pk := by
    simp_slice [hS7, hS6c, hS6b, hS6a, hS6, hS5g]; exact hS5f_pk10704
  have hS7_sk : (stack7.drop 5488).take 3168 = skPke ++ pk ++ sha3_256List pk ++ seed.drop 32 := by
    rw [show (3168 : Nat) = 1536 + (1568 + (16 + (16 + (16 + 16)))) from rfl,
        readSlice_append_slices, readSlice_append_slices, readSlice_append_slices,
        readSlice_append_slices, readSlice_append_slices]
    have hP0 : (stack7.drop 5488).take 1536 = skPke := by
      simp_slice [hS7, hS6c, hS6b, hS6a, hS6, hS5g, hS5f, hS5e, hS5d, hS5c, hS5b, hS5a, hS5, hS4]; exact hS3_sk
    have hP1 : (stack7.drop 7024).take 1568 = pk := by
      simp_slice [hS7, hS6c, hS6b, hS6a, hS6, hS5g, hS5f, hS5e, hS5d, hS5c, hS5b, hS5a]; exact hS5_pk7024
    have hP2 : (stack7.drop 8592).take 16 = (sha3_256List pk).take 16 := by
      simp_slice [hS7, hS6c, hS6b]; rw [← hS6a]
      rw [readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega), hEncH0]
    have hP3 : (stack7.drop 8608).take 16 = (sha3_256List pk).drop 16 := by
      simp_slice [hS7, hS6c]; rw [← hS6b]
      rw [readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega), hEncH1]
    have hP4 : (stack7.drop 8624).take 16 = (seed.drop 32).take 16 := by
      simp_slice [hS7]; rw [← hS6c]
      rw [readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega), hEncZ0]
    have hP5 : (stack7.drop 8640).take 16 = (seed.drop 48).take 16 := by
      rw [← hS7]; rw [readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega), hEncZ1]
    have hzSplit : (seed.drop 32).take 16 ++ (seed.drop 48).take 16 = seed.drop 32 := by
      have h1 := readSlice_append_slices seed 32 16 16
      rw [show (16 + 16 : Nat) = 32 from rfl, List.take_of_length_le (by simp [hSeedLen])] at h1
      exact h1.symm
    rw [hP0, hP1, hP2, hP3, hP4, hP5, hzSplit, ← List.append_assoc ((sha3_256List pk).take 16),
        List.take_append_drop]
    simp only [List.append_assoc]
  rw [hS7_pk, hS7_sk]
  let sk := skPke ++ pk ++ sha3_256List pk ++ seed.drop 32
  have hSkLen : sk.length = 3168 := by simp [sk, hSkPkeLen, hPkLen, sha3_256List_length, hSeedLen]
  have houtMerge : (ptsTo outPtr .full sk ∗ ptsTo (outPtr + 3168#64) .full pk) = ptsTo outPtr .full (sk ++ pk) := by
    have := ptsTo_append (addr := outPtr) (dq := .full) (bs1 := sk) (bs2 := pk) (by omega)
    rw [hSkLen] at this; exact this.symm
  refine Entails.trans (by rw [← houtMerge]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stack7 ∗ (ptsTo outPtr .full (sk ++ pk) ∗ ptsTo seedPtr dqSeed seed ∗ F)) ?_
  exact kyberKgV5_b234_ret hS7Len hPost

/-! ## 5. Parts B & C — Rolled 4-Poly `Serialize12` (`b225..b232 -> b233`) -/

private theorem symVal_eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off with | zero => simp [SymVal.eval] | succ _ => rfl

private theorem val_encodeLE_w16 (h : BitVec 16) :
    Val.encodeLE .w16 (.int .w16 h) = leBytes16 h := by
  simp only [Val.encodeLE, Val.asInt, W.bits, leBytes16, AsmCore.leBytes16]
  rfl

private theorem val_encodeLE_w32 (w : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 w) = leBytes32 w := by
  simp only [Val.encodeLE, Val.asInt, W.bits, leBytes32, AsmCore.leBytes32]
  rfl

private theorem val_encodeLE_w128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  simp only [Val.encodeLE, Val.as128, leBytes128, AsmCore.leBytes128]

private theorem truncate16_zeroExtend128 (x : BitVec 16) :
    (x.zeroExtend 128).truncate 16 = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem writeSlice_ser12_8stores (bs : List (BitVec 8)) (off : Nat) (v0 v1 : BitVec 128)
    (hoff : off + 24 ≤ bs.length) :
    let m0 := ser12VecPipe v0
    let m1 := ser12VecPipe v1
    let m0Hi := simdExt16b m0 m0 8
    let m1Hi := simdExt16b m1 m1 8
    let s1 := writeSlice bs off (Val.encodeLE .w32 (.int .w32 (m0.truncate 32)))
    let s2 := writeSlice s1 (off + 12) (Val.encodeLE .w32 (.int .w32 (m1.truncate 32)))
    let s3 := writeSlice s2 (off + 6) (Val.encodeLE .w32 (.int .w32 (m0Hi.truncate 32)))
    let s4 := writeSlice s3 (off + 4) (Val.encodeLE .w16 (.int .w16 (((lane16 m0 2).zeroExtend 128).truncate 16)))
    let s5 := writeSlice s4 (off + 16) (Val.encodeLE .w16 (.int .w16 (((lane16 m1 2).zeroExtend 128).truncate 16)))
    let s6 := writeSlice s5 (off + 18) (Val.encodeLE .w32 (.int .w32 (m1Hi.truncate 32)))
    let s7 := writeSlice s6 (off + 10) (Val.encodeLE .w16 (.int .w16 (((lane16 m0Hi 2).zeroExtend 128).truncate 16)))
    writeSlice s7 (off + 22) (Val.encodeLE .w16 (.int .w16 (((lane16 m1Hi 2).zeroExtend 128).truncate 16))) =
    writeSlice bs off (ser12PairBytes v0 v1) := by
  dsimp only [ser12PairBytes]
  simp only [truncate16_zeroExtend128, val_encodeLE_w32, val_encodeLE_w16]
  set b0 := leBytes32 ((ser12VecPipe v0).truncate 32)
  set b4 := leBytes16 (lane16 (ser12VecPipe v0) 2)
  set b6 := leBytes32 ((simdExt16b (ser12VecPipe v0) (ser12VecPipe v0) 8).truncate 32)
  set b10 := leBytes16 (lane16 (simdExt16b (ser12VecPipe v0) (ser12VecPipe v0) 8) 2)
  set b12 := leBytes32 ((ser12VecPipe v1).truncate 32)
  set b16 := leBytes16 (lane16 (ser12VecPipe v1) 2)
  set b18 := leBytes32 ((simdExt16b (ser12VecPipe v1) (ser12VecPipe v1) 8).truncate 32)
  set b22 := leBytes16 (lane16 (simdExt16b (ser12VecPipe v1) (ser12VecPipe v1) 8) 2)
  have l0 : b0.length = 4 := by simp [b0]
  have l4 : b4.length = 2 := by simp [b4]
  have l6 : b6.length = 4 := by simp [b6]
  have l10 : b10.length = 2 := by simp [b10]
  have l12 : b12.length = 4 := by simp [b12]
  have l16 : b16.length = 2 := by simp [b16]
  have l18 : b18.length = 4 := by simp [b18]
  have l22 : b22.length = 2 := by simp [b22]
  -- Reorder: (0, 12, 6, 4, 16, 18, 10, 22) -> (0, 4, 6, 10, 12, 16, 18, 22)
  have hL : ∀ (s p : List (BitVec 8)) (o : Nat), s.length = bs.length → o + p.length ≤ bs.length →
      (writeSlice s o p).length = bs.length := fun s p o hs ho => by rw [writeSlice_length (by omega), hs]
  have hC : ∀ (s p1 p2 : List (BitVec 8)) (o1 o2 : Nat),
      s.length = bs.length → o1 + p1.length ≤ bs.length → o2 + p2.length ≤ bs.length →
      (o1 + p1.length ≤ o2 ∨ o2 + p2.length ≤ o1) →
      writeSlice (writeSlice s o1 p1) o2 p2 = writeSlice (writeSlice s o2 p2) o1 p1 :=
    fun s p1 p2 o1 o2 hs h1 h2 hd => writeSlice_writeSlice_comm s p1 p2 o1 o2 (by omega) (by omega) hd
  have hA : ∀ (s p1 p2 : List (BitVec 8)) (o1 o2 : Nat),
      s.length = bs.length → o2 = o1 + p1.length → o1 + p1.length + p2.length ≤ bs.length →
      writeSlice (writeSlice s o1 p1) o2 p2 = writeSlice s o1 (p1 ++ p2) := by
    intro s p1 p2 o1 o2 hs ho hbd; subst ho; exact writeSlice_writeSlice_adjacent s p1 p2 o1 (by omega)
  have L0 : (writeSlice bs off b0).length = bs.length := hL _ _ _ rfl (by omega)
  have L0_12 : (writeSlice (writeSlice bs off b0) (off + 12) b12).length = bs.length := hL _ _ _ L0 (by omega)
  -- Move b4 past b6, then past b12: (0, 12, 6, 4) -> (0, 4, 12, 6)
  rw [hC _ b6 b4 (off + 6) (off + 4) L0_12 (by omega) (by omega) (by right; omega)]
  rw [hC _ b12 b4 (off + 12) (off + 4) L0 (by omega) (by omega) (by right; omega)]
  have L04 : (writeSlice (writeSlice bs off b0) (off + 4) b4).length = bs.length := hL _ _ _ L0 (by omega)
  -- Move b6 past b12: (0, 4, 12, 6) -> (0, 4, 6, 12)
  rw [hC _ b12 b6 (off + 12) (off + 6) L04 (by omega) (by omega) (by right; omega)]
  have L046 : (writeSlice (writeSlice (writeSlice bs off b0) (off + 4) b4) (off + 6) b6).length = bs.length :=
    hL _ _ _ L04 (by omega)
  have L046_12 : (writeSlice (writeSlice (writeSlice (writeSlice bs off b0) (off + 4) b4) (off + 6) b6) (off + 12) b12).length = bs.length :=
    hL _ _ _ L046 (by omega)
  have L046_12_16 : (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice bs off b0) (off + 4) b4) (off + 6) b6) (off + 12) b12) (off + 16) b16).length = bs.length :=
    hL _ _ _ L046_12 (by omega)
  -- Move b10 past b18, b16, b12: (0, 4, 6, 12, 16, 18, 10) -> (0, 4, 6, 10, 12, 16, 18)
  rw [hC _ b18 b10 (off + 18) (off + 10) L046_12_16 (by omega) (by omega) (by right; omega)]
  rw [hC _ b16 b10 (off + 16) (off + 10) L046_12 (by omega) (by omega) (by right; omega)]
  rw [hC _ b12 b10 (off + 12) (off + 10) L046 (by omega) (by omega) (by right; omega)]
  -- Merge adjacent slices left-to-right: 0+4+6+10+12+16+18+22
  rw [hA _ b0 b4 off (off + 4) rfl (by omega) (by omega)]
  rw [hA _ (b0 ++ b4) b6 off (off + 6) rfl (by simp [l0, l4]) (by simp [l0, l4, l6]; omega)]
  rw [hA _ (b0 ++ b4 ++ b6) b10 off (off + 10) rfl (by simp [l0, l4, l6]) (by simp [l0, l4, l6, l10]; omega)]
  rw [hA _ (b0 ++ b4 ++ b6 ++ b10) b12 off (off + 12) rfl (by simp [l0, l4, l6, l10]) (by simp [l0, l4, l6, l10, l12]; omega)]
  rw [hA _ (b0 ++ b4 ++ b6 ++ b10 ++ b12) b16 off (off + 16) rfl (by simp [l0, l4, l6, l10, l12]) (by simp [l0, l4, l6, l10, l12, l16]; omega)]
  rw [hA _ (b0 ++ b4 ++ b6 ++ b10 ++ b12 ++ b16) b18 off (off + 18) rfl (by simp [l0, l4, l6, l10, l12, l16]) (by simp [l0, l4, l6, l10, l12, l16, l18]; omega)]
  rw [hA _ (b0 ++ b4 ++ b6 ++ b10 ++ b12 ++ b16 ++ b18) b22 off (off + 22) rfl (by simp [l0, l4, l6, l10, l12, l16, l18]) (by simp [l0, l4, l6, l10, l12, l16, l18, l22]; omega)]

private def buildPoly32 (f : Fin 32 → BitVec 128) : Nat → Nat → List (BitVec 8)
  | 0, base => leBytes128 (f ⟨base % 32, Nat.mod_lt _ (by decide)⟩)
  | d + 1, base => buildPoly32 f d base ++ buildPoly32 f d (base + 2 ^ d)

private theorem buildPoly32_length (f : Fin 32 → BitVec 128) :
    ∀ (d base : Nat), (buildPoly32 f d base).length = 16 * 2 ^ d
  | 0, _ => by simp [buildPoly32]
  | d + 1, base => by
      simp only [buildPoly32, List.length_append, buildPoly32_length f d]
      rw [Nat.pow_succ]; omega

private theorem poly32Bytes_chunk16 (f : Fin 32 → BitVec 128) (j : Fin 32) :
    ((poly32Bytes f).drop (16 * j.1)).take 16 = Val.encodeLE .w128 (.v128 (f j)) := by
  rw [val_encodeLE_w128]
  have hEq : poly32Bytes f = buildPoly32 f 5 0 := rfl
  rw [hEq]
  have htree : ∀ (d base idx : Nat), idx < 2 ^ d → base + 2 ^ d ≤ 32 →
      ((buildPoly32 f d base).drop (16 * idx)).take 16 =
        leBytes128 (f ⟨(base + idx) % 32, Nat.mod_lt _ (by decide)⟩) := by
    intro d
    induction d with
    | zero =>
      intro base idx hidx _
      have hi0 : idx = 0 := by omega
      subst hi0; simp [buildPoly32]
    | succ d ih =>
      intro base idx hidx hbd
      have hlenL : (buildPoly32 f d base).length = 16 * 2 ^ d := buildPoly32_length f d base
      simp only [buildPoly32]
      by_cases hlt : idx < 2 ^ d
      · rw [List.drop_append, List.take_append_of_le_length (by simp [hlenL]; omega)]
        exact ih base idx hlt (by rw [Nat.pow_succ] at hbd; omega)
      · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlenL,
            show 16 * idx - 16 * 2 ^ d = 16 * (idx - 2 ^ d) by omega]
        have h1 := ih (base + 2 ^ d) (idx - 2 ^ d) (by rw [Nat.pow_succ] at hidx; omega)
          (by rw [Nat.pow_succ] at hbd; omega)
        rwa [show base + 2 ^ d + (idx - 2 ^ d) = base + idx by omega] at h1
  have h5 := htree 5 0 j.1 j.2 (by decide)
  simpa [Nat.mod_eq_of_lt j.2] using h5

private theorem readSlice_nested_slice {bs sub : List (BitVec 8)} {off subOff len subLen : Nat}
    (h : (bs.drop off).take len = sub) (hsub : subOff + subLen ≤ len) :
    (bs.drop (off + subOff)).take subLen = (sub.drop subOff).take subLen := by
  rw [← h, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem poly32Bytes_decode_chunk {stack : List (BitVec 8)} {p : Poly16} {baseOff : Nat}
    (hp : (stack.drop baseOff).take 512 = poly32Bytes (PolyVec128 p)) (j : Fin 32) :
    Val.decodeLE .w128 ((stack.drop (baseOff + 16 * j.1)).take 16) = .v128 (PolyVec128 p j) := by
  rw [readSlice_nested_slice hp (by omega), poly32Bytes_chunk16]
  exact Val.decodeLE_encodeLE .w128 rfl

private theorem arm64WpFuncM_pure_push_sym {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {op : CorePureOp} {argVars : List VarId}
    {rest : List PromotedOp} {senv : List SymVal} {sv : SymVal} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {P : SepProp}
    (hEval : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op
        (argVars.map fun v => (symEnvGet senv v).eval bases) = sv.eval bases)
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest ((sv :: senv).map (SymVal.eval bases)) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
        (PromotedOp.orig (.pure op argVars) :: rest) (senv.map (SymVal.eval bases)) regs k) := by
  dsimp only [evalPromotedOps, envGetList]
  have hmap : argVars.map (envGet (senv.map (SymVal.eval bases))) =
      argVars.map (fun v => (symEnvGet senv v).eval bases) :=
    List.map_congr_left fun v _ => envGet_map_symVal bases senv v
  rw [hmap, hEval]; exact hCont

private theorem symBuf_preserves_aligned {base : BitVec 64} {stack stack' : List (BitVec 8)}
    {sb' : SymBuf} (hLen : stack.length = 25440)
    (hSbLen : sb'.len = 25440)
    (hCh : sb'.chunk16 = some (fun k => (Val.decodeLE .w128 ((stack.drop (16 * k)).take 16)).as128))
    (hM : sb'.Matches (.init base .full stack'))
    (off m : Nat) (hMod : off % 16 = 0) (hBnd : off + 16 * m ≤ 25440)
    (hMiss : ∀ j < m, lookupNat sb'.cache16 (off + 16 * j) = none) :
    (stack'.drop off).take (16 * m) = (stack.drop off).take (16 * m) := by
  induction m generalizing off with
  | zero => simp
  | succ m ih =>
    rw [show 16 * (m + 1) = 16 + 16 * m by omega, readSlice_append_slices, readSlice_append_slices]
    congr 1
    · have hk : 16 * (off / 16) = off := by omega
      have hget := hM.get_chunk16 hCh (k := off / 16)
        (by rw [hk]; simpa using hMiss 0 (by omega)) (by omega)
      rw [hk] at hget; rw [hget]
      have hlen16 : ((stack.drop off).take 16).length = 16 := by simp [hLen]; omega
      have hv := Val.encodeLE_decodeLE .w128 hlen16
      cases hd : Val.decodeLE .w128 ((stack.drop off).take 16) with
      | v128 v => simpa [hd, Val.as128] using hv
      | int _ _ => simp [Val.decodeLE] at hd
      | bool _ => simp [Val.decodeLE] at hd
    · exact ih (off + 16) (by omega) (by omega) fun j hj => by
        have := hMiss (j + 1) (by omega)
        rwa [show off + 16 * (j + 1) = off + 16 + 16 * j by omega] at this

private theorem writeSlice_prefix_extend {stack bs : List (BitVec 8)} {baseOff k stride : Nat}
    (hStack : baseOff + stride * (k + 1) ≤ stack.length)
    (hBs : stride * (k + 1) ≤ bs.length)
    (hPrev : (stack.drop baseOff).take (stride * k) = bs.take (stride * k)) :
    ((writeSlice stack (baseOff + stride * k) (readSlice bs (stride * k) stride)).drop baseOff).take
      (stride * (k + 1)) = bs.take (stride * (k + 1)) := by
  have hmul : stride * (k + 1) = stride * k + stride := Nat.mul_succ stride k
  have hplen : (readSlice bs (stride * k) stride).length = stride := by
    simp only [readSlice, List.length_take, List.length_drop]; omega
  rw [hmul, readSlice_append_slices]
  have hL : ((writeSlice stack (baseOff + stride * k) (readSlice bs (stride * k) stride)).drop baseOff).take
      (stride * k) = bs.take (stride * k) := by
    rw [readSlice_writeSlice_disj stack _ (baseOff + stride * k) baseOff (stride * k)
        (by omega) (by omega) (by left; omega), hPrev]
  have hR : ((writeSlice stack (baseOff + stride * k) (readSlice bs (stride * k) stride)).drop
      (baseOff + stride * k)).take stride = readSlice bs (stride * k) stride :=
    readSlice_writeSlice_copy hplen (by omega)
  rw [hL, hR]
  have hsplit := readSlice_append_slices bs 0 (stride * k) stride
  simpa [readSlice] using hsplit.symm

private theorem evalPromotedTerm_br_sym
    (bases : Nat → BitVec 64) (nb : BlockId) (args : List VarId)
    (senv : List SymVal) (regs : RegEnv) (vals : List Val)
    (hvals : args.map (fun v => (symEnvGet senv v).eval bases) = vals) :
    evalPromotedTerm (.br nb args) (senv.map (SymVal.eval bases)) regs =
    FuncM.ret (StepOutcome.jump nb vals regs) := by
  dsimp only [evalPromotedTerm, envGetList]
  rw [List.map_congr_left fun v _ => envGet_map_symVal bases senv v, hvals]

private theorem evalPromotedTerm_br_sym_raw
    (bases : Nat → BitVec 64) (nb : BlockId) (args : List VarId)
    (senv : List SymVal) (regs : RegEnv) :
    evalPromotedTerm (.br nb args) (senv.map (SymVal.eval bases)) regs =
    FuncM.ret (StepOutcome.jump nb ((args.map (symEnvGet senv)).map (SymVal.eval bases)) regs) :=
  evalPromotedTerm_br_sym bases nb args senv regs _ (by rw [List.map_map]; rfl)

private theorem evalPromotedTerm_condBr_sym
    (bases : Nat → BitVec 64) (condVar : VarId) (tb fb : BlockId)
    (targs fargs : List VarId) (senv : List SymVal) (regs : RegEnv)
    (c : Bool) (tvals fvals : List Val)
    (hc : ((symEnvGet senv condVar).eval bases).asBool = c)
    (ht : targs.map (fun v => (symEnvGet senv v).eval bases) = tvals)
    (hf : fargs.map (fun v => (symEnvGet senv v).eval bases) = fvals) :
    evalPromotedTerm (.condBr condVar tb targs fb fargs) (senv.map (SymVal.eval bases)) regs =
    FuncM.ret (if c then StepOutcome.jump tb tvals regs else StepOutcome.jump fb fvals regs) := by
  dsimp only [evalPromotedTerm, envGetList]
  have ht' : targs.map (envGet (senv.map (SymVal.eval bases))) = tvals :=
    (List.map_congr_left fun v _ => envGet_map_symVal bases senv v).trans ht
  have hf' : fargs.map (envGet (senv.map (SymVal.eval bases))) = fvals :=
    (List.map_congr_left fun v _ => envGet_map_symVal bases senv v).trans hf
  rw [envGet_map_symVal, hc, ht', hf']
  cases c <;> rfl

private def enc4 (v : Array Poly) : List (BitVec 8) :=
  byteEncode 12 (v.getD 0 zeroPoly) ++ byteEncode 12 (v.getD 1 zeroPoly) ++
  byteEncode 12 (v.getD 2 zeroPoly) ++ byteEncode 12 (v.getD 3 zeroPoly)

private theorem enc4_length (v : Array Poly) : (enc4 v).length = 1536 := by
  simp [enc4, byteEncode_length]

private theorem enc4_slice (v : Array Poly) (idx : Fin 4) :
    readSlice (enc4 v) (384 * idx.1) 384 = byteEncode 12 (v.getD idx.1 zeroPoly) := by
  have hlen : ∀ i, (byteEncode 12 (v.getD i zeroPoly)).length = 384 := fun _ => byteEncode_length _ _
  fin_cases idx <;> dsimp only [readSlice, enc4] <;> simp only [List.append_assoc]
  · rw [List.drop_zero, List.take_append_of_le_length (by rw [hlen]), List.take_of_length_le (by rw [hlen])]
  · rw [List.drop_append, hlen, List.drop_of_length_le (by rw [hlen]), List.nil_append,
        show 384 * 1 - 384 = 0 from rfl, List.drop_zero,
        List.take_append_of_le_length (by rw [hlen]), List.take_of_length_le (by rw [hlen])]
  · rw [List.drop_append, hlen, List.drop_of_length_le (by rw [hlen]; omega), List.nil_append,
        List.drop_append, hlen, List.drop_of_length_le (by rw [hlen]), List.nil_append,
        show 384 * 2 - 384 - 384 = 0 from rfl, List.drop_zero,
        List.take_append_of_le_length (by rw [hlen]), List.take_of_length_le (by rw [hlen])]
  · rw [List.drop_append, hlen, List.drop_of_length_le (by rw [hlen]; omega), List.nil_append,
        List.drop_append, hlen, List.drop_of_length_le (by rw [hlen]; omega), List.nil_append,
        List.drop_append, hlen, List.drop_of_length_le (by rw [hlen]), List.nil_append,
        show 384 * 3 - 384 - 384 - 384 = 0 from rfl, List.drop_zero, List.take_of_length_le (by rw [hlen])]

private theorem kyberKgV5_b227_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {idx : Fin 4} {p16 : Poly16} {f : Poly} {stack0 : List (BitVec 8)} {F : SepProp}
    (hpB : PolyBounded16 1664 p16) (hpR : PolyRepresents p16 f)
    (hfC : ∀ j < 256, f.getD j 0 < mlkemQ)
    (hPoly : (stack0.drop (18896 + 512 * idx.1)).take 512 = poly32Bytes (PolyVec128 p16))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop 2384).take 384 = byteEncode 12 f →
      (∀ o l, o + l ≤ 25440 → (o + l ≤ 2384 ∨ 2768 ≤ o) → (stack'.drop o).take l = (stack0.drop o).take l) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost
          228 [.int .w64 (ab 0 + 21072#64), .int .w64 (BitVec.ofNat 64 idx.1),
               .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx.1)), .int .w64 384#64,
               .int .w64 10240#64, .int .w64 (ab 0 + 2384#64),
               .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 16))] []) :
    ∀ (rem k : Nat) (stack : List (BitVec 8)),
      k + rem = 16 → rem > 0 → stack.length = 25440 →
      (stack.drop 2384).take (24 * k) = (byteEncode 12 f).take (24 * k) →
      (∀ o l, o + l ≤ 25440 → (o + l ≤ 2384 ∨ 2768 ≤ o) → (stack.drop o).take l = (stack0.drop o).take l) →
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost
          227 [.int .w64 (BitVec.ofNat 64 (24 * k)), .int .w64 (ab 0 + 21072#64),
               .int .w64 (BitVec.ofNat 64 idx.1), .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx.1)),
               .int .w64 384#64, .int .w64 10240#64,
               .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 32 * k + 16)),
               .int .w64 (ab 0 + 2384#64),
               .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 16)),
               .v128 (dup8x16 0x0d01#16)] [] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hgt; omega
  | succ rem ih =>
    intro k stack hsum _ hLen hPref hOut
    refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
    have hBlk : mlkemV5KyberKg_l1.blocks[227]? = some (mlkemV5KyberKg_l1.blocks[227]'(by decide +kernel)) := rfl
    rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 227 hBlk]
    have hprom : (promoteBlock kyberKgPlan 227 (mlkemV5KyberKg_l1.blocks[227]'(by decide +kernel))).ops =
        ((mlkemV5KyberKg_l1.blocks[227]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig := rfl
    rw [hprom]
    let bases : Nat → BitVec 64 := fun _ => ab 0
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
      intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    let senv0 : List SymVal :=
      [.val (.v128 (dup8x16 0x0d01#16)), .ptr 0 (18896 + 512 * idx.1 + 16), .ptr 0 2384,
       .ptr 0 (18896 + 512 * idx.1 + 32 * k + 16), .val (.int .w64 10240#64), .val (.int .w64 384#64),
       .val (.int .w64 (BitVec.ofNat 64 (8192 + 512 * idx.1))), .val (.int .w64 (BitVec.ofNat 64 idx.1)),
       .ptr 0 21072, .val (.int .w64 (BitVec.ofNat 64 (24 * k)))]
    have hsenv0 : [Val.int .w64 (BitVec.ofNat 64 (24 * k)), .int .w64 (ab 0 + 21072#64),
        .int .w64 (BitVec.ofNat 64 idx.1), .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx.1)),
        .int .w64 384#64, .int .w64 10240#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 32 * k + 16)),
        .int .w64 (ab 0 + 2384#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 16)),
        .v128 (dup8x16 0x0d01#16)].reverse = senv0.map (SymVal.eval bases) := rfl
    rw [hsenv0]
    have hPolyCur : (stack.drop (18896 + 512 * idx.1)).take 512 = poly32Bytes (PolyVec128 p16) := by
      rw [hOut (18896 + 512 * idx.1) 512 (by omega) (by right; omega)]; exact hPoly
    let v0 := PolyVec128 p16 ⟨2 * k, by omega⟩
    let v1 := PolyVec128 p16 ⟨2 * k + 1, by omega⟩
    have hdec0 : Val.decodeLE .w128 ((stack.drop (18896 + 512 * idx.1 + 32 * k)).take 16) = .v128 v0 := by
      simpa [show 16 * (2 * k) = 32 * k by omega] using poly32Bytes_decode_chunk hPolyCur ⟨2 * k, by omega⟩
    have hdec1 : Val.decodeLE .w128 ((stack.drop (18896 + 512 * idx.1 + 32 * k + 16)).take 16) = .v128 v1 := by
      simpa [show 18896 + 512 * idx.1 + 16 * (2 * k + 1) = 18896 + 512 * idx.1 + 32 * k + 16 by omega]
        using poly32Bytes_decode_chunk hPolyCur ⟨2 * k + 1, by omega⟩
    -- Ops 0..2: load v0; Ops 3..5: load v1
    step_to hSym hAll 0 2 (.load .w128 0)
    refine arm64WpFuncM_load_slice_sym (off := 18896 + 512 * idx.1 + 32 * k) (sv := .val (.v128 v0))
      (by change ((SymVal.ptr 0 (18896 + 512 * idx.1 + 32 * k)).eval bases).as64 = _; rw [symVal_eval_ptr])
      (by dsimp [MemW.bytes]; omega) (by omega) hdec0 ?_
    step_to hSym hAll 3 5 (.load .w128 0)
    refine arm64WpFuncM_load_slice_sym (off := 18896 + 512 * idx.1 + 32 * k + 16) (sv := .val (.v128 v1))
      rfl (by dsimp [MemW.bytes]; omega) (by omega) hdec1 ?_
    -- Op 6: al+2384 + 24*k -> .ptr 0 (2384 + 24*k)
    step_to hSym hAll 6 6 (.pure (.bin .add .w64) [8, 15])
    refine arm64WpFuncM_pure_push_sym (sv := .ptr 0 (2384 + 24 * k))
      (by change Val.int .w64 ((ab 0 + 2384#64) + BitVec.ofNat 64 (24 * k)) =
            (SymVal.ptr 0 (2384 + 24 * k)).eval bases
          rw [symVal_eval_ptr, BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
    -- Ops 7..71: ser12 SIMD + 8 stores (.w32/.w16)
    let m0 := ser12VecPipe v0
    let m1 := ser12VecPipe v1
    let m0Hi := simdExt16b m0 m0 8
    let m1Hi := simdExt16b m1 m1 8
    step_to hSym hAll 7 39 (.store .w32 32 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k) (v := .int .w32 (m0.truncate 32))
      (by change ((SymVal.ptr 0 (2384 + 24 * k)).eval bases).as64 = _; rw [symVal_eval_ptr])
      rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w1 := writeSlice stack (2384 + 24 * k) (Val.encodeLE .w32 (.int .w32 (m0.truncate 32)))
    have hw1 : w1.length = 25440 := writeSlice_enc_len_eq hLen (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 40 45 (.store .w32 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 12) (v := .int .w32 (m1.truncate 32))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w2 := writeSlice w1 (2384 + 24 * k + 12) (Val.encodeLE .w32 (.int .w32 (m1.truncate 32)))
    have hw2 : w2.length = 25440 := writeSlice_enc_len_eq hw1 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 46 50 (.store .w32 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 6) (v := .int .w32 (m0Hi.truncate 32))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w3 := writeSlice w2 (2384 + 24 * k + 6) (Val.encodeLE .w32 (.int .w32 (m0Hi.truncate 32)))
    have hw3 : w3.length = 25440 := writeSlice_enc_len_eq hw2 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 51 55 (.store .w16 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 4) (v := .int .w16 (((lane16 m0 2).zeroExtend 128).truncate 16))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w4 := writeSlice w3 (2384 + 24 * k + 4) (Val.encodeLE .w16 (.int .w16 (((lane16 m0 2).zeroExtend 128).truncate 16)))
    have hw4 : w4.length = 25440 := writeSlice_enc_len_eq hw3 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 56 59 (.store .w16 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 16) (v := .int .w16 (((lane16 m1 2).zeroExtend 128).truncate 16))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w5 := writeSlice w4 (2384 + 24 * k + 16) (Val.encodeLE .w16 (.int .w16 (((lane16 m1 2).zeroExtend 128).truncate 16)))
    have hw5 : w5.length = 25440 := writeSlice_enc_len_eq hw4 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 60 63 (.store .w32 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 18) (v := .int .w32 (m1Hi.truncate 32))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w6 := writeSlice w5 (2384 + 24 * k + 18) (Val.encodeLE .w32 (.int .w32 (m1Hi.truncate 32)))
    have hw6 : w6.length = 25440 := writeSlice_enc_len_eq hw5 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 64 67 (.store .w16 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 10) (v := .int .w16 (((lane16 m0Hi 2).zeroExtend 128).truncate 16))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w7 := writeSlice w6 (2384 + 24 * k + 10) (Val.encodeLE .w16 (.int .w16 (((lane16 m0Hi 2).zeroExtend 128).truncate 16)))
    have hw7 : w7.length = 25440 := writeSlice_enc_len_eq hw6 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 68 71 (.store .w16 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 22) (v := .int .w16 (((lane16 m1Hi 2).zeroExtend 128).truncate 16))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    -- Collapse 8 stores into 1 writeSlice of ser12PairBytes = readSlice (byteEncode 12 f) (24*k) 24
    dsimp only [w7, w6, w5, w4, w3, w2, w1]
    rw [writeSlice_ser12_8stores stack (2384 + 24 * k) v0 v1 (by omega)]
    rw [ser12Signed_eq_slice hpB (by omega) hpR hfC (c := k) (by omega)]
    generalize hSt' : writeSlice stack (2384 + 24 * k) (readSlice (byteEncode 12 f) (24 * k) 24) = stack'
    have hLen' : stack'.length = 25440 := by
      rw [← hSt']; exact writeSlice_len_eq hLen (by simp [readSlice, byteEncode_length]; omega)
    have hPref' : (stack'.drop 2384).take (24 * (k + 1)) = (byteEncode 12 f).take (24 * (k + 1)) := by
      rw [← hSt']; exact writeSlice_prefix_extend (by omega) (by rw [byteEncode_length]; omega) hPref
    have hOut' : ∀ o l, o + l ≤ 25440 → (o + l ≤ 2384 ∨ 2768 ≤ o) →
        (stack'.drop o).take l = (stack0.drop o).take l := by
      intro o l hol hd
      rw [← hSt', readSlice_writeSlice_disj stack _ (2384 + 24 * k) o l
          (by simp [readSlice, byteEncode_length]; omega) (by omega)
          (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by simp [readSlice, byteEncode_length]; omega)))]
      exact hOut o l hol hd
    -- Op 72 + terminator condBr
    apply arm64WpFuncM_step_tail 72 hSym hAll
    · rfl
    have hTerm : (mlkemV5KyberKg_l1.blocks[227]'(by decide +kernel)).term =
        .condBr 0 227 [56, 73, 72, 71, 70, 69, 54, 67, 66, 65] 228 [73, 72, 71, 70, 69, 67, 66] := rfl
    have hk1 : BitVec.ofNat 64 (24 * k) + 24#64 = BitVec.ofNat 64 (24 * (k + 1)) := by
      rw [← BitVec.ofNat_add, show 24 * k + 24 = 24 * (k + 1) by omega]
    have hCondEq : (!(BitVec.ofNat 64 (24 * k) + 24#64 - 384#64 == 0#64)) = decide (rem ≠ 0) := by
      rw [hk1]
      cases rem with
      | zero =>
        have hk15 : 24 * (k + 1) = 384 := by omega
        rw [hk15]; decide
      | succ r' =>
        have hlt : 24 * (k + 1) < 384 := by omega
        have hne : BitVec.ofNat 64 (24 * (k + 1)) - 384#64 ≠ 0#64 := by
          intro h0
          have := congrArg BitVec.toNat h0
          simp [BitVec.toNat_sub] at this; omega
        simp [hne]
    have hsrc1 : 18896 + 512 * idx.1 + 32 * k + 16 + 32 = 18896 + 512 * idx.1 + 32 * (k + 1) + 16 := by omega
    rw [hTerm, evalPromotedTerm_condBr_sym (c := decide (rem ≠ 0))
      (tvals := [.int .w64 (BitVec.ofNat 64 (24 * (k + 1))), .int .w64 (ab 0 + 21072#64),
        .int .w64 (BitVec.ofNat 64 idx.1), .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx.1)),
        .int .w64 384#64, .int .w64 10240#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 32 * (k + 1) + 16)),
        .int .w64 (ab 0 + 2384#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 16)),
        .v128 (dup8x16 0x0d01#16)])
      (fvals := [.int .w64 (ab 0 + 21072#64), .int .w64 (BitVec.ofNat 64 idx.1),
        .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx.1)), .int .w64 384#64,
        .int .w64 10240#64, .int .w64 (ab 0 + 2384#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 16))])
      (hc := by change (!(BitVec.ofNat 64 (24 * k) + 24#64 - 384#64 == 0#64)) = _; exact hCondEq)
      (ht := by
        change [Val.int .w64 (BitVec.ofNat 64 (24 * k) + 24#64), .int .w64 (ab 0 + 21072#64),
          .int .w64 (BitVec.ofNat 64 idx.1), .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx.1)),
          .int .w64 384#64, .int .w64 10240#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 32 * k + 16 + 32)),
          .int .w64 (ab 0 + 2384#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx.1 + 16)),
          .v128 (dup8x16 0x0d01#16)] = _
        rw [hk1, hsrc1])
      (hf := rfl)]
    cases rem with
    | zero =>
      dsimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
      have h384 : (stack'.drop 2384).take 384 = byteEncode 12 f := by
        have hk16 : 24 * (k + 1) = 384 := by omega
        rw [hk16] at hPref'
        rw [hPref', List.take_of_length_le (by rw [byteEncode_length])]
      exact hCont stack' hLen' h384 hOut'
    | succ r' =>
      dsimp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, decide_true,
        ↓reduceIte, arm64WpFuncM_ret]
      exact ih (k + 1) stack' (by omega) (by omega) hLen' hPref' hOut'

private theorem lookupNat_none_of_range {α : Type} {xs : List (Nat × α)} {lo hi k : Nat}
    (hall : xs.all (fun p => Nat.ble lo p.1 && Nat.blt p.1 hi) = true)
    (hout : k < lo ∨ hi ≤ k) : lookupNat xs k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hall
    have hne : hd.1 ≠ k := by omega
    have hbeq : Nat.beq hd.1 k = false := by
      cases hb : Nat.beq hd.1 k with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne
    simp only [lookupNat, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ih hall.2

private theorem interpBufMem_singleton (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init base dq bs] = (ptsTo base dq bs ∗ emp) := rfl

private theorem symBuf_init_stack {base : BitVec 64} {n : Nat} {stack : List (BitVec 8)}
    (hLen : stack.length = n) (hsz : n ≤ 2 ^ 64) :
    SymBufsMatch
      [{ base := base, len := n, dq := .full, constBytes := some stack,
         chunk16 := some (fun k => (Val.decodeLE .w128 ((stack.drop (16 * k)).take 16)).as128),
         cache16 := [], cache8 := [] }]
      [.init base .full stack] := by
  refine symBufsMatch_cons ?_ symBufsMatch_nil
  have hC : ∀ k, 16 * k + 16 ≤ stack.length →
      (stack.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 ((Val.decodeLE .w128 ((stack.drop (16 * k)).take 16)).as128)) := by
    intro k hk
    have hlen16 : ((stack.drop (16 * k)).take 16).length = 16 := by simp; omega
    have hv := Val.encodeLE_decodeLE .w128 hlen16
    cases hd : Val.decodeLE .w128 ((stack.drop (16 * k)).take 16) with
    | v128 v => simpa [hd, Val.as128] using hv.symm
    | int _ _ => simp [Val.decodeLE] at hd
    | bool _ => simp [Val.decodeLE] at hd
  have hInit := SymBuf.Matches.init_chunk16 (base := base) (dq := .full) (bs := stack)
    (f := fun k => (Val.decodeLE .w128 ((stack.drop (16 * k)).take 16)).as128) (by omega) hC
  rwa [hLen] at hInit

private theorem arm64WpFuncM_step_buf_chunk {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sb' : SymBuf} {stack : List (BitVec 8)} {F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBases0 : bases 0 = ab 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen : stack.length = 25440)
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv
      [{ base := ab 0, len := 25440, dq := .full, constBytes := some stack,
         chunk16 := some (fun k => (Val.decodeLE .w128 ((stack.drop (16 * k)).take 16)).as128),
         cache16 := [], cache8 := [] }] = some (senv', [sb']))
    (hSbBase : sb'.base = ab 0) (hSbDq : sb'.dq = .full) (hSbLen : sb'.len = 25440)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25440 →
      sb'.Matches (.init (ab 0) .full stack') →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  refine Entails.trans (by rw [interpBufMem_singleton]; sep_perm :
    _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases)
    (fun i sb hi => by cases i with | zero => cases hi; exact hBases0.symm | succ _ => cases hi)
    hSym hAlloca hStep (symBuf_init_stack hLen (by omega)) fun m1 hm1 => ?_
  rcases symBufsMatch_cons_elim hm1 with ⟨c1, mrest, rfl, hM1, hmrest⟩
  cases symBufsMatch_nil_elim hmrest
  rcases hM1 with ⟨stack', rfl, hS1Len, hM1_rest⟩
  have hM1' : sb'.Matches (.init (ab 0) .full stack') := by
    rw [← hSbBase, ← hSbDq]; exact ⟨stack', rfl, hS1Len, hM1_rest⟩
  rw [hSbBase, hSbDq]
  refine Entails.trans (by rw [interpBufMem_singleton]; sep_perm :
    interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack'] ∗ F ⊢ ptsTo (ab 0) .full stack' ∗ F) ?_
  exact hCont stack' (by omega) hM1'

private theorem kyberKgV5_b226_to_b229
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {tHat16 : Fin 4 → Poly16} {tHat : Array Poly} {stack0 : List (BitVec 8)} {F : SepProp}
    (hMemcpy : KyberKgMemcpyOk envCtx)
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hRep : Vec4Represents 1664 tHat16 tHat)
    (hCanon : ∀ i : Fin 4, ∀ j < 256, (tHat.getD i.1 zeroPoly).getD j 0 < mlkemQ)
    (hDup : (stack0.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 0x0d01#16)))
    (hTHat : ∀ i : Fin 4, (stack0.drop (18896 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (tHat16 i)))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop 21072).take 1536 = enc4 tHat →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
        (o + 16 * m ≤ 2384 ∨ (2768 ≤ o ∧ o + 16 * m ≤ 21072)) →
        (stack'.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 229 [] []) :
    ∀ (rem idx : Nat) (stack : List (BitVec 8)),
      idx + rem = 4 → rem > 0 → stack.length = 25440 →
      (stack.drop 21072).take (384 * idx) = (enc4 tHat).take (384 * idx) →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
        (o + 16 * m ≤ 2384 ∨ (2768 ≤ o ∧ o + 16 * m ≤ 21072)) →
        (stack.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost
          226 [.int .w64 (ab 0 + 21072#64), .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx)), .int .w64 384#64,
               .int .w64 10240#64, .int .w64 (ab 0 + 2384#64),
               .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16)),
               .v128 (dup8x16 0x0d01#16)] [] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hgt; omega
  | succ rem ih =>
    intro idx stack hsum _ hLen hPref hPres
    have hidxLt : idx < 4 := by omega
    let iFin : Fin 4 := ⟨idx, hidxLt⟩
    -- Step b226 (54 ops: 24 × .w128 zero stores at 2384..2768) in ONE stepMlKemOpsFast!
    refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
    have hBlk226 : mlkemV5KyberKg_l1.blocks[226]? = some (mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)) := rfl
    rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 226 hBlk226]
    have hprom226 : (promoteBlock kyberKgPlan 226 (mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel))).ops =
        ((mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)).ops.take 22).map PromotedOp.orig ++
        ((((mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)).ops.drop 22).take 16).map PromotedOp.orig ++
        (((mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)).ops.drop 38).map PromotedOp.orig ++ [])) := by
      have hsplit : (mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)).ops =
          (mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)).ops.take 22 ++
          (((mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)).ops.drop 22).take 16 ++
           (mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)).ops.drop 38) := rfl
      rw [List.append_nil, ← List.map_append, ← List.map_append, ← hsplit]; rfl
    rw [hprom226]
    let bases : Nat → BitVec 64 := fun _ => ab 0
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
      intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    let senv226 : List SymVal :=
      [.val (.v128 (dup8x16 0x0d01#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16))),
       .ptr 0 2384, .val (.int .w64 10240#64), .val (.int .w64 384#64),
       .val (.int .w64 (BitVec.ofNat 64 (8192 + 512 * idx))),
       .val (.int .w64 (BitVec.ofNat 64 idx)), .ptr 0 21072]
    have hsenv226 : [Val.int .w64 (ab 0 + 21072#64), .int .w64 (BitVec.ofNat 64 idx),
        .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx)), .int .w64 384#64,
        .int .w64 10240#64, .int .w64 (ab 0 + 2384#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16)),
        .v128 (dup8x16 0x0d01#16)].reverse = senv226.map (SymVal.eval bases) := rfl
    rw [hsenv226]
    refine arm64WpFuncM_step_buf_chunk (bases := bases) rfl hSym hAll hLen rfl rfl rfl rfl fun stackA hSALen hMA => ?_
    refine arm64WpFuncM_step_buf_chunk (bases := bases) rfl hSym hAll hSALen rfl rfl rfl rfl fun stackB hSBLen hMB => ?_
    refine arm64WpFuncM_step_buf_chunk (bases := bases) rfl hSym hAll hSBLen rfl rfl rfl rfl fun stack1 hS1Len hM1' => ?_
    have hTerm226 : (mlkemV5KyberKg_l1.blocks[226]'(by decide +kernel)).term =
        .br 227 [26, 37, 36, 35, 34, 33, 24, 32, 31, 30] := rfl
    dsimp only [evalPromotedOps]
    rw [hTerm226, evalPromotedTerm_br_sym
      (vals := [.int .w64 0#64, .int .w64 (ab 0 + 21072#64), .int .w64 (BitVec.ofNat 64 idx),
        .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx)), .int .w64 384#64, .int .w64 10240#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16)),
        .int .w64 (ab 0 + 2384#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16)),
        .v128 (dup8x16 0x0d01#16)])
      (hvals := by
        change [Val.int .w64 (0#64 ||| 0#64), .int .w64 (ab 0 + 21072#64),
          .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx)),
          .int .w64 384#64, .int .w64 10240#64,
          .int .w64 (0#64 ||| (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16))),
          .int .w64 (ab 0 + 2384#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16)),
          .v128 (dup8x16 0x0d01#16)] = _
        rw [BitVec.zero_or, BitVec.zero_or])]
    dsimp only [arm64WpFuncM_ret]
    have hS1PresAll : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ 2384 ∨ 2768 ≤ o) →
        (stack1.drop o).take (16 * m) = (stack.drop o).take (16 * m) := by
      intro o m hmod hbnd hout
      have h1 := symBuf_preserves_aligned hSBLen rfl rfl hM1' o m hmod hbnd fun j hj =>
        lookupNat_none_of_range (lo := 2384) (hi := 2768) rfl (by omega)
      have h2 := symBuf_preserves_aligned hSALen rfl rfl hMB o m hmod hbnd fun j hj =>
        lookupNat_none_of_range (lo := 2384) (hi := 2768) rfl (by omega)
      have h3 := symBuf_preserves_aligned hLen rfl rfl hMA o m hmod hbnd fun j hj =>
        lookupNat_none_of_range (lo := 2384) (hi := 2768) rfl (by omega)
      exact h1.trans (h2.trans h3)
    clear hMA hMB hM1'
    have hS1Poly : (stack1.drop (18896 + 512 * idx)).take 512 = poly32Bytes (PolyVec128 (tHat16 iFin)) := by
      have h1 := hS1PresAll (18896 + 512 * idx) 32 (by omega) (by omega) (by right; omega)
      have h2 := hPres (18896 + 512 * idx) 32 (by omega) (by omega) (by right; omega)
      simpa using h1.trans (h2.trans (hTHat iFin))
    have hS1Pref : (stack1.drop 21072).take (384 * idx) = (enc4 tHat).take (384 * idx) := by
      have h1 := hS1PresAll 21072 (24 * idx) (by omega) (by omega) (by right; omega)
      simpa [show 16 * (24 * idx) = 384 * idx by omega] using h1.trans (by simpa [show 16 * (24 * idx) = 384 * idx by omega] using hPref)
    -- Run inner b227 loop (16 iterations) -> enters b228!
    refine kyberKgV5_b227_loop (idx := iFin) (p16 := tHat16 iFin) (f := tHat.getD idx zeroPoly)
      (stack0 := stack1) (hRep iFin).1 (hRep iFin).2 (hCanon iFin) hS1Poly ?_ 16 0 stack1
      (by omega) (by omega) hS1Len (by simp) (fun _ _ _ _ => rfl)
    intro stack2 hS2Len hS2Enc hS2Out
    -- Step b228: 2× memcpy + load dup3329 + condBr
    refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
    have hBlk228 : mlkemV5KyberKg_l1.blocks[228]? = some (mlkemV5KyberKg_l1.blocks[228]'(by decide +kernel)) := rfl
    rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 228 hBlk228]
    have hprom228 : (promoteBlock kyberKgPlan 228 (mlkemV5KyberKg_l1.blocks[228]'(by decide +kernel))).ops =
        ((mlkemV5KyberKg_l1.blocks[228]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig := rfl
    rw [hprom228]
    let senv228 : List SymVal :=
      [.val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16))),
       .ptr 0 2384, .val (.int .w64 10240#64), .val (.int .w64 384#64),
       .val (.int .w64 (BitVec.ofNat 64 (8192 + 512 * idx))),
       .val (.int .w64 (BitVec.ofNat 64 idx)), .ptr 0 21072]
    have hsenv228 : [Val.int .w64 (ab 0 + 21072#64), .int .w64 (BitVec.ofNat 64 idx),
        .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx)), .int .w64 384#64,
        .int .w64 10240#64, .int .w64 (ab 0 + 2384#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16))].reverse =
        senv228.map (SymVal.eval bases) := rfl
    rw [hsenv228]
    -- Op 10: memcpy(al+23504, al+2384, 384)
    step_to hSym hAll 0 10 (.call 1 1 [4, 8, 6])
    rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 2384#64), .int .w64 384#64]) (hArgs := rfl)]
    refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hS2Len (dstOff := 23504) (srcOff := 2384) (n := 384)
      (by omega) (by omega) (by omega) (by omega) (by right; omega) ?_
    rw [hS2Enc]; generalize hS3 : writeSlice stack2 23504 (byteEncode 12 (tHat.getD idx zeroPoly)) = stack3
    have hS3Len : stack3.length = 25440 := by rw [← hS3]; exact writeSlice_len_eq hS2Len (by rw [byteEncode_length]; omega)
    have hS3Tmp : (stack3.drop 23504).take 384 = byteEncode 12 (tHat.getD idx zeroPoly) := by
      rw [← hS3]; exact readSlice_writeSlice_copy (byteEncode_length _ _) (by omega)
    -- Op 12: al+21072 + idx * 384 -> .ptr 0 (21072 + 384 * idx)
    push_sym (.ptr 0 23504)
    step_to hSym hAll 11 12 (.pure (.bin .add .w64) [18, 0])
    refine arm64WpFuncM_pure_push_sym (sv := .ptr 0 (21072 + 384 * idx))
      (by change Val.int .w64 ((ab 0 + 21072#64) + (BitVec.ofNat 64 idx * 384#64)) =
            (SymVal.ptr 0 (21072 + 384 * idx)).eval bases
          rw [symVal_eval_ptr, BitVec.add_assoc]
          congr 2; apply BitVec.eq_of_toNat_eq; simp; omega) ?_
    -- Op 18: memcpy(al+21072+384*idx, al+23504, 384)
    step_to hSym hAll 13 18 (.call 1 1 [5, 0, 2])
    rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + BitVec.ofNat 64 (21072 + 384 * idx)),
        .int .w64 (ab 0 + 23504#64), .int .w64 384#64])
      (hArgs := by change [(SymVal.ptr 0 (21072 + 384 * idx)).eval bases, _, _] = _; rw [symVal_eval_ptr]; rfl)]
    refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hS3Len (dstOff := 21072 + 384 * idx) (srcOff := 23504) (n := 384)
      (by omega) (by omega) (by omega) (by omega) (by left; omega) ?_
    rw [hS3Tmp]; generalize hS4 : writeSlice stack3 (21072 + 384 * idx) (byteEncode 12 (tHat.getD idx zeroPoly)) = stack4
    have hS4Len : stack4.length = 25440 := by rw [← hS4]; exact writeSlice_len_eq hS3Len (by rw [byteEncode_length]; omega)
    -- Op 20: load dup3329 from al+2368
    rw [push_sym_eq (sv := .ptr 0 (21072 + 384 * idx)) (symVal_eval_ptr bases 0 _)]
    step_to hSym hAll 19 20 (.load .w128 0)
    have hS4Pres : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
        (o + 16 * m ≤ 2384 ∨ (2768 ≤ o ∧ o + 16 * m ≤ 21072)) →
        (stack4.drop o).take (16 * m) = (stack0.drop o).take (16 * m) := by
      intro o m hmod hbnd hrng
      rw [← hS4, readSlice_writeSlice_disj stack3 _ (21072 + 384 * idx) o (16 * m)
          (by rw [byteEncode_length]; omega) (by omega) (by left; omega)]
      rw [← hS3, readSlice_writeSlice_disj stack2 _ 23504 o (16 * m)
          (by rw [byteEncode_length]; omega) (by omega) (by left; omega)]
      rw [hS2Out o (16 * m) hbnd (by omega), hS1PresAll o m hmod hbnd (by omega)]
      exact hPres o m hmod hbnd hrng
    have hdecDup : Val.decodeLE .w128 ((stack4.drop 2368).take 16) = .v128 (dup8x16 0x0d01#16) := by
      have h1 := hS4Pres 2368 1 (by omega) (by omega) (by left; omega)
      simp only [Nat.mul_one] at h1; rw [h1, hDup]; exact Val.decodeLE_encodeLE .w128 rfl
    refine arm64WpFuncM_load_slice_sym (off := 2368) (sv := .val (.v128 (dup8x16 0x0d01#16)))
      rfl (by dsimp [MemW.bytes]; omega) (by omega) hdecDup ?_
    -- Ops 21..31 + terminator condBr
    apply arm64WpFuncM_step_tail 21 hSym hAll
    · rfl
    have hTerm228 : (mlkemV5KyberKg_l1.blocks[228]'(by decide +kernel)).term =
        .condBr 0 226 [38, 1, 24, 35, 34, 33, 3, 11] 229 [] := rfl
    have hNextOff : BitVec.ofNat 64 (8192 + 512 * idx) + 512#64 = BitVec.ofNat 64 (8192 + 512 * (idx + 1)) := by
      rw [← BitVec.ofNat_add, show 8192 + 512 * idx + 512 = 8192 + 512 * (idx + 1) by simp [Nat.mul_add, Nat.add_assoc]]
    have hNextIdx : (0#64 ||| (BitVec.ofNat 64 idx + 1#64)) = BitVec.ofNat 64 (idx + 1) := by
      rw [BitVec.zero_or, ← BitVec.ofNat_add]
    have hNextSrc : ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16) + 512#64 =
        ab 0 + BitVec.ofNat 64 (18896 + 512 * (idx + 1) + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 18896 + 512 * idx + 16 + 512 = 18896 + 512 * (idx + 1) + 16 by omega]
    have hCond228 : (!(BitVec.ofNat 64 (8192 + 512 * idx) + 512#64 - 10240#64 == 0#64)) = decide (rem ≠ 0) := by
      rw [hNextOff]
      cases rem with
      | zero =>
        have h4 : 8192 + 512 * (idx + 1) = 10240 := by omega
        rw [h4]; decide
      | succ r' =>
        have hne : BitVec.ofNat 64 (8192 + 512 * (idx + 1)) - 10240#64 ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_sub] at this; omega
        simp [hne]
    rw [hTerm228, evalPromotedTerm_condBr_sym (c := decide (rem ≠ 0))
      (tvals := [.int .w64 (ab 0 + 21072#64), .int .w64 (BitVec.ofNat 64 (idx + 1)),
        .int .w64 (BitVec.ofNat 64 (8192 + 512 * (idx + 1))), .int .w64 384#64,
        .int .w64 10240#64, .int .w64 (ab 0 + 2384#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * (idx + 1) + 16)),
        .v128 (dup8x16 0x0d01#16)])
      (fvals := [])
      (hc := by change (!(BitVec.ofNat 64 (8192 + 512 * idx) + 512#64 - 10240#64 == 0#64)) = _; exact hCond228)
      (ht := by
        change [Val.int .w64 (ab 0 + 21072#64), .int .w64 (0#64 ||| (BitVec.ofNat 64 idx + 1#64)),
          .int .w64 (BitVec.ofNat 64 (8192 + 512 * idx) + 512#64), .int .w64 384#64,
          .int .w64 10240#64, .int .w64 (ab 0 + 2384#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * idx + 16) + 512#64),
          .v128 (dup8x16 0x0d01#16)] = _
        rw [hNextIdx, hNextOff, hNextSrc])
      (hf := rfl)]
    have hS3Pref : (stack3.drop 21072).take (384 * idx) = (enc4 tHat).take (384 * idx) := by
      rw [← hS3, readSlice_writeSlice_disj stack2 _ 23504 21072 (384 * idx)
          (by rw [byteEncode_length]; omega) (by omega) (by left; omega)]
      rw [hS2Out 21072 (384 * idx) (by omega) (by right; omega)]; exact hS1Pref
    have hS4Pref : (stack4.drop 21072).take (384 * (idx + 1)) = (enc4 tHat).take (384 * (idx + 1)) := by
      rw [← hS4, ← enc4_slice tHat iFin]
      have hB1 : 21072 + 384 * (idx + 1) ≤ stack3.length := by
        rw [hS3Len]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 384 hidxLt) 21072) (by decide)
      have hB2 : 384 * (idx + 1) ≤ (enc4 tHat).length := by
        rw [enc4_length]; exact Nat.mul_le_mul_left 384 hidxLt
      exact writeSlice_prefix_extend hB1 hB2 hS3Pref
    cases rem with
    | zero =>
      dsimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
      have h1536 : (stack4.drop 21072).take 1536 = enc4 tHat := by
        have h4 : 384 * (idx + 1) = 1536 := by omega
        rw [h4] at hS4Pref; rw [hS4Pref, List.take_of_length_le (by rw [enc4_length])]
      exact hCont stack4 hS4Len h1536 hS4Pres
    | succ r' =>
      dsimp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, decide_true,
        ↓reduceIte, arm64WpFuncM_ret]
      exact ih (idx + 1) stack4 (by omega) (by omega) hS4Len hS4Pref hS4Pres

private theorem kyberKgV5_b225_to_b229
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {tHat16 : Fin 4 → Poly16} {tHat : Array Poly} {stack rho : List (BitVec 8)} {F : SepProp}
    (hMemset : KyberKgMemset1536Ok envCtx)
    (hMemcpy : KyberKgMemcpyOk envCtx)
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25440)
    (hRhoLen : rho.length = 32)
    (hRhoHi : (stack.drop 0).take 16 = rho.drop 16)
    (hRhoLo : (stack.drop 16).take 16 = rho.take 16)
    (hRep : Vec4Represents 1664 tHat16 tHat)
    (hCanon : ∀ i : Fin 4, ∀ j < 256, (tHat.getD i.1 zeroPoly).getD j 0 < mlkemQ)
    (hTHat : ∀ i : Fin 4, (stack.drop (18896 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (tHat16 i)))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop 32).take 32 = (stack.drop 32).take 32 →
      (stack'.drop 8656).take 2048 = (stack.drop 8656).take 2048 →
      (stack'.drop 20944).take 32 = rho →
      (stack'.drop 21072).take 1536 = enc4 tHat →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 229 [] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 225 [] [] := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
  have hBlk : mlkemV5KyberKg_l1.blocks[225]? = some (mlkemV5KyberKg_l1.blocks[225]'(by decide +kernel)) := rfl
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 225 hBlk]
  have hprom : (promoteBlock kyberKgPlan 225 (mlkemV5KyberKg_l1.blocks[225]'(by decide +kernel))).ops =
      ((mlkemV5KyberKg_l1.blocks[225]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig := rfl
  rw [hprom]
  let bases : Nat → BitVec 64 := fun _ => ab 0
  let symMap : SymId → Option SymVal := fun _ => none
  let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro _ _ h; simp [symMap] at h
  have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
  have hnil : ([] : List Val).reverse = (([] : List SymVal).map (SymVal.eval bases)) := rfl
  rw [hnil]
  let vHi : Val := Val.decodeLE .w128 ((stack.drop 0).take 16)
  let vLo : Val := Val.decodeLE .w128 ((stack.drop 16).take 16)
  have hEncHi : Val.encodeLE .w128 vHi = rho.drop 16 := by
    rw [show vHi = Val.decodeLE .w128 (rho.drop 16) by dsimp only [vHi]; rw [hRhoHi]]
    exact Val.encodeLE_decodeLE .w128 (by simp [hRhoLen])
  have hEncLo : Val.encodeLE .w128 vLo = rho.take 16 := by
    rw [show vLo = Val.decodeLE .w128 (rho.take 16) by dsimp only [vLo]; rw [hRhoLo]]
    exact Val.encodeLE_decodeLE .w128 (by simp [hRhoLen])
  -- Op 1: load vHi @ al+0; Op 4: load vLo @ al+16
  step_to hSym hAll 0 1 (.load .w128 0)
  refine arm64WpFuncM_load_slice_sym (off := 0) (sv := .val vHi)
    (by change ((SymVal.ptr 0 0).eval bases).as64 = _; rw [symVal_eval_ptr]) (by dsimp [MemW.bytes]; omega) (by omega) rfl ?_
  step_to hSym hAll 2 4 (.load .w128 0)
  refine arm64WpFuncM_load_slice_sym (off := 16) (sv := .val vLo) rfl (by dsimp [MemW.bytes]; omega) (by omega) rfl ?_
  -- Op 16: store vLo @ al+20944; Op 20: store vHi @ al+20960
  step_to hSym hAll 5 16 (.store .w128 0 11)
  refine arm64WpFuncM_store_slice_sym (off := 20944) (v := vLo) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS1 : writeSlice stack 20944 (Val.encodeLE .w128 vLo) = stack1
  have hS1Len : stack1.length = 25440 := by rw [← hS1]; exact writeSlice_enc_len_eq hStackLen (by decide)
  step_to hSym hAll 17 20 (.store .w128 0 17)
  refine arm64WpFuncM_store_slice_sym (off := 20960) (v := vHi) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS2 : writeSlice stack1 20960 (Val.encodeLE .w128 vHi) = stack2
  have hS2Len : stack2.length = 25440 := by rw [← hS2]; exact writeSlice_enc_len_eq hS1Len (by decide)
  -- Op 21: memset(al+21072, 0, 1536)
  step_to hSym hAll 21 21 (.call 0 1 [11, 7, 5])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 21072#64), .int .w64 0#64, .int .w64 1536#64]) (hArgs := rfl)]
  refine arm64WpFuncM_call_memset_stack hMemset hab hS2Len (off := 21072) (by omega) fun r0 => ?_
  generalize hS3 : writeSlice stack2 21072 (List.replicate 1536 0#8) = stack3
  have hS3Len : stack3.length = 25440 := by rw [← hS3]; exact writeSlice_len_eq hS2Len (by rw [List.length_replicate]; omega)
  -- Ops 22..42: dup3329 (`isaRaw 5153`), store @ al+2368, br 226
  push_sym (.val r0)
  step_to hSym hAll 22 42 (.store .w128 0 14)
  refine arm64WpFuncM_store_slice_sym (off := 2368) (v := .v128 (dup8x16 0x0d01#16)) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS4 : writeSlice stack3 2368 (Val.encodeLE .w128 (.v128 (dup8x16 0x0d01#16))) = stack4
  have hS4Len : stack4.length = 25440 := by rw [← hS4]; exact writeSlice_enc_len_eq hS3Len (by decide)
  have hEmpty : ((mlkemV5KyberKg_l1.blocks[225]'(by decide +kernel)).ops.drop 43).map PromotedOp.orig = [] := rfl
  have hTerm : (mlkemV5KyberKg_l1.blocks[225]'(by decide +kernel)).term = .br 226 [22, 9, 6, 3, 1, 5, 8, 14] := rfl
  rw [hEmpty, evalPromotedOps, hTerm, evalPromotedTerm_br_sym
    (vals := [.int .w64 (ab 0 + 21072#64), .int .w64 0#64, .int .w64 8192#64, .int .w64 384#64,
      .int .w64 10240#64, .int .w64 (ab 0 + 2384#64), .int .w64 (ab 0 + 18912#64), .v128 (dup8x16 0x0d01#16)])
    (hvals := rfl)]
  dsimp only [arm64WpFuncM_ret]
  have hS4Dup : (stack4.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 0x0d01#16)) := by
    rw [← hS4]; exact readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega)
  have hS4THat : ∀ i : Fin 4, (stack4.drop (18896 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (tHat16 i)) := by
    intro i; simp_slice [hS4, hS3, hS2, hS1]; exact hTHat i
  have hS4Rho : (stack4.drop 20944).take 32 = rho := by
    rw [show (32 : Nat) = 16 + 16 from rfl, readSlice_append_slices]
    have r0 : (stack4.drop 20944).take 16 = rho.take 16 := by
      simp_slice [hS4, hS3, hS2]; rw [← hS1]
      rw [readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega), hEncLo]
    have r1 : (stack4.drop 20960).take 16 = rho.drop 16 := by
      simp_slice [hS4, hS3]; rw [← hS2]
      rw [readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega), hEncHi]
    rw [r0, r1, List.take_append_drop]
  have hS4Hdr : (stack4.drop 32).take 32 = (stack.drop 32).take 32 := by simp_slice [hS4, hS3, hS2, hS1]
  have hS4SHat : (stack4.drop 8656).take 2048 = (stack.drop 8656).take 2048 := by simp_slice [hS4, hS3, hS2, hS1]
  refine kyberKgV5_b226_to_b229 hMemcpy hab hRep hCanon hS4Dup hS4THat ?_ 4 0 stack4
    (by omega) (by omega) hS4Len (by simp) (fun _ _ _ _ _ => rfl)
  intro stack5 hS5Len hS5Pk hS5Pres
  have h5Hdr : (stack5.drop 32).take 32 = (stack4.drop 32).take 32 := by
    simpa using hS5Pres 32 2 (by omega) (by omega) (by left; omega)
  have h5SHat : (stack5.drop 8656).take 2048 = (stack4.drop 8656).take 2048 := by
    simpa using hS5Pres 8656 128 (by omega) (by omega) (by right; omega)
  have h5Rho : (stack5.drop 20944).take 32 = (stack4.drop 20944).take 32 := by
    simpa using hS5Pres 20944 2 (by omega) (by omega) (by right; omega)
  exact hCont stack5 hS5Len (h5Hdr.trans hS4Hdr) (h5SHat.trans hS4SHat) (h5Rho.trans hS4Rho) hS5Pk

/-! ### Section 6: Part C — Serialize12 `sHat` (`b229..b232 -> b233`) -/

private theorem kyberKgV5_b231_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {idx : Fin 4} {p16 : Poly16} {f : Poly} {stack0 : List (BitVec 8)} {F : SepProp}
    (hpB : PolyBounded16 1664 p16) (hpR : PolyRepresents p16 f)
    (hfC : ∀ j < 256, f.getD j 0 < mlkemQ)
    (hPoly : (stack0.drop (8656 + 512 * idx.1)).take 512 = poly32Bytes (PolyVec128 p16))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop 2384).take 384 = byteEncode 12 f →
      (∀ o l, o + l ≤ 25440 → (o + l ≤ 2384 ∨ 2768 ≤ o) → (stack'.drop o).take l = (stack0.drop o).take l) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 232
          [.int .w64 (ab 0 + 23504#64), .int .w64 (BitVec.ofNat 64 (512 * idx.1)),
           .int .w64 (ab 0 + 2384#64), .int .w64 (BitVec.ofNat 64 idx.1),
           .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 16))] []) :
    ∀ (rem k : Nat) (stack : List (BitVec 8)),
      k + rem = 16 → 0 < rem → stack.length = 25440 →
      (stack.drop 2384).take (24 * k) = (byteEncode 12 f).take (24 * k) →
      (∀ o l, o + l ≤ 25440 → (o + l ≤ 2384 ∨ 2768 ≤ o) → (stack.drop o).take l = (stack0.drop o).take l) →
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 231
          [.int .w64 (BitVec.ofNat 64 (24 * k)), .int .w64 (ab 0 + 23504#64),
           .int .w64 (BitVec.ofNat 64 (512 * idx.1)), .int .w64 (ab 0 + 2384#64),
           .int .w64 (BitVec.ofNat 64 idx.1),
           .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 32 * k + 16)),
           .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 16)),
           .v128 (dup8x16 0x0d01#16)] [] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hgt; omega
  | succ rem ih =>
    intro k stack hsum _ hLen hPref hOut
    have hkLt : k < 16 := by omega
    refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
    have hBlk : mlkemV5KyberKg_l1.blocks[231]? = some (mlkemV5KyberKg_l1.blocks[231]'(by decide +kernel)) := rfl
    rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 231 hBlk]
    have hprom : (promoteBlock kyberKgPlan 231 (mlkemV5KyberKg_l1.blocks[231]'(by decide +kernel))).ops =
        ((mlkemV5KyberKg_l1.blocks[231]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig := rfl
    rw [hprom]
    let bases : Nat → BitVec 64 := fun _ => ab 0
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
      intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    let senv0 : List SymVal :=
      [.val (.v128 (dup8x16 0x0d01#16)), .ptr 0 (8656 + 512 * idx.1 + 16), .val (.int .w64 384#64),
       .ptr 0 (8656 + 512 * idx.1 + 32 * k + 16), .val (.int .w64 (BitVec.ofNat 64 idx.1)),
       .ptr 0 2384, .val (.int .w64 (BitVec.ofNat 64 (512 * idx.1))),
       .ptr 0 23504, .val (.int .w64 (BitVec.ofNat 64 (24 * k)))]
    have hsenv0 : [Val.int .w64 (BitVec.ofNat 64 (24 * k)), .int .w64 (ab 0 + 23504#64),
        .int .w64 (BitVec.ofNat 64 (512 * idx.1)), .int .w64 (ab 0 + 2384#64),
        .int .w64 (BitVec.ofNat 64 idx.1),
        .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 32 * k + 16)),
        .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 16)),
        .v128 (dup8x16 0x0d01#16)].reverse = senv0.map (SymVal.eval bases) := rfl
    rw [hsenv0]
    have hPolyCur : (stack.drop (8656 + 512 * idx.1)).take 512 = poly32Bytes (PolyVec128 p16) := by
      rw [hOut (8656 + 512 * idx.1) 512 (by omega) (by right; omega)]; exact hPoly
    let v0 := PolyVec128 p16 ⟨2 * k, by omega⟩
    let v1 := PolyVec128 p16 ⟨2 * k + 1, by omega⟩
    have hdec0 : Val.decodeLE .w128 ((stack.drop (8656 + 512 * idx.1 + 32 * k)).take 16) = .v128 v0 := by
      simpa [show 16 * (2 * k) = 32 * k by omega] using poly32Bytes_decode_chunk hPolyCur ⟨2 * k, by omega⟩
    have hdec1 : Val.decodeLE .w128 ((stack.drop (8656 + 512 * idx.1 + 32 * k + 16)).take 16) = .v128 v1 := by
      simpa [show 8656 + 512 * idx.1 + 16 * (2 * k + 1) = 8656 + 512 * idx.1 + 32 * k + 16 by omega]
        using poly32Bytes_decode_chunk hPolyCur ⟨2 * k + 1, by omega⟩
    step_to hSym hAll 0 2 (.load .w128 0)
    refine arm64WpFuncM_load_slice_sym (off := 8656 + 512 * idx.1 + 32 * k) (sv := .val (.v128 v0))
      (by change ((SymVal.ptr 0 (8656 + 512 * idx.1 + 32 * k)).eval bases).as64 = _; rw [symVal_eval_ptr])
      (by dsimp [MemW.bytes]; omega) (by omega) hdec0 ?_
    step_to hSym hAll 3 5 (.load .w128 0)
    refine arm64WpFuncM_load_slice_sym (off := 8656 + 512 * idx.1 + 32 * k + 16) (sv := .val (.v128 v1))
      rfl (by dsimp [MemW.bytes]; omega) (by omega) hdec1 ?_
    step_to hSym hAll 6 6 (.pure (.bin .add .w64) [11, 14])
    refine arm64WpFuncM_pure_push_sym (sv := .ptr 0 (2384 + 24 * k))
      (by change Val.int .w64 ((ab 0 + 2384#64) + BitVec.ofNat 64 (24 * k)) =
            (SymVal.ptr 0 (2384 + 24 * k)).eval bases
          rw [symVal_eval_ptr, BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
    let m0 := ser12VecPipe v0
    let m1 := ser12VecPipe v1
    let m0Hi := simdExt16b m0 m0 8
    let m1Hi := simdExt16b m1 m1 8
    step_to hSym hAll 7 39 (.store .w32 32 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k) (v := .int .w32 (m0.truncate 32))
      (by change ((SymVal.ptr 0 (2384 + 24 * k)).eval bases).as64 = _; rw [symVal_eval_ptr])
      rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w1 := writeSlice stack (2384 + 24 * k) (Val.encodeLE .w32 (.int .w32 (m0.truncate 32)))
    have hw1 : w1.length = 25440 := writeSlice_enc_len_eq hLen (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 40 45 (.store .w32 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 12) (v := .int .w32 (m1.truncate 32))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w2 := writeSlice w1 (2384 + 24 * k + 12) (Val.encodeLE .w32 (.int .w32 (m1.truncate 32)))
    have hw2 : w2.length = 25440 := writeSlice_enc_len_eq hw1 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 46 50 (.store .w32 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 6) (v := .int .w32 (m0Hi.truncate 32))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w3 := writeSlice w2 (2384 + 24 * k + 6) (Val.encodeLE .w32 (.int .w32 (m0Hi.truncate 32)))
    have hw3 : w3.length = 25440 := writeSlice_enc_len_eq hw2 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 51 55 (.store .w16 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 4) (v := .int .w16 (((lane16 m0 2).zeroExtend 128).truncate 16))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w4 := writeSlice w3 (2384 + 24 * k + 4) (Val.encodeLE .w16 (.int .w16 (((lane16 m0 2).zeroExtend 128).truncate 16)))
    have hw4 : w4.length = 25440 := writeSlice_enc_len_eq hw3 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 56 59 (.store .w16 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 16) (v := .int .w16 (((lane16 m1 2).zeroExtend 128).truncate 16))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w5 := writeSlice w4 (2384 + 24 * k + 16) (Val.encodeLE .w16 (.int .w16 (((lane16 m1 2).zeroExtend 128).truncate 16)))
    have hw5 : w5.length = 25440 := writeSlice_enc_len_eq hw4 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 60 63 (.store .w32 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 18) (v := .int .w32 (m1Hi.truncate 32))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w6 := writeSlice w5 (2384 + 24 * k + 18) (Val.encodeLE .w32 (.int .w32 (m1Hi.truncate 32)))
    have hw6 : w6.length = 25440 := writeSlice_enc_len_eq hw5 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 64 67 (.store .w16 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 10) (v := .int .w16 (((lane16 m0Hi 2).zeroExtend 128).truncate 16))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    set w7 := writeSlice w6 (2384 + 24 * k + 10) (Val.encodeLE .w16 (.int .w16 (((lane16 m0Hi 2).zeroExtend 128).truncate 16)))
    have hw7 : w7.length = 25440 := writeSlice_enc_len_eq hw6 (by dsimp [MemW.bytes]; omega)
    step_to hSym hAll 68 71 (.store .w16 1 0)
    refine arm64WpFuncM_store_slice_sym (off := 2384 + 24 * k + 22) (v := .int .w16 (((lane16 m1Hi 2).zeroExtend 128).truncate 16))
      rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
    dsimp only [w7, w6, w5, w4, w3, w2, w1]
    rw [writeSlice_ser12_8stores stack (2384 + 24 * k) v0 v1 (by omega)]
    rw [ser12Signed_eq_slice hpB (by omega) hpR hfC (c := k) (by omega)]
    generalize hSt' : writeSlice stack (2384 + 24 * k) (readSlice (byteEncode 12 f) (24 * k) 24) = stack'
    have hLen' : stack'.length = 25440 := by
      rw [← hSt']; exact writeSlice_len_eq hLen (by simp [readSlice, byteEncode_length]; omega)
    have hPref' : (stack'.drop 2384).take (24 * (k + 1)) = (byteEncode 12 f).take (24 * (k + 1)) := by
      rw [← hSt']; exact writeSlice_prefix_extend (by omega) (by rw [byteEncode_length]; omega) hPref
    have hOut' : ∀ o l, o + l ≤ 25440 → (o + l ≤ 2384 ∨ 2768 ≤ o) →
        (stack'.drop o).take l = (stack0.drop o).take l := by
      intro o l hol hd
      rw [← hSt', readSlice_writeSlice_disj stack _ (2384 + 24 * k) o l
          (by simp [readSlice, byteEncode_length]; omega) (by omega)
          (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by simp [readSlice, byteEncode_length]; omega)))]
      exact hOut o l hol hd
    apply arm64WpFuncM_step_tail 72 hSym hAll
    · rfl
    have hTerm : (mlkemV5KyberKg_l1.blocks[231]'(by decide +kernel)).term =
        .condBr 0 231 [56, 72, 71, 70, 69, 54, 67, 66, 65] 232 [72, 71, 70, 69, 67, 66] := rfl
    have hk1 : BitVec.ofNat 64 (24 * k) + 24#64 = BitVec.ofNat 64 (24 * (k + 1)) := by
      rw [← BitVec.ofNat_add, show 24 * k + 24 = 24 * (k + 1) by omega]
    have hCondEq : (!(BitVec.ofNat 64 (24 * k) + 24#64 - 384#64 == 0#64)) = decide (rem ≠ 0) := by
      rw [hk1]
      cases rem with
      | zero =>
        have hk15 : 24 * (k + 1) = 384 := by omega
        rw [hk15]; decide
      | succ r' =>
        have hne : BitVec.ofNat 64 (24 * (k + 1)) - 384#64 ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_sub] at this; omega
        simp [hne]
    have hsrc1 : 8656 + 512 * idx.1 + 32 * k + 16 + 32 = 8656 + 512 * idx.1 + 32 * (k + 1) + 16 := by omega
    rw [hTerm, evalPromotedTerm_condBr_sym (c := decide (rem ≠ 0))
      (tvals := [.int .w64 (BitVec.ofNat 64 (24 * (k + 1))), .int .w64 (ab 0 + 23504#64),
        .int .w64 (BitVec.ofNat 64 (512 * idx.1)), .int .w64 (ab 0 + 2384#64),
        .int .w64 (BitVec.ofNat 64 idx.1),
        .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 32 * (k + 1) + 16)),
        .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 16)),
        .v128 (dup8x16 0x0d01#16)])
      (fvals := [.int .w64 (ab 0 + 23504#64), .int .w64 (BitVec.ofNat 64 (512 * idx.1)),
        .int .w64 (ab 0 + 2384#64), .int .w64 (BitVec.ofNat 64 idx.1),
        .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 16))])
      (hc := by change (!(BitVec.ofNat 64 (24 * k) + 24#64 - 384#64 == 0#64)) = _; exact hCondEq)
      (ht := by
        change [Val.int .w64 (BitVec.ofNat 64 (24 * k) + 24#64), .int .w64 (ab 0 + 23504#64),
          .int .w64 (BitVec.ofNat 64 (512 * idx.1)), .int .w64 (ab 0 + 2384#64),
          .int .w64 (BitVec.ofNat 64 idx.1),
          .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 32 * k + 16 + 32)),
          .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx.1 + 16)),
          .v128 (dup8x16 0x0d01#16)] = _
        rw [hk1, hsrc1])
      (hf := rfl)]
    cases rem with
    | zero =>
      dsimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
      have h384 : (stack'.drop 2384).take 384 = byteEncode 12 f := by
        have hk16 : 24 * (k + 1) = 384 := by omega
        rw [hk16] at hPref'; rw [hPref', List.take_of_length_le (by rw [byteEncode_length])]
      exact hCont stack' hLen' h384 hOut'
    | succ r' =>
      dsimp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, decide_true,
        ↓reduceIte, arm64WpFuncM_ret]
      exact ih (k + 1) stack' (by omega) (by omega) hLen' hPref' hOut'

private theorem kyberKgV5_b230_to_b233
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sHat16 : Fin 4 → Poly16} {sHat : Array Poly} {stack0 : List (BitVec 8)} {F : SepProp}
    (hMemcpy : KyberKgMemcpyOk envCtx)
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hRep : Vec4Represents 1664 sHat16 sHat)
    (hCanon : ∀ i : Fin 4, ∀ j < 256, (sHat.getD i.1 zeroPoly).getD j 0 < mlkemQ)
    (hDup : (stack0.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 0x0d01#16)))
    (hSHat : ∀ i : Fin 4, (stack0.drop (8656 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 i)))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop 23504).take 1536 = enc4 sHat →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ 2384 ∨ (2768 ≤ o ∧ o + 16 * m ≤ 23504)) →
        (stack'.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 233 [] []) :
    ∀ (rem idx : Nat) (stack : List (BitVec 8)),
      idx + rem = 4 → 0 < rem → stack.length = 25440 →
      (stack.drop 23504).take (384 * idx) = (enc4 sHat).take (384 * idx) →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ 2384 ∨ (2768 ≤ o ∧ o + 16 * m ≤ 23504)) →
        (stack.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 230
          [.int .w64 (ab 0 + 23504#64), .int .w64 (BitVec.ofNat 64 (512 * idx)),
           .int .w64 (ab 0 + 2384#64), .int .w64 (BitVec.ofNat 64 idx),
           .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16)),
           .v128 (dup8x16 0x0d01#16)] [] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hgt; omega
  | succ rem ih =>
    intro idx stack hsum _ hLen hPref hPres
    have hidxLt : idx < 4 := by omega
    let iFin : Fin 4 := ⟨idx, hidxLt⟩
    refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
    have hBlk230 : mlkemV5KyberKg_l1.blocks[230]? = some (mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)) := rfl
    rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 230 hBlk230]
    have hprom230 : (promoteBlock kyberKgPlan 230 (mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel))).ops =
        ((mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)).ops.take 22).map PromotedOp.orig ++
        ((((mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)).ops.drop 22).take 16).map PromotedOp.orig ++
        (((mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)).ops.drop 38).map PromotedOp.orig ++ [])) := by
      have hsplit : (mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)).ops =
          (mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)).ops.take 22 ++
          (((mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)).ops.drop 22).take 16 ++
           (mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)).ops.drop 38) := rfl
      rw [List.append_nil, ← List.map_append, ← List.map_append, ← hsplit]; rfl
    rw [hprom230]
    let bases : Nat → BitVec 64 := fun _ => ab 0
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
      intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    let senv230 : List SymVal :=
      [.val (.v128 (dup8x16 0x0d01#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16))),
       .val (.int .w64 384#64), .val (.int .w64 (BitVec.ofNat 64 idx)),
       .ptr 0 2384, .val (.int .w64 (BitVec.ofNat 64 (512 * idx))), .ptr 0 23504]
    have hsenv230 : [Val.int .w64 (ab 0 + 23504#64), .int .w64 (BitVec.ofNat 64 (512 * idx)),
        .int .w64 (ab 0 + 2384#64), .int .w64 (BitVec.ofNat 64 idx), .int .w64 384#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16)),
        .v128 (dup8x16 0x0d01#16)].reverse = senv230.map (SymVal.eval bases) := rfl
    rw [hsenv230]
    refine arm64WpFuncM_step_buf_chunk (bases := bases) rfl hSym hAll hLen rfl rfl rfl rfl fun stackA hSALen hMA => ?_
    refine arm64WpFuncM_step_buf_chunk (bases := bases) rfl hSym hAll hSALen rfl rfl rfl rfl fun stackB hSBLen hMB => ?_
    refine arm64WpFuncM_step_buf_chunk (bases := bases) rfl hSym hAll hSBLen rfl rfl rfl rfl fun stack1 hS1Len hM1' => ?_
    have hTerm230 : (mlkemV5KyberKg_l1.blocks[230]'(by decide +kernel)).term =
        .br 231 [26, 36, 35, 34, 33, 24, 32, 31, 30] := rfl
    dsimp only [evalPromotedOps]
    rw [hTerm230, evalPromotedTerm_br_sym
      (vals := [.int .w64 0#64, .int .w64 (ab 0 + 23504#64), .int .w64 (BitVec.ofNat 64 (512 * idx)),
        .int .w64 (ab 0 + 2384#64), .int .w64 (BitVec.ofNat 64 idx),
        .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16)),
        .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16)),
        .v128 (dup8x16 0x0d01#16)])
      (hvals := by
        change [Val.int .w64 (0#64 ||| 0#64), .int .w64 (ab 0 + 23504#64),
          .int .w64 (BitVec.ofNat 64 (512 * idx)), .int .w64 (ab 0 + 2384#64),
          .int .w64 (BitVec.ofNat 64 idx),
          .int .w64 (0#64 ||| (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16))),
          .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16)),
          .v128 (dup8x16 0x0d01#16)] = _
        rw [BitVec.zero_or, BitVec.zero_or])]
    dsimp only [arm64WpFuncM_ret]
    have hS1PresAll : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ 2384 ∨ 2768 ≤ o) →
        (stack1.drop o).take (16 * m) = (stack.drop o).take (16 * m) := by
      intro o m hmod hbnd hout
      have h1 := symBuf_preserves_aligned hSBLen rfl rfl hM1' o m hmod hbnd fun j hj =>
        lookupNat_none_of_range (lo := 2384) (hi := 2768) rfl (by omega)
      have h2 := symBuf_preserves_aligned hSALen rfl rfl hMB o m hmod hbnd fun j hj =>
        lookupNat_none_of_range (lo := 2384) (hi := 2768) rfl (by omega)
      have h3 := symBuf_preserves_aligned hLen rfl rfl hMA o m hmod hbnd fun j hj =>
        lookupNat_none_of_range (lo := 2384) (hi := 2768) rfl (by omega)
      exact h1.trans (h2.trans h3)
    clear hMA hMB hM1'
    have hS1Poly : (stack1.drop (8656 + 512 * idx)).take 512 = poly32Bytes (PolyVec128 (sHat16 iFin)) := by
      have h1 := hS1PresAll (8656 + 512 * idx) 32 (by omega) (by omega) (by right; omega)
      have h2 := hPres (8656 + 512 * idx) 32 (by omega) (by omega) (by right; omega)
      simpa using h1.trans (h2.trans (hSHat iFin))
    have hS1Pref : (stack1.drop 23504).take (384 * idx) = (enc4 sHat).take (384 * idx) := by
      have h1 := hS1PresAll 23504 (24 * idx) (by omega) (by omega) (by right; omega)
      simpa [show 16 * (24 * idx) = 384 * idx by omega] using h1.trans (by simpa [show 16 * (24 * idx) = 384 * idx by omega] using hPref)
    refine kyberKgV5_b231_loop (idx := iFin) (p16 := sHat16 iFin) (f := sHat.getD idx zeroPoly)
      (stack0 := stack1) (hRep iFin).1 (hRep iFin).2 (hCanon iFin) hS1Poly ?_ 16 0 stack1
      (by omega) (by omega) hS1Len (by simp) (fun _ _ _ _ => rfl)
    intro stack2 hS2Len hS2Enc hS2Out
    -- Step b232: 2× memcpy + load dup3329 + condBr
    refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
    have hBlk232 : mlkemV5KyberKg_l1.blocks[232]? = some (mlkemV5KyberKg_l1.blocks[232]'(by decide +kernel)) := rfl
    rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 232 hBlk232]
    have hprom232 : (promoteBlock kyberKgPlan 232 (mlkemV5KyberKg_l1.blocks[232]'(by decide +kernel))).ops =
        ((mlkemV5KyberKg_l1.blocks[232]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig := rfl
    rw [hprom232]
    let senv232 : List SymVal :=
      [.val (.int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16))),
       .val (.int .w64 384#64), .val (.int .w64 (BitVec.ofNat 64 idx)),
       .ptr 0 2384, .val (.int .w64 (BitVec.ofNat 64 (512 * idx))), .ptr 0 23504]
    have hsenv232 : [Val.int .w64 (ab 0 + 23504#64), .int .w64 (BitVec.ofNat 64 (512 * idx)),
        .int .w64 (ab 0 + 2384#64), .int .w64 (BitVec.ofNat 64 idx), .int .w64 384#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16))].reverse =
        senv232.map (SymVal.eval bases) := rfl
    rw [hsenv232]
    step_to hSym hAll 0 10 (.call 1 1 [4, 8, 6])
    rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 25040#64), .int .w64 (ab 0 + 2384#64), .int .w64 384#64]) (hArgs := rfl)]
    refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hS2Len (dstOff := 25040) (srcOff := 2384) (n := 384)
      (by omega) (by omega) (by omega) (by omega) (by right; omega) ?_
    rw [hS2Enc]; generalize hS3 : writeSlice stack2 25040 (byteEncode 12 (sHat.getD idx zeroPoly)) = stack3
    have hS3Len : stack3.length = 25440 := by rw [← hS3]; exact writeSlice_len_eq hS2Len (by rw [byteEncode_length]; omega)
    have hS3Tmp : (stack3.drop 25040).take 384 = byteEncode 12 (sHat.getD idx zeroPoly) := by
      rw [← hS3]; exact readSlice_writeSlice_copy (byteEncode_length _ _) (by omega)
    push_sym (.ptr 0 25040)
    step_to hSym hAll 11 12 (.pure (.bin .add .w64) [17, 0])
    refine arm64WpFuncM_pure_push_sym (sv := .ptr 0 (23504 + 384 * idx))
      (by change Val.int .w64 ((ab 0 + 23504#64) + (BitVec.ofNat 64 idx * 384#64)) =
            (SymVal.ptr 0 (23504 + 384 * idx)).eval bases
          rw [symVal_eval_ptr, BitVec.add_assoc]
          congr 2; apply BitVec.eq_of_toNat_eq; simp; omega) ?_
    step_to hSym hAll 13 18 (.call 1 1 [5, 0, 2])
    rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + BitVec.ofNat 64 (23504 + 384 * idx)),
        .int .w64 (ab 0 + 25040#64), .int .w64 384#64])
      (hArgs := by change [(SymVal.ptr 0 (23504 + 384 * idx)).eval bases, _, _] = _; rw [symVal_eval_ptr]; rfl)]
    refine arm64WpFuncM_call_memcpy_stack_self hMemcpy hab hS3Len (dstOff := 23504 + 384 * idx) (srcOff := 25040) (n := 384)
      (by omega) (by omega) (by omega) (by omega) (by left; omega) ?_
    rw [hS3Tmp]; generalize hS4 : writeSlice stack3 (23504 + 384 * idx) (byteEncode 12 (sHat.getD idx zeroPoly)) = stack4
    have hS4Len : stack4.length = 25440 := by rw [← hS4]; exact writeSlice_len_eq hS3Len (by rw [byteEncode_length]; omega)
    rw [push_sym_eq (sv := .ptr 0 (23504 + 384 * idx)) (symVal_eval_ptr bases 0 _)]
    step_to hSym hAll 19 20 (.load .w128 0)
    have hS4Pres : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
        (o + 16 * m ≤ 2384 ∨ (2768 ≤ o ∧ o + 16 * m ≤ 23504)) →
        (stack4.drop o).take (16 * m) = (stack0.drop o).take (16 * m) := by
      intro o m hmod hbnd hrng
      rw [← hS4, readSlice_writeSlice_disj stack3 _ (23504 + 384 * idx) o (16 * m)
          (by rw [byteEncode_length]; omega) (by omega) (by left; omega)]
      rw [← hS3, readSlice_writeSlice_disj stack2 _ 25040 o (16 * m)
          (by rw [byteEncode_length]; omega) (by omega) (by left; omega)]
      rw [hS2Out o (16 * m) hbnd (by omega), hS1PresAll o m hmod hbnd (by omega)]
      exact hPres o m hmod hbnd hrng
    have hdecDup : Val.decodeLE .w128 ((stack4.drop 2368).take 16) = .v128 (dup8x16 0x0d01#16) := by
      have h1 := hS4Pres 2368 1 (by omega) (by omega) (by left; omega)
      simp only [Nat.mul_one] at h1; rw [h1, hDup]; exact Val.decodeLE_encodeLE .w128 rfl
    refine arm64WpFuncM_load_slice_sym (off := 2368) (sv := .val (.v128 (dup8x16 0x0d01#16)))
      rfl (by dsimp [MemW.bytes]; omega) (by omega) hdecDup ?_
    apply arm64WpFuncM_step_tail 21 hSym hAll
    · rfl
    have hTerm232 : (mlkemV5KyberKg_l1.blocks[232]'(by decide +kernel)).term =
        .condBr 0 230 [38, 25, 36, 1, 34, 3, 12] 233 [] := rfl
    have hNextOff : BitVec.ofNat 64 (512 * idx) + 512#64 = BitVec.ofNat 64 (512 * (idx + 1)) := by
      rw [← BitVec.ofNat_add, show 512 * idx + 512 = 512 * (idx + 1) by simp [Nat.mul_add]]
    have hNextIdx : (0#64 ||| (BitVec.ofNat 64 idx + 1#64)) = BitVec.ofNat 64 (idx + 1) := by
      rw [BitVec.zero_or, ← BitVec.ofNat_add]
    have hNextSrc : ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16) + 512#64 =
        ab 0 + BitVec.ofNat 64 (8656 + 512 * (idx + 1) + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8656 + 512 * idx + 16 + 512 = 8656 + 512 * (idx + 1) + 16 by omega]
    have hCond232 : (!(BitVec.ofNat 64 (512 * idx) + 512#64 - 2048#64 == 0#64)) = decide (rem ≠ 0) := by
      rw [hNextOff]
      cases rem with
      | zero =>
        have h4 : 512 * (idx + 1) = 2048 := by omega
        rw [h4]; decide
      | succ r' =>
        have hne : BitVec.ofNat 64 (512 * (idx + 1)) - 2048#64 ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_sub] at this; omega
        simp [hne]
    rw [hTerm232, evalPromotedTerm_condBr_sym (c := decide (rem ≠ 0))
      (tvals := [.int .w64 (ab 0 + 23504#64), .int .w64 (BitVec.ofNat 64 (512 * (idx + 1))),
        .int .w64 (ab 0 + 2384#64), .int .w64 (BitVec.ofNat 64 (idx + 1)), .int .w64 384#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * (idx + 1) + 16)), .v128 (dup8x16 0x0d01#16)])
      (fvals := [])
      (hc := by change (!(BitVec.ofNat 64 (512 * idx) + 512#64 - 2048#64 == 0#64)) = _; exact hCond232)
      (ht := by
        change [Val.int .w64 (ab 0 + 23504#64), .int .w64 (BitVec.ofNat 64 (512 * idx) + 512#64),
          .int .w64 (ab 0 + 2384#64), .int .w64 (0#64 ||| (BitVec.ofNat 64 idx + 1#64)),
          .int .w64 384#64, .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * idx + 16) + 512#64),
          .v128 (dup8x16 0x0d01#16)] = _
        rw [hNextIdx, hNextOff, hNextSrc])
      (hf := rfl)]
    have hS3Pref : (stack3.drop 23504).take (384 * idx) = (enc4 sHat).take (384 * idx) := by
      rw [← hS3, readSlice_writeSlice_disj stack2 _ 25040 23504 (384 * idx)
          (by rw [byteEncode_length]; omega) (by omega) (by left; omega)]
      rw [hS2Out 23504 (384 * idx) (by omega) (by right; omega)]; exact hS1Pref
    have hS4Pref : (stack4.drop 23504).take (384 * (idx + 1)) = (enc4 sHat).take (384 * (idx + 1)) := by
      rw [← hS4, ← enc4_slice sHat iFin]
      have hB1 : 23504 + 384 * (idx + 1) ≤ stack3.length := by
        rw [hS3Len]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 384 hidxLt) 23504) (by decide)
      have hB2 : 384 * (idx + 1) ≤ (enc4 sHat).length := by
        rw [enc4_length]; exact Nat.mul_le_mul_left 384 hidxLt
      exact writeSlice_prefix_extend hB1 hB2 hS3Pref
    cases rem with
    | zero =>
      dsimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
      have h1536 : (stack4.drop 23504).take 1536 = enc4 sHat := by
        have h4 : 384 * (idx + 1) = 1536 := by omega
        rw [h4] at hS4Pref; rw [hS4Pref, List.take_of_length_le (by rw [enc4_length])]
      exact hCont stack4 hS4Len h1536 hS4Pres
    | succ r' =>
      dsimp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, decide_true,
        ↓reduceIte, arm64WpFuncM_ret]
      exact ih (idx + 1) stack4 (by omega) (by omega) hS4Len hS4Pref hS4Pres

private theorem kyberKgV5_b229_to_b233
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sHat16 : Fin 4 → Poly16} {sHat : Array Poly} {stack rho pk0 : List (BitVec 8)} {F : SepProp}
    (hMemset : KyberKgMemset1536Ok envCtx)
    (hMemcpy : KyberKgMemcpyOk envCtx)
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25440)
    (hRhoLen : rho.length = 32)
    (hRhoPtr : (stack.drop 32).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 20944#64)))
    (hRho : (stack.drop 20944).take 32 = rho)
    (hPk0 : (stack.drop 21072).take 1536 = pk0)
    (hRep : Vec4Represents 1664 sHat16 sHat)
    (hCanon : ∀ i : Fin 4, ∀ j < 256, (sHat.getD i.1 zeroPoly).getD j 0 < mlkemQ)
    (hSHat : ∀ i : Fin 4, (stack.drop (8656 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 i)))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop 32).take 32 = (stack.drop 32).take 32 →
      (stack'.drop 21072).take 1568 = pk0 ++ rho →
      (stack'.drop 23504).take 1536 = enc4 sHat →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 233 [] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 229 [] [] := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberKgPlan_valid)
  have hBlk : mlkemV5KyberKg_l1.blocks[229]? = some (mlkemV5KyberKg_l1.blocks[229]'(by decide +kernel)) := rfl
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 kyberKgPlan envCtx.symAddr ab cfg.tlsBase 229 hBlk]
  have hprom : (promoteBlock kyberKgPlan 229 (mlkemV5KyberKg_l1.blocks[229]'(by decide +kernel))).ops =
      ((mlkemV5KyberKg_l1.blocks[229]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig := rfl
  rw [hprom]
  let bases : Nat → BitVec 64 := fun _ => ab 0
  let symMap : SymId → Option SymVal := fun _ => none
  let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro _ _ h; simp [symMap] at h
  have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
  have hnil : ([] : List Val).reverse = (([] : List SymVal).map (SymVal.eval bases)) := rfl
  rw [hnil]
  -- Op 1: load rhoPtr = ab 0 + 20944#64 from al+32
  step_to hSym hAll 0 1 (.load .w64 0)
  have hdecRhoPtr : Val.decodeLE .w64 ((stack.drop 32).take 8) = .int .w64 (ab 0 + 20944#64) := by
    rw [hRhoPtr]; exact Val.decodeLE_encodeLE .w64 rfl
  refine arm64WpFuncM_load_slice_sym (off := 32) (sv := .ptr 0 20944)
    rfl (by dsimp [MemW.bytes]; omega) (by omega) hdecRhoPtr ?_
  -- Op 12: load rhoLo @ al+20944; Op 15: load rhoHi @ al+20960
  let vLo : Val := Val.decodeLE .w128 ((stack.drop 20944).take 16)
  let vHi : Val := Val.decodeLE .w128 ((stack.drop 20960).take 16)
  have hRhoLo : (stack.drop 20944).take 16 = rho.take 16 := by
    have h := congrArg (List.take 16) hRho; simpa [List.take_take] using h
  have hRhoHi : (stack.drop 20960).take 16 = rho.drop 16 := by
    have h := congrArg (List.drop 16) hRho
    simpa [List.drop_take, List.drop_drop] using h
  have hEncLo : Val.encodeLE .w128 vLo = rho.take 16 := by
    rw [show vLo = Val.decodeLE .w128 (rho.take 16) by dsimp only [vLo]; rw [hRhoLo]]
    exact Val.encodeLE_decodeLE .w128 (by simp [hRhoLen])
  have hEncHi : Val.encodeLE .w128 vHi = rho.drop 16 := by
    rw [show vHi = Val.decodeLE .w128 (rho.drop 16) by dsimp only [vHi]; rw [hRhoHi]]
    exact Val.encodeLE_decodeLE .w128 (by simp [hRhoLen])
  step_to hSym hAll 2 12 (.load .w128 10)
  refine arm64WpFuncM_load_slice_sym (off := 20944) (sv := .val vLo) rfl (by dsimp [MemW.bytes]; omega) (by omega) rfl ?_
  step_to hSym hAll 13 15 (.load .w128 0)
  refine arm64WpFuncM_load_slice_sym (off := 20960) (sv := .val vHi) rfl (by dsimp [MemW.bytes]; omega) (by omega) rfl ?_
  -- Op 19: store vLo @ al+22608; Op 21: store vHi @ al+22624
  step_to hSym hAll 16 19 (.store .w128 0 6)
  refine arm64WpFuncM_store_slice_sym (off := 22608) (v := vLo) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS1 : writeSlice stack 22608 (Val.encodeLE .w128 vLo) = stack1
  have hS1Len : stack1.length = 25440 := by rw [← hS1]; exact writeSlice_enc_len_eq hStackLen (by decide)
  step_to hSym hAll 20 21 (.store .w128 0 4)
  refine arm64WpFuncM_store_slice_sym (off := 22624) (v := vHi) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS2 : writeSlice stack1 22624 (Val.encodeLE .w128 vHi) = stack2
  have hS2Len : stack2.length = 25440 := by rw [← hS2]; exact writeSlice_enc_len_eq hS1Len (by decide)
  -- Op 22: memset(al+23504, 0, 1536)
  step_to hSym hAll 22 22 (.call 0 1 [11, 13, 9])
  rw [evalPromotedOps_call_sym (argVals := [.int .w64 (ab 0 + 23504#64), .int .w64 0#64, .int .w64 1536#64]) (hArgs := rfl)]
  refine arm64WpFuncM_call_memset_stack hMemset hab hS2Len (off := 23504) (by omega) fun r0 => ?_
  generalize hS3 : writeSlice stack2 23504 (List.replicate 1536 0#8) = stack3
  have hS3Len : stack3.length = 25440 := by rw [← hS3]; exact writeSlice_len_eq hS2Len (by rw [List.length_replicate]; omega)
  -- Ops 23..41: dup3329, store @ al+2368, br 230
  push_sym (.val r0)
  step_to hSym hAll 23 41 (.store .w128 0 9)
  refine arm64WpFuncM_store_slice_sym (off := 2368) (v := .v128 (dup8x16 0x0d01#16)) rfl rfl (by dsimp [MemW.bytes]; omega) (by omega) ?_
  generalize hS4 : writeSlice stack3 2368 (Val.encodeLE .w128 (.v128 (dup8x16 0x0d01#16))) = stack4
  have hS4Len : stack4.length = 25440 := by rw [← hS4]; exact writeSlice_enc_len_eq hS3Len (by decide)
  have hEmpty : ((mlkemV5KyberKg_l1.blocks[229]'(by decide +kernel)).ops.drop 42).map PromotedOp.orig = [] := rfl
  have hTerm : (mlkemV5KyberKg_l1.blocks[229]'(by decide +kernel)).term = .br 230 [21, 13, 7, 10, 3, 1, 9] := rfl
  rw [hEmpty, evalPromotedOps, hTerm, evalPromotedTerm_br_sym
    (vals := [.int .w64 (ab 0 + 23504#64), .int .w64 0#64, .int .w64 (ab 0 + 2384#64),
      .int .w64 0#64, .int .w64 384#64, .int .w64 (ab 0 + 8672#64), .v128 (dup8x16 0x0d01#16)])
    (hvals := rfl)]
  dsimp only [arm64WpFuncM_ret]
  have hS4Dup : (stack4.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 0x0d01#16)) := by
    rw [← hS4]; exact readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega)
  have hS4SHat : ∀ i : Fin 4, (stack4.drop (8656 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 i)) := by
    intro i; simp_slice [hS4, hS3, hS2, hS1]; exact hSHat i
  have hS4Pk : (stack4.drop 21072).take 1568 = pk0 ++ rho := by
    rw [show (1568 : Nat) = 1536 + 32 from rfl, readSlice_append_slices]
    have hp0 : (stack4.drop 21072).take 1536 = pk0 := by simp_slice [hS4, hS3, hS2, hS1]; exact hPk0
    have hr : (stack4.drop 22608).take 32 = rho := by
      rw [show (32 : Nat) = 16 + 16 from rfl, readSlice_append_slices]
      have r0 : (stack4.drop 22608).take 16 = rho.take 16 := by
        simp_slice [hS4, hS3, hS2]; rw [← hS1]
        rw [readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega), hEncLo]
      have r1 : (stack4.drop 22624).take 16 = rho.drop 16 := by
        simp_slice [hS4, hS3]; rw [← hS2]
        rw [readSlice_writeSlice_copy (Val.encodeLE_length .w128 _) (by dsimp [MemW.bytes]; omega), hEncHi]
      rw [r0, r1, List.take_append_drop]
    rw [hp0, hr]
  have hS4Hdr : (stack4.drop 32).take 32 = (stack.drop 32).take 32 := by simp_slice [hS4, hS3, hS2, hS1]
  refine kyberKgV5_b230_to_b233 hMemcpy hab hRep hCanon hS4Dup hS4SHat ?_ 4 0 stack4
    (by omega) (by omega) hS4Len (by simp) (fun _ _ _ _ _ => rfl)
  intro stack5 hS5Len hS5Sk hS5Pres
  have h5Hdr : (stack5.drop 32).take 32 = (stack4.drop 32).take 32 := by
    simpa using hS5Pres 32 2 (by omega) (by omega) (by left; omega)
  have h5Pk : (stack5.drop 21072).take 1568 = (stack4.drop 21072).take 1568 := by
    simpa using hS5Pres 21072 98 (by omega) (by omega) (by right; omega)
  exact hCont stack5 hS5Len (h5Hdr.trans hS4Hdr) (h5Pk.trans hS4Pk) hS5Sk

/-! ### Section 7: Part A — Pure Tier-1 `BufReaches` Dot + Add `e` + Barrett (`b212..b224 -> b225`) -/

private def chunk16Of (stack : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  (Val.decodeLE .w128 ((stack.drop (16 * k)).take 16)).as128

private theorem chunk16Of_poly {stack : List (BitVec 8)} {baseChunk : Nat} {v : Fin 32 → BitVec 128}
    (hPoly : (stack.drop (16 * baseChunk)).take 512 = poly32Bytes v) (j : Fin 32) :
    chunk16Of stack (baseChunk + j.1) = v j := by
  dsimp only [chunk16Of]
  rw [show 16 * (baseChunk + j.1) = 16 * baseChunk + 16 * j.1 by omega,
      readSlice_nested_slice hPoly (by omega), poly32Bytes_chunk16, Val.decodeLE_encodeLE .w128 rfl]

private theorem symBuf_matches_cache16 {sb : SymBuf} {base : BitVec 64} {dq : Dfrac}
    {stack : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hM : sb.Matches (.init base dq stack)) (h : lookupNat sb.cache16 off = some v) :
    (stack.drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
  rcases hM with ⟨bs, hcell, _, _, _, h16, _, _⟩
  cases hcell
  exact (h16 off v h).2.2

private def cache16Holds (stack : List (BitVec 8)) : List (Nat × BitVec 128) → Prop
  | [] => True
  | (off, v) :: rest =>
      (stack.drop off).take 16 = Val.encodeLE .w128 (.v128 v) ∧ cache16Holds stack rest

private def nodupNats : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (Nat.beq x)) && nodupNats xs

private theorem cache16Holds_of_lookup {stack : List (BitVec 8)} :
    ∀ (xs : List (Nat × BitVec 128)),
      nodupNats (xs.map Prod.fst) = true →
      (∀ off v, lookupNat xs off = some v → (stack.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) →
      cache16Holds stack xs
  | [], _, _ => trivial
  | (k, v) :: tl, hnd, h => by
    simp only [List.map_cons, nodupNats, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hnd
    refine ⟨h k v (by simp [lookupNat]), cache16Holds_of_lookup tl hnd.2 fun off w hl => h off w ?_⟩
    have hmem : off ∈ tl.map Prod.fst := by
      clear h hnd
      induction tl with
      | nil => simp [lookupNat] at hl
      | cons p rest ih =>
        simp only [lookupNat] at hl
        cases hb : Nat.beq p.1 off with
        | true => simp [Nat.eq_of_beq_eq_true hb]
        | false =>
          rw [hb] at hl; simp only [Bool.false_eq_true, ↓reduceIte] at hl
          exact List.mem_cons_of_mem _ (ih hl)
    have hne : Nat.beq k off = false := Bool.eq_false_iff.mpr (hnd.1 off hmem)
    simp [lookupNat, hne, hl]

private theorem symBuf_matches_cache16Holds {sb : SymBuf} {base : BitVec 64} {dq : Dfrac}
    {stack : List (BitVec 8)}
    (hM : sb.Matches (.init base dq stack))
    (hnd : nodupNats (sb.cache16.map Prod.fst) = true) :
    cache16Holds stack sb.cache16 := by
  rcases hM with ⟨bs, hcell, _, _, _, h16, _, _⟩
  cases hcell
  exact cache16Holds_of_lookup sb.cache16 hnd fun off v h => (h16 off v h).2.2

private theorem poly32Bytes_eq_of_chunks {stack : List (BitVec 8)} {off : Nat} {v : Fin 32 → BitVec 128}
    (hLen : off + 512 ≤ stack.length)
    (hCh : ∀ j : Fin 32, (stack.drop (off + 16 * j.1)).take 16 = Val.encodeLE .w128 (.v128 (v j))) :
    (stack.drop off).take 512 = poly32Bytes v := by
  have hlenL : ((stack.drop off).take 512).length = 512 := by simp; omega
  have hlenR : (poly32Bytes v).length = 512 := poly32Bytes_length v
  apply List.ext_getElem (by rw [hlenL, hlenR])
  intro idx h1 h2
  have hlt : idx < 512 := by omega
  let j : Fin 32 := ⟨idx / 16, by omega⟩
  have hEq : (stack.drop (off + 16 * j.1)).take 16 = ((poly32Bytes v).drop (16 * j.1)).take 16 := by
    rw [hCh j, ← poly32Bytes_chunk16 v j]
  have h1' := congrArg (·[idx % 16]?) hEq
  simp only [List.getElem?_take, List.getElem?_drop, Nat.mod_lt idx (by decide : 0 < 16), ↓reduceIte] at h1'
  rw [List.getElem?_eq_getElem (by dsimp only [j]; omega),
      List.getElem?_eq_getElem (by rw [poly32Bytes_length]; dsimp only [j]; omega)] at h1'
  have h2' := Option.some.inj h1'
  simp only [List.getElem_take, List.getElem_drop]
  convert h2' using 2 <;> (dsimp only [j]; omega)

private theorem polyAdd16_zero_left (p : Poly16) (hp : p.size = 256) :
    polyAdd16 (Array.replicate 256 0#16) p = p := by
  apply Array.ext
  · simp [polyAdd16, hp]
  · intro i h1 h2
    simp [polyAdd16, Array.getD, hp]

private theorem polyVec128_zero (j : Fin 32) :
    PolyVec128 (Array.replicate 256 0#16) j = 0#128 := by
  apply LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16
  intro l
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128]
  have hlt : 8 * j.1 + l.1 < 256 := by omega
  simp [Array.getD, hlt, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16]

private def zetaW64 (off : Nat) : BitVec 64 :=
  match Val.decodeLE .w16 ((Ntt1024Rodata.zetaAtom.bytes.drop off).take 2) with
  | .int .w16 v => v.zeroExtend 64
  | _ => 0#64

private def b219MakeZ (a b : BitVec 64) : BitVec 128 :=
  LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
    (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
        ((a.truncate 32).zeroExtend 128) 1 (b.truncate 16))
      2 (((0#32 - a.truncate 32).zeroExtend 64).truncate 16))
    3 (((0#32 - b.truncate 32).zeroExtend 64).truncate 16)

private theorem zetaW64_eq_tree (off : Nat) :
    zetaW64 off = match Val.decodeLE .w16 ((Ntt1024Dot0.zetaTreeBytes.drop off).take 2) with
      | .int .w16 v => v.zeroExtend 64
      | _ => 0#64 := by
  dsimp only [zetaW64]; rw [Ntt1024Dot0.zetaAtom_bytes_eq_tree]

private theorem zetaAtom_nttMul_ok (k : Fin 16) :
    (((zetaW64 (128 + 8 * k.1)).truncate 32 - 32768#32 == 0#32) = false) ∧
    (((zetaW64 (128 + 8 * k.1 + 4)).truncate 32 - 32768#32 == 0#32) = false) ∧
    (((zetaW64 (128 + 8 * k.1 + 2)).truncate 32 - 32768#32 == 0#32) = false) ∧
    (((zetaW64 (128 + 8 * k.1 + 6)).truncate 32 - 32768#32 == 0#32) = false) ∧
    b219MakeZ (zetaW64 (128 + 8 * k.1)) (zetaW64 (128 + 8 * k.1 + 4)) = nttMulZLo k.1 ∧
    b219MakeZ (zetaW64 (128 + 8 * k.1 + 2)) (zetaW64 (128 + 8 * k.1 + 6)) = nttMulZHi k.1 := by
  simp only [zetaW64_eq_tree]
  revert k
  decide +kernel

private theorem decodeLE_w16_zetaW64 (off : Nat) :
    Val.decodeLE .w16 ((Ntt1024Rodata.zetaAtom.bytes.drop off).take 2) =
      .int .w16 ((zetaW64 off).truncate 16) := by
  dsimp only [zetaW64]
  cases hd : Val.decodeLE .w16 ((Ntt1024Rodata.zetaAtom.bytes.drop off).take 2) with
  | int w v =>
    cases w <;> simp [Val.decodeLE] at hd
    simp
  | v128 _ => simp [Val.decodeLE] at hd
  | bool _ => simp [Val.decodeLE] at hd

private theorem zetaW64_truncate_zeroExtend (off : Nat) :
    ((zetaW64 off).truncate 16).zeroExtend 64 = zetaW64 off := by
  dsimp only [zetaW64]
  cases hd : Val.decodeLE .w16 ((Ntt1024Rodata.zetaAtom.bytes.drop off).take 2) with
  | int w v => cases w <;> simp [Val.decodeLE] at hd; simp
  | v128 _ => simp [Val.decodeLE] at hd
  | bool _ => simp [Val.decodeLE] at hd

private theorem symBuf_init_stack_zeta {ab0 zetaPtr : BitVec 64} {dqZeta : Dfrac}
    {stack : List (BitVec 8)} (hLen : stack.length = 25440) :
    SymBufsMatch
      [{ base := ab0, len := 25440, dq := .full, constBytes := some stack,
         chunk16 := some (chunk16Of stack), cache16 := [], cache8 := [] },
       { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
         chunk16 := none, cache16 := [], cache8 := [] }]
      [.init ab0 .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] := by
  refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)
  · have hM := symBuf_init_stack (base := ab0) hLen (by omega)
    rcases symBufsMatch_cons_elim hM with ⟨_, _, hEq, hHead, _⟩
    cases hEq; exact hHead
  · exact ⟨Ntt1024Rodata.zetaAtom.bytes, rfl, Ntt1024Rodata.zetaAtom_bytes_len, (by decide : 256 ≤ 2 ^ 64),
      fun _ hcb => by cases hcb; rfl,
      fun _ _ h => by simp [lookupNat] at h,
      fun _ _ h => by simp [lookupNat] at h,
      fun _ _ h _ _ => by cases h⟩

private theorem symBuf_const_pair {ab0 zetaPtr : BitVec 64} {dqZeta : Dfrac}
    {stack : List (BitVec 8)} (hLen : stack.length = 25440) :
    SymBufsMatch
      [{ base := ab0, len := 25440, dq := .full, constBytes := some stack,
         chunk16 := none, cache16 := [], cache8 := [] },
       { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
         chunk16 := none, cache16 := [], cache8 := [] }]
      [.init ab0 .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] := by
  refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)
  · exact ⟨stack, rfl, hLen, (by decide : 25440 ≤ 2 ^ 64),
      fun _ h => by cases h; rfl,
      fun _ _ h => by simp [lookupNat] at h,
      fun _ _ h => by simp [lookupNat] at h,
      fun _ _ h _ _ => by cases h⟩
  · exact ⟨Ntt1024Rodata.zetaAtom.bytes, rfl, Ntt1024Rodata.zetaAtom_bytes_len, (by decide : 256 ≤ 2 ^ 64),
      fun _ h => by cases h; rfl,
      fun _ _ h => by simp [lookupNat] at h,
      fun _ _ h => by simp [lookupNat] at h,
      fun _ _ h _ _ => by cases h⟩

private theorem bufFuncMReaches_step_buf_chunk {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Q : α → BufMem → Prop}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sb' : SymBuf} {stack : List (BitVec 8)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hBases0 : bases 0 = ab 0) (hBases1 : bases 1 = zetaPtr)
    (hLen : stack.length = 25440)
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv
      [{ base := ab 0, len := 25440, dq := .full, constBytes := some stack,
         chunk16 := some (chunk16Of stack), cache16 := [], cache8 := [] },
       { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
         chunk16 := none, cache16 := [], cache8 := [] }] =
      some (senv', [sb', { base := zetaPtr, len := 256, dq := dqZeta,
                           constBytes := some Ntt1024Rodata.zetaAtom.bytes,
                           chunk16 := none, cache16 := [], cache8 := [] }]))
    (hSbBase : sb'.base = ab 0) (hSbDq : sb'.dq = .full) (hSbLen : sb'.len = 25440)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25440 →
      sb'.Matches (.init (ab 0) .full stack') →
      BufFuncMReaches [.init (ab 0) .full stack', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
        (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (bases := bases)
    (fun i sb hi => by
      cases i with
      | zero => cases hi; exact hBases0.symm
      | succ j => cases j with | zero => cases hi; exact hBases1.symm | succ _ => cases hi)
    hSym hAlloca hStep (symBuf_init_stack_zeta hLen) fun m1 hm1 => ?_
  rcases symBufsMatch_cons_elim hm1 with ⟨c1, mrest, rfl, hM1, hmrest⟩
  rcases symBufsMatch_cons_elim hmrest with ⟨c2, mrest2, rfl, hM2, hmrest2⟩
  cases symBufsMatch_nil_elim hmrest2
  rcases hM1 with ⟨stack', rfl, hS1Len, hM1_rest⟩
  rcases hM2 with ⟨zbs, rfl, _, _, hZcb, _, _, _⟩
  have hzEq : zbs = Ntt1024Rodata.zetaAtom.bytes := hZcb _ rfl
  subst hzEq
  have hM1' : sb'.Matches (.init (ab 0) .full stack') := by
    rw [← hSbBase, ← hSbDq]; exact ⟨stack', rfl, hS1Len, hM1_rest⟩
  rw [hSbBase, hSbDq]
  exact hCont stack' (by omega) hM1'

private theorem bufFuncMReaches_step_pure {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Q : α → BufMem → Prop}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {stack : List (BitVec 8)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hBases0 : bases 0 = ab 0) (hBases1 : bases 1 = zetaPtr)
    (hLen : stack.length = 25440)
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv
      [{ base := ab 0, len := 25440, dq := .full, constBytes := some stack,
         chunk16 := none, cache16 := [], cache8 := [] },
       { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
         chunk16 := none, cache16 := [], cache8 := [] }] =
      some (senv',
        [{ base := ab 0, len := 25440, dq := .full, constBytes := some stack,
           chunk16 := none, cache16 := [], cache8 := [] },
         { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
           chunk16 := none, cache16 := [], cache8 := [] }]))
    (hCont : BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (bases := bases)
    (fun i sb hi => by
      cases i with
      | zero => cases hi; exact hBases0.symm
      | succ j => cases j with | zero => cases hi; exact hBases1.symm | succ _ => cases hi)
    hSym hAlloca hStep (symBuf_const_pair hLen) fun m1 hm1 => ?_
  rcases symBufsMatch_cons_elim hm1 with ⟨c1, mrest, rfl, hM1, hmrest⟩
  rcases symBufsMatch_cons_elim hmrest with ⟨c2, mrest2, rfl, hM2, hmrest2⟩
  cases symBufsMatch_nil_elim hmrest2
  rcases hM1 with ⟨s', rfl, _, _, hScb, _, _, _⟩
  rcases hM2 with ⟨z', rfl, _, _, hZcb, _, _, _⟩
  rw [hScb _ rfl, hZcb _ rfl]
  exact hCont

private theorem bufFuncMReaches_step_to {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Q : α → BufMem → Prop}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {allOps : List Op} (start stop : Nat) (nextOp : Op)
    {senv senv' : List SymVal} {stack : List (BitVec 8)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hBases0 : bases 0 = ab 0) (hBases1 : bases 1 = zetaPtr)
    (hLen : stack.length = 25440)
    (hSplit : allOps.drop start = (allOps.drop start).take (stop - start) ++ nextOp :: allOps.drop (stop + 1))
    (hStep : stepMlKemOpsFast symMap allocaMap ((allOps.drop start).take (stop - start)) senv
      [{ base := ab 0, len := 25440, dq := .full, constBytes := some stack,
         chunk16 := none, cache16 := [], cache8 := [] },
       { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
         chunk16 := none, cache16 := [], cache8 := [] }] =
      some (senv',
        [{ base := ab 0, len := 25440, dq := .full, constBytes := some stack,
           chunk16 := none, cache16 := [], cache8 := [] },
         { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
           chunk16 := none, cache16 := [], cache8 := [] }]))
    (hCont : BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls (.orig nextOp :: (allOps.drop (stop + 1)).map .orig)
        (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls ((allOps.drop start).map .orig)
        (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  rw [hSplit, List.map_append, List.map_cons]
  exact bufFuncMReaches_step_pure hSym hAlloca hBases0 hBases1 hLen hStep hCont

private theorem bufFuncMReaches_step_tail {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Q : α → BufMem → Prop}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {allOps : List Op} (start : Nat)
    {senv senv' : List SymVal} {stack : List (BitVec 8)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hBases0 : bases 0 = ab 0) (hBases1 : bases 1 = zetaPtr)
    (hLen : stack.length = 25440)
    (hStep : stepMlKemOpsFast symMap allocaMap (allOps.drop start) senv
      [{ base := ab 0, len := 25440, dq := .full, constBytes := some stack,
         chunk16 := none, cache16 := [], cache8 := [] },
       { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
         chunk16 := none, cache16 := [], cache8 := [] }] =
      some (senv',
        [{ base := ab 0, len := 25440, dq := .full, constBytes := some stack,
           chunk16 := none, cache16 := [], cache8 := [] },
         { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some Ntt1024Rodata.zetaAtom.bytes,
           chunk16 := none, cache16 := [], cache8 := [] }]))
    (hCont : BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (k (senv'.map (SymVal.eval bases)) regs) Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls ((allOps.drop start).map .orig)
        (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  have hApp : (allOps.drop start).map PromotedOp.orig = (allOps.drop start).map PromotedOp.orig ++ [] := by simp
  rw [hApp]
  exact bufFuncMReaches_step_pure hSym hAlloca hBases0 hBases1 hLen hStep (by simpa [evalPromotedOps] using hCont)

private theorem bufFuncMReaches_load_stack_sym {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Q : α → BufMem → Prop}
    {bases : Nat → BitVec 64} {w : MemW} {addrVar : VarId} {rest : List PromotedOp}
    {senv : List SymVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {stack : List (BitVec 8)} {off : Nat} {sv : SymVal}
    (hAddr : ((symEnvGet senv addrVar).eval bases).as64 = ab 0 + BitVec.ofNat 64 off)
    (hLen : stack.length = 25440) (hRange : off + w.bytes ≤ 25440)
    (hVal : Val.decodeLE w ((stack.drop off).take w.bytes) = sv.eval bases)
    (hCont : BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls rest ((sv :: senv).map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls (.orig (.load w addrVar) :: rest)
        (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  refine buf_step_load_at 0 (by rw [envGet_map_symVal]; exact hAddr) rfl
    (BufCell.read_init_at (ab 0) .full stack off w (by omega) (by omega)) ?_
  rw [hVal]; exact hCont

private theorem bufFuncMReaches_load_zeta_sym {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Q : α → BufMem → Prop}
    {bases : Nat → BitVec 64} {w : MemW} {addrVar : VarId} {rest : List PromotedOp}
    {senv : List SymVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {stack : List (BitVec 8)} {off : Nat} {sv : SymVal}
    (hAddr : ((symEnvGet senv addrVar).eval bases).as64 = zetaPtr + BitVec.ofNat 64 off)
    (hRange : off + w.bytes ≤ 256)
    (hVal : Val.decodeLE w ((Ntt1024Rodata.zetaAtom.bytes.drop off).take w.bytes) = sv.eval bases)
    (hCont : BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls rest ((sv :: senv).map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls (.orig (.load w addrVar) :: rest)
        (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  refine buf_step_load_at 1 (by rw [envGet_map_symVal]; exact hAddr) rfl
    (BufCell.read_init_at zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes off w
      (by rw [Ntt1024Rodata.zetaAtom_bytes_len]; decide)
      (by rw [Ntt1024Rodata.zetaAtom_bytes_len]; exact hRange)) ?_
  rw [hVal]; exact hCont

private theorem bufFuncMReaches_store_stack_sym {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Q : α → BufMem → Prop}
    {bases : Nat → BitVec 64} {w : MemW} {addrVar valVar : VarId} {rest : List PromotedOp}
    {senv : List SymVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {stack : List (BitVec 8)} {off : Nat} {v : Val}
    (hAddr : ((symEnvGet senv addrVar).eval bases).as64 = ab 0 + BitVec.ofNat 64 off)
    (hVal : (symEnvGet senv valVar).eval bases = v)
    (hLen : stack.length = 25440) (hRange : off + w.bytes ≤ 25440)
    (hCont : BufFuncMReaches
      [.init (ab 0) .full (writeSlice stack off (Val.encodeLE w v)),
       .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls rest (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes]
      (evalPromotedOps symAddr ab tls (.orig (.store w addrVar valVar) :: rest)
        (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  refine buf_step_store_at 0 (by rw [envGet_map_symVal]; exact hAddr)
    (by rw [envGet_map_symVal]; exact hVal) rfl
    (BufCell.write_init_at (ab 0) stack off w v (by omega) (by omega)) ?_
  exact hCont

private theorem bufFuncMReaches_pure_push_sym {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {m : BufMem} {Q : α → BufMem → Prop}
    {bases : Nat → BitVec 64} {pop : CorePureOp} {argVars : List VarId} {rest : List PromotedOp}
    {senv : List SymVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {sv : SymVal}
    (hVal : evalCorePureOp symAddr ab tls pop (argVars.map (fun v => (symEnvGet senv v).eval bases)) = sv.eval bases)
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest ((sv :: senv).map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.pure pop argVars) :: rest)
        (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  refine buf_step_pure_val (v := sv.eval bases) ?_ hCont
  have hArgs : envGetList (senv.map (SymVal.eval bases)) argVars =
      argVars.map (fun v => (symEnvGet senv v).eval bases) := by
    simp only [envGetList]; congr 1; funext v; exact envGet_map_symVal bases senv v
  rw [hArgs]; exact hVal

local macro "buf_step_to" hSym:term:arg hAll:term:arg hLen:term:arg s:term:arg e:term:arg op:term:arg : tactic =>
  `(tactic| refine bufFuncMReaches_step_to $s $e $op $hSym $hAll rfl rfl $hLen rfl rfl ?_)

private theorem bufReaches_b215_loop
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    {r c : Fin 4} {aPoly sPoly : Poly16} {stack0 : List (BitVec 8)}
    (hA : (stack0.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 aPoly))
    (hS : (stack0.drop (8656 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 sPoly))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop 21072).take 512 = poly32Bytes (PolyVec128 (neonPolyNttMul16 aPoly sPoly)) →
      (∀ o l, o + l ≤ 25440 → (o + l ≤ 21072 ∨ 21584 ≤ o) → (stack'.drop o).take l = (stack0.drop o).take l) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 220
        [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
         .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)),
         .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))] []
        [.init (ab 0) .full stack', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) :
    ∀ (rem k : Nat) (stack : List (BitVec 8)),
      k + rem = 16 → 0 < rem → stack.length = 25440 →
      (stack.drop 21072).take (32 * k) = (poly32Bytes (PolyVec128 (neonPolyNttMul16 aPoly sPoly))).take (32 * k) →
      (∀ o l, o + l ≤ 25440 → (o + l ≤ 21072 ∨ 21584 ≤ o) → (stack.drop o).take l = (stack0.drop o).take l) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 215
        [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
         .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)),
         .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1)),
         .int .w64 (BitVec.ofNat 64 (32 * k)),
         .int .w64 (zetaPtr + BitVec.ofNat 64 (128 + 8 * k + 6))] []
        [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hgt; omega
  | succ rem ih =>
    intro k stack hsum _ hLen hPref hOut
    have hkLt : k < 16 := by omega
    let kFin : Fin 16 := ⟨k, hkLt⟩
    have ⟨hz0Ne, hz2Ne, hz1Ne, hz3Ne, hzLo, hzHi⟩ := zetaAtom_nttMul_ok kFin
    let bases : Nat → BitVec 64 := fun | 0 => ab 0 | _ => zetaPtr
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    let z0 := zetaW64 (128 + 8 * k)
    let z2 := zetaW64 (128 + 8 * k + 4)
    let z1 := zetaW64 (128 + 8 * k + 2)
    let z3 := zetaW64 (128 + 8 * k + 6)
    -- Step b215: load z0 @ zetaPtr + 128 + 8*k
    refine BufReaches.step_blk_eq (b := 215) (blk := mlkemV5KyberKg_l1.blocks[215]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[215]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    let senv215 : List SymVal :=
      [.ptr 1 (128 + 8 * k + 6), .val (.int .w64 (BitVec.ofNat 64 (32 * k))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1))),
       .val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 (ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 (zetaPtr + 134#64)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16))),
       .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))),
       .val (.v128 0#128), .val (.int .w64 (ab 0 + 18896#64)),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1)))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1))),
       .val (.int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1)))),
       .val (.int .w64 (BitVec.ofNat 64 (r.1 + 1)))]
    rw [show [Val.int .w64 (BitVec.ofNat 64 (r.1 + 1)), Val.int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)), Val.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
        Val.int .w64 (ab 0 + 18896#64), Val.v128 0#128,
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
        Val.v128 (dup8x16 0x0400#16), Val.v128 (dup8x16 0xf2ff#16),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
        Val.int .w64 (zetaPtr + 134#64), Val.int .w64 62209#64, Val.int .w64 3329#64,
        Val.int .w64 (ab 0 + 21072#64), Val.int .w64 20553#64, Val.int .w64 1353#64, Val.int .w64 20159#64,
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1)),
        Val.int .w64 (BitVec.ofNat 64 (32 * k)),
        Val.int .w64 (zetaPtr + BitVec.ofNat 64 (128 + 8 * k + 6))].reverse = senv215.map (SymVal.eval bases) from rfl]
    buf_step_to hSym hAll hLen 0 2 (.load .w16 0)
    refine bufFuncMReaches_load_zeta_sym (off := 128 + 8 * k) (sv := .val (.int .w16 (z0.truncate 16)))
      (by change ((SymVal.ptr 1 (128 + 8 * k)).eval bases).as64 = _; rw [symVal_eval_ptr]; rfl)
      (by dsimp [MemW.bytes]; omega) (decodeLE_w16_zetaW64 _) ?_
    apply bufFuncMReaches_step_tail 3 hSym hAll rfl rfl hLen
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[215]'(by decide +kernel)).term =
        .condBr 2 237 [] 216 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8] from rfl]
    rw [evalPromotedTerm_condBr_sym (c := false) (tvals := [])
      (fvals := (senv215.reverse ++ [SymVal.val (.int .w64 z0)]).map (SymVal.eval bases))
      (hc := by change (((z0.truncate 16).zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false
                rw [zetaW64_truncate_zeroExtend]; exact hz0Ne)
      (ht := rfl)
      (hf := by
        have hze : ((z0.truncate 16).zeroExtend 64) = z0 := zetaW64_truncate_zeroExtend _
        change [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Val.int .w64 ((z0.truncate 16).zeroExtend 64)] = _
        rw [hze]; rfl)]
    refine BufFuncMReaches.ret ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step b216: load z2 @ zetaPtr + 128 + 8*k + 4
    refine BufReaches.step_blk_eq (b := 216) (blk := mlkemV5KyberKg_l1.blocks[216]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[216]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    rw [← List.map_reverse, List.reverse_append, List.reverse_reverse, List.reverse_singleton, List.singleton_append]
    buf_step_to hSym hAll hLen 0 2 (.load .w16 0)
    refine bufFuncMReaches_load_zeta_sym (off := 128 + 8 * k + 4) (sv := .val (.int .w16 (z2.truncate 16)))
      rfl (by dsimp [MemW.bytes]; omega) (decodeLE_w16_zetaW64 _) ?_
    apply bufFuncMReaches_step_tail 3 hSym hAll rfl rfl hLen
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[216]'(by decide +kernel)).term =
        .condBr 2 238 [] 217 [34, 33, 32, 31, 8, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] from rfl]
    let senv217 : List SymVal :=
      [.val (.int .w64 z0), .ptr 1 (128 + 8 * k + 6), .val (.int .w64 (BitVec.ofNat 64 (32 * k))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1))),
       .val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 (ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 (zetaPtr + 134#64)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16))),
       .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))),
       .val (.v128 0#128), .val (.int .w64 (ab 0 + 18896#64)),
       .val (.int .w64 z2),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1)))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1))),
       .val (.int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1)))),
       .val (.int .w64 (BitVec.ofNat 64 (r.1 + 1)))]
    rw [evalPromotedTerm_condBr_sym (c := false) (tvals := []) (fvals := senv217.reverse.map (SymVal.eval bases))
      (hc := by change (((z2.truncate 16).zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false
                rw [zetaW64_truncate_zeroExtend]; exact hz2Ne)
      (ht := rfl)
      (hf := by
        have hze : ((z2.truncate 16).zeroExtend 64) = z2 := zetaW64_truncate_zeroExtend _
        change [_, _, _, _, Val.int .w64 ((z2.truncate 16).zeroExtend 64), _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
        rw [hze]; rfl)]
    refine BufFuncMReaches.ret ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step b217: load z1 @ zetaPtr + 128 + 8*k + 2
    refine BufReaches.step_blk_eq (b := 217) (blk := mlkemV5KyberKg_l1.blocks[217]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[217]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    rw [← List.map_reverse, List.reverse_reverse]
    buf_step_to hSym hAll hLen 0 2 (.load .w16 0)
    refine bufFuncMReaches_load_zeta_sym (off := 128 + 8 * k + 2) (sv := .val (.int .w16 (z1.truncate 16)))
      rfl (by dsimp [MemW.bytes]; omega) (decodeLE_w16_zetaW64 _) ?_
    apply bufFuncMReaches_step_tail 3 hSym hAll rfl rfl hLen
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[217]'(by decide +kernel)).term =
        .condBr 2 235 [] 218 [35, 34, 33, 32, 31, 30, 29, 28, 27, 8, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] from rfl]
    let senv218 : List SymVal :=
      [.val (.int .w64 z0), .ptr 1 (128 + 8 * k + 6), .val (.int .w64 (BitVec.ofNat 64 (32 * k))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1))),
       .val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 (ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 (zetaPtr + 134#64)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16))),
       .val (.v128 (dup8x16 0xf2ff#16)), .val (.int .w64 z1), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))),
       .val (.v128 0#128), .val (.int .w64 (ab 0 + 18896#64)),
       .val (.int .w64 z2),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1)))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1))),
       .val (.int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1)))),
       .val (.int .w64 (BitVec.ofNat 64 (r.1 + 1)))]
    rw [evalPromotedTerm_condBr_sym (c := false) (tvals := []) (fvals := senv218.reverse.map (SymVal.eval bases))
      (hc := by change (((z1.truncate 16).zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false
                rw [zetaW64_truncate_zeroExtend]; exact hz1Ne)
      (ht := rfl)
      (hf := by
        have hze : ((z1.truncate 16).zeroExtend 64) = z1 := zetaW64_truncate_zeroExtend _
        change [_, _, _, _, _, _, _, _, _, Val.int .w64 ((z1.truncate 16).zeroExtend 64), _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
        rw [hze]; rfl)]
    refine BufFuncMReaches.ret ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step b218: load z3 @ zetaPtr + 128 + 8*k + 6
    refine BufReaches.step_blk_eq (b := 218) (blk := mlkemV5KyberKg_l1.blocks[218]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[218]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    rw [← List.map_reverse, List.reverse_reverse]
    buf_step_to hSym hAll hLen 0 2 (.load .w16 3)
    refine bufFuncMReaches_load_zeta_sym (off := 128 + 8 * k + 6) (sv := .val (.int .w16 (z3.truncate 16)))
      rfl (by dsimp [MemW.bytes]; omega) (decodeLE_w16_zetaW64 _) ?_
    apply bufFuncMReaches_step_tail 3 hSym hAll rfl rfl hLen
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[218]'(by decide +kernel)).term =
        .condBr 2 236 [] 219 [36, 35, 34, 33, 32, 8, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 10, 12] from rfl]
    let senv219 : List SymVal :=
      [.val (.int .w64 z0), .ptr 1 (128 + 8 * k + 6 + 8), .val (.int .w64 (BitVec.ofNat 64 (32 * k))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1))),
       .val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 (ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 (zetaPtr + 134#64)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16))),
       .val (.v128 (dup8x16 0xf2ff#16)), .val (.int .w64 z1), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))),
       .val (.v128 0#128), .val (.int .w64 (ab 0 + 18896#64)),
       .val (.int .w64 z3), .val (.int .w64 z2),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1)))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1))),
       .val (.int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1)))),
       .val (.int .w64 (BitVec.ofNat 64 (r.1 + 1)))]
    rw [evalPromotedTerm_condBr_sym (c := false) (tvals := []) (fvals := senv219.reverse.map (SymVal.eval bases))
      (hc := by change (((z3.truncate 16).zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false
                rw [zetaW64_truncate_zeroExtend]; exact hz3Ne)
      (ht := rfl)
      (hf := by
        have hze : ((z3.truncate 16).zeroExtend 64) = z3 := zetaW64_truncate_zeroExtend _
        change [_, _, _, _, _, Val.int .w64 ((z3.truncate 16).zeroExtend 64), _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
        rw [hze]; rfl)]
    refine BufFuncMReaches.ret ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step b219: load vA0, vA1, vS0, vS1; NEON nttMul; store 2 × .w128 to scratch + 32*k
    refine BufReaches.step_blk_eq (b := 219) (blk := mlkemV5KyberKg_l1.blocks[219]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[219]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    rw [← List.map_reverse, List.reverse_reverse]
    have hACur : (stack.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 aPoly) := by
      rw [hOut (10704 + 2048 * r.1 + 512 * c.1) 512 (by omega) (by left; omega)]; exact hA
    have hSCur : (stack.drop (8656 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 sPoly) := by
      rw [hOut (8656 + 512 * c.1) 512 (by omega) (by left; omega)]; exact hS
    let vA0 := PolyVec128 aPoly ⟨2 * k, by omega⟩
    let vA1 := PolyVec128 aPoly ⟨2 * k + 1, by omega⟩
    let vS0 := PolyVec128 sPoly ⟨2 * k, by omega⟩
    let vS1 := PolyVec128 sPoly ⟨2 * k + 1, by omega⟩
    have hdecA0 : Val.decodeLE .w128 ((stack.drop (10704 + 2048 * r.1 + 512 * c.1 + 32 * k)).take 16) = .v128 vA0 := by
      simpa [show 16 * (2 * k) = 32 * k by omega] using poly32Bytes_decode_chunk hACur ⟨2 * k, by omega⟩
    have hdecA1 : Val.decodeLE .w128 ((stack.drop (10704 + 2048 * r.1 + 512 * c.1 + 32 * k + 16)).take 16) = .v128 vA1 := by
      simpa [show 10704 + 2048 * r.1 + 512 * c.1 + 16 * (2 * k + 1) = 10704 + 2048 * r.1 + 512 * c.1 + 32 * k + 16 by omega]
        using poly32Bytes_decode_chunk hACur ⟨2 * k + 1, by omega⟩
    have hdecS0 : Val.decodeLE .w128 ((stack.drop (8656 + 512 * c.1 + 32 * k)).take 16) = .v128 vS0 := by
      simpa [show 16 * (2 * k) = 32 * k by omega] using poly32Bytes_decode_chunk hSCur ⟨2 * k, by omega⟩
    have hdecS1 : Val.decodeLE .w128 ((stack.drop (8656 + 512 * c.1 + 32 * k + 16)).take 16) = .v128 vS1 := by
      simpa [show 8656 + 512 * c.1 + 16 * (2 * k + 1) = 8656 + 512 * c.1 + 32 * k + 16 by omega]
        using poly32Bytes_decode_chunk hSCur ⟨2 * k + 1, by omega⟩
    -- Op 0: aCol + 32*k -> .ptr 0 (10704 + 2048*r + 512*c + 32*k)
    buf_step_to hSym hAll hLen 0 0 (.pure (.bin .add .w64) [3, 2])
    refine bufFuncMReaches_pure_push_sym (sv := .ptr 0 (10704 + 2048 * r.1 + 512 * c.1 + 32 * k))
      (by change Val.int .w64 ((ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1)) + BitVec.ofNat 64 (32 * k)) =
            (SymVal.ptr 0 (10704 + 2048 * r.1 + 512 * c.1 + 32 * k)).eval bases
          rw [symVal_eval_ptr, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl) ?_
    -- Op 1: sCol + 32*k -> .ptr 0 (8656 + 512*c + 32*k)
    buf_step_to hSym hAll hLen 1 1 (.pure (.bin .add .w64) [5, 3])
    refine bufFuncMReaches_pure_push_sym (sv := .ptr 0 (8656 + 512 * c.1 + 32 * k))
      (by change Val.int .w64 ((ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)) + BitVec.ofNat 64 (32 * k)) =
            (SymVal.ptr 0 (8656 + 512 * c.1 + 32 * k)).eval bases
          rw [symVal_eval_ptr, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl) ?_
    -- Op 3: load vA0; Op 6: load vA1; Op 8: load vS0; Op 11: load vS1
    buf_step_to hSym hAll hLen 2 3 (.load .w128 2)
    refine bufFuncMReaches_load_stack_sym (off := 10704 + 2048 * r.1 + 512 * c.1 + 32 * k) (sv := .val (.v128 vA0))
      (by change ((SymVal.ptr 0 _).eval bases).as64 = _; rw [symVal_eval_ptr]; rfl)
      hLen (by dsimp [MemW.bytes]; omega) hdecA0 ?_
    buf_step_to hSym hAll hLen 4 6 (.load .w128 0)
    refine bufFuncMReaches_load_stack_sym (off := 10704 + 2048 * r.1 + 512 * c.1 + 32 * k + 16) (sv := .val (.v128 vA1))
      rfl hLen (by dsimp [MemW.bytes]; omega) hdecA1 ?_
    buf_step_to hSym hAll hLen 7 8 (.load .w128 6)
    refine bufFuncMReaches_load_stack_sym (off := 8656 + 512 * c.1 + 32 * k) (sv := .val (.v128 vS0))
      (by change ((SymVal.ptr 0 _).eval bases).as64 = _; rw [symVal_eval_ptr]; rfl)
      hLen (by dsimp [MemW.bytes]; omega) hdecS0 ?_
    buf_step_to hSym hAll hLen 9 11 (.load .w128 0)
    refine bufFuncMReaches_load_stack_sym (off := 8656 + 512 * c.1 + 32 * k + 16) (sv := .val (.v128 vS1))
      rfl hLen (by dsimp [MemW.bytes]; omega) hdecS1 ?_
    -- Op 42: scratch + 32*k -> .ptr 0 (21072 + 32*k)
    buf_step_to hSym hAll hLen 12 42 (.pure (.bin .add .w64) [50, 44])
    refine bufFuncMReaches_pure_push_sym (sv := .ptr 0 (21072 + 32 * k))
      (by change Val.int .w64 ((ab 0 + 21072#64) + BitVec.ofNat 64 (32 * k)) =
            (SymVal.ptr 0 (21072 + 32 * k)).eval bases
          rw [symVal_eval_ptr, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl) ?_
    -- Ops 43..86: store vOut0 @ 21072 + 32*k
    let pair := nttMulNeonPairWithZ (b219MakeZ z0 z2) (b219MakeZ z1 z3) vS0 vS1 vA0 vA1
    have hPairEq : pair =
        (PolyVec128 (neonPolyNttMul16 aPoly sPoly) ⟨2 * k, by omega⟩,
         PolyVec128 (neonPolyNttMul16 aPoly sPoly) ⟨2 * k + 1, by omega⟩) :=
      nttMulNeonPair_swap_eq hkLt hzLo hzHi aPoly sPoly
    buf_step_to hSym hAll hLen 43 86 (.store .w128 43 1)
    refine bufFuncMReaches_store_stack_sym (off := 21072 + 32 * k) (v := .v128 pair.1)
      (by change ((SymVal.ptr 0 (21072 + 32 * k)).eval bases).as64 = _; rw [symVal_eval_ptr]; rfl)
      rfl hLen (by dsimp [MemW.bytes]; omega) ?_
    generalize hS1 : writeSlice stack (21072 + 32 * k) (Val.encodeLE .w128 (.v128 pair.1)) = stack1
    have hS1Len : stack1.length = 25440 := by rw [← hS1]; exact writeSlice_enc_len_eq hLen (by dsimp [MemW.bytes]; omega)
    -- Ops 87..89: store vOut1 @ 21072 + 32*k + 16
    buf_step_to hSym hAll hS1Len 87 89 (.store .w128 0 2)
    refine bufFuncMReaches_store_stack_sym (off := 21072 + 32 * k + 16) (v := .v128 pair.2)
      rfl rfl hS1Len (by dsimp [MemW.bytes]; omega) ?_
    generalize hS2 : writeSlice stack1 (21072 + 32 * k + 16) (Val.encodeLE .w128 (.v128 pair.2)) = stack2
    have hS2Len : stack2.length = 25440 := by rw [← hS2]; exact writeSlice_enc_len_eq hS1Len (by dsimp [MemW.bytes]; omega)
    -- Op 90 + terminator condBr
    apply bufFuncMReaches_step_tail 90 hSym hAll rfl rfl hS2Len
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[219]'(by decide +kernel)).term =
        .condBr 0 215 [114, 113, 112, 111, 108, 107, 106, 105, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 44, 90]
                  220 [114, 113, 112, 111, 108, 107, 106, 105, 103, 42, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92] from rfl]
    have hk1 : BitVec.ofNat 64 (32 * k) + 32#64 = BitVec.ofNat 64 (32 * (k + 1)) := by
      rw [← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by simp [Nat.mul_add]]
    have hCond219 : (!(BitVec.ofNat 64 (32 * k) + 32#64 - 512#64 == 0#64)) = decide (rem ≠ 0) := by
      rw [hk1]
      cases rem with
      | zero =>
        have hk16 : 32 * (k + 1) = 512 := by omega
        rw [hk16]; decide
      | succ r' =>
        have hne : BitVec.ofNat 64 (32 * (k + 1)) - 512#64 ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_sub] at this; omega
        simp [hne]
    have hzNext : 128 + 8 * k + 6 + 8 = 128 + 8 * (k + 1) + 6 := by omega
    rw [evalPromotedTerm_condBr_sym (c := decide (rem ≠ 0))
      (tvals := [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)), .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
        .int .w64 (ab 0 + 18896#64), .v128 0#128, .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
        .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
        .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
        .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1)),
        .int .w64 (BitVec.ofNat 64 (32 * (k + 1))),
        .int .w64 (zetaPtr + BitVec.ofNat 64 (128 + 8 * (k + 1) + 6))])
      (fvals := [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)), .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
        .int .w64 (ab 0 + 18896#64), .v128 0#128, .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
        .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
        .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
        .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))])
      (hc := by change (!(BitVec.ofNat 64 (32 * k) + 32#64 - 512#64 == 0#64)) = _; exact hCond219)
      (ht := by
        change [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Val.int .w64 (BitVec.ofNat 64 (32 * k) + 32#64),
          Val.int .w64 (zetaPtr + BitVec.ofNat 64 (128 + 8 * k + 6 + 8))] = _
        rw [hk1, hzNext]; rfl)
      (hf := rfl)]
    refine BufFuncMReaches.ret ?_
    have hS2Out : ∀ o l, o + l ≤ 25440 → (o + l ≤ 21072 ∨ 21584 ≤ o) →
        (stack2.drop o).take l = (stack0.drop o).take l := by
      intro o l hol hd
      rw [← hS2, readSlice_writeSlice_disj stack1 _ (21072 + 32 * k + 16) o l
          (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega) (by omega)
          (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega)))]
      rw [← hS1, readSlice_writeSlice_disj stack _ (21072 + 32 * k) o l
          (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega) (by omega)
          (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega)))]
      exact hOut o l hol hd
    have hPair1 : pair.1 = PolyVec128 (neonPolyNttMul16 aPoly sPoly) ⟨2 * k, by omega⟩ := congrArg Prod.fst hPairEq
    have hPair2 : pair.2 = PolyVec128 (neonPolyNttMul16 aPoly sPoly) ⟨2 * k + 1, by omega⟩ := congrArg Prod.snd hPairEq
    have hS2Pref : (stack2.drop 21072).take (32 * (k + 1)) =
        (poly32Bytes (PolyVec128 (neonPolyNttMul16 aPoly sPoly))).take (32 * (k + 1)) := by
      have hP1 : (stack1.drop 21072).take (16 * (2 * k + 1)) =
          (poly32Bytes (PolyVec128 (neonPolyNttMul16 aPoly sPoly))).take (16 * (2 * k + 1)) := by
        have hEq1 : Val.encodeLE .w128 (.v128 pair.1) =
            readSlice (poly32Bytes (PolyVec128 (neonPolyNttMul16 aPoly sPoly))) (16 * (2 * k)) 16 := by
          rw [hPair1]; exact (poly32Bytes_chunk16 _ ⟨2 * k, by omega⟩).symm
        rw [← hS1, show 21072 + 32 * k = 21072 + 16 * (2 * k) by omega, hEq1]
        exact writeSlice_prefix_extend (by omega) (by rw [poly32Bytes_length]; omega)
          (by simpa [show 16 * (2 * k) = 32 * k by omega] using hPref)
      have hEq2 : Val.encodeLE .w128 (.v128 pair.2) =
          readSlice (poly32Bytes (PolyVec128 (neonPolyNttMul16 aPoly sPoly))) (16 * (2 * k + 1)) 16 := by
        rw [hPair2]; exact (poly32Bytes_chunk16 _ ⟨2 * k + 1, by omega⟩).symm
      rw [← hS2, show 21072 + 32 * k + 16 = 21072 + 16 * (2 * k + 1) by omega, hEq2]
      simpa [show 16 * (2 * k + 1 + 1) = 32 * (k + 1) by omega] using
        writeSlice_prefix_extend (baseOff := 21072) (k := 2 * k + 1) (stride := 16)
          (by omega) (by rw [poly32Bytes_length]; omega) hP1
    cases rem with
    | zero =>
      dsimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h512 : (stack2.drop 21072).take 512 = poly32Bytes (PolyVec128 (neonPolyNttMul16 aPoly sPoly)) := by
        have hk16 : 32 * (k + 1) = 512 := by omega
        rw [hk16] at hS2Pref; rw [hS2Pref, List.take_of_length_le (by rw [poly32Bytes_length])]
      exact hCont stack2 hS2Len h512 hS2Out
    | succ r' =>
      dsimp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, decide_true, ↓reduceIte]
      exact ih (k + 1) stack2 (by omega) (by omega) hS2Len hS2Pref hS2Out

private theorem bufReaches_b223_loop
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    {r : Fin 4} {dotPoly ePoly : Poly16} {stack0 : List (BitVec 8)}
    (hDotSz : dotPoly.size = 256)
    (hDot : (stack0.drop (18896 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 dotPoly))
    (hE : (stack0.drop (2384 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 ePoly))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop (18896 + 512 * r.1)).take 512 =
        poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dotPoly ePoly)) →
      (∀ o l, o + l ≤ 25440 → (o + l ≤ 18896 + 512 * r.1 ∨ 18896 + 512 * r.1 + 512 ≤ o) →
        (stack'.drop o).take l = (stack0.drop o).take l) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 224
        [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
         .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
        [.init (ab 0) .full stack', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) :
    ∀ (rem k : Nat) (stack : List (BitVec 8)),
      k + rem = 16 → 0 < rem → stack.length = 25440 →
      (stack.drop (18896 + 512 * r.1)).take (32 * k) =
        (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dotPoly ePoly))).take (32 * k) →
      (∀ o l, o + l ≤ 25440 → (o + l ≤ 18896 + 512 * r.1 ∨ 18896 + 512 * r.1 + 32 * k ≤ o) →
        (stack.drop o).take l = (stack0.drop o).take l) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 223
        [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 32 * k + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 32 * k + 16)),
         .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (BitVec.ofNat 64 rem)] []
        [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hgt; omega
  | succ rem ih =>
    intro k stack hsum _ hLen hPref hOut
    have hkLt : k < 16 := by omega
    let bases : Nat → BitVec 64 := fun | 0 => ab 0 | _ => zetaPtr
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    refine BufReaches.step_blk_eq (b := 223) (blk := mlkemV5KyberKg_l1.blocks[223]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[223]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    let senv223 : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 (rem + 1))),
       .val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 (ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 (zetaPtr + 134#64)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16))),
       .val (.v128 (dup8x16 0x0d01#16)), .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))),
       .val (.v128 0#128), .val (.int .w64 (ab 0 + 18896#64)),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1)))),
       .ptr 0 (2384 + 512 * r.1 + 32 * k + 16),
       .ptr 0 (18896 + 512 * r.1 + 32 * k + 16),
       .val (.int .w64 (BitVec.ofNat 64 (r.1 + 1)))]
    rw [show [Val.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 32 * k + 16)),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 32 * k + 16)),
        Val.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
        Val.int .w64 (ab 0 + 18896#64), Val.v128 0#128,
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
        Val.v128 (dup8x16 0x0400#16), Val.v128 (dup8x16 0xf2ff#16), Val.v128 (dup8x16 0x0d01#16),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
        Val.int .w64 (zetaPtr + 134#64), Val.int .w64 62209#64, Val.int .w64 3329#64,
        Val.int .w64 (ab 0 + 21072#64), Val.int .w64 20553#64, Val.int .w64 1353#64, Val.int .w64 20159#64,
        Val.int .w64 (BitVec.ofNat 64 (rem + 1))].reverse = senv223.map (SymVal.eval bases) from rfl]
    let d0 := PolyVec128 dotPoly ⟨2 * k, by omega⟩
    let d1 := PolyVec128 dotPoly ⟨2 * k + 1, by omega⟩
    let e0 := PolyVec128 ePoly ⟨2 * k, by omega⟩
    let e1 := PolyVec128 ePoly ⟨2 * k + 1, by omega⟩
    have hdecD0 : Val.decodeLE .w128 ((stack.drop (18896 + 512 * r.1 + 32 * k)).take 16) = .v128 d0 := by
      rw [hOut (18896 + 512 * r.1 + 32 * k) 16 (by omega) (by right; omega)]
      simpa [show 16 * (2 * k) = 32 * k by omega] using poly32Bytes_decode_chunk hDot ⟨2 * k, by omega⟩
    have hdecD1 : Val.decodeLE .w128 ((stack.drop (18896 + 512 * r.1 + 32 * k + 16)).take 16) = .v128 d1 := by
      rw [hOut (18896 + 512 * r.1 + 32 * k + 16) 16 (by omega) (by right; omega)]
      simpa [show 18896 + 512 * r.1 + 16 * (2 * k + 1) = 18896 + 512 * r.1 + 32 * k + 16 by omega]
        using poly32Bytes_decode_chunk hDot ⟨2 * k + 1, by omega⟩
    have hdecE0 : Val.decodeLE .w128 ((stack.drop (2384 + 512 * r.1 + 32 * k)).take 16) = .v128 e0 := by
      rw [hOut (2384 + 512 * r.1 + 32 * k) 16 (by omega) (by left; omega)]
      simpa [show 16 * (2 * k) = 32 * k by omega] using poly32Bytes_decode_chunk hE ⟨2 * k, by omega⟩
    have hdecE1 : Val.decodeLE .w128 ((stack.drop (2384 + 512 * r.1 + 32 * k + 16)).take 16) = .v128 e1 := by
      rw [hOut (2384 + 512 * r.1 + 32 * k + 16) 16 (by omega) (by left; omega)]
      simpa [show 2384 + 512 * r.1 + 16 * (2 * k + 1) = 2384 + 512 * r.1 + 32 * k + 16 by omega]
        using poly32Bytes_decode_chunk hE ⟨2 * k + 1, by omega⟩
    -- Load d0, d1, e0, e1
    buf_step_to hSym hAll hLen 0 3 (.load .w128 0)
    refine bufFuncMReaches_load_stack_sym (off := 18896 + 512 * r.1 + 32 * k) (sv := .val (.v128 d0))
      (by change ((SymVal.ptr 0 _).eval bases).as64 = _; rw [symVal_eval_ptr]; rfl)
      hLen (by dsimp [MemW.bytes]; omega) hdecD0 ?_
    buf_step_to hSym hAll hLen 4 6 (.load .w128 0)
    refine bufFuncMReaches_load_stack_sym (off := 18896 + 512 * r.1 + 32 * k + 16) (sv := .val (.v128 d1))
      rfl hLen (by dsimp [MemW.bytes]; omega) hdecD1 ?_
    buf_step_to hSym hAll hLen 7 30 (.load .w128 0)
    refine bufFuncMReaches_load_stack_sym (off := 2384 + 512 * r.1 + 32 * k) (sv := .val (.v128 e0))
      (by change ((SymVal.ptr 0 _).eval bases).as64 = _; rw [symVal_eval_ptr]; rfl)
      hLen (by dsimp [MemW.bytes]; omega) hdecE0 ?_
    buf_step_to hSym hAll hLen 31 33 (.load .w128 0)
    refine bufFuncMReaches_load_stack_sym (off := 2384 + 512 * r.1 + 32 * k + 16) (sv := .val (.v128 e1))
      rfl hLen (by dsimp [MemW.bytes]; omega) hdecE1 ?_
    -- Store vecToStdAddBarrett d0 e0 and d1 e1
    buf_step_to hSym hAll hLen 34 48 (.store .w128 0 3)
    refine bufFuncMReaches_store_stack_sym (off := 18896 + 512 * r.1 + 32 * k)
      (v := .v128 (vecToStdAddBarrett d0 e0))
      (by change ((SymVal.ptr 0 _).eval bases).as64 = _; rw [symVal_eval_ptr]; rfl)
      rfl hLen (by dsimp [MemW.bytes]; omega) ?_
    generalize hS1 : writeSlice stack (18896 + 512 * r.1 + 32 * k) (Val.encodeLE .w128 (.v128 (vecToStdAddBarrett d0 e0))) = stack1
    have hS1Len : stack1.length = 25440 := by rw [← hS1]; exact writeSlice_enc_len_eq hLen (by dsimp [MemW.bytes]; omega)
    buf_step_to hSym hAll hS1Len 49 51 (.store .w128 0 4)
    refine bufFuncMReaches_store_stack_sym (off := 18896 + 512 * r.1 + 32 * k + 16)
      (v := .v128 (vecToStdAddBarrett d1 e1))
      rfl rfl hS1Len (by dsimp [MemW.bytes]; omega) ?_
    generalize hS2 : writeSlice stack1 (18896 + 512 * r.1 + 32 * k + 16) (Val.encodeLE .w128 (.v128 (vecToStdAddBarrett d1 e1))) = stack2
    have hS2Len : stack2.length = 25440 := by rw [← hS2]; exact writeSlice_enc_len_eq hS1Len (by dsimp [MemW.bytes]; omega)
    -- Tail ops 52..54 + condBr
    apply bufFuncMReaches_step_tail 52 hSym hAll rfl rfl hS2Len
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[223]'(by decide +kernel)).term =
        .condBr 0 223 [72, 1, 17, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 43]
                  224 [72, 69, 68, 67, 66, 65, 64, 62, 61, 60, 59, 58, 57, 56, 55, 54] from rfl]
    have hRemSub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    have hCond223 : (!(BitVec.ofNat 64 (rem + 1) - 1#64 == 0#64)) = decide (rem ≠ 0) := by
      rw [hRemSub]
      cases rem with
      | zero => decide
      | succ r' =>
        have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
        simp [hne]
    have htNext : 18896 + 512 * r.1 + 32 * k + 16 + 32 = 18896 + 512 * r.1 + 32 * (k + 1) + 16 := by omega
    have heNext : 2384 + 512 * r.1 + 32 * k + 16 + 32 = 2384 + 512 * r.1 + 32 * (k + 1) + 16 := by omega
    rw [evalPromotedTerm_condBr_sym (c := decide (rem ≠ 0))
      (tvals := [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 32 * (k + 1) + 16)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 32 * (k + 1) + 16)),
        .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
        .int .w64 (ab 0 + 18896#64), .v128 0#128,
        .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
        .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
        .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
        .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
        .int .w64 (BitVec.ofNat 64 rem)])
      (fvals := [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
        .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
        .int .w64 (ab 0 + 18896#64), .v128 0#128,
        .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
        .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
        .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
        .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64])
      (hc := by change (!(BitVec.ofNat 64 (rem + 1) - 1#64 == 0#64)) = _; exact hCond223)
      (ht := by
        change [_, Val.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 32 * k + 16 + 32)),
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 32 * k + 16 + 32)),
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Val.int .w64 (BitVec.ofNat 64 (rem + 1) - 1#64)] = _
        rw [htNext, heNext, hRemSub]; rfl)
      (hf := rfl)]
    refine BufFuncMReaches.ret ?_
    have hS2Out : ∀ o l, o + l ≤ 25440 → (o + l ≤ 18896 + 512 * r.1 ∨ 18896 + 512 * r.1 + 32 * (k + 1) ≤ o) →
        (stack2.drop o).take l = (stack0.drop o).take l := by
      intro o l hol hd
      rw [← hS2, readSlice_writeSlice_disj stack1 _ (18896 + 512 * r.1 + 32 * k + 16) o l
          (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega) (by omega)
          (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega)))]
      rw [← hS1, readSlice_writeSlice_disj stack _ (18896 + 512 * r.1 + 32 * k) o l
          (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega) (by omega)
          (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega)))]
      exact hOut o l hol (hd.elim Or.inl (fun h => Or.inr (by omega)))
    have hS2Pref : (stack2.drop (18896 + 512 * r.1)).take (32 * (k + 1)) =
        (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dotPoly ePoly))).take (32 * (k + 1)) := by
      have hEq1 : Val.encodeLE .w128 (.v128 (vecToStdAddBarrett d0 e0)) =
          readSlice (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dotPoly ePoly))) (16 * (2 * k)) 16 := by
        rw [vecToStdAddBarrett_eq dotPoly ePoly hDotSz ⟨2 * k, by omega⟩]
        exact (poly32Bytes_chunk16 _ ⟨2 * k, by omega⟩).symm
      have hP1 : (stack1.drop (18896 + 512 * r.1)).take (16 * (2 * k + 1)) =
          (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dotPoly ePoly))).take (16 * (2 * k + 1)) := by
        rw [← hS1, show 18896 + 512 * r.1 + 32 * k = 18896 + 512 * r.1 + 16 * (2 * k) by omega, hEq1]
        exact writeSlice_prefix_extend (by omega) (by rw [poly32Bytes_length]; omega)
          (by simpa [show 16 * (2 * k) = 32 * k by omega] using hPref)
      have hEq2 : Val.encodeLE .w128 (.v128 (vecToStdAddBarrett d1 e1)) =
          readSlice (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dotPoly ePoly))) (16 * (2 * k + 1)) 16 := by
        rw [vecToStdAddBarrett_eq dotPoly ePoly hDotSz ⟨2 * k + 1, by omega⟩]
        exact (poly32Bytes_chunk16 _ ⟨2 * k + 1, by omega⟩).symm
      rw [← hS2, show 18896 + 512 * r.1 + 32 * k + 16 = 18896 + 512 * r.1 + 16 * (2 * k + 1) by omega, hEq2]
      simpa [show 16 * (2 * k + 1 + 1) = 32 * (k + 1) by omega] using
        writeSlice_prefix_extend (baseOff := 18896 + 512 * r.1) (k := 2 * k + 1) (stride := 16)
          (by omega) (by rw [poly32Bytes_length]; omega) hP1
    cases rem with
    | zero =>
      dsimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h512 : (stack2.drop (18896 + 512 * r.1)).take 512 =
          poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dotPoly ePoly)) := by
        have hk16 : 32 * (k + 1) = 512 := by omega
        rw [hk16] at hS2Pref; rw [hS2Pref, List.take_of_length_le (by rw [poly32Bytes_length])]
      exact hCont stack2 hS2Len h512 (by simpa [show 32 * (k + 1) = 512 by omega] using hS2Out)
    | succ r' =>
      dsimp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, decide_true, ↓reduceIte]
      exact ih (k + 1) stack2 (by omega) (by omega) hS2Len hS2Pref hS2Out

private theorem chunk16Of_eq_of_pres {stack1 stack0 : List (BitVec 8)} {k : Nat}
    (h : (stack1.drop (16 * k)).take 16 = (stack0.drop (16 * k)).take 16) :
    chunk16Of stack1 k = chunk16Of stack0 k := by
  dsimp only [chunk16Of]; rw [h]

private theorem range_chunk_disjoint {o m lo hi j : Nat}
    (ho : o + 16 * m ≤ lo ∨ hi ≤ o) (hj : j < m) :
    o + 16 * j < lo ∨ hi ≤ o + 16 * j := by omega

private theorem mod16_mul16 (k : Nat) : (16 * k) % 16 = 0 := by omega
private theorem mod16_add_mul16 {a j : Nat} (ha : a % 16 = 0) : (a + 16 * j) % 16 = 0 := by omega
private theorem add_mul16_le {a j b : Nat} (h : a + 512 ≤ b) (hj : j < 32) : a + 16 * j + 16 * 1 ≤ b := by omega
private theorem add_mul16_le_left {a j d : Nat} (h : 16 * j + 16 ≤ d) : a + 16 * j + 16 * 1 ≤ a + d := by omega

local macro "solve_b213" rN:term:arg tOff:term:arg
    ab:ident zetaPtr:ident bases:ident hSym:ident hAll:ident hLen:ident hOpsSplit:ident hCont:ident stack:ident : tactic =>
  `(tactic| (
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at $hCont ⊢
    refine BufReaches.step_blk_eq (b := 213) (blk := mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)) rfl $hOpsSplit ?_
    let senv213 : List SymVal :=
      [.val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 ($ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 ($zetaPtr + 134#64)),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 ($tOff + 16))),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 (2384 + 512 * $rN + 16))),
       .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN))),
       .val (.v128 0#128), .ptr 0 18896,
       .val (.int .w64 (BitVec.ofNat 64 (2048 * $rN))), .val (.int .w64 (BitVec.ofNat 64 $rN))]
    change BufFuncMReaches _ (evalPromotedOps _ _ _ _ (senv213.map (SymVal.eval $bases)) _ _) _ _
    refine bufFuncMReaches_step_buf_chunk $hSym $hAll rfl rfl $hLen rfl rfl rfl rfl fun stackA hSALen hMA => ?_
    refine bufFuncMReaches_step_buf_chunk $hSym $hAll rfl rfl hSALen rfl rfl rfl rfl fun stackB hSBLen hMB => ?_
    refine bufFuncMReaches_step_buf_chunk $hSym $hAll rfl rfl hSBLen rfl rfl rfl rfl fun stackC hSCLen hMC => ?_
    refine bufFuncMReaches_step_buf_chunk $hSym $hAll rfl rfl hSCLen rfl rfl rfl rfl fun stack1 hS1Len hMD => ?_
    dsimp only [evalPromotedOps]
    rw [show (mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).term =
        .br 214 [66, 70, 74, 68, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 64, 62] from rfl]
    rw [evalPromotedTerm_br_sym (vals := _) (hvals := by
      change [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        Val.int .w64 (0#64 ||| ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN)))] = _
      rw [BitVec.zero_or])]
    refine BufFuncMReaches.ret ?_
    have hPA : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff ∨ $tOff + 128 ≤ o) →
        (stackA.drop o).take (16 * m) = (($stack).drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned $hLen rfl rfl hMA o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff) (hi := $tOff + 128) rfl (range_chunk_disjoint ho hj)
    have hPB : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff + 128 ∨ $tOff + 256 ≤ o) →
        (stackB.drop o).take (16 * m) = (stackA.drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned hSALen rfl rfl hMB o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff + 128) (hi := $tOff + 256) rfl (range_chunk_disjoint ho hj)
    have hPC : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff + 256 ∨ $tOff + 384 ≤ o) →
        (stackC.drop o).take (16 * m) = (stackB.drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned hSBLen rfl rfl hMC o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff + 256) (hi := $tOff + 384) rfl (range_chunk_disjoint ho hj)
    have hPD : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff + 384 ∨ $tOff + 512 ≤ o) →
        (stack1.drop o).take (16 * m) = (stackC.drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned hSCLen rfl rfl hMD o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff + 384) (hi := $tOff + 512) rfl (range_chunk_disjoint ho hj)
    have hZeroPoly : (stack1.drop $tOff).take 512 = poly32Bytes (PolyVec128 (Array.replicate 256 0#16)) := by
      refine poly32Bytes_eq_of_chunks (by rw [hS1Len]; decide) fun j => ?_
      rw [polyVec128_zero]
      rcases j with ⟨jv, hjv⟩
      dsimp only
      by_cases h24 : 24 ≤ jv
      · interval_cases jv <;> exact symBuf_matches_cache16 hMD rfl
      · rw [hPD ($tOff + 16 * jv) 1 (mod16_add_mul16 (by decide)) (add_mul16_le (by decide) hjv) (Or.inl (add_mul16_le_left (by clear * - h24; omega)))]
        by_cases h16 : 16 ≤ jv
        · interval_cases jv <;> exact symBuf_matches_cache16 hMC rfl
        · rw [hPC ($tOff + 16 * jv) 1 (mod16_add_mul16 (by decide)) (add_mul16_le (by decide) hjv) (Or.inl (add_mul16_le_left (by clear * - h16; omega)))]
          by_cases h8 : 8 ≤ jv
          · interval_cases jv <;> exact symBuf_matches_cache16 hMB rfl
          · rw [hPB ($tOff + 16 * jv) 1 (mod16_add_mul16 (by decide)) (add_mul16_le (by decide) hjv) (Or.inl (add_mul16_le_left (by clear * - h8; omega)))]
            interval_cases jv <;> exact symBuf_matches_cache16 hMA rfl
    clear hMA hMB hMC hMD
    have hPres : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff ∨ $tOff + 512 ≤ o) →
        (stack1.drop o).take (16 * m) = (($stack).drop o).take (16 * m) := fun o m hm hb ho =>
      (hPD o m hm hb (by omega)).trans ((hPC o m hm hb (by omega)).trans
        ((hPB o m hm hb (by omega)).trans (hPA o m hm hb (by omega))))
    exact $hCont stack1 hS1Len hZeroPoly hPres))

private theorem mlkemV5_b220_ops_split :
    (promoteBlock Mem2RegPlan.empty 220 (mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel))).ops =
      ((mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)).ops.take 81).map PromotedOp.orig ++
      ((((mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)).ops.drop 81).take 54).map PromotedOp.orig ++
      (((mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)).ops.drop 135).map PromotedOp.orig ++ [])) := by
  have hs : (mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)).ops =
      (mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)).ops.take 81 ++
      (((mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)).ops.drop 81).take 54 ++
       (mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)).ops.drop 135) := by
    rw [show (135 : Nat) = 81 + 54 from rfl, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [promoteBlock_ops_empty Mem2RegPlan.empty 220 _ rfl rfl, List.append_nil, ← List.map_append, ← List.map_append, ← hs]

private theorem mlkemV5_b221_ops_split :
    (promoteBlock Mem2RegPlan.empty 221 (mlkemV5KyberKg_l1.blocks[221]'(by decide +kernel))).ops =
      ((mlkemV5KyberKg_l1.blocks[221]'(by decide +kernel)).ops.take 69).map PromotedOp.orig ++
      (((mlkemV5KyberKg_l1.blocks[221]'(by decide +kernel)).ops.drop 69).map PromotedOp.orig ++ []) := by
  rw [promoteBlock_ops_empty Mem2RegPlan.empty 221 _ rfl rfl, List.append_nil, ← List.map_append, List.take_append_drop]

private theorem b221_cond_eq (c : Fin 4) :
    (!(BitVec.ofNat 64 (512 * (c.1 + 1)) - 2048#64 == 0#64)) = decide (c.1 + 1 < 4) := by
  fin_cases c <;> decide

private theorem eq_of_chunk16_eq {stack : List (BitVec 8)} {k1 k2 : Nat} {v : BitVec 128}
    (h : chunk16Of stack k2 = v) (hk : k1 = k2) : chunk16Of stack k1 = v := hk ▸ h

private theorem encode_simdAdd8h_eq_or_comm {a b c d : BitVec 128}
    (h : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    Val.encodeLE .w128 (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h a b)) =
    Val.encodeLE .w128 (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h c d)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [simdAdd8h_comm]

private def b221Vals (ab : AllocaId → BitVec 64) (zetaPtr : BitVec 64) (rN : Nat) (c : Fin 4)
    (acc prod : Poly16) : List Val :=
  [.int .w64 (BitVec.ofNat 64 (rN + 1)),
   .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
   .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN)),
   .int .w64 (BitVec.ofNat 64 (2048 * (rN + 1))),
   .int .w64 (ab 0 + 18896#64), .v128 0#128,
   .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN)),
   .v128 (dup8x16 0x0400#16),
   .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (PolyVec128 prod ⟨18, by decide⟩) (PolyVec128 acc ⟨18, by decide⟩)),
   .v128 (PolyVec128 acc ⟨28, by decide⟩),
   .v128 (PolyVec128 prod ⟨29, by decide⟩),
   .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
   .v128 (PolyVec128 prod ⟨19, by decide⟩),
   .v128 (PolyVec128 prod ⟨28, by decide⟩),
   .bool (BitVec.ofNat 64 (512 * (c.1 + 1)) - 2048#64 == 0#64),
   .v128 (PolyVec128 acc ⟨19, by decide⟩),
   .v128 (PolyVec128 acc ⟨29, by decide⟩),
   .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * rN + 16)),
   .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN + 16)),
   .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
   .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
   .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * (c.1 + 1))),
   .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN + 512 * (c.1 + 1)))]

local macro "solve_b220_only" rN:term:arg tOff:term:arg bCh:term:arg
    symAddr:ident ab:ident zetaPtr:ident c:ident stack:ident acc:ident prod:ident : tactic =>
  `(tactic| (
    intro hLen hAcc hProd hCont
    let bases : Nat → BitVec 64 := fun | 0 => $ab 0 | _ => $zetaPtr
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 ($symAddr s) := by intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 ($ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    have hNextS : $ab 0 + BitVec.ofNat 64 (8656 + 512 * ($c).1) + 512#64 =
        $ab 0 + BitVec.ofNat 64 (8656 + 512 * (($c).1 + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8656 + 512 * ($c).1 + 512 = 8656 + 512 * (($c).1 + 1) by simp [Nat.mul_add, Nat.add_assoc]]
    have hNextA : $ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN + 512 * ($c).1) + 512#64 =
        $ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN + 512 * (($c).1 + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 10704 + 2048 * $rN + 512 * ($c).1 + 512 = 10704 + 2048 * $rN + 512 * (($c).1 + 1) by simp [Nat.mul_add, Nat.add_assoc]]
    have hProdCh : ∀ j : Fin 32, chunk16Of $stack (1317 + j.1) = PolyVec128 $prod j :=
      chunk16Of_poly (baseChunk := 1317) hProd
    have hAccCh : ∀ j : Fin 32, chunk16Of $stack ($bCh + j.1) = PolyVec128 $acc j :=
      chunk16Of_poly (baseChunk := $bCh) hAcc
    refine BufReaches.step_blk_eq (b := 220) (blk := mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)) rfl mlkemV5_b220_ops_split ?_
    let senv220 : List SymVal :=
      [.val (.int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN + 512 * ($c).1))),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 (8656 + 512 * ($c).1))),
       .val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 ($ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 ($zetaPtr + 134#64)),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 ($tOff + 16))),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 (2384 + 512 * $rN + 16))),
       .val (.v128 (dup8x16 0x0d01#16)), .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN))),
       .val (.v128 0#128), .val (.int .w64 ($ab 0 + 18896#64)),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * ($rN + 1)))),
       .ptr 0 $tOff,
       .val (.int .w64 (BitVec.ofNat 64 (512 * (($c).1 + 1)))),
       .val (.int .w64 (BitVec.ofNat 64 ($rN + 1)))]
    change BufFuncMReaches _ (evalPromotedOps _ _ _ _ (senv220.map (SymVal.eval bases)) _ _) _ _
    refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hLen rfl rfl rfl rfl fun stackA hSALen hMA => ?_
    refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hSALen rfl rfl rfl rfl fun stackB hSBLen hMB => ?_
    refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hSBLen rfl rfl rfl rfl fun stackC hSCLen hMC => ?_
    dsimp only [evalPromotedOps]
    have hPA : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff ∨ $tOff + 96 ≤ o) →
        (stackA.drop o).take (16 * m) = (($stack).drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned hLen rfl rfl hMA o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff) (hi := $tOff + 96) rfl (range_chunk_disjoint ho hj)
    have hPB : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff + 96 ∨ $tOff + 192 ≤ o) →
        (stackB.drop o).take (16 * m) = (stackA.drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned hSALen rfl rfl hMB o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff + 96) (hi := $tOff + 192) rfl (range_chunk_disjoint ho hj)
    have hPC : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff + 192 ∨ $tOff + 288 ≤ o) →
        (stackC.drop o).take (16 * m) = (stackB.drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned hSBLen rfl rfl hMC o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff + 192) (hi := $tOff + 288) rfl (range_chunk_disjoint ho hj)
    rcases symBuf_matches_cache16Holds hMC rfl with ⟨hC5, hC4, hC3, hC2, hC1, hC0, _⟩
    rcases symBuf_matches_cache16Holds hMB rfl with ⟨hB5, hB4, hB3, hB2, hB1, hB0, _⟩
    rcases symBuf_matches_cache16Holds hMA rfl with ⟨hA5, hA4, hA3, hA2, hA1, hA0, _⟩
    clear hMA hMB hMC
    have hChA : ∀ k, (16 * k + 16 ≤ $tOff ∨ $tOff + 96 ≤ 16 * k) → 16 * k + 16 ≤ 25440 → chunk16Of stackA k = chunk16Of $stack k :=
      fun k ho hb => chunk16Of_eq_of_pres (hPA (16 * k) 1 (mod16_mul16 k) hb ho)
    have hChB : ∀ k, (16 * k + 16 ≤ $tOff ∨ $tOff + 192 ≤ 16 * k) → 16 * k + 16 ≤ 25440 → chunk16Of stackB k = chunk16Of $stack k :=
      fun k ho hb => (chunk16Of_eq_of_pres (hPB (16 * k) 1 (mod16_mul16 k) hb (by omega))).trans (hChA k (by omega) hb)
    rw [show (mlkemV5KyberKg_l1.blocks[220]'(by decide +kernel)).term =
        .br 221 [192, 191, 190, 189, 188, 187, 186, 185, 0, 104, 135, 184, 183, 5, 137, 163, 7, 101,
                 182, 181, 180, 179, 178, 177, 176, 175, 174, 149, 155] from rfl]
    rw [evalPromotedTerm_br_sym (vals := b221Vals $ab $zetaPtr $rN $c $acc $prod) (hvals := by
      dsimp only [b221Vals]
      change [_, _, _, _, _, _, _, _,
        Val.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (chunk16Of stackB (1317 + 18)) (chunk16Of stackB ($bCh + 18))),
        Val.v128 (chunk16Of $stack ($bCh + 28)),
        Val.v128 (chunk16Of $stack (1317 + 29)),
        _, _,
        Val.v128 (chunk16Of stackB (1317 + 19)),
        Val.v128 (chunk16Of $stack (1317 + 28)),
        _,
        Val.v128 (chunk16Of stackB ($bCh + 19)),
        Val.v128 (chunk16Of $stack ($bCh + 29)),
        _, _, _, _, _, _, _, _, _,
        Val.int .w64 ($ab 0 + BitVec.ofNat 64 (8656 + 512 * ($c).1) + 512#64),
        Val.int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN + 512 * ($c).1) + 512#64)] = _
      rw [hChB (1317 + 18) (Or.inr (by decide)) (by decide),
          hChB ($bCh + 18) (Or.inr (by decide)) (by decide),
          hChB (1317 + 19) (Or.inr (by decide)) (by decide),
          hChB ($bCh + 19) (Or.inr (by decide)) (by decide),
          hProdCh ⟨18, by decide⟩, hAccCh ⟨18, by decide⟩,
          hProdCh ⟨19, by decide⟩, hAccCh ⟨19, by decide⟩,
          hProdCh ⟨28, by decide⟩, hAccCh ⟨28, by decide⟩,
          hProdCh ⟨29, by decide⟩, hAccCh ⟨29, by decide⟩,
          hNextS, hNextA]; try rfl)]
    refine BufFuncMReaches.ret ?_
    have hLowC : ∀ j : Fin 32, j.1 < 18 →
        (stackC.drop ($tOff + 16 * j.1)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 $acc $prod) j)) := by
      intro j hjLt
      rw [polyVec128_polyAdd16, ← hProdCh j, ← hAccCh j]
      rcases j with ⟨jv, hjv⟩
      dsimp only at hjLt ⊢
      by_cases h12 : 12 ≤ jv
      · interval_cases jv <;>
        · (first | refine hC0.trans ?_ | refine hC1.trans ?_ | refine hC2.trans ?_ | refine hC3.trans ?_
                 | refine hC4.trans ?_ | refine hC5.trans ?_)
          repeat (first
            | rw [hChB _ (Or.inr (by decide)) (by decide)]
            | rw [hChA _ (Or.inr (by decide)) (by decide)])
          first
          | exact encode_simdAdd8h_eq_or_comm (Or.inr ⟨congrArg _ (by decide), congrArg _ (by decide)⟩)
          | exact encode_simdAdd8h_eq_or_comm (Or.inl ⟨congrArg _ (by decide), congrArg _ (by decide)⟩)
      · rw [hPC ($tOff + 16 * jv) 1 (mod16_add_mul16 (by decide)) (add_mul16_le (by decide) hjv) (Or.inl (add_mul16_le_left (by omega)))]
        by_cases h6 : 6 ≤ jv
        · interval_cases jv <;>
          · (first | refine hB0.trans ?_ | refine hB1.trans ?_ | refine hB2.trans ?_ | refine hB3.trans ?_
                   | refine hB4.trans ?_ | refine hB5.trans ?_)
            repeat (rw [hChA _ (Or.inr (by decide)) (by decide)])
            first
            | exact encode_simdAdd8h_eq_or_comm (Or.inr ⟨congrArg _ (by decide), congrArg _ (by decide)⟩)
            | exact encode_simdAdd8h_eq_or_comm (Or.inl ⟨congrArg _ (by decide), congrArg _ (by decide)⟩)
        · rw [hPB ($tOff + 16 * jv) 1 (mod16_add_mul16 (by decide)) (add_mul16_le (by decide) hjv) (Or.inl (add_mul16_le_left (by omega)))]
          interval_cases jv <;>
          · (first | refine hA0.trans ?_ | refine hA1.trans ?_ | refine hA2.trans ?_ | refine hA3.trans ?_
                   | refine hA4.trans ?_ | refine hA5.trans ?_)
            first
            | exact encode_simdAdd8h_eq_or_comm (Or.inr ⟨congrArg _ (by decide), congrArg _ (by decide)⟩)
            | exact encode_simdAdd8h_eq_or_comm (Or.inl ⟨congrArg _ (by decide), congrArg _ (by decide)⟩)
    have hPresC : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff ∨ $tOff + 288 ≤ o) →
        (stackC.drop o).take (16 * m) = (($stack).drop o).take (16 * m) := fun o m hm hb ho =>
      (hPC o m hm hb (by omega)).trans ((hPB o m hm hb (by omega)).trans (hPA o m hm hb (by omega)))
    exact hCont stackC hSCLen hLowC hPresC))

local macro "solve_b221_only" rN:term:arg tOff:term:arg bCh:term:arg
    symAddr:ident ab:ident zetaPtr:ident c:ident stackC:ident acc:ident prod:ident : tactic =>
  `(tactic| (
    intro hLenC hAccC hProdC hLowC hCont
    let bases : Nat → BitVec 64 := fun | 0 => $ab 0 | _ => $zetaPtr
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 ($symAddr s) := by intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 ($ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    refine BufReaches.step_blk_eq (b := 221) (blk := mlkemV5KyberKg_l1.blocks[221]'(by decide +kernel)) rfl mlkemV5_b221_ops_split ?_
    let senv221 : List SymVal :=
      [.val (.int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN + 512 * (($c).1 + 1)))),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 (8656 + 512 * (($c).1 + 1)))),
       .val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 ($ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 ($zetaPtr + 134#64)),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 ($tOff + 16))),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 (2384 + 512 * $rN + 16))),
       .val (.v128 (PolyVec128 $acc ⟨29, by decide⟩)),
       .val (.v128 (PolyVec128 $acc ⟨19, by decide⟩)),
       .val (.bool (BitVec.ofNat 64 (512 * (($c).1 + 1)) - 2048#64 == 0#64)),
       .val (.v128 (PolyVec128 $prod ⟨28, by decide⟩)),
       .val (.v128 (PolyVec128 $prod ⟨19, by decide⟩)),
       .val (.v128 (dup8x16 0x0d01#16)), .val (.v128 (dup8x16 0xf2ff#16)),
       .val (.v128 (PolyVec128 $prod ⟨29, by decide⟩)),
       .val (.v128 (PolyVec128 $acc ⟨28, by decide⟩)),
       .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (PolyVec128 $prod ⟨18, by decide⟩) (PolyVec128 $acc ⟨18, by decide⟩))),
       .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN))),
       .val (.v128 0#128), .val (.int .w64 ($ab 0 + 18896#64)),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * ($rN + 1)))),
       .ptr 0 $tOff,
       .val (.int .w64 (BitVec.ofNat 64 (512 * (($c).1 + 1)))),
       .val (.int .w64 (BitVec.ofNat 64 ($rN + 1)))]
    change BufFuncMReaches _ (evalPromotedOps _ _ _ _ (senv221.map (SymVal.eval bases)) _ _) _ _
    refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hLenC rfl rfl rfl rfl fun stackD hSDLen hMD => ?_
    refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hSDLen rfl rfl rfl rfl fun stack1 hS1Len hME => ?_
    dsimp only [evalPromotedOps]
    rw [show (mlkemV5KyberKg_l1.blocks[221]'(by decide +kernel)).term =
        .condBr 0 214 [120, 119, 118, 117, 116, 115, 114, 113, 109, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92]
                  222 [120, 117, 116, 115, 114, 113, 109, 108, 102, 101, 100, 99, 98, 97, 96, 95, 94] from rfl]
    rw [evalPromotedTerm_condBr_sym (c := decide (($c).1 + 1 < 4))
      (tvals := [.int .w64 (BitVec.ofNat 64 ($rN + 1)), .int .w64 (BitVec.ofNat 64 (512 * (($c).1 + 1))),
        .int .w64 ($ab 0 + BitVec.ofNat 64 $tOff), .int .w64 (BitVec.ofNat 64 (2048 * ($rN + 1))),
        .int .w64 ($ab 0 + 18896#64), .v128 0#128, .int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN)),
        .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
        .int .w64 ($ab 0 + BitVec.ofNat 64 (2384 + 512 * $rN + 16)),
        .int .w64 ($ab 0 + BitVec.ofNat 64 ($tOff + 16)),
        .int .w64 ($zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 ($ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
        .int .w64 ($ab 0 + BitVec.ofNat 64 (8656 + 512 * (($c).1 + 1))),
        .int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN + 512 * (($c).1 + 1)))])
      (fvals := [.int .w64 (BitVec.ofNat 64 ($rN + 1)), .int .w64 (BitVec.ofNat 64 (2048 * ($rN + 1))),
        .int .w64 ($ab 0 + 18896#64), .v128 0#128, .int .w64 ($ab 0 + BitVec.ofNat 64 (10704 + 2048 * $rN)),
        .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
        .int .w64 ($ab 0 + BitVec.ofNat 64 (2384 + 512 * $rN + 16)),
        .int .w64 ($ab 0 + BitVec.ofNat 64 ($tOff + 16)),
        .int .w64 ($zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 ($ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64])
      (hc := by change (!(BitVec.ofNat 64 (512 * (($c).1 + 1)) - 2048#64 == 0#64)) = _; exact b221_cond_eq $c)
      (ht := rfl) (hf := rfl)]
    refine BufFuncMReaches.ret ?_
    have hPD : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff + 288 ∨ $tOff + 400 ≤ o) →
        (stackD.drop o).take (16 * m) = (($stackC).drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned hLenC rfl rfl hMD o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff + 288) (hi := $tOff + 400) rfl (range_chunk_disjoint ho hj)
    have hPE : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff + 400 ∨ $tOff + 512 ≤ o) →
        (stack1.drop o).take (16 * m) = (stackD.drop o).take (16 * m) := fun o m hm hb ho =>
      symBuf_preserves_aligned hSDLen rfl rfl hME o m hm hb fun j hj =>
        lookupNat_none_of_range (lo := $tOff + 400) (hi := $tOff + 512) rfl (range_chunk_disjoint ho hj)
    rcases symBuf_matches_cache16Holds hME rfl with ⟨hE6, hE5, hE4, hE3, hE2, hE1, hE0, _⟩
    rcases symBuf_matches_cache16Holds hMD rfl with ⟨hD6, hD5, hD4, hD3, hD2, hD1, hD0, _⟩
    clear hMD hME
    have hChD : ∀ k, (16 * k + 16 ≤ $tOff + 288 ∨ $tOff + 400 ≤ 16 * k) → 16 * k + 16 ≤ 25440 → chunk16Of stackD k = chunk16Of $stackC k :=
      fun k ho hb => chunk16Of_eq_of_pres (hPD (16 * k) 1 (mod16_mul16 k) hb ho)
    have hSumPoly : (stack1.drop $tOff).take 512 = poly32Bytes (PolyVec128 (polyAdd16 $acc $prod)) := by
      refine poly32Bytes_eq_of_chunks (by rw [hS1Len]; decide) fun j => ?_
      rcases j with ⟨jv, hjv⟩
      by_cases h18 : 18 ≤ jv
      · rw [polyVec128_polyAdd16]
        have hPjv : chunk16Of $stackC (1317 + jv) = PolyVec128 $prod ⟨jv, hjv⟩ := hProdC ⟨jv, hjv⟩
        have hAjv : chunk16Of $stackC ($bCh + jv) = PolyVec128 $acc ⟨jv, hjv⟩ := hAccC ⟨jv, hjv⟩ h18
        dsimp only at hPjv hAjv ⊢
        by_cases h25 : 25 ≤ jv
        · interval_cases jv <;>
          · (first | refine hE0.trans ?_ | refine hE1.trans ?_ | refine hE2.trans ?_ | refine hE3.trans ?_
                   | refine hE4.trans ?_ | refine hE5.trans ?_ | refine hE6.trans ?_)
            repeat (rw [hChD _ (Or.inr (by decide)) (by decide)])
            first
            | exact encode_simdAdd8h_eq_or_comm (Or.inr
                ⟨by first | with_reducible rfl | exact eq_of_chunk16_eq hPjv (by decide),
                 by first | with_reducible rfl | exact eq_of_chunk16_eq hAjv (by decide)⟩)
            | exact encode_simdAdd8h_eq_or_comm (Or.inl
                ⟨by first | with_reducible rfl | exact eq_of_chunk16_eq hAjv (by decide),
                 by first | with_reducible rfl | exact eq_of_chunk16_eq hPjv (by decide)⟩)
        · rw [hPE ($tOff + 16 * jv) 1 (mod16_add_mul16 (by decide)) (add_mul16_le (by decide) hjv) (Or.inl (add_mul16_le_left (by omega)))]
          interval_cases jv <;>
          · (first | refine hD0.trans ?_ | refine hD1.trans ?_ | refine hD2.trans ?_ | refine hD3.trans ?_
                   | refine hD4.trans ?_ | refine hD5.trans ?_ | refine hD6.trans ?_)
            first
            | exact encode_simdAdd8h_eq_or_comm (Or.inr
                ⟨by first | with_reducible rfl | exact eq_of_chunk16_eq hPjv (by decide),
                 by first | with_reducible rfl | exact eq_of_chunk16_eq hAjv (by decide)⟩)
            | exact encode_simdAdd8h_eq_or_comm (Or.inl
                ⟨by first | with_reducible rfl | exact eq_of_chunk16_eq hAjv (by decide),
                 by first | with_reducible rfl | exact eq_of_chunk16_eq hPjv (by decide)⟩)
      · rw [hPE ($tOff + 16 * jv) 1 (mod16_add_mul16 (by decide)) (add_mul16_le (by decide) hjv) (Or.inl (add_mul16_le_left (by omega))),
            hPD ($tOff + 16 * jv) 1 (mod16_add_mul16 (by decide)) (add_mul16_le (by decide) hjv) (Or.inl (add_mul16_le_left (by omega)))]
        exact hLowC ⟨jv, hjv⟩ (by dsimp only; omega)
    have hPresD : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ $tOff + 288 ∨ $tOff + 512 ≤ o) →
        (stack1.drop o).take (16 * m) = (($stackC).drop o).take (16 * m) := fun o m hm hb ho =>
      (hPE o m hm hb (by omega)).trans (hPD o m hm hb (by omega))
    have hC := hCont stack1 hS1Len hSumPoly hPresD
    by_cases hc : ($c).1 + 1 < 4
    · simp only [hc, decide_true, ↓reduceIte] at hC ⊢; exact hC
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hC ⊢; exact hC))

set_option maxRecDepth 4096 in
private theorem bufReaches_b213_zero
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (r : Fin 4) {stack : List (BitVec 8)} (hLen : stack.length = 25440)
    (hCont : ∀ stack1 : List (BitVec 8), stack1.length = 25440 →
      (stack1.drop (18896 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 (Array.replicate 256 0#16)) →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
        (o + 16 * m ≤ 18896 + 512 * r.1 ∨ 18896 + 512 * r.1 + 512 ≤ o) →
        (stack1.drop o).take (16 * m) = (stack.drop o).take (16 * m)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
        [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 0#64,
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)),
         .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (ab 0 + 8656#64),
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))] []
        [.init (ab 0) .full stack1, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 213
      [.int .w64 (BitVec.ofNat 64 r.1), .int .w64 (BitVec.ofNat 64 (2048 * r.1)),
       .int .w64 (ab 0 + 18896#64), .v128 0#128,
       .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
       .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
       .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
       .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
       .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
      [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | _ => zetaPtr
  let symMap : SymId → Option SymVal := fun _ => none
  let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; simp [symMap] at h
  have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
  have hOpsSplit : (promoteBlock Mem2RegPlan.empty 213 (mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel))).ops =
      ((mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops.take 37).map PromotedOp.orig ++
      ((((mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops.drop 37).take 24).map PromotedOp.orig ++
      ((((mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops.drop 61).take 24).map PromotedOp.orig ++
      (((mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops.drop 85).map PromotedOp.orig ++ []))) := by
    have hs : (mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops =
        (mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops.take 37 ++
        (((mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops.drop 37).take 24 ++
        (((mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops.drop 61).take 24 ++
         (mlkemV5KyberKg_l1.blocks[213]'(by decide +kernel)).ops.drop 85)) := rfl
    rw [List.append_nil, ← List.map_append, ← List.map_append, ← List.map_append, ← hs]; rfl
  fin_cases r
  · solve_b213 0 18896 ab zetaPtr bases hSym hAll hLen hOpsSplit hCont stack
  · solve_b213 1 19408 ab zetaPtr bases hSym hAll hLen hOpsSplit hCont stack
  · solve_b213 2 19920 ab zetaPtr bases hSym hAll hLen hOpsSplit hCont stack
  · solve_b213 3 20432 ab zetaPtr bases hSym hAll hLen hOpsSplit hCont stack

private theorem bufReaches_b214_zero
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    {r c : Fin 4} {stack : List (BitVec 8)} (hLen : stack.length = 25440)
    (hCont : ∀ stack1 : List (BitVec 8), stack1.length = 25440 →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ 21072 ∨ 21584 ≤ o) →
        (stack1.drop o).take (16 * m) = (stack.drop o).take (16 * m)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 215
        [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
         .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)),
         .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1)),
         .int .w64 0#64, .int .w64 (zetaPtr + 134#64)] []
        [.init (ab 0) .full stack1, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
      [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
       .int .w64 (BitVec.ofNat 64 (512 * c.1)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)),
       .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
       .int .w64 (ab 0 + 18896#64), .v128 0#128,
       .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
       .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
       .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
       .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
       .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
       .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))] []
      [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | _ => zetaPtr
  let symMap : SymId → Option SymVal := fun _ => none
  let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
  have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; simp [symMap] at h
  have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
  have hOpsSplit : (promoteBlock Mem2RegPlan.empty 214 (mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel))).ops =
      ((mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops.take 23).map PromotedOp.orig ++
      ((((mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops.drop 23).take 16).map PromotedOp.orig ++
      ((((mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops.drop 39).take 16).map PromotedOp.orig ++
      (((mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops.drop 55).map PromotedOp.orig ++ []))) := by
    have hs : (mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops =
        (mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops.take 23 ++
        (((mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops.drop 23).take 16 ++
        (((mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops.drop 39).take 16 ++
         (mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).ops.drop 55)) := rfl
    rw [List.append_nil, ← List.map_append, ← List.map_append, ← List.map_append, ← hs]; rfl
  refine BufReaches.step_blk_eq (b := 214) (blk := mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)) rfl hOpsSplit ?_
  let senv214 : List SymVal :=
    [.val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))),
     .val (.int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1))),
     .val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
     .val (.int .w64 (ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
     .val (.int .w64 (zetaPtr + 134#64)),
     .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16))),
     .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16))),
     .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 0x0400#16)),
     .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))),
     .val (.v128 0#128), .val (.int .w64 (ab 0 + 18896#64)),
     .val (.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1)))),
     .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1))),
     .val (.int .w64 (BitVec.ofNat 64 (512 * c.1))),
     .val (.int .w64 (BitVec.ofNat 64 (r.1 + 1)))]
  change BufFuncMReaches _ (evalPromotedOps _ _ _ _ (senv214.map (SymVal.eval bases)) _ _) _ _
  refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hLen rfl rfl rfl rfl fun stackA hSALen hMA => ?_
  refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hSALen rfl rfl rfl rfl fun stackB hSBLen hMB => ?_
  refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hSBLen rfl rfl rfl rfl fun stackC hSCLen hMC => ?_
  refine bufFuncMReaches_step_buf_chunk hSym hAll rfl rfl hSCLen rfl rfl rfl rfl fun stack1 hS1Len hMD => ?_
  dsimp only [evalPromotedOps]
  rw [show (mlkemV5KyberKg_l1.blocks[214]'(by decide +kernel)).term =
      .br 215 [58, 34, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36, 32] from rfl]
  have h512 : BitVec.ofNat 64 (512 * c.1) + 512#64 = BitVec.ofNat 64 (512 * (c.1 + 1)) := by
    rw [← BitVec.ofNat_add, show 512 * c.1 + 512 = 512 * (c.1 + 1) by simp [Nat.mul_add]]
  rw [evalPromotedTerm_br_sym (vals := _) (hvals := by
    change [_, Val.int .w64 (BitVec.ofNat 64 (512 * c.1) + 512#64), _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      Val.int .w64 (0#64 ||| 0#64), Val.int .w64 (0#64 ||| (zetaPtr + 134#64))] = _
    rw [h512, BitVec.zero_or, BitVec.zero_or])]
  refine BufFuncMReaches.ret ?_
  have hPres : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 → (o + 16 * m ≤ 21072 ∨ 21584 ≤ o) →
      (stack1.drop o).take (16 * m) = (stack.drop o).take (16 * m) := by
    intro o m hm hb ho
    have h4 := symBuf_preserves_aligned hSCLen rfl rfl hMD o m hm hb fun j hj => lookupNat_none_of_range (lo := 21072) (hi := 21584) rfl (by omega)
    have h3 := symBuf_preserves_aligned hSBLen rfl rfl hMC o m hm hb fun j hj => lookupNat_none_of_range (lo := 21072) (hi := 21584) rfl (by omega)
    have h2 := symBuf_preserves_aligned hSALen rfl rfl hMB o m hm hb fun j hj => lookupNat_none_of_range (lo := 21072) (hi := 21584) rfl (by omega)
    have h1 := symBuf_preserves_aligned hLen rfl rfl hMA o m hm hb fun j hj => lookupNat_none_of_range (lo := 21072) (hi := 21584) rfl (by omega)
    exact h4.trans (h3.trans (h2.trans h1))
  clear hMA hMB hMC hMD
  exact hCont stack1 hS1Len hPres

private abbrev B220OnlyStmt
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls zetaPtr : BitVec 64)
    (dqZeta : Dfrac) (Stop : StepOutcome → BufMem → Prop)
    (rN : Nat) (c : Fin 4) (acc prod : Poly16) (stack : List (BitVec 8)) : Prop :=
  stack.length = 25440 →
  (stack.drop (18896 + 512 * rN)).take 512 = poly32Bytes (PolyVec128 acc) →
  (stack.drop 21072).take 512 = poly32Bytes (PolyVec128 prod) →
  (∀ stackC : List (BitVec 8), stackC.length = 25440 →
    (∀ j : Fin 32, j.1 < 18 →
      (stackC.drop (18896 + 512 * rN + 16 * j.1)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 acc prod) j))) →
    (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
      (o + 16 * m ≤ 18896 + 512 * rN ∨ 18896 + 512 * rN + 288 ≤ o) →
      (stackC.drop o).take (16 * m) = (stack.drop o).take (16 * m)) →
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 221
      (b221Vals ab zetaPtr rN c acc prod) []
      [.init (ab 0) .full stackC, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) →
  BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 220
    [.int .w64 (BitVec.ofNat 64 (rN + 1)),
     .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
     .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN)),
     .int .w64 (BitVec.ofNat 64 (2048 * (rN + 1))),
     .int .w64 (ab 0 + 18896#64), .v128 0#128,
     .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN)),
     .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
     .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * rN + 16)),
     .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN + 16)),
     .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
     .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
     .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
     .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN + 512 * c.1))] []
    [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem

private abbrev B221OnlyStmt
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls zetaPtr : BitVec 64)
    (dqZeta : Dfrac) (Stop : StepOutcome → BufMem → Prop)
    (rN : Nat) (c : Fin 4) (acc prod : Poly16) (stackC : List (BitVec 8)) : Prop :=
  stackC.length = 25440 →
  (∀ j : Fin 32, 18 ≤ j.1 → chunk16Of stackC (1181 + 32 * rN + j.1) = PolyVec128 acc j) →
  (∀ j : Fin 32, chunk16Of stackC (1317 + j.1) = PolyVec128 prod j) →
  (∀ j : Fin 32, j.1 < 18 →
    (stackC.drop (18896 + 512 * rN + 16 * j.1)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 acc prod) j))) →
  (∀ stack1 : List (BitVec 8), stack1.length = 25440 →
    (stack1.drop (18896 + 512 * rN)).take 512 = poly32Bytes (PolyVec128 (polyAdd16 acc prod)) →
    (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
      (o + 16 * m ≤ 18896 + 512 * rN + 288 ∨ 18896 + 512 * rN + 512 ≤ o) →
      (stack1.drop o).take (16 * m) = (stackC.drop o).take (16 * m)) →
    if c.1 + 1 < 4 then
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
        [.int .w64 (BitVec.ofNat 64 (rN + 1)),
         .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN)),
         .int .w64 (BitVec.ofNat 64 (2048 * (rN + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * rN + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * (c.1 + 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN + 512 * (c.1 + 1)))] []
        [.init (ab 0) .full stack1, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem
    else
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 222
        [.int .w64 (BitVec.ofNat 64 (rN + 1)),
         .int .w64 (BitVec.ofNat 64 (2048 * (rN + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * rN + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
        [.init (ab 0) .full stack1, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) →
  BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 221
    (b221Vals ab zetaPtr rN c acc prod) []
    [.init (ab 0) .full stackC, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem

private abbrev B220AddStmt
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls zetaPtr : BitVec 64)
    (dqZeta : Dfrac) (Stop : StepOutcome → BufMem → Prop)
    (rN : Nat) (c : Fin 4) (acc prod : Poly16) (stack : List (BitVec 8)) : Prop :=
  stack.length = 25440 →
  (stack.drop (18896 + 512 * rN)).take 512 = poly32Bytes (PolyVec128 acc) →
  (stack.drop 21072).take 512 = poly32Bytes (PolyVec128 prod) →
  (∀ stack1 : List (BitVec 8), stack1.length = 25440 →
    (stack1.drop (18896 + 512 * rN)).take 512 = poly32Bytes (PolyVec128 (polyAdd16 acc prod)) →
    (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
      (o + 16 * m ≤ 18896 + 512 * rN ∨ 18896 + 512 * rN + 512 ≤ o) →
      (stack1.drop o).take (16 * m) = (stack.drop o).take (16 * m)) →
    if c.1 + 1 < 4 then
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
        [.int .w64 (BitVec.ofNat 64 (rN + 1)),
         .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN)),
         .int .w64 (BitVec.ofNat 64 (2048 * (rN + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * rN + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * (c.1 + 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN + 512 * (c.1 + 1)))] []
        [.init (ab 0) .full stack1, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem
    else
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 222
        [.int .w64 (BitVec.ofNat 64 (rN + 1)),
         .int .w64 (BitVec.ofNat 64 (2048 * (rN + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * rN + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
        [.init (ab 0) .full stack1, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) →
  BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 220
    [.int .w64 (BitVec.ofNat 64 (rN + 1)),
     .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
     .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN)),
     .int .w64 (BitVec.ofNat 64 (2048 * (rN + 1))),
     .int .w64 (ab 0 + 18896#64), .v128 0#128,
     .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN)),
     .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
     .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * rN + 16)),
     .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * rN + 16)),
     .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
     .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
     .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
     .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * rN + 512 * c.1))] []
    [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem

set_option maxRecDepth 4096 in
private theorem bufReaches_b220_r0
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (c : Fin 4) {acc prod : Poly16} {stack : List (BitVec 8)} :
    B220OnlyStmt symAddr ab tls zetaPtr dqZeta Stop 0 c acc prod stack := by
  solve_b220_only 0 18896 1181 symAddr ab zetaPtr c stack acc prod

set_option maxRecDepth 4096 in
private theorem bufReaches_b220_r1
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (c : Fin 4) {acc prod : Poly16} {stack : List (BitVec 8)} :
    B220OnlyStmt symAddr ab tls zetaPtr dqZeta Stop 1 c acc prod stack := by
  solve_b220_only 1 19408 1213 symAddr ab zetaPtr c stack acc prod

set_option maxRecDepth 4096 in
private theorem bufReaches_b220_r2
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (c : Fin 4) {acc prod : Poly16} {stack : List (BitVec 8)} :
    B220OnlyStmt symAddr ab tls zetaPtr dqZeta Stop 2 c acc prod stack := by
  solve_b220_only 2 19920 1245 symAddr ab zetaPtr c stack acc prod

set_option maxRecDepth 4096 in
private theorem bufReaches_b220_r3
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (c : Fin 4) {acc prod : Poly16} {stack : List (BitVec 8)} :
    B220OnlyStmt symAddr ab tls zetaPtr dqZeta Stop 3 c acc prod stack := by
  solve_b220_only 3 20432 1277 symAddr ab zetaPtr c stack acc prod

set_option maxRecDepth 4096 in
private theorem bufReaches_b221_r0
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (c : Fin 4) {acc prod : Poly16} {stackC : List (BitVec 8)} :
    B221OnlyStmt symAddr ab tls zetaPtr dqZeta Stop 0 c acc prod stackC := by
  solve_b221_only 0 18896 1181 symAddr ab zetaPtr c stackC acc prod

set_option maxRecDepth 4096 in
private theorem bufReaches_b221_r1
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (c : Fin 4) {acc prod : Poly16} {stackC : List (BitVec 8)} :
    B221OnlyStmt symAddr ab tls zetaPtr dqZeta Stop 1 c acc prod stackC := by
  solve_b221_only 1 19408 1213 symAddr ab zetaPtr c stackC acc prod

set_option maxRecDepth 4096 in
private theorem bufReaches_b221_r2
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (c : Fin 4) {acc prod : Poly16} {stackC : List (BitVec 8)} :
    B221OnlyStmt symAddr ab tls zetaPtr dqZeta Stop 2 c acc prod stackC := by
  solve_b221_only 2 19920 1245 symAddr ab zetaPtr c stackC acc prod

set_option maxRecDepth 4096 in
private theorem bufReaches_b221_r3
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (c : Fin 4) {acc prod : Poly16} {stackC : List (BitVec 8)} :
    B221OnlyStmt symAddr ab tls zetaPtr dqZeta Stop 3 c acc prod stackC := by
  solve_b221_only 3 20432 1277 symAddr ab zetaPtr c stackC acc prod

private theorem bufReaches_b220_b221_combine
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    {rN : Nat} (hr : rN < 4) {c : Fin 4} {acc prod : Poly16} {stack : List (BitVec 8)}
    (h220 : B220OnlyStmt symAddr ab tls zetaPtr dqZeta Stop rN c acc prod stack)
    (h221 : ∀ stackC, B221OnlyStmt symAddr ab tls zetaPtr dqZeta Stop rN c acc prod stackC) :
    B220AddStmt symAddr ab tls zetaPtr dqZeta Stop rN c acc prod stack := by
  intro hLen hAcc hProd hCont
  have hAccCh : ∀ j : Fin 32, chunk16Of stack (1181 + 32 * rN + j.1) = PolyVec128 acc j :=
    chunk16Of_poly (baseChunk := 1181 + 32 * rN) (by simpa [show 16 * (1181 + 32 * rN) = 18896 + 512 * rN by omega] using hAcc)
  have hProdCh : ∀ j : Fin 32, chunk16Of stack (1317 + j.1) = PolyVec128 prod j :=
    chunk16Of_poly (baseChunk := 1317) hProd
  refine h220 hLen hAcc hProd fun stackC hSCLen hLowC hPresC => ?_
  refine h221 stackC hSCLen ?_ ?_ hLowC fun stack1 hS1Len hSumPoly hPresD => ?_
  · intro j hj
    exact (chunk16Of_eq_of_pres (hPresC (16 * (1181 + 32 * rN + j.1)) 1 (mod16_mul16 _) (by omega) (by right; omega))).trans (hAccCh j)
  · intro j
    exact (chunk16Of_eq_of_pres (hPresC (16 * (1317 + j.1)) 1 (mod16_mul16 _) (by omega) (by right; omega))).trans (hProdCh j)
  · exact hCont stack1 hS1Len hSumPoly fun o m hm hb ho =>
      (hPresD o m hm hb (by omega)).trans (hPresC o m hm hb (by omega))

private theorem bufReaches_b220_b221_add
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (r c : Fin 4) {acc prod : Poly16} {stack : List (BitVec 8)} :
    B220AddStmt symAddr ab tls zetaPtr dqZeta Stop r.1 c acc prod stack := by
  rcases r with ⟨rv, hrv⟩
  interval_cases rv
  · exact bufReaches_b220_b221_combine (rN := 0) (by decide) (bufReaches_b220_r0 c) (fun _ => bufReaches_b221_r0 c)
  · exact bufReaches_b220_b221_combine (rN := 1) (by decide) (bufReaches_b220_r1 c) (fun _ => bufReaches_b221_r1 c)
  · exact bufReaches_b220_b221_combine (rN := 2) (by decide) (bufReaches_b220_r2 c) (fun _ => bufReaches_b221_r2 c)
  · exact bufReaches_b220_b221_combine (rN := 3) (by decide) (bufReaches_b220_r3 c) (fun _ => bufReaches_b221_r3 c)

private theorem bufReaches_b214_col_loop
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    (r : Fin 4) {aMat16 : Fin 4 → Fin 4 → Poly16} {sHat16 : Fin 4 → Poly16} {stack0 : List (BitVec 8)}
    (hLen0 : stack0.length = 25440)
    (hA : ∀ c : Fin 4, (stack0.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (aMat16 r c)))
    (hS : ∀ c : Fin 4, (stack0.drop (8656 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 c)))
    (hAcc0 : (stack0.drop (18896 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 (Array.replicate 256 0#16)))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (stack'.drop (18896 + 512 * r.1)).take 512 =
        poly32Bytes (PolyVec128 (neonDot4Poly16 (aMat16 r 0) (aMat16 r 1) (aMat16 r 2) (aMat16 r 3)
          (sHat16 0) (sHat16 1) (sHat16 2) (sHat16 3))) →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
        (o + 16 * m ≤ 18896 + 512 * r.1 ∨ (18896 + 512 * r.1 + 512 ≤ o ∧ o + 16 * m ≤ 21072)) →
        (stack'.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 222
        [.int .w64 (BitVec.ofNat 64 (r.1 + 1)),
         .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
        [.init (ab 0) .full stack', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
      [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 0#64,
       .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)),
       .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
       .int .w64 (ab 0 + 18896#64), .v128 0#128,
       .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
       .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
       .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
       .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
       .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
       .int .w64 (ab 0 + 8656#64),
       .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))] []
      [.init (ab 0) .full stack0, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
  have hStepCol : ∀ (c : Fin 4) (acc : Poly16) (st : List (BitVec 8)),
      st.length = 25440 →
      (st.drop (18896 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 acc) →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
        (o + 16 * m ≤ 18896 + 512 * r.1 ∨ (18896 + 512 * r.1 + 512 ≤ o ∧ o + 16 * m ≤ 21072)) →
        (st.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
      (∀ st' : List (BitVec 8), st'.length = 25440 →
        (st'.drop (18896 + 512 * r.1)).take 512 =
          poly32Bytes (PolyVec128 (polyAdd16 acc (neonPolyNttMul16 (aMat16 r c) (sHat16 c)))) →
        (∀ o m, o % 16 = 0 → o + 16 * m ≤ 25440 →
          (o + 16 * m ≤ 18896 + 512 * r.1 ∨ (18896 + 512 * r.1 + 512 ≤ o ∧ o + 16 * m ≤ 21072)) →
          (st'.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
        if c.1 + 1 < 4 then
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
            [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 (BitVec.ofNat 64 (512 * (c.1 + 1))),
             .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)), .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
             .int .w64 (ab 0 + 18896#64), .v128 0#128, .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
             .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
             .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
             .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
             .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
             .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * (c.1 + 1))),
             .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * (c.1 + 1)))] []
            [.init (ab 0) .full st', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem
        else
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 222
            [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
             .int .w64 (ab 0 + 18896#64), .v128 0#128, .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
             .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16), .v128 (dup8x16 0x0d01#16),
             .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
             .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
             .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
            [.init (ab 0) .full st', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 214
        [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 (BitVec.ofNat 64 (512 * c.1)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1)), .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
         .int .w64 (ab 0 + 18896#64), .v128 0#128, .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64,
         .int .w64 (ab 0 + BitVec.ofNat 64 (8656 + 512 * c.1)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1 + 512 * c.1))] []
        [.init (ab 0) .full st, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
    intro c acc st hStLen hStAcc hStPres hNext
    refine bufReaches_b214_zero (r := r) (c := c) hStLen fun st1 hSt1Len hSt1Pres => ?_
    have hA1 : (st1.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (aMat16 r c)) := by
      have h1 := hSt1Pres (10704 + 2048 * r.1 + 512 * c.1) 32 (by omega) (by omega) (by left; omega)
      have h2 := hStPres (10704 + 2048 * r.1 + 512 * c.1) 32 (by omega) (by omega) (by left; omega)
      simpa using h1.trans (h2.trans (hA c))
    have hS1 : (st1.drop (8656 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 c)) := by
      have h1 := hSt1Pres (8656 + 512 * c.1) 32 (by omega) (by omega) (by left; omega)
      have h2 := hStPres (8656 + 512 * c.1) 32 (by omega) (by omega) (by left; omega)
      simpa using h1.trans (h2.trans (hS c))
    have hAcc1 : (st1.drop (18896 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 acc) := by
      have h1 := hSt1Pres (18896 + 512 * r.1) 32 (by omega) (by omega) (by left; omega)
      simpa using h1.trans hStAcc
    refine bufReaches_b215_loop (r := r) (c := c) hA1 hS1 ?_ 16 0 st1 (by omega) (by omega) hSt1Len (by simp) (fun _ _ _ _ => rfl)
    intro st2 hSt2Len hSt2Prod hSt2Out
    have hAcc2 : (st2.drop (18896 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 acc) := by
      rw [hSt2Out (18896 + 512 * r.1) 512 (by omega) (by left; omega)]; exact hAcc1
    refine bufReaches_b220_b221_add r c hSt2Len hAcc2 hSt2Prod fun st3 hSt3Len hSt3Sum hSt3Pres => ?_
    refine hNext st3 hSt3Len hSt3Sum fun o m hm hb ho => ?_
    have h3 := hSt3Pres o m hm hb (by omega)
    have h2 := hSt2Out o (16 * m) hb (by left; omega)
    have h1 := hSt1Pres o m hm hb (by left; omega)
    exact h3.trans (h2.trans (h1.trans (hStPres o m hm hb ho)))
  -- Unroll c = 0, 1, 2, 3
  refine hStepCol 0 (Array.replicate 256 0#16) stack0 hLen0 hAcc0 (fun _ _ _ _ _ => rfl) fun st1 h1Len h1Acc h1Pres => ?_
  dsimp only [Fin.val_zero, Nat.zero_add, show (1 : Nat) < 4 by decide, ↓reduceIte]
  rw [polyAdd16_zero_left _ (neonPolyNttMul16_size _ _)] at h1Acc
  refine hStepCol 1 _ st1 h1Len h1Acc h1Pres fun st2 h2Len h2Acc h2Pres => ?_
  dsimp only [Fin.val_one, show (1 + 1 : Nat) < 4 by decide, ↓reduceIte]
  refine hStepCol 2 _ st2 h2Len h2Acc h2Pres fun st3 h3Len h3Acc h3Pres => ?_
  dsimp only [Fin.val_two, show (2 + 1 : Nat) < 4 by decide, ↓reduceIte]
  refine hStepCol 3 _ st3 h3Len h3Acc h3Pres fun st4 h4Len h4Acc h4Pres => ?_
  simp only [show ¬((3 : Fin 4).1 + 1 < 4) by decide, ↓reduceIte]
  exact hCont st4 h4Len h4Acc h4Pres

private theorem bufReaches_b213_row_loop
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls zetaPtr : BitVec 64}
    {dqZeta : Dfrac} {Stop : StepOutcome → BufMem → Prop}
    {aMat16 : Fin 4 → Fin 4 → Poly16} {sHat16 eHat16 : Fin 4 → Poly16} {stack0 : List (BitVec 8)}
    (hLen0 : stack0.length = 25440)
    (hE : ∀ i : Fin 4, (stack0.drop (2384 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (eHat16 i)))
    (hS : ∀ i : Fin 4, (stack0.drop (8656 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 i)))
    (hA : ∀ r c : Fin 4, (stack0.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (aMat16 r c)))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (∀ i : Fin 4, (stack'.drop (18896 + 512 * i.1)).take 512 =
        poly32Bytes (PolyVec128 (neonThat4Row16 (aMat16 i 0) (aMat16 i 1) (aMat16 i 2) (aMat16 i 3)
          (sHat16 0) (sHat16 1) (sHat16 2) (sHat16 3) (eHat16 i)))) →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 18896 →
        (stack'.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 225 [] []
        [.init (ab 0) .full stack', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 213
      [.int .w64 0#64, .int .w64 0#64, .int .w64 (ab 0 + 18896#64), .v128 0#128,
       .int .w64 (ab 0 + 10704#64), .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
       .int .w64 (ab 0 + 2400#64), .int .w64 (ab 0 + 18912#64),
       .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
       .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
      [.init (ab 0) .full stack0, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
  let tHat16 : Fin 4 → Poly16 := fun i =>
    neonThat4Row16 (aMat16 i 0) (aMat16 i 1) (aMat16 i 2) (aMat16 i 3) (sHat16 0) (sHat16 1) (sHat16 2) (sHat16 3) (eHat16 i)
  have hOneRow : ∀ (r : Fin 4) (st : List (BitVec 8)), st.length = 25440 →
      (∀ i : Fin 4, i.1 < r.1 → (st.drop (18896 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (tHat16 i))) →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 18896 → (st.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
      (∀ st' : List (BitVec 8), st'.length = 25440 →
        (∀ i : Fin 4, i.1 < r.1 + 1 → (st'.drop (18896 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (tHat16 i))) →
        (∀ o m, o % 16 = 0 → o + 16 * m ≤ 18896 → (st'.drop o).take (16 * m) = (stack0.drop o).take (16 * m)) →
        if r.1 + 1 < 4 then
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 213
            [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
             .int .w64 (ab 0 + 18896#64), .v128 0#128,
             .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * (r.1 + 1))),
             .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
             .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * (r.1 + 1) + 16)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * (r.1 + 1) + 16)),
             .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
             .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
            [.init (ab 0) .full st', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem
        else
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 225 [] []
            [.init (ab 0) .full st', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 213
        [.int .w64 (BitVec.ofNat 64 r.1), .int .w64 (BitVec.ofNat 64 (2048 * r.1)),
         .int .w64 (ab 0 + 18896#64), .v128 0#128,
         .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1)),
         .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
         .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16)),
         .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
         .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64] []
        [.init (ab 0) .full st, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
    intro r st hStLen hPrevRows hStPres hNext
    refine bufReaches_b213_zero r hStLen fun st1 hSt1Len hSt1Zero hSt1Pres => ?_
    have hA1 : ∀ c : Fin 4, (st1.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (aMat16 r c)) := fun c => by
      have h1 := hSt1Pres (10704 + 2048 * r.1 + 512 * c.1) 32 (by omega) (by omega) (by left; omega)
      have h2 := hStPres (10704 + 2048 * r.1 + 512 * c.1) 32 (by omega) (by omega)
      simpa using h1.trans (h2.trans (hA r c))
    have hS1 : ∀ c : Fin 4, (st1.drop (8656 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 c)) := fun c => by
      have h1 := hSt1Pres (8656 + 512 * c.1) 32 (by omega) (by omega) (by left; omega)
      have h2 := hStPres (8656 + 512 * c.1) 32 (by omega) (by omega)
      simpa using h1.trans (h2.trans (hS c))
    refine bufReaches_b214_col_loop r hSt1Len hA1 hS1 hSt1Zero fun st2 hSt2Len hSt2Dot hSt2Pres => ?_
    -- Step b222 (6 pure ops -> br 223)
    let bases : Nat → BitVec 64 := fun | 0 => ab 0 | _ => zetaPtr
    let symMap : SymId → Option SymVal := fun _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    refine BufReaches.step_blk_eq (b := 222) (blk := mlkemV5KyberKg_l1.blocks[222]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[222]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    let senv222 : List SymVal :=
      [.val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 (ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 (zetaPtr + 134#64)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16))),
       .val (.v128 (dup8x16 0x0d01#16)), .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))),
       .val (.v128 0#128), .val (.int .w64 (ab 0 + 18896#64)),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1)))),
       .val (.int .w64 (BitVec.ofNat 64 (r.1 + 1)))]
    change BufFuncMReaches _ (evalPromotedOps _ _ _ _ (senv222.map (SymVal.eval bases)) _ _) _ _
    apply bufFuncMReaches_step_tail 0 hSym hAll rfl rfl hSt2Len
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[222]'(by decide +kernel)).term =
        .br 223 [22, 4, 2, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 0] from rfl]
    rw [evalPromotedTerm_br_sym (vals := _) (hvals := by
      change [_, Val.int .w64 (0#64 ||| _), Val.int .w64 (0#64 ||| _), _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
      rw [BitVec.zero_or, BitVec.zero_or])]
    refine BufFuncMReaches.ret ?_
    have hE2 : (st2.drop (2384 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 (eHat16 r)) := by
      have h2 := hSt2Pres (2384 + 512 * r.1) 32 (by omega) (by omega) (by left; omega)
      have h1 := hSt1Pres (2384 + 512 * r.1) 32 (by omega) (by omega) (by left; omega)
      have h0 := hStPres (2384 + 512 * r.1) 32 (by omega) (by omega)
      simpa using h2.trans (h1.trans (h0.trans (hE r)))
    refine bufReaches_b223_loop (r := r) (neonDot4Poly16_size _ _ _ _ _ _ _ _) hSt2Dot hE2 ?_
      16 0 st2 (by omega) (by omega) hSt2Len (by simp) (fun _ _ _ _ => rfl)
    intro st3 hSt3Len hSt3Row hSt3Out
    -- Step b224 (14 pure ops -> condBr 213 / 225)
    refine BufReaches.step_blk_eq (b := 224) (blk := mlkemV5KyberKg_l1.blocks[224]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[224]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    let senv224 : List SymVal :=
      [.val (.int .w64 20159#64), .val (.int .w64 1353#64), .val (.int .w64 20553#64),
       .val (.int .w64 (ab 0 + 21072#64)), .val (.int .w64 3329#64), .val (.int .w64 62209#64),
       .val (.int .w64 (zetaPtr + 134#64)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16))),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16))),
       .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 0x0400#16)),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1))),
       .val (.v128 0#128), .val (.int .w64 (ab 0 + 18896#64)),
       .val (.int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1)))),
       .val (.int .w64 (BitVec.ofNat 64 (r.1 + 1)))]
    change BufFuncMReaches _ (evalPromotedOps _ _ _ _ (senv224.map (SymVal.eval bases)) _ _) _ _
    apply bufFuncMReaches_step_tail 0 hSym hAll rfl rfl hSt3Len
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[224]'(by decide +kernel)).term =
        .condBr 0 213 [29, 28, 27, 26, 5, 24, 23, 3, 1, 20, 19, 18, 17, 16, 15, 14] 225 [] from rfl]
    have hCond224 : (!(BitVec.ofNat 64 (2048 * (r.1 + 1)) - 8192#64 == 0#64)) = decide (r.1 + 1 < 4) := by
      fin_cases r <;> decide
    have hNextAR : ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1) + 2048#64 =
        ab 0 + BitVec.ofNat 64 (10704 + 2048 * (r.1 + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 10704 + 2048 * r.1 + 2048 = 10704 + 2048 * (r.1 + 1) by simp [Nat.mul_add, Nat.add_assoc]]
    have hNextER : ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16) + 512#64 =
        ab 0 + BitVec.ofNat 64 (2384 + 512 * (r.1 + 1) + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 2384 + 512 * r.1 + 16 + 512 = 2384 + 512 * (r.1 + 1) + 16 by omega]
    have hNextTR : ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16) + 512#64 =
        ab 0 + BitVec.ofNat 64 (18896 + 512 * (r.1 + 1) + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 18896 + 512 * r.1 + 16 + 512 = 18896 + 512 * (r.1 + 1) + 16 by omega]
    rw [evalPromotedTerm_condBr_sym (c := decide (r.1 + 1 < 4))
      (tvals := [.int .w64 (BitVec.ofNat 64 (r.1 + 1)), .int .w64 (BitVec.ofNat 64 (2048 * (r.1 + 1))),
        .int .w64 (ab 0 + 18896#64), .v128 0#128,
        .int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * (r.1 + 1))),
        .v128 (dup8x16 0x0400#16), .v128 (dup8x16 0xf2ff#16),
        .int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * (r.1 + 1) + 16)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * (r.1 + 1) + 16)),
        .int .w64 (zetaPtr + 134#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 21072#64), .int .w64 20553#64, .int .w64 1353#64, .int .w64 20159#64])
      (fvals := [])
      (hc := by change (!(BitVec.ofNat 64 (2048 * (r.1 + 1)) - 8192#64 == 0#64)) = _; exact hCond224)
      (ht := by
        change [_, _, _, _, Val.int .w64 (ab 0 + BitVec.ofNat 64 (10704 + 2048 * r.1) + 2048#64), _, _,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (2384 + 512 * r.1 + 16) + 512#64),
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (18896 + 512 * r.1 + 16) + 512#64), _, _, _, _, _, _, _] = _
        rw [hNextAR, hNextER, hNextTR]; rfl)
      (hf := rfl)]
    refine BufFuncMReaches.ret ?_
    have hSt3Rows : ∀ i : Fin 4, i.1 < r.1 + 1 → (st3.drop (18896 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (tHat16 i)) := by
      intro i hi
      by_cases heq : i = r
      · subst heq; exact hSt3Row
      · have hlt : i.1 < r.1 := by have : i.1 ≠ r.1 := fun h => heq (Fin.ext h); omega
        have h3 := hSt3Out (18896 + 512 * i.1) 512 (by omega) (by left; omega)
        have h2 : (st2.drop (18896 + 512 * i.1)).take 512 = (st1.drop (18896 + 512 * i.1)).take 512 := by
          simpa using hSt2Pres (18896 + 512 * i.1) 32 (by omega) (by omega) (by left; omega)
        have h1 : (st1.drop (18896 + 512 * i.1)).take 512 = (st.drop (18896 + 512 * i.1)).take 512 := by
          simpa using hSt1Pres (18896 + 512 * i.1) 32 (by omega) (by omega) (by left; omega)
        exact h3.trans (h2.trans (h1.trans (hPrevRows i hlt)))
    have hSt3Pres : ∀ o m, o % 16 = 0 → o + 16 * m ≤ 18896 → (st3.drop o).take (16 * m) = (stack0.drop o).take (16 * m) := by
      intro o m hm hb
      have h3 := hSt3Out o (16 * m) (by omega) (by left; omega)
      have h2 := hSt2Pres o m hm (by omega) (by left; omega)
      have h1 := hSt1Pres o m hm (by omega) (by left; omega)
      exact h3.trans (h2.trans (h1.trans (hStPres o m hm hb)))
    have hN := hNext st3 hSt3Len hSt3Rows hSt3Pres
    by_cases hr : r.1 + 1 < 4
    · simp only [hr, decide_true, ↓reduceIte] at hN ⊢; exact hN
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte] at hN ⊢; exact hN
  -- Unroll r = 0, 1, 2, 3
  refine hOneRow 0 stack0 hLen0 (fun i hi => by omega) (fun _ _ _ _ => rfl) fun st1 h1Len h1Rows h1Pres => ?_
  dsimp only [Fin.val_zero, Nat.zero_add, show (1 : Nat) < 4 by decide, ↓reduceIte]
  refine hOneRow 1 st1 h1Len h1Rows h1Pres fun st2 h2Len h2Rows h2Pres => ?_
  dsimp only [Fin.val_one, show (1 + 1 : Nat) < 4 by decide, ↓reduceIte]
  refine hOneRow 2 st2 h2Len h2Rows h2Pres fun st3 h3Len h3Rows h3Pres => ?_
  dsimp only [Fin.val_two, show (2 + 1 : Nat) < 4 by decide, ↓reduceIte]
  refine hOneRow 3 st3 h3Len h3Rows h3Pres fun st4 h4Len h4Rows h4Pres => ?_
  simp only [show ¬((3 : Fin 4).1 + 1 < 4) by decide, ↓reduceIte]
  exact hCont st4 h4Len (fun i => h4Rows i i.2) h4Pres

private theorem kyberKgV5_b212_to_b225
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetaPtr : BitVec 64} {dqZeta : Dfrac}
    {aMat16 : Fin 4 → Fin 4 → Poly16} {sHat16 eHat16 : Fin 4 → Poly16}
    {stack : List (BitVec 8)} {F : SepProp}
    (hZetaSym : envCtx.symAddr 35 = zetaPtr + 134#64)
    (hStackLen : stack.length = 25440)
    (hTHatPtr : (stack.drop 56).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 18896#64)))
    (hE : ∀ i : Fin 4, (stack.drop (2384 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (eHat16 i)))
    (hS : ∀ i : Fin 4, (stack.drop (8656 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 i)))
    (hA : ∀ r c : Fin 4, (stack.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (aMat16 r c)))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 25440 →
      (∀ i : Fin 4, (stack'.drop (18896 + 512 * i.1)).take 512 =
        poly32Bytes (PolyVec128 (neonThat4Row16 (aMat16 i 0) (aMat16 i 1) (aMat16 i 2) (aMat16 i 3)
          (sHat16 0) (sHat16 1) (sHat16 2) (sHat16 3) (eHat16 i)))) →
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 18896 →
        (stack'.drop o).take (16 * m) = (stack.drop o).take (16 * m)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 225 [] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 212 [] [] := by
  let Stop : StepOutcome → BufMem → Prop := fun out m =>
    ∃ stack' : List (BitVec 8),
      out = .jump 225 [] [] ∧
      m = [.init (ab 0) .full stack', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] ∧
      stack'.length = 25440 ∧
      (∀ i : Fin 4, (stack'.drop (18896 + 512 * i.1)).take 512 =
        poly32Bytes (PolyVec128 (neonThat4Row16 (aMat16 i 0) (aMat16 i 1) (aMat16 i 2) (aMat16 i 3)
          (sHat16 0) (sHat16 1) (sHat16 2) (sHat16 3) (eHat16 i)))) ∧
      (∀ o m, o % 16 = 0 → o + 16 * m ≤ 18896 →
        (stack'.drop o).take (16 * m) = (stack.drop o).take (16 * m))
  have hReach : BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
      212 [] [] [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] arm64BufRawSem := by
    let bases : Nat → BitVec 64 := fun | 0 => ab 0 | _ => zetaPtr
    let symMap : SymId → Option SymVal := fun | 35 => some (.ptr 1 134) | _ => none
    let allocaMap : AllocaId → Option SymVal := fun | 0 => some (.ptr 0 0) | _ => none
    have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
      intro s sv h
      by_cases hs : s = 35
      · subst hs; simp [symMap] at h; subst h; rw [hZetaSym]; rfl
      · simp [symMap] at h
    have hAll : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => simp [allocaMap] at h; subst h; rfl | succ _ => simp [allocaMap] at h
    refine BufReaches.step_blk_eq (b := 212) (blk := mlkemV5KyberKg_l1.blocks[212]'(by decide +kernel)) rfl
      (ops := ((mlkemV5KyberKg_l1.blocks[212]'(by decide +kernel)).ops.drop 0).map PromotedOp.orig) rfl ?_
    have hnil : ([] : List Val).reverse = (([] : List SymVal).map (SymVal.eval bases)) := rfl
    rw [hnil]
    buf_step_to hSym hAll hStackLen 0 8 (.load .w64 0)
    have hdecTHat : Val.decodeLE .w64 ((stack.drop 56).take 8) = .int .w64 (ab 0 + 18896#64) := by
      rw [hTHatPtr]; exact Val.decodeLE_encodeLE .w64 rfl
    refine bufFuncMReaches_load_stack_sym (off := 56) (sv := .ptr 0 18896)
      rfl hStackLen (by dsimp [MemW.bytes]; omega) hdecTHat ?_
    apply bufFuncMReaches_step_tail 9 hSym hAll rfl rfl hStackLen
    · rfl
    rw [show (mlkemV5KyberKg_l1.blocks[212]'(by decide +kernel)).term =
        .br 213 [19, 22, 25, 15, 28, 14, 12, 17, 16, 13, 10, 8, 6, 2, 4, 0] from rfl]
    rw [evalPromotedTerm_br_sym (vals := _) (hvals := rfl)]
    refine BufFuncMReaches.ret ?_
    refine bufReaches_b213_row_loop hStackLen hE hS hA fun stack' hS'Len hS'Rows hS'Pres => ?_
    exact BufReaches.done 225 [] [] _ ⟨stack', rfl, rfl, hS'Len, hS'Rows, hS'Pres⟩
  have hPair : ∀ bs, interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] =
      (ptsTo (ab 0) .full bs ∗ (ptsTo zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes ∗ emp)) := fun _ => rfl
  refine Entails.trans (by rw [hPair]; sep_perm :
    _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack, .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] ∗ F) ?_
  refine arm64WpPromotedBlock_of_bufReaches kyberKgPlan_valid (bufReaches_keptAllocaPlan (sz := 25440) hReach) ?_ ?_
  · intro nb nvs nrs m' ⟨stack', hEq, hM', hS'Len, hS'Rows, hS'Pres⟩
    cases hEq; subst hM'
    refine Entails.trans (by rw [hPair]; sep_perm :
      interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack', .init zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes] ∗ F ⊢
      ptsTo (ab 0) .full stack' ∗ ptsTo zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes ∗ F) ?_
    exact hCont stack' hS'Len hS'Rows hS'Pres
  · intro _ _ _ ⟨_, hEq, _⟩; cases hEq

/-! ## 8. Public Top-Level Theorem (`b212..b234 -> ret`) -/

private theorem sampleVecCbd2_4_ntt_lt_mlkemQ (sigma : List (BitVec 8)) (i : Fin 4) (j : Nat) (hj : j < 256) :
    (((sampleVecCbd2 4 sigma 0).map polyNtt).getD i.1 zeroPoly).getD j 0 < mlkemQ := by
  have hlt : i.1 < ((sampleVecCbd2 4 sigma 0).map polyNtt).size := by
    rw [Array.size_map]; dsimp only [sampleVecCbd2]; rw [Array.size_ofFn]; exact i.2
  rw [← Array.getElem_eq_getD (h := hlt), Array.getElem_map]
  have hget : (sampleVecCbd2 4 sigma 0)[i.1]'(by dsimp only [sampleVecCbd2]; rw [Array.size_ofFn]; exact i.2) =
      CryptoGames.MLKEM.samplePolyCbd2
        (CryptoGames.SHA3.shake256List 128 (sigma.take 32 ++ [BitVec.ofNat 8 (0 + i.1)])) := by
    dsimp only [sampleVecCbd2]; exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact i.2)
  rw [hget]
  exact (polyNtt_size_and_lt (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt.samplePolyCbd2_canonical _).1).2 j hj

/-- End-to-end ProofLib V5 correctness of `kyber_generate_keypair` Phases 4+5 (`b212..b234 -> ret`)
    under `keptAllocaPlan 25440`: computes `tHat = A ◦ sHat + eHat` (Montgomery-to-standard + Barrett),
    serializes `tHat` and `sHat` via `ByteEncode_12`, hashes `pk` with `SHA3-256`, packs `sk ‖ pk`
    into `outPtr` (`4,736` bytes), reclaims the `25,440`-byte frame, and returns `outPtr` in `x0`. -/
public theorem kyberKgV5_dotSer_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {seedPtr outPtr zetaPtr : BitVec 64} {dqSeed dqZeta : Dfrac}
    {seed : List.Vector (BitVec 8) 64}
    {stack : List (BitVec 8)}
    {aMat16 : Fin 4 → Fin 4 → Poly16} {sHat16 eHat16 : Fin 4 → Poly16} {F : SepProp}
    (hMemset : KyberKgMemset1536Ok envCtx)
    (hMemcpy : KyberKgMemcpyOk envCtx)
    (hMemcpyU : KyberKgMemcpyUninitOk envCtx)
    (hKeccak : KyberKgKeccak256Ok envCtx)
    (hZetaSym : envCtx.symAddr 35 = zetaPtr + 134#64)
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hout : outPtr.toNat + 4736 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25440)
    (hRhoHi : (stack.drop 0).take 16 = ((sha3_512List (seed.toList.take 32)).take 32).drop 16)
    (hRhoLo : (stack.drop 16).take 16 = ((sha3_512List (seed.toList.take 32)).take 32).take 16)
    (hRhoPtr : (stack.drop 32).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 20944#64)))
    (hSeedPtr : (stack.drop 40).take 8 = Val.encodeLE .w64 (.int .w64 seedPtr))
    (hOutPtr : (stack.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr))
    (hTHatPtr : (stack.drop 56).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 18896#64)))
    (hEHat : ∀ i : Fin 4, (stack.drop (2384 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (eHat16 i)))
    (hSHat : ∀ i : Fin 4, (stack.drop (8656 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 i)))
    (hAMat : ∀ r c : Fin 4, (stack.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (aMat16 r c)))
    (hAMatRep : Mat4Represents aMat16 (sampleMatrixWith sampleNtt 4 ((sha3_512List (seed.toList.take 32)).take 32) true))
    (hSHatRep : Vec4Represents 1664 sHat16 ((sampleVecCbd2 4 ((sha3_512List (seed.toList.take 32)).drop 32) 0).map polyNtt))
    (hEHatRep : Vec4Represents 1664 eHat16 ((sampleVecCbd2 4 ((sha3_512List (seed.toList.take 32)).drop 32) 4).map polyNtt))
    (hPost :
      let (pk, sk) := kyber1024KeyPair seed.toList
      (ptsTo outPtr .full (sk ++ pk) ∗ ptsTo seedPtr dqSeed seed.toList ∗
        ptsTo zetaPtr dqZeta FromSeedDefs.zetaAtom.bytes ∗ F) ⊢
        post [.int .w64 outPtr]) :
    (ptsTo (ab 0) .full stack ∗ ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList ∗
      ptsTo zetaPtr dqZeta FromSeedDefs.zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 kyberKgPlan post tailPost 212 [] [] := by
  let g := sha3_512List (seed.toList.take 32)
  let rho := g.take 32
  let sigma := g.drop 32
  let aMat := sampleMatrixWith sampleNtt 4 rho true
  let sHat := (sampleVecCbd2 4 sigma 0).map polyNtt
  let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
  let tHat : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
    polyAdd (vecDotNtt 4 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
  let tHat16 : Fin 4 → Poly16 := fun i =>
    neonThat4Row16 (aMat16 i 0) (aMat16 i 1) (aMat16 i 2) (aMat16 i 3)
      (sHat16 0) (sHat16 1) (sHat16 2) (sHat16 3) (eHat16 i)
  have hgLen : g.length = 64 := sha3_512List_length _
  have hRhoLen : rho.length = 32 := by simp [rho, hgLen]
  have hSigEq : (g.drop 32).take 32 = sigma := List.take_of_length_le (by simp [hgLen])
  have hTHatRep : Vec4Represents 1664 tHat16 tHat := by
    intro i
    have hget : tHat.getD i.1 zeroPoly = polyAdd (vecDotNtt 4 (aMat.getD i.1 #[]) sHat) (eHat.getD i.1 zeroPoly) := by
      simp [tHat, Array.getD, i.2]
    rw [hget]
    exact neonThat4Row16_spec (hAMatRep i 0).1 (hAMatRep i 1).1 (hAMatRep i 2).1 (hAMatRep i 3).1
      (hSHatRep 0).1 (hSHatRep 1).1 (hSHatRep 2).1 (hSHatRep 3).1 (hEHatRep i).1
      (hAMatRep i 0).2 (hAMatRep i 1).2 (hAMatRep i 2).2 (hAMatRep i 3).2
      (hSHatRep 0).2 (hSHatRep 1).2 (hSHatRep 2).2 (hSHatRep 3).2 (hEHatRep i).2
  have hTHatCanon : ∀ i : Fin 4, ∀ j < 256, (tHat.getD i.1 zeroPoly).getD j 0 < mlkemQ := by
    intro i j hj
    have hget : tHat.getD i.1 zeroPoly = polyAdd (vecDotNtt 4 (aMat.getD i.1 #[]) sHat) (eHat.getD i.1 zeroPoly) := by
      simp [tHat, Array.getD, i.2]
    rw [hget]
    exact polyAdd_getD_lt_mlkemQ _ _ hj
  have hSHatCanon : ∀ i : Fin 4, ∀ j < 256, (sHat.getD i.1 zeroPoly).getD j 0 < mlkemQ :=
    fun i j hj => sampleVecCbd2_4_ntt_lt_mlkemQ sigma i j hj
  -- Phase 4 (Part A: b212..b224 -> b225)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (ab 0) .full stack ∗ ptsTo zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes ∗
      (ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F)) ?_
  refine kyberKgV5_b212_to_b225 hZetaSym hStackLen hTHatPtr hEHat hSHat hAMat fun stack1 hS1Len hS1THat hS1Pres => ?_
  have h1RhoHi : (stack1.drop 0).take 16 = rho.drop 16 := by
    have h := hS1Pres 0 1 (by omega) (by omega); simpa using h.trans hRhoHi
  have h1RhoLo : (stack1.drop 16).take 16 = rho.take 16 := by
    have h := hS1Pres 16 1 (by omega) (by omega); simpa using h.trans hRhoLo
  have h1Hdr : (stack1.drop 32).take 32 = (stack.drop 32).take 32 := by
    simpa using hS1Pres 32 2 (by omega) (by omega)
  have h1SHat : (stack1.drop 8656).take 2048 = (stack.drop 8656).take 2048 := by
    simpa using hS1Pres 8656 128 (by omega) (by omega)
  -- Phase 5a (Part B: b225..b228 -> b229)
  refine kyberKgV5_b225_to_b229 hMemset hMemcpy hab hS1Len hRhoLen h1RhoHi h1RhoLo hTHatRep hTHatCanon hS1THat
    fun stack2 hS2Len h2Hdr h2SHat h2Rho h2Pk0 => ?_
  have h2Hdr0 : (stack2.drop 32).take 32 = (stack.drop 32).take 32 := h2Hdr.trans h1Hdr
  have h2RhoPtr : (stack2.drop 32).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 20944#64)) := by
    have h := readSlice_nested_slice h2Hdr0 (subOff := 0) (subLen := 8) (by omega)
    simpa using h.trans (by simpa using (readSlice_nested_slice (by rfl : (stack.drop 32).take 32 = (stack.drop 32).take 32) (subOff := 0) (subLen := 8) (by omega)).symm.trans hRhoPtr)
  have h2SHatEach : ∀ i : Fin 4, (stack2.drop (8656 + 512 * i.1)).take 512 = poly32Bytes (PolyVec128 (sHat16 i)) := by
    intro i
    have hAll2 : (stack2.drop 8656).take 2048 = (stack.drop 8656).take 2048 := h2SHat.trans h1SHat
    have h := readSlice_nested_slice hAll2 (subOff := 512 * i.1) (subLen := 512) (by omega)
    have h0 := readSlice_nested_slice (by rfl : (stack.drop 8656).take 2048 = (stack.drop 8656).take 2048) (subOff := 512 * i.1) (subLen := 512) (by omega)
    exact h.trans (h0.symm.trans (hSHat i))
  -- Phase 5b (Part C: b229..b232 -> b233)
  refine kyberKgV5_b229_to_b233 hMemset hMemcpy hab hS2Len hRhoLen h2RhoPtr h2Rho h2Pk0 hSHatRep hSHatCanon h2SHatEach
    fun stack3 hS3Len h3Hdr h3Pk h3SkPke => ?_
  have h3Hdr0 : (stack3.drop 32).take 32 = (stack.drop 32).take 32 := h3Hdr.trans h2Hdr0
  have h3SeedPtr : (stack3.drop 40).take 8 = Val.encodeLE .w64 (.int .w64 seedPtr) := by
    have h := readSlice_nested_slice h3Hdr0 (subOff := 8) (subLen := 8) (by omega)
    have h0 := readSlice_nested_slice (by rfl : (stack.drop 32).take 32 = (stack.drop 32).take 32) (subOff := 8) (subLen := 8) (by omega)
    exact h.trans (h0.symm.trans hSeedPtr)
  have h3OutPtr : (stack3.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr) := by
    have h := readSlice_nested_slice h3Hdr0 (subOff := 16) (subLen := 8) (by omega)
    have h0 := readSlice_nested_slice (by rfl : (stack.drop 32).take 32 = (stack.drop 32).take 32) (subOff := 16) (subLen := 8) (by omega)
    exact h.trans (h0.symm.trans hOutPtr)
  -- Phase 5c (Part D: b233..b234 -> ret)
  refine Entails.trans (by sep_perm :
    ptsTo (ab 0) .full stack3 ∗ ptsTo zetaPtr dqZeta Ntt1024Rodata.zetaAtom.bytes ∗
      (ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢
    ptsTo (ab 0) .full stack3 ∗ ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList ∗
      (ptsTo zetaPtr dqZeta FromSeedDefs.zetaAtom.bytes ∗ F)) ?_
  refine kyberKgV5_b233_to_ret hMemcpy hMemcpyU hKeccak hab hout hS3Len seed.2
    (by simp [enc4_length, hRhoLen]) (enc4_length sHat) h3SeedPtr h3OutPtr h3Pk h3SkPke ?_
  have hParts := kyber1024KeyPair_eq_parts seed
  dsimp only [g, rho, sigma, aMat, sHat, eHat, tHat] at hParts ⊢
  rw [hSigEq] at hParts
  have hEncFlat : ∀ v : Array Poly,
      ((List.range 4).map fun i => byteEncode 12 (v.getD i zeroPoly)).flatten = enc4 v := fun v => by
    simp [enc4, List.range_succ, List.append_assoc]
  rw [hEncFlat, hEncFlat] at hParts
  rw [hParts] at hPost
  exact hPost

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5DotSer
