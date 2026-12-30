/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.VDec.MlKemV5Decaps768DecompShards.Meta -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import ProofLib.Arm64.V5
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import

import ProofLib.Core.V5.Tier1.Tactics
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeDeser10
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# Wave 4C Phases 1+2+3 (`b0..b75 -> b76`) of `decapsulate_compressed_key` (ProofLib V5)

Proves CPA-PKE decryption for `mlkem768::incremental::decapsulate_compressed_key`
(`GeneratedLean.VDec.MlKemV5Decaps768Decomp.mlkemV5Decaps768_l1`) under `keptAllocaPlan 25792`:
1. Stage 1 (`b0..b6 -> b7`): stack probe, spill `sretPtr`/`H(pk)`/`z`/`dkPtr`, copy `ct1 ++ ct2`
   into `2384`/`3472`, and 12-bit NEON deserialize `s_hat[0..2]` into `22528..24064`.
2. Stage 2 (`b7..b31 -> b32`): 10-bit NEON deserialize+decompress `ct1` + 7-layer FwdNTT + Barrett
   producing `u_hat[0..2]` at `11984..13520` (and copied to `5808..7344` in `b32`).
3. Stage 3 (`b32..b75 -> b76`): `deserialize_4` + decompress4 `ct2` -> `v` at `19296..19808`,
   rank-3 NTT dot product `s_hat · u_hat`, 7-layer NEON InvNTT (`b44..b72`), `v - su` (`b73`),
   and compress1/encode1 (`b74..b75`) producing `m'` (32 B) at `20832..20864`, handing off to `b76`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5CpaDec

open scoped LibsignalBinary.Proofs.Common.FastSep

open AtomSep (SepProp Dfrac ptsTo ptsToUninit)
open AsmCore.Process (ProcessOutcome)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.MlKemV5Decaps768Decomp (mlkemV5Decaps768_l1)
open LibsignalBinary.Generated.Crypto
  (libcrux_ml_kem_cst16_off3c0Atom libcrux_ml_kem_cst16_off3d0Atom
   libcrux_ml_kem_cst16_off3e0Atom libcrux_ml_kem_cst16_off3f0Atom
   libcrux_ml_kem_cst16_off400Atom libcrux_ml_kem_cst16_off410Atom
   libcrux_ml_kem_cst16_off420Atom
   cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (keptAllocaPlan SymVal SymBuf SymBufsMatch stepMlKemOpsFast
   lookupNat symEnvGet envGetList_map_symVal
   stepMlKemOpsFast_preserves_bases stepMlKemOpsFast_append evalPromotedOps_append_bind
   arm64WpFuncM_of_stepMlKemOpsFast bufReaches_keptAllocaPlan
   bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
   bufFuncMReaches_of_stepMlKemOpsFast symBases symBases_agree
   symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim symBufsMatch_cons_elim
   wpOps_cons_pure_arm64 wpOps_cons_pure_val_arm64
   wpOps_cons_store_uninit_arm64 wpOps_cons_load_materialize_arm64)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (deserializeChunk16Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (zetasAtom)
open CryptoGames.MLKEM
  (Poly16 byteDecodeMod decodeAndDecompress polyNtt vecDotNtt polyInvNtt polySub compressAndEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)

public section

/-- Pure ML-KEM-768 CPA-PKE decrypted 32-byte message `m' = Compress1(v - InvNTT(s_hat · u_hat))`. -/
@[expose] def decaps768CpaDecMsg (dkBs ct1Bs ct2Bs : List (BitVec 8)) : List (BitVec 8) :=
  let s0 := byteDecodeMod 12 ((dkBs.drop 0).take 384)
  let s1 := byteDecodeMod 12 ((dkBs.drop 384).take 384)
  let s2 := byteDecodeMod 12 ((dkBs.drop 768).take 384)
  let u0 := polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 0).take 320))
  let u1 := polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 320).take 320))
  let u2 := polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 640).take 320))
  let v := decodeAndDecompress 4 ct2Bs
  compressAndEncode 1 (polySub v (polyInvNtt (vecDotNtt 3 #[s0, s1, s2] #[u0, u1, u2])))

/-- V5 `memcpy` specification writing into `ptsToUninit dst n` (`sym 0`, `ccId 1`). -/
@[expose] def decaps768MemcpyUninitV4Spec (ccId : CallConvId) (dq : Dfrac)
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

/-- V5 `memset` specification overwriting initialized `dstBs` (`sym 1`, `ccId 1`). -/
@[expose] def decaps768MemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dstBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full dstBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let c := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝

/-- V5 `deserialize_4` specification (`sym 10`, `ccId 2`, args `[x0=inPtr, x1=8, x8=outPtr] -> []`),
    overwriting initialized 32-byte `oldOut`, matching `PortableDeserializeBase.deserialize4Spec`. -/
@[expose] def decaps768Deserialize4V4Spec (ccId : CallConvId) (dq : Dfrac)
    (inBs oldOut : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let inPtr := (args.getD 0 (.int .w64 0#64)).as64
    let inLen := (args.getD 1 (.int .w64 0#64)).as64
    let outPtr := (args.getD 2 (.int .w64 0#64)).as64
    ⌜inLen = 8#64 ∧ inBs.length = 8 ∧ oldOut.length = 32 ∧
      inPtr.toNat + 8 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq inBs ∗ ptsTo outPtr .full oldOut
  post := fun args rets =>
    let inPtr := (args.getD 0 (.int .w64 0#64)).as64
    let outPtr := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo inPtr dq inBs ∗ ptsTo outPtr .full (deserializeChunk16Bytes 4 inBs) ∗ ⌜rets = []⌝

/-- Call environment assumptions needed by Phases 1+2+3 (`b0..b75`):
    `sym 0` = `memcpy` (`ccId 1`), `sym 1` = `memset` (`ccId 1`),
    and `sym 10` = `deserialize_4` (`ccId 2`). -/
structure Decaps768CpaDecCallsOk (envCtx : Arm64EnvCtx) (dqCt1 : Dfrac) : Prop where
  memcpy_uninit_ok : ∀ (srcBs : List (BitVec 8)),
    envCtx.calls 0 1 (decaps768MemcpyUninitV4Spec 1 dqCt1 srcBs)
  memcpy_full_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  memset_full_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 1 1 (decaps768MemsetFullV4Spec 1 dstBs)
  deserialize4_ok : ∀ inBs oldOut : List (BitVec 8),
    envCtx.calls 10 2 (decaps768Deserialize4V4Spec 2 .full inBs oldOut)

/-- Read-only symbol address bindings used in Phases 1+2+3 (`b0..b75`). -/
structure Decaps768CpaDecSymsOk (envCtx : Arm64EnvCtx)
    (ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
     ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr : BitVec 64) : Prop where
  sym2 : envCtx.symAddr 2 = ro3c0Ptr
  sym3 : envCtx.symAddr 3 = cst18Ptr
  sym4 : envCtx.symAddr 4 = cst20Ptr
  sym5 : envCtx.symAddr 5 = cst28Ptr
  sym6 : envCtx.symAddr 6 = cst30Ptr
  sym7 : envCtx.symAddr 7 = zetasPtr
  sym8 : envCtx.symAddr 8 = ro3d0Ptr
  sym9 : envCtx.symAddr 9 = ro3e0Ptr
  sym11 : envCtx.symAddr 11 = zetasPtr + 134#64
  sym12 : envCtx.symAddr 12 = ro3f0Ptr
  sym13 : envCtx.symAddr 13 = zetasPtr + 248#64
  sym14 : envCtx.symAddr 14 = ro400Ptr
  sym15 : envCtx.symAddr 15 = zetasPtr + 124#64
  sym16 : envCtx.symAddr 16 = ro410Ptr
  sym17 : envCtx.symAddr 17 = ro420Ptr

/-- Persistent read-only memory resources consumed in Phases 1+2+3 (`b0..b75`). -/
@[expose] def Decaps768CpaDecRoMem
    (ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
     ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr : BitVec 64)
    (dqZ : Dfrac) : SepProp :=
  ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗
  ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗
  ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗
  ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗
  ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗
  ptsTo zetasPtr dqZ zetasAtom.bytes ∗
  ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
  ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
  ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
  ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗
  ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
  ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes

/-- Exact 5 entry arguments (`[x22, x23, x25, x28, x29]`) passed from `b75` into `b76`. -/
@[expose] def decaps768B76Args (ab0 dkPtr zetasPtr : BitVec 64) : List Val :=
  [ .int .w64 zetasPtr,
    .int .w64 (dkPtr + 384#64),
    .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64),
    .int .w64 (ab0 + 25856#64) ]

/-- Stack-slice invariant on `alloca 0` (`25792` B at `ab 0`) upon entering block `76`. -/
structure Decaps768CpaDecStack
    (ab0 sretPtr dkPtr : BitVec 64)
    (dkBs ct1Bs ct2Bs m' stack : List (BitVec 8)) : Prop where
  len : stack.length = 25792
  sretPtr_eq : (stack.drop 136).take 8 = AsmCore.leBytes64 sretPtr
  ro400_eq : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes
  ro3f0_eq : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes
  ptr248_eq : (stack.drop 248).take 8 = AsmCore.leBytes64 (ab0 + 22792#64)
  ro3e0_eq : (stack.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes
  ro3d0_eq : (stack.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes
  hpkPtr_eq : (stack.drop 2032).take 8 = AsmCore.leBytes64 (dkPtr + 2336#64)
  zPtr_eq : (stack.drop 2048).take 8 = AsmCore.leBytes64 (dkPtr + 2368#64)
  dkPtr_eq : (stack.drop 2080).take 8 = AsmCore.leBytes64 dkPtr
  ro3c0_eq : (stack.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes
  ct2384_eq : (stack.drop 2384).take 1088 = ct1Bs ++ ct2Bs
  ct3472_eq : (stack.drop 3472).take 1088 = ct1Bs ++ ct2Bs
  mPrime_eq : (stack.drop 20832).take 32 = m'
  mPrime_def : m' = decaps768CpaDecMsg dkBs ct1Bs ct2Bs

/-- O(1) proof that `keptAllocaPlan 25792` is valid for `mlkemV5Decaps768_l1`. -/
theorem decaps768V5_keptPlan_valid :
    checkMem2Reg mlkemV5Decaps768_l1 (keptAllocaPlan 25792) = true := by
  have hA : mlkemV5Decaps768_l1.allocas = [{ size := 25792, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

end

/-! ## Section 1: Private Core Helpers (`MlKemV5SymEngine` Thin Wrappers) -/

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
  (lane16 lane32 lane64 lane8 pack8x16 pack2x64 dup8x16 dup4hLow ext_lane16 ext_lane32
   PolyVec128 lane16_pack8x16 lane16_polyVec128 lane16_dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
  (simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdMla8h simdSshr8h simdTbl16b
   simdTrn1_8h simdTrn1_4s simdTrn2_4s simdUshlElem16
   lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdMla8h lane16_simdTrn1_8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
  (neonPolyNtt16 neonNttStage16 simdMontMul8h nttLayer4VecPair nttLayer2VecPair)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonDecompressLane16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec
  (neonPolyNttMul16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
  (zeroPoly16 cpaDecDiff16 ser1ChunkAt)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
  (decodeAndDecompress_size hwStage6_tbl_eq hwStage7_tbl_eq hwMontMulRuntime_eq neonPolyNtt16_of_stages)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
  (hwBarrett8h hwInvNttLayer2Pair hwInvNttLayer4Pair)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (simdZip1_2d simdZip2_2d simdUshr4s simdUmlal4s simdUshll8h0 simdUshl4h simdIns16
   lane16_simdIns16 lane16_simdUshl4h lane16_simdUshll8h0 lane32_simdUshr4s lane32_simdUmlal4s)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
  (simdXtn4h simdShrn4h16 lane16_simdXtn4h lane16_simdShrn4h16)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
  (decodeCoeff16 getLsbD_decodeCoeff16 decodeCoeff16_chunk_toNat_eq_byteDecodeRaw deserializeChunk16Bytes_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (montZetaAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdUshl8h lane16_simdSqdmulh8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonDecompressLane16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (neonNttStage16_size byteDecodeRaw_size hwMontMul128_eq nttStage8h_vec_pair)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdIns32)

private theorem arm64WpPromotedBlock_of_wpBlockTerm_kept
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Decaps768_l1.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Decaps768_l1.allocas ab ∗ tailPost rets)) (fun o _ => onExit o) blkId args) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost blkId args [] :=
  MlKemV5SymEngine.arm64WpPromotedBlock_kept_intro rfl (by decide) h

private theorem wpBlockTerm_of_arm64WpPromotedBlock_kept
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val} {P : SepProp}
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (h : P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost blkId args []) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Decaps768_l1.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Decaps768_l1.allocas ab ∗ tailPost rets)) (fun o _ => onExit o) blkId args :=
  MlKemV5SymEngine.arm64WpPromotedBlock_kept_elim rfl (by decide) hab h

private abbrev writeSlice (bs : List (BitVec 8)) (off : Nat) (val : List (BitVec 8)) : List (BitVec 8) := updateBytes bs off val

private theorem writeSlice_length {bs val : List (BitVec 8)} {off : Nat} (h : off + val.length ≤ bs.length) :
    (writeSlice bs off val).length = bs.length := MlKemV5SymEngine.updateBytes_length h

private theorem writeSlice_slice_eq {bs val : List (BitVec 8)} {off : Nat} (h : off + val.length ≤ bs.length) :
    ((writeSlice bs off val).drop off).take val.length = val := MlKemV5SymEngine.updateBytes_slice_eq h

private theorem writeSlice_slice_disjoint_left {bs val : List (BitVec 8)} {off p len : Nat} (hle : p + len ≤ off) (hOff : off ≤ bs.length) :
    ((writeSlice bs off val).drop p).take len = (bs.drop p).take len := by
  simp only [writeSlice, updateBytes, List.append_assoc]; have h1 : (bs.take off).length = off := by simp; omega
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h1]; omega), List.take_drop, List.take_take, Nat.min_eq_left hle, ← List.take_drop]

private theorem writeSlice_slice_disjoint_right {bs val : List (BitVec 8)} {off p len : Nat} (hle : off + val.length ≤ p) (hb : off + val.length ≤ bs.length) :
    ((writeSlice bs off val).drop p).take len = (bs.drop p).take len := MlKemV5SymEngine.updateBytes_slice_disjoint hb (Or.inr hle)

private theorem writeSlice_self (bs : List (BitVec 8)) (off len : Nat) (h : off + len ≤ bs.length) :
    writeSlice bs off ((bs.drop off).take len) = bs :=
  MlKemV5SymEngine.updateBytes_noop_of_eq bs _ off (by simp [List.length_take, List.length_drop, Nat.min_eq_left (by omega : len ≤ bs.length - off)])

private theorem ptsTo_slice_split {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (off len : Nat) (h : off + len ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢ ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗ ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)) := by
  rw [MlKemV5SymEngine.ptsTo_split_slice h hB]; exact AtomSep.Entails.refl _

private theorem ptsTo_slice_merge {base : BitVec 64} {dq : Dfrac} {bs val : List (BitVec 8)} (off : Nat) (h : off + val.length ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 off) dq val ∗ ptsTo (base + BitVec.ofNat 64 (off + val.length)) dq (bs.drop (off + val.length))) ⊢ ptsTo base dq (writeSlice bs off val) := by
  rw [MlKemV5SymEngine.ptsTo_merge_slice h hB rfl]; exact AtomSep.Entails.refl _

private def vec128At (bs : List (BitVec 8)) (k : Nat) : BitVec 128 := (Val.decodeLE .w128 ((bs.drop (16 * k)).take 16)).as128

private theorem encodeLE_decodeLE_w128 (cs : List (BitVec 8)) (h : cs.length = 16) :
    Val.encodeLE .w128 (.v128 (Val.decodeLE .w128 cs).as128) = cs := by
  have hEnc := Val.encodeLE_decodeLE .w128 h; have hTy := Val.decodeLE_ty .w128 cs
  cases hv : Val.decodeLE .w128 cs with
  | int _ _ => rw [hv] at hTy; cases hTy
  | bool _ => rw [hv] at hTy; cases hTy
  | v128 x => rw [hv] at hEnc; exact hEnc

private theorem encodeLE_vec128At {bs : List (BitVec 8)} {k : Nat} (h : 16 * k + 16 ≤ bs.length) :
    Val.encodeLE .w128 (.v128 (vec128At bs k)) = (bs.drop (16 * k)).take 16 := encodeLE_decodeLE_w128 _ (by simp; omega)

private theorem symBuf_stack_init (base : BitVec 64) (stack : List (BitVec 8)) (hLen : stack.length = 25792) :
    SymBuf.Matches { base := base, len := 25792, chunk16 := some (vec128At stack) } (.init base .full stack) :=
  ⟨stack, rfl, hLen, show 25792 ≤ 2 ^ 64 by decide, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ k h _ hLt => by cases h; dsimp only at hLt; exact (encodeLE_vec128At (by omega)).symm)⟩

private theorem symBuf_stack_init_cache8 (base : BitVec 64) (stack : List (BitVec 8)) (hLen : stack.length = 25792)
    (off8 : Nat) (v8 : BitVec 64) (hMod : off8 % 8 = 0) (hEnd : off8 + 8 ≤ 25792)
    (hVal : (stack.drop off8).take 8 = Val.encodeLE .w64 (.int .w64 v8)) :
    SymBuf.Matches { base := base, len := 25792, chunk16 := some (vec128At stack), cache8 := [(off8, v8)] } (.init base .full stack) :=
  ⟨stack, rfl, hLen, show 25792 ≤ 2 ^ 64 by decide, (fun _ h => by cases h), (fun _ _ h => by cases h),
   (fun o v h => by
     simp only [lookupNat] at h; split at h
     · rename_i hEq; cases h; rw [← Nat.eq_of_beq_eq_true hEq]; exact ⟨hMod, hEnd, hVal⟩
     · cases h),
   (fun _ k h _ hLt => by cases h; dsimp only at hLt; exact (encodeLE_vec128At (by omega)).symm)⟩

private theorem wpOps_of_arm64WpFuncM_orig
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ arm64WpFuncM envCtx cfg onExit (fun p : List Val × RegEnv => k p.1) (fun _ => AtomSep.emp)
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env [] (fun e r => .ret (e, r)))) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ops env k := by
  have hSound := evalPromotedOps_sound (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg (fun o _ => onExit o)) [] Mem2RegPlan.empty rfl
    (fun p : List Val × RegEnv => k p.1) (fun _ => AtomSep.emp) k (fun e r => .ret (e, r)) ops [] env []
    (by intro v; simp [absEnvGet, AbsPtr.matches]) (by simp [RegEnvWf, Mem2RegPlan.empty]) (fun env' regs' _ _ => by change (AtomSep.emp ∗ k env') ⊢ k env'; sep_perm)
  rw [show Mem2RegPlan.empty.fields = [] from rfl, show Mem2RegPlan.empty.retArities = [] from rfl, promoteOps_empty] at hSound
  exact AtomSep.Entails.trans (AtomSep.Entails.trans (by sep_perm : P ⊢ AtomSep.emp ∗ P) (AtomSep.sepConj_mono_right AtomSep.emp h)) hSound

private theorem stepBlk_decaps768
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} (blkId : BlockId) {blk : V4Block} (hBlk : mlkemV5Decaps768_l1.blocks[blkId]? = some blk)
    {args : List Val} {P : SepProp}
    (h : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out : StepOutcome => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) args.reverse [] (fun env' regs' => evalPromotedTerm blk.term env' regs'))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost blkId args [] :=
  MlKemV5SymEngine.arm64WpPromotedBlock_kept_enter decaps768V5_keptPlan_valid hBlk h

private theorem arm64WpFuncM_call_memcpy_stack_lr
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {argVars : List VarId} {rest : List PromotedOp} {env : List Val}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {stack : List (BitVec 8)} {F : SepProp} {srcOff dstOff n : Nat}
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8), envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hStack : stack.length = 25792) (hDisj : srcOff + n ≤ dstOff) (hEnd : dstOff + n ≤ 25792)
    (hArgs : envGetList env argVars = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 n)])
    (hCont : (ptsTo (ab 0) .full (writeSlice stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.int .w64 (ab 0 + BitVec.ofNat 64 dstOff) :: env) regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 0 1 argVars) :: rest) env regs k) := by
  dsimp only [evalPromotedOps]; rw [hArgs]
  exact MlKemV5SymEngine.arm64WpFuncM_call_memcpy_stack (hMemcpy _ _) (by omega) (by omega) (by omega) (by omega) (Or.inr hDisj) hCont

private theorem arm64WpFuncM_call_memcpy_stack_rl
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {argVars : List VarId} {rest : List PromotedOp} {env : List Val}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {stack : List (BitVec 8)} {F : SepProp} {dstOff srcOff n : Nat}
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8), envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hStack : stack.length = 25792) (hDisj : dstOff + n ≤ srcOff) (hEnd : srcOff + n ≤ 25792)
    (hArgs : envGetList env argVars = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 n)])
    (hCont : (ptsTo (ab 0) .full (writeSlice stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.int .w64 (ab 0 + BitVec.ofNat 64 dstOff) :: env) regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 0 1 argVars) :: rest) env regs k) := by
  dsimp only [evalPromotedOps]; rw [hArgs]
  exact MlKemV5SymEngine.arm64WpFuncM_call_memcpy_stack (hMemcpy _ _) (by omega) (by omega) (by omega) (by omega) (Or.inl hDisj) hCont

private theorem arm64WpFuncM_call_memset_stack
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {argVars : List VarId} {rest : List PromotedOp} {env : List Val}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {stack : List (BitVec 8)} {F : SepProp} {dstOff n : Nat}
    (hMemset : ∀ dstBs : List (BitVec 8), envCtx.calls 1 1 (decaps768MemsetFullV4Spec 1 dstBs))
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hStack : stack.length = 25792) (hEnd : dstOff + n ≤ 25792)
    (hArgs : envGetList env argVars = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)])
    (hCont : (ptsTo (ab 0) .full (writeSlice stack dstOff (List.replicate n 0#8)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.int .w64 (ab 0 + BitVec.ofNat 64 dstOff) :: env) regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 1 1 argVars) :: rest) env regs k) := by
  dsimp only [evalPromotedOps]; rw [hArgs]
  exact MlKemV5SymEngine.arm64WpFuncM_call_memset_stack (hMemset _) (by omega) (by omega) (by omega) hCont

private theorem arm64WpFuncM_store_stack
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {w : MemW} {addrVar valVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {stack : List (BitVec 8)} {F : SepProp} {off : Nat} {v : Val}
    (hStack : stack.length = 25792) (hEnd : off + w.bytes ≤ 25792) (hAddr : (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off) (hVal : envGet env valVar = v)
    (hCont : (ptsTo (ab 0) .full (writeSlice stack off (Val.encodeLE w v)) ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.store w addrVar valVar) :: rest) env regs k) := by
  dsimp only [evalPromotedOps]; rw [hAddr, hVal]
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left F (ptsTo_slice_split off w.bytes (by omega) (by omega))) ?_
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((stack.drop off).take w.bytes) ∗
    (ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ F)) ?_
  refine wpFuncM_store_full (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (onExit := fun o _ => onExit o)
    (P := ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ F)
    (by simp [List.length_take, List.length_drop]; omega) ?_
  have hEncLen : (Val.encodeLE w v).length = w.bytes := Val.encodeLE_length w v
  have hM := ptsTo_slice_merge (base := ab 0) (dq := .full) (bs := stack) (val := Val.encodeLE w v) off (by omega) (by omega)
  rw [hEncLen] at hM
  change ((ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ F) ∗ ptsTo (ab 0 + BitVec.ofNat 64 off) .full (Val.encodeLE w v)) ⊢ _
  exact AtomSep.Entails.trans (by sep_perm : _ ⊢ (ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 off) .full (Val.encodeLE w v) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes))) ∗ F)
    (AtomSep.Entails.trans (AtomSep.sepConj_mono_left F hM) hCont)

private theorem arm64WpFuncM_call_deser4_stack
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {argVars : List VarId} {rest : List PromotedOp} {env : List Val}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {stack : List (BitVec 8)} {F : SepProp} {srcOff dstOff : Nat}
    (hDeser : ∀ srcBs oldOut : List (BitVec 8), envCtx.calls 10 2 (decaps768Deserialize4V4Spec 2 .full srcBs oldOut))
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hStack : stack.length = 25792) (hDisj : srcOff + 8 ≤ dstOff) (hEnd : dstOff + 32 ≤ 25792)
    (hArgs : envGetList env argVars = [.int .w64 (ab 0 + BitVec.ofNat 64 srcOff), .int .w64 8#64, .int .w64 (ab 0 + BitVec.ofNat 64 dstOff)])
    (hCont : (ptsTo (ab 0) .full (writeSlice stack dstOff (deserializeChunk16Bytes 4 ((stack.drop srcOff).take 8))) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 10 2 argVars) :: rest) env regs k) := by
  dsimp only [evalPromotedOps]; rw [hArgs]
  rcases MlKemV5SymEngine.ptsTo_split_two_disjoint (base := ab 0) (dq := .full) (bs := stack) (o1 := dstOff) (l1 := 32) (o2 := srcOff) (l2 := 8) (by omega) (by omega) (Or.inr hDisj) (by omega) with ⟨restMem, hSplitEq, hMergeEq⟩
  have hResLen : (deserializeChunk16Bytes 4 ((stack.drop srcOff).take 8)).length = 32 := deserializeChunk16Bytes_length 4 _
  have hPure : (8#64 : BitVec 64) = 8#64 ∧ ((stack.drop srcOff).take 8).length = 8 ∧ ((stack.drop dstOff).take 32).length = 32 ∧
      (ab 0 + BitVec.ofNat 64 srcOff).toNat + 8 ≤ 2 ^ 64 ∧ (ab 0 + BitVec.ofNat 64 dstOff).toNat + 32 ≤ 2 ^ 64 :=
    ⟨rfl, by simp [hStack]; omega, by simp [hStack]; omega, MlKemV5SymEngine.bv64_add_toNat_le hab (by omega), MlKemV5SymEngine.bv64_add_toNat_le hab (by omega)⟩
  change _ ⊢ wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail _
  refine AtomSep.Entails.trans ?_ (wpFuncM_call_intro (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (onExit := fun o _ => onExit o)
    (decaps768Deserialize4V4Spec 2 .full ((stack.drop srcOff).take 8) ((stack.drop dstOff).take 32)) (hDeser _ _) (P := restMem ∗ F) fun retVals => ?_)
  · dsimp only [decaps768Deserialize4V4Spec]
    exact AtomSep.Entails.trans (by rw [hSplitEq]; sep_perm : (ptsTo (ab 0) .full stack ∗ F) ⊢ (AtomSep.emp ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full ((stack.drop srcOff).take 8) ∗ ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full ((stack.drop dstOff).take 32)) ∗ (restMem ∗ F))
      (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (AtomSep.pure_intro hPure)))
  · dsimp only [decaps768Deserialize4V4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    refine AtomSep.Entails.trans (by
      change ((restMem ∗ F) ∗ (ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full ((stack.drop srcOff).take 8) ∗ ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full (deserializeChunk16Bytes 4 ((stack.drop srcOff).take 8)) ∗ ⌜retVals = []⌝)) ⊢ _; sep_perm :
      _ ⊢ ⌜retVals = []⌝ ∗ ((ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full (deserializeChunk16Bytes 4 ((stack.drop srcOff).take 8)) ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full ((stack.drop srcOff).take 8) ∗ restMem) ∗ F)) ?_
    refine AtomSep.pure_sepConj_elim_left fun hRet => ?_; subst hRet; simp only [List.reverse_nil, List.nil_append]
    exact AtomSep.Entails.trans (by dsimp only [writeSlice]; rw [hMergeEq _ hResLen]; exact AtomSep.Entails.refl _ : _ ⊢ ptsTo (ab 0) .full (writeSlice stack dstOff (deserializeChunk16Bytes 4 ((stack.drop srcOff).take 8))) ∗ F) hCont

private theorem lookupNat_none_of_forall_ne {α : Type} {l : List (Nat × α)} {k : Nat} (h : ∀ p ∈ l, p.1 ≠ k) : lookupNat l k = none := by
  cases hLk : lookupNat l k with
  | none => rfl
  | some v => exact absurd rfl (h (k, v) (MlKemV5SymEngine.lookupNat_mem hLk))

private theorem slice_eq_of_chunk16_eq {bs bs' : List (BitVec 8)} (off m : Nat) (h : ∀ j < m, (bs'.drop (off + 16 * j)).take 16 = (bs.drop (off + 16 * j)).take 16) :
    (bs'.drop off).take (16 * m) = (bs.drop off).take (16 * m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 16 * (m + 1) = 16 * m + 16 by omega, List.take_add, List.take_add, List.drop_drop, List.drop_drop, ih fun j hj => h j (by omega), h m (by omega)]

private theorem slice_preserved_of_symBuf_matches {sb : SymBuf} {base : BitVec 64} {stack stack' : List (BitVec 8)} {off m : Nat}
    (hM : sb.Matches (.init base .full stack')) (hLen : stack.length = 25792) (hSbLen : sb.len = 25792) (hCh : sb.chunk16 = some (vec128At stack))
    (hMod : off % 16 = 0) (hEnd : off + 16 * m ≤ 25792) (hDisj : ∀ p ∈ sb.cache16, p.1 < off ∨ off + 16 * m ≤ p.1) :
    (stack'.drop off).take (16 * m) = (stack.drop off).take (16 * m) :=
  slice_eq_of_chunk16_eq off m fun j hj => by
    rcases hM with ⟨bs', hC, _, _, _, _, _, hChunk⟩; injection hC with _ _ hBs; subst hBs
    have hK := hChunk (vec128At stack) (off / 16 + j) hCh (lookupNat_none_of_forall_ne fun p hp => by have := hDisj p hp; omega) (by omega)
    rw [show 16 * (off / 16 + j) = off + 16 * j by omega] at hK; rw [hK, encodeLE_vec128At (by omega), show 16 * (off / 16 + j) = off + 16 * j by omega]

private theorem chunk8_preserved_of_symBuf_matches {sb : SymBuf} {base : BitVec 64} {stack stack' : List (BitVec 8)} {off : Nat}
    (hM : sb.Matches (.init base .full stack')) (hLen : stack.length = 25792) (hSbLen : sb.len = 25792) (hCh : sb.chunk16 = some (vec128At stack))
    (hMod : off % 8 = 0) (hEnd : off + 8 ≤ 25792) (hMiss : lookupNat sb.cache16 (16 * (off / 16)) = none) :
    (stack'.drop off).take 8 = (stack.drop off).take 8 := by
  rcases hM with ⟨bs', hC, _, _, _, _, _, hChunk⟩; injection hC with _ _ hBs; subst hBs
  have hSub := congrArg (fun l => (l.drop (off % 16)).take 8) ((hChunk (vec128At stack) (off / 16) hCh hMiss (by omega)).trans (encodeLE_vec128At (by omega)))
  simpa only [MlKemV5SymEngine.slice_of_slice (show off % 16 + 8 ≤ 16 by omega), show 16 * (off / 16) + off % 16 = off by omega] using hSub

private theorem arm64WpFuncM_pure {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {op : CorePureOp} {argVars : List VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {P : SepProp}
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) :: env) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.pure op argVars) :: rest) env regs k) := hCont

private theorem arm64WpFuncM_load_buf {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {w : MemW} {addrVar : VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : SepProp} {off : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hEnd : off + w.bytes ≤ bs.length) (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hCont : (ptsTo base dq bs ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) regs k)) :
    (ptsTo base dq bs ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.load w addrVar) :: rest) env regs k) := by
  dsimp only [evalPromotedOps]; rw [hAddr]
  have hSp := MlKemV5SymEngine.ptsTo_split_slice (base := base) (dq := dq) (bs := bs) hEnd hB
  refine AtomSep.Entails.trans (by rw [hSp]; sep_perm : (ptsTo base dq bs ∗ F) ⊢ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take w.bytes) ∗ (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) dq (bs.drop (off + w.bytes)) ∗ F)) ?_
  refine wpFuncM_load_ptsTo (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (onExit := fun o _ => onExit o)
    (P := ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) dq (bs.drop (off + w.bytes)) ∗ F) (by simp [List.length_take, List.length_drop]; omega) ?_
  change ((ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) dq (bs.drop (off + w.bytes)) ∗ F) ∗ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take w.bytes)) ⊢ _
  exact AtomSep.Entails.trans (by rw [hSp]; sep_perm) hCont

private theorem arm64WpFuncM_term_br {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {tgt : BlockId} {argVars : List VarId} {env vs : List Val} {P : SepProp}
    (hVs : envGetList env argVars = vs)
    (hNext : P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost tgt vs []) :
    P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out : StepOutcome => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [] env [] (fun env' regs' => evalPromotedTerm (.br tgt argVars) env' regs')) := by
  dsimp only [evalPromotedOps, evalPromotedTerm]; rw [arm64WpFuncM_ret, hVs]; exact hNext

private theorem arm64WpFuncM_term_condBr {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {condVar : VarId} {tb eb : BlockId} {tArgs eArgs : List VarId} {env : List Val} {cond : Bool} {P : SepProp}
    (hCond : envGet env condVar = .bool cond)
    (hNext : if cond then P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost tb (envGetList env tArgs) []
      else P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost eb (envGetList env eArgs) []) :
    P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out : StepOutcome => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [] env [] (fun env' regs' => evalPromotedTerm (.condBr condVar tb tArgs eb eArgs) env' regs')) := by
  dsimp only [evalPromotedOps, evalPromotedTerm]; rw [hCond]; cases cond <;> simpa [Val.asBool, arm64WpFuncM_ret] using hNext

private def PolyOnStack (stack : List (BitVec 8)) (off : Nat) (p : Poly16) : Prop :=
  ∀ j : Fin 32, (stack.drop (off + 16 * j.val)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p j))

private theorem polyOnStack_writeSlice_disjoint_left {stack val : List (BitVec 8)} {off wOff : Nat} {p : Poly16}
    (hP : PolyOnStack stack off p) (hDisj : off + 512 ≤ wOff) (hOff : wOff ≤ stack.length) : PolyOnStack (writeSlice stack wOff val) off p :=
  fun j => (writeSlice_slice_disjoint_left (by omega) hOff).trans (hP j)

private theorem polyOnStack_writeSlice_disjoint_right {stack val : List (BitVec 8)} {off wOff : Nat} {p : Poly16}
    (hP : PolyOnStack stack off p) (hDisj : wOff + val.length ≤ off) (hEnd : wOff + val.length ≤ stack.length) : PolyOnStack (writeSlice stack wOff val) off p :=
  fun j => (writeSlice_slice_disjoint_right (by omega) hEnd).trans (hP j)

private theorem polyOnStack_of_memcpy {stack : List (BitVec 8)} {srcOff dstOff : Nat} {p : Poly16}
    (hLen : stack.length = 25792) (hSrc : srcOff + 512 ≤ 25792) (hDst : dstOff + 512 ≤ 25792) (hP : PolyOnStack stack srcOff p) :
    PolyOnStack (writeSlice stack dstOff ((stack.drop srcOff).take 512)) dstOff p := fun j => by
  have hCopy := writeSlice_slice_eq (bs := stack) (off := dstOff) (val := (stack.drop srcOff).take 512) (by simp [hLen]; omega)
  simp only [List.length_take, List.length_drop, hLen, Nat.min_eq_left (by omega : 512 ≤ 25792 - srcOff)] at hCopy
  have hSub := congrArg (fun l => (l.drop (16 * j.val)).take 16) hCopy
  simp only [MlKemV5SymEngine.slice_of_slice (show 16 * j.val + 16 ≤ 512 by omega)] at hSub; exact hSub.trans (hP j)

private theorem polyOnStack_of_symBuf_preserved {sb : SymBuf} {base : BitVec 64} {stack stack' : List (BitVec 8)} {off : Nat} {p : Poly16}
    (hM : sb.Matches (.init base .full stack')) (hLen : stack.length = 25792) (hSbLen : sb.len = 25792) (hCh : sb.chunk16 = some (vec128At stack))
    (hMod : off % 16 = 0) (hEnd : off + 512 ≤ 25792) (hDisj : ∀ q ∈ sb.cache16, q.1 < off ∨ off + 512 ≤ q.1) (hP : PolyOnStack stack off p) :
    PolyOnStack stack' off p := fun j => by
  simpa only [Nat.mul_one] using (slice_preserved_of_symBuf_matches (off := off + 16 * j.val) (m := 1) hM hLen hSbLen hCh (by omega) (by omega) (fun q hq => by have := hDisj q hq; omega)).trans (hP j)

private theorem wpOps_cons_call_erased_args {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {args : List Val} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp} {spec : V4CallSpec SepProp}
    (hArgs : envGetList env argVars = args) (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val, (P ∗ spec.post args retVals) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre args ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  rw [← hArgs]; exact wpOps_cons_call_erased hCall fun retVals => by rw [hArgs]; exact hRest retVals

/-! ## Section 2: Stage 1 (`b0..b6 -> b7`) -/

open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
  (ExtVal ExtBuf ExtCfg extBases extBases_agree extEnvAllExact ExtBufsMatch
   extBufsMatch_nil extBufsMatch_cons extBufsMatch_nil_elim extBufsMatch_cons_elim
   allocaMapOfBase allocaMapOfBase_sound symMapOfBase symMapOfBase_sound
   stepExtOpsFast stepExtOpsFast_append
   arm64WpFuncM_of_stepExtOpsFast bufFuncMReaches_of_stepExtOpsFast
   bufReaches_br_of_stepExtOpsFast bufReaches_condBr_of_stepExtOpsFast
   StackSeg interpStackSegs interpStackSegs_append stepUninitOpsFast wpOps_of_stepUninitOpsFast
   segsContig stackMatchesSegs materializeStackSegs partitionSegs partitionSegs_interp
   interpBufMem_singleton_init interpBufMem_pair_init interpBufMem_triple_init
   bv64_add_ofNat_add bv64_add_toNat_le)

private meta partial def reduceListWithUntil (stop? : Option Lean.Expr)
    (f : Lean.Expr → Lean.MetaM Lean.Expr) (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Bool) := do
  let isStop (x : Lean.Expr) : Bool :=
    match stop? with
    | some s => x == s
    | none => false
  let rec go (cur : Lean.Expr) (acc : Array Lean.Expr) : Lean.MetaM (Lean.Expr × Array Lean.Expr) := do
    if isStop cur then return (cur, acc)
    let cur ← Lean.Meta.whnf cur
    if isStop cur then return (cur, acc)
    if cur.isAppOfArity ``List.cons 3 then
      let hd ← f (cur.getArg! 1)
      go (cur.getArg! 2) (acc.push hd)
    else
      return (cur, acc)
  let (tl, arr) ← go e #[]
  if arr.isEmpty then return (tl, false)
  let ty := (← Lean.Meta.inferType arr[0]!)
  return (arr.foldr (fun hd t => Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) ty hd t) tl, true)

private meta def reduceListWith (f : Lean.Expr → Lean.MetaM Lean.Expr)
    (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  return (← reduceListWithUntil none f e).1

private meta def reduceStackSegFlat (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  if e.isAppOfArity ``StackSeg.uninit 2 then
    return Lean.mkApp2 (Lean.mkConst ``StackSeg.uninit) (← Lean.Meta.whnf (e.getArg! 0)) (← Lean.Meta.whnf (e.getArg! 1))
  else if e.isAppOfArity ``StackSeg.zero 2 then
    return Lean.mkApp2 (Lean.mkConst ``StackSeg.zero) (← Lean.Meta.whnf (e.getArg! 0)) (← Lean.Meta.whnf (e.getArg! 1))
  else if e.isAppOfArity ``StackSeg.init 3 then
    let off ← Lean.Meta.whnf (e.getArg! 0)
    let len ← Lean.Meta.whnf (e.getArg! 1)
    let bs := e.getArg! 2
    let bs' ← if bs.isAppOfArity ``Val.encodeLE 2 then do
        let w ← Lean.Meta.whnf (bs.getArg! 0)
        let v ← Lean.Meta.whnf (bs.getArg! 1)
        pure (Lean.mkApp2 (Lean.mkConst ``Val.encodeLE) w v)
      else pure bs
    return Lean.mkApp3 (Lean.mkConst ``StackSeg.init) off len bs'
  else return e

private meta def reduceExtValFlat (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  if e.isAppOfArity ``ExtVal.ptr 2 then
    return Lean.mkApp2 (Lean.mkConst ``ExtVal.ptr) (← Lean.Meta.whnf (e.getArg! 0)) (← Lean.Meta.whnf (e.getArg! 1))
  else return e

private meta def reduceSlotEntryFlat (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  if e.isAppOfArity ``Prod.mk 4 then
    let off ← Lean.Meta.whnf (e.getArg! 2)
    let p2 ← Lean.Meta.whnf (e.getArg! 3)
    if p2.isAppOfArity ``Prod.mk 4 then
      let w ← Lean.Meta.whnf (p2.getArg! 2)
      let ev ← reduceExtValFlat (p2.getArg! 3)
      let p2' := Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) (p2.getArg! 0) (p2.getArg! 1) w ev
      return Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) (e.getArg! 0) (e.getArg! 1) off p2'
  return e

private meta def reduceNatPairFlat (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  if e.isAppOfArity ``Prod.mk 4 then
    return Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero])
      (e.getArg! 0) (e.getArg! 1) (← Lean.Meta.whnf (e.getArg! 2)) (← Lean.Meta.whnf (e.getArg! 3))
  return e

private meta def reduceExtBufFlat (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  if e.isAppOfArity ``ExtBuf.mk 8 then
    let base ← Lean.Meta.whnf (e.getArg! 0)
    let len ← Lean.Meta.whnf (e.getArg! 1)
    let dq ← Lean.Meta.whnf (e.getArg! 2)
    let cb ← Lean.Meta.whnf (e.getArg! 3)
    let rc ← Lean.Meta.whnf (e.getArg! 4)
    let ch ← Lean.Meta.whnf (e.getArg! 5)
    let slots ← reduceListWith reduceSlotEntryFlat (e.getArg! 6)
    let clob ← reduceListWith reduceNatPairFlat (e.getArg! 7)
    return Lean.mkAppN (Lean.mkConst ``ExtBuf.mk) #[base, len, dq, cb, rc, ch, slots, clob]
  else return e

private meta def evalPairStepCore (hName senvName bufName : Lean.Ident) (e : Lean.Syntax)
    (bufTy : Lean.Expr) (reduceBuf : Lean.Expr → Lean.MetaM Lean.Expr) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let eExpr ← Lean.Elab.Tactic.elabTerm e none
    let w ← Lean.Meta.whnf eExpr
    if !w.isAppOfArity ``Option.some 2 then
      throwError "eval_pair_fast: expression did not reduce to `Option.some`: {w}"
    let pair ← Lean.Meta.whnf (w.getArg! 1)
    if !pair.isAppOfArity ``Prod.mk 4 then
      throwError "eval_pair_fast: inner value did not reduce to `Prod.mk`: {pair}"
    let senvFlat ← reduceListWith reduceExtValFlat (pair.getArg! 2)
    let bufFlat ← reduceListWith reduceBuf (pair.getArg! 3)
    let listExtVal := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``ExtVal)
    let listBuf := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) bufTy
    let g ← Lean.Elab.Tactic.getMainGoal
    let (_, g) ← g.let senvName.getId senvFlat (some listExtVal)
    let (_, g) ← g.let bufName.getId bufFlat (some listBuf)
    Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.withMainContext do
      let lctx ← Lean.getLCtx
      let some dSenv := lctx.findFromUserName? senvName.getId | throwError "missing senv"
      let some dBuf := lctx.findFromUserName? bufName.getId | throwError "missing buf"
      let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) listExtVal listBuf
      let rhs := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) prodTy
        (Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero])
          listExtVal listBuf dSenv.toExpr dBuf.toExpr)
      let eqTy ← Lean.Meta.mkEq eExpr rhs
      let prf ← Lean.Meta.mkEqRefl rhs
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g) ← g.note hName.getId prf eqTy
      Lean.Elab.Tactic.replaceMainGoal [g]

local elab "eval_uninit_fast " hName:ident senvName:ident segsName:ident " : " e:term : tactic =>
  evalPairStepCore hName senvName segsName e (Lean.mkConst ``StackSeg) reduceStackSegFlat

local elab "eval_ext_fast " hName:ident senvName:ident ebufsName:ident " : " e:term : tactic =>
  evalPairStepCore hName senvName ebufsName e (Lean.mkConst ``ExtBuf) reduceExtBufFlat

private meta partial def collectListElems (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Array Lean.Expr) := do
  let rec go (cur : Lean.Expr) (acc : Array Lean.Expr) : Lean.MetaM (Lean.Expr × Array Lean.Expr) := do
    let w ← Lean.Meta.whnf cur
    if w.isAppOfArity ``List.cons 3 then go (w.getArg! 2) (acc.push (w.getArg! 1))
    else if w.isAppOfArity ``List.nil 1 then return (w.getArg! 0, acc)
    else throwError "collectListElems: not a concrete list: {w}"
  go e #[]

private meta def mkExprList (ty : Lean.Expr) (elems : Array Lean.Expr) : Lean.Expr :=
  elems.foldr (fun hd tl => Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) ty hd tl)
    (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) ty)

private theorem stepExtOpsFast_drop_split
    {ecfg : ExtCfg} {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {ops : List Op} {start len : Nat} {senv₀ senv₁ senv₂ : List ExtVal} {ebufs₀ ebufs₁ ebufs₂ : List ExtBuf}
    (h1 : stepExtOpsFast ecfg symMap allocaMap ((ops.drop start).take len) senv₀ ebufs₀ = some (senv₁, ebufs₁))
    (h2 : stepExtOpsFast ecfg symMap allocaMap (ops.drop (start + len)) senv₁ ebufs₁ = some (senv₂, ebufs₂)) :
    stepExtOpsFast ecfg symMap allocaMap (ops.drop start) senv₀ ebufs₀ = some (senv₂, ebufs₂) := by
  rw [← List.take_append_drop len (ops.drop start), stepExtOpsFast_append, h1]
  dsimp only [Option.bind]; rw [List.drop_drop]; exact h2

private meta def evalChunkedTactic (stepFn dropSplitFn : Lean.Name) (valTy bufTy : Lean.Expr)
    (redVal : Lean.Expr → Lean.MetaM Lean.Expr)
    (redBufs : Lean.Expr → Lean.MVarId → Array (Option Lean.Expr) → Lean.MetaM (Lean.Expr × Lean.MVarId × Array (Option Lean.Expr)))
    (chunkSize : Nat) (shareSenvTail : Bool)
    (hName senvName bufsName : Lean.Ident) (prefixArgs : Array Lean.Expr) (opsE senv0E bufs0E : Lean.Expr) :
    Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let (opTy, opArr) ← collectListElems opsE
    let nOps := opArr.size
    let senvTy := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) valTy
    let bufsTy := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) bufTy
    let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) senvTy bufsTy
    let mut g ← Lean.Elab.Tactic.getMainGoal
    if nOps ≤ chunkSize then
      let callE := Lean.mkAppN (Lean.mkConst stepFn) (prefixArgs ++ #[opsE, senv0E, bufs0E])
      let w ← Lean.Meta.whnf callE
      if !w.isAppOfArity ``Option.some 2 then throwError "eval_chunked: single chunk not Option.some: {w}"
      let pair ← Lean.Meta.whnf (w.getArg! 1)
      if !pair.isAppOfArity ``Prod.mk 4 then throwError "eval_chunked: single chunk not Prod.mk: {pair}"
      let stopSe? := if shareSenvTail && senv0E.isFVar then some senv0E else none
      let (senvFlat, _) ← reduceListWithUntil stopSe? redVal (pair.getArg! 2)
      let (bufsFlat, g', _) ← redBufs (pair.getArg! 3) g #[]
      g := g'
      let (fSe, g') ← g.let senvName.getId senvFlat (some senvTy)
      let (fSb, g') ← g'.let bufsName.getId bufsFlat (some bufsTy)
      Lean.Elab.Tactic.replaceMainGoal [g']
      Lean.Elab.Tactic.withMainContext do
        let finalRhs := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) prodTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) senvTy bufsTy (Lean.mkFVar fSe) (Lean.mkFVar fSb))
        let fullEqTy ← Lean.Meta.mkEq callE finalRhs
        let prf ← Lean.Meta.mkEqRefl finalRhs
        let g ← Lean.Elab.Tactic.getMainGoal
        let (_, g) ← g.note hName.getId prf fullEqTy
        Lean.Elab.Tactic.replaceMainGoal [g]
    else
      let mut starts : Array Nat := #[]
      let mut st := 0
      while st < nOps do
        starts := starts.push st
        st := st + chunkSize
      let nChunks := starts.size
      let mut seVars : Array Lean.Expr := #[senv0E]
      let mut sbVars : Array Lean.Expr := #[bufs0E]
      let mut chunkPrfs : Array Lean.Expr := #[]
      let mut prevC16 : Array (Option Lean.Expr) := #[]
      for idx in [0:nChunks] do
        let start := starts[idx]!
        let isLast := idx + 1 == nChunks
        let dropE := Lean.mkApp3 (Lean.mkConst ``List.drop [Lean.Level.zero]) opTy (Lean.mkNatLit start) opsE
        let cOps := if isLast then dropE
          else Lean.mkApp3 (Lean.mkConst ``List.take [Lean.Level.zero]) opTy (Lean.mkNatLit chunkSize) dropE
        let curSe := seVars[idx]!
        let curSb := sbVars[idx]!
        let (fSe, fSb, hChunk, gNext, nextC16) ← g.withContext do
          let callE := Lean.mkAppN (Lean.mkConst stepFn) (prefixArgs ++ #[cOps, curSe, curSb])
          let w ← Lean.Meta.whnf callE
          if !w.isAppOfArity ``Option.some 2 then throwError "eval_chunked: chunk {idx} not Option.some: {w}"
          let pair ← Lean.Meta.whnf (w.getArg! 1)
          if !pair.isAppOfArity ``Prod.mk 4 then throwError "eval_chunked: chunk {idx} not Prod.mk: {pair}"
          let stopSe? := if (shareSenvTail || !isLast) && curSe.isFVar then some curSe else none
          let (senvFlat, _) ← reduceListWithUntil stopSe? redVal (pair.getArg! 2)
          let (bufsFlat, g1, nextC16) ← redBufs (pair.getArg! 3) g prevC16
          let seNm := if isLast then senvName.getId else Lean.Name.mkSimple s!"_cse{idx}"
          let sbNm := if isLast then bufsName.getId else Lean.Name.mkSimple s!"_csb{idx}"
          let (fSeId, g2) ← g1.let seNm senvFlat (some senvTy)
          let (fSbId, g3) ← g2.let sbNm bufsFlat (some bufsTy)
          let fSe := Lean.mkFVar fSeId
          let fSb := Lean.mkFVar fSbId
          let rhs := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) prodTy
            (Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) senvTy bufsTy fSe fSb)
          let prf ← Lean.Meta.mkEqRefl rhs
          pure (fSe, fSb, prf, g3, nextC16)
        g := gNext
        prevC16 := nextC16
        seVars := seVars.push fSe
        sbVars := sbVars.push fSb
        chunkPrfs := chunkPrfs.push hChunk
      Lean.Elab.Tactic.replaceMainGoal [g]
      Lean.Elab.Tactic.withMainContext do
        let finalSe := seVars[nChunks]!
        let finalSb := sbVars[nChunks]!
        let mut accPrf := chunkPrfs[nChunks - 1]!
        for rev in [0:nChunks - 1] do
          let idx := nChunks - 2 - rev
          let start := starts[idx]!
          accPrf := Lean.mkAppN (Lean.mkConst dropSplitFn)
            (prefixArgs ++ #[opsE, Lean.mkNatLit start, Lean.mkNatLit chunkSize,
              seVars[idx]!, seVars[idx + 1]!, finalSe,
              sbVars[idx]!, sbVars[idx + 1]!, finalSb,
              chunkPrfs[idx]!, accPrf])
        let fullCall := Lean.mkAppN (Lean.mkConst stepFn) (prefixArgs ++ #[opsE, senv0E, bufs0E])
        let finalRhs := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) prodTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) senvTy bufsTy finalSe finalSb)
        let fullEqTy ← Lean.Meta.mkEq fullCall finalRhs
        let g ← Lean.Elab.Tactic.getMainGoal
        let (_, g) ← g.note hName.getId accPrf fullEqTy
        Lean.Elab.Tactic.replaceMainGoal [g]

private meta def reduceExtBufsSimple (e : Lean.Expr) (g : Lean.MVarId)
    (prev : Array (Option Lean.Expr)) : Lean.MetaM (Lean.Expr × Lean.MVarId × Array (Option Lean.Expr)) := do
  let flat ← reduceListWith reduceExtBufFlat e
  return (flat, g, prev)

local elab "eval_ext_chunked " hName:ident senvName:ident ebufsName:ident " : "
    ecfgT:term " , " symMapT:term " , " allocaMapT:term " , " opsT:term " , " senvT:term " , " ebufsT:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let ecfgE ← Lean.Elab.Tactic.elabTerm ecfgT none; let symMapE ← Lean.Elab.Tactic.elabTerm symMapT none
    let allocaMapE ← Lean.Elab.Tactic.elabTerm allocaMapT none; let opsE ← Lean.Elab.Tactic.elabTerm opsT none
    let senv0E ← Lean.Elab.Tactic.elabTerm senvT none; let ebufs0E ← Lean.Elab.Tactic.elabTerm ebufsT none
    evalChunkedTactic ``MlKemV5SymEngine.stepExtOpsFast ``stepExtOpsFast_drop_split (Lean.mkConst ``ExtVal) (Lean.mkConst ``ExtBuf)
      reduceExtValFlat reduceExtBufsSimple 10 false hName senvName ebufsName #[ecfgE, symMapE, allocaMapE] opsE senv0E ebufs0E

private theorem extValIsExact_val (v : Val) : MlKemV5SymEngine.extValIsExact (.val v) = true := rfl
private theorem extValIsExact_ptr (b : Nat) (o : Nat) : MlKemV5SymEngine.extValIsExact (.ptr b o) = true := rfl

private def extEnvGet : List ExtVal → Nat → ExtVal
  | [], _ => .val (.int .w64 0#64)
  | v :: _, 0 => v
  | _ :: tl, n + 1 => extEnvGet tl n

private theorem envGet_map_extVal {bases : Nat → BitVec 64} {senv : List ExtVal} {k : Nat} {ev : ExtVal}
    (h : extEnvGet senv k = ev) :
    envGet (senv.map (ExtVal.eval bases)) k = ev.eval bases := by
  cases h; unfold envGet; induction senv generalizing k with
  | nil => cases k <;> rfl
  | cons a tl ih => cases k with | zero => rfl | succ n => exact ih

private theorem envGetList_map_extVal {bases : Nat → BitVec 64} {senv : List ExtVal} {ks : List Nat} {evs : List ExtVal}
    (h : ks.map (extEnvGet senv) = evs) :
    envGetList (senv.map (ExtVal.eval bases)) ks = evs.map (ExtVal.eval bases) := by
  cases h; unfold envGetList; induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg₂ List.cons (envGet_map_extVal rfl) ih

private theorem envGetList_cons3_map_extVal {bases : Nat → BitVec 64} {a b c : Val}
    {senv : List ExtVal} {ks : List Nat} {evs : List ExtVal}
    (h : ks.map (extEnvGet (ExtVal.val a :: ExtVal.val b :: ExtVal.val c :: senv)) = evs) :
    envGetList (a :: b :: c :: senv.map (ExtVal.eval bases)) ks = evs.map (ExtVal.eval bases) :=
  envGetList_map_extVal (senv := ExtVal.val a :: ExtVal.val b :: ExtVal.val c :: senv) h

private theorem extValIsExact_getD : ∀ {l : List ExtVal}, extEnvAllExact l = true → ∀ i,
    MlKemV5SymEngine.extValIsExact (l.getD i (.val (.int .w64 0#64))) = true
  | [], _, _ => rfl
  | _ :: _, h, 0 => by simp only [extEnvAllExact, Bool.and_eq_true] at h; exact h.1
  | _ :: xs, h, i + 1 => by simp only [extEnvAllExact, Bool.and_eq_true] at h; exact extValIsExact_getD h.2 i

private theorem extEnvAllExact_drop : ∀ {l : List ExtVal}, extEnvAllExact l = true → ∀ n, extEnvAllExact (l.drop n) = true
  | _, h, 0 => h
  | [], _, _ + 1 => rfl
  | _ :: xs, h, n + 1 => by simp only [extEnvAllExact, Bool.and_eq_true] at h; exact extEnvAllExact_drop h.2 n

private theorem extBuf_matches_init_elim {bases : Nat → BitVec 64} {eb : ExtBuf} {c : BufCell} (h : eb.Matches bases c) :
    ∃ bs, c = .init eb.base eb.dq bs ∧ bs.length = eb.len ∧ eb.Matches bases (.init eb.base eb.dq bs) := by
  rcases h with ⟨bs, rfl, hL, hRest⟩; exact ⟨bs, rfl, hL, bs, rfl, hL, hRest⟩

private theorem extBuf_constBytes_eq {bases : Nat → BitVec 64} {eb : ExtBuf} {bs bs' : List (BitVec 8)}
    (h : eb.Matches bases (.init eb.base eb.dq bs')) (hCb : eb.constBytes = some bs)
    (hLen : bs.length = eb.len) (hEmpty : eb.clobbered = []) : bs' = bs := by
  have hL : bs'.length = eb.len := by obtain ⟨_, hEq, hL', _⟩ := extBuf_matches_init_elim h; cases hEq; exact hL'
  have hSl := h.get_untouched (qOff := 0) (qLen := eb.len) hCb (by rw [hEmpty]; rfl)
  simp only [List.drop_zero] at hSl; rw [List.take_of_length_le hL.le, List.take_of_length_le hLen.le] at hSl; exact hSl

private theorem extBuf_matches_ro64 {bases : Nat → BitVec 64} {base : BitVec 64} {bs : List (BitVec 8)} {w : BitVec 64}
    (hLen : bs.length = 8) (hBs : bs = Val.encodeLE .w64 (.int .w64 w)) :
    ExtBuf.Matches bases { base := base, len := 8, dq := .discarded, constBytes := some bs, readConst := false, slots := [(0, .w64, .val (.int .w64 w))] } (.init base .discarded bs) := by
  simpa [hLen] using ExtBuf.Matches.init_slots (bases := bases) (base := base) (dq := .discarded) (bs := bs)
    (slots := [(0, .w64, .val (.int .w64 w))]) (by omega) fun o mw ev hMem => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl, rfl⟩
      exact ⟨by dsimp [MemW.bytes]; omega, by dsimp [MemW.bytes]; rw [List.drop_zero, List.take_of_length_le (by omega), hBs, Val.decodeLE_encodeLE .w64 rfl]; rfl⟩

private theorem extBuf_matches_ro128 {bases : Nat → BitVec 64} {base : BitVec 64} {bs : List (BitVec 8)} {w : BitVec 128}
    (hLen : bs.length = 16) (hBs : bs = Val.encodeLE .w128 (.v128 w)) :
    ExtBuf.Matches bases { base := base, len := 16, dq := .discarded, constBytes := some bs, readConst := false, slots := [(0, .w128, .val (.v128 w))] } (.init base .discarded bs) := by
  simpa [hLen] using ExtBuf.Matches.init_slots (bases := bases) (base := base) (dq := .discarded) (bs := bs)
    (slots := [(0, .w128, .val (.v128 w))]) (by omega) fun o mw ev hMem => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl, rfl⟩
      exact ⟨by dsimp [MemW.bytes]; omega, by dsimp [MemW.bytes]; rw [List.drop_zero, List.take_of_length_le (by omega), hBs, Val.decodeLE_encodeLE .w128 rfl]; rfl⟩

private theorem allDisjoint_of_range {clob : List (Nat × Nat)} {lo hi qOff qLen : Nat}
    (hRange : clob.all (fun p => decide (lo ≤ p.1 ∧ p.1 + p.2 ≤ hi)) = true) (hDisj : qOff + qLen ≤ lo ∨ hi ≤ qOff) :
    MlKemV5SymEngine.allDisjoint clob qOff qLen = true := by
  unfold MlKemV5SymEngine.allDisjoint; rw [List.all_eq_true] at hRange ⊢; intro p hp
  have hP := decide_eq_true_eq.mp (hRange p hp); exact (MlKemV5SymEngine.disjointRange_iff qOff qLen p.1 p.2).mpr (by omega)

local elab "eval_part_fast " hName:ident pLName:ident pMName:ident pRName:ident " : " e:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let eExpr ← Lean.Elab.Tactic.elabTerm e none
    let t1 ← Lean.Meta.whnf eExpr; let t2 ← Lean.Meta.whnf (t1.getArg! 3)
    let pLFlat ← reduceListWith reduceStackSegFlat (t1.getArg! 2)
    let pMFlat ← reduceListWith reduceStackSegFlat (t2.getArg! 2)
    let pRFlat ← reduceListWith reduceStackSegFlat (t2.getArg! 3)
    let listSeg := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``StackSeg)
    let g ← Lean.Elab.Tactic.getMainGoal
    let (_, g) ← g.let pLName.getId pLFlat (some listSeg); let (_, g) ← g.let pMName.getId pMFlat (some listSeg)
    let (_, g) ← g.let pRName.getId pRFlat (some listSeg); Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.withMainContext do
      let lctx ← Lean.getLCtx
      let some dL := lctx.findFromUserName? pLName.getId | throwError "missing pL"
      let some dM := lctx.findFromUserName? pMName.getId | throwError "missing pM"
      let some dR := lctx.findFromUserName? pRName.getId | throwError "missing pR"
      let innerTy := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) listSeg listSeg
      let inner := Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) listSeg listSeg dM.toExpr dR.toExpr
      let rhs := Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) listSeg innerTy dL.toExpr inner
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g) ← g.note hName.getId (← Lean.Meta.mkEqRefl rhs) (← Lean.Meta.mkEq eExpr rhs)
      Lean.Elab.Tactic.replaceMainGoal [g]

private abbrev ecfgPlain : ExtCfg := { align0 := false, allowAny := false }
private abbrev alloca0Ext : AllocaId → Int → Option ExtVal := allocaMapOfBase (fun s => if s == 0 then some (.ptr 0 0) else none)

private theorem alloca0Ext_sound {bases : Nat → BitVec 64} {ab : AllocaId → BitVec 64} (h0 : bases 0 = ab 0) :
    ∀ slot off ev, alloca0Ext slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
  allocaMapOfBase_sound fun slot ev h => by
    split at h
    · rename_i hEq; cases h; rw [beq_iff_eq.mp hEq]; simp [ExtVal.Matches, h0]
    · cases h

private theorem cond_mul_lt16 {step c : Nat} (hStep : 0 < step) (hLim : step * 16 < 2 ^ 64) (hc : c < 16) :
    (!(((BitVec.ofNat 64 (step * c) + BitVec.ofNat 64 step) - BitVec.ofNat 64 (step * 16)) == 0#64)) = decide (c + 1 < 16) := by
  rw [show BitVec.ofNat 64 (step * c) + BitVec.ofNat 64 step = BitVec.ofNat 64 (step * (c + 1)) by rw [← BitVec.ofNat_add]; congr 1]
  by_cases h16 : c + 1 = 16
  · rw [h16]; simp
  · have hNe : BitVec.ofNat 64 (step * (c + 1)) - BitVec.ofNat 64 (step * 16) ≠ 0#64 := fun heq => by
      have h1 : BitVec.ofNat 64 (step * (c + 1)) = BitVec.ofNat 64 (step * 16) := by rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (step * (c + 1))) (BitVec.ofNat 64 (step * 16)), heq, BitVec.zero_add]
      have h2 := congrArg BitVec.toNat h1; simp only [BitVec.toNat_ofNat] at h2
      have hMul : step * (c + 1) < step * 16 := Nat.mul_lt_mul_of_pos_left (by omega) hStep
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hLim] at h2; omega
    simp [beq_false_of_ne hNe, show c + 1 < 16 by omega]

private theorem cond_mul_succ_lt16 (step : Nat) {c : Nat} (hStep : 0 < step) (hLim : step * 16 < 2 ^ 64) (hc : c < 16) :
    (!(BitVec.ofNat 64 (step * (c + 1)) - BitVec.ofNat 64 (step * 16) == 0#64)) = decide (c + 1 < 16) := by
  simpa only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add] using cond_mul_lt16 hStep hLim hc

private def decapsBlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList mlkemV5Decaps768_l1.blocks

private def decapsBlk (k : Nat) : V4Block :=
  (decapsBlkTree.get? k).getD ⟨[], [], .unreachable⟩

private theorem decaps768_blk_eq (k : Nat) (hk : (decapsBlkTree.get? k).isSome = true := by rfl) :
    mlkemV5Decaps768_l1.blocks[k]? = some (decapsBlk k) := by
  rw [show mlkemV5Decaps768_l1.blocks[k]? = decapsBlkTree.get? k by
    simp only [decapsBlkTree, MlKemV5SymEngine.get?_idxTreeOfList]]
  unfold decapsBlk
  cases h : decapsBlkTree.get? k with
  | none => rw [h] at hk; cases hk
  | some blk => rfl

private theorem interpBufMem_nil : interpBufMem arm64V4Arch.logic [] = AtomSep.emp := rfl

private theorem arm64WpFuncM_step_pure_ext {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List ExtVal} {regs : RegEnv} {bases : Nat → BitVec 64} {symMap : SymId → Int → Option ExtVal}
    {allocaMap : AllocaId → Int → Option ExtVal} {k : List Val → RegEnv → FuncM α} {P : SepProp}
    (hSym : ∀ s addend ev, symMap s addend = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hEx0 : extEnvAllExact senv = true) (hEx1 : extEnvAllExact senv' = true)
    (hStep : stepExtOpsFast ecfgPlain symMap allocaMap ops senv [] = some (senv', []))
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (ExtVal.eval bases)) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (ExtVal.eval bases)) regs k) := by
  refine AtomSep.Entails.trans (by rw [interpBufMem_nil]; sep_perm : P ⊢ interpBufMem arm64V4Arch.logic [] ∗ P) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun _ _ h => by cases h) hSym hAlloca hEx0 hEx1 hStep (extBufsMatch_nil _) fun m' hM' => ?_
  cases extBufsMatch_nil_elim hM'; exact AtomSep.Entails.trans (by rw [interpBufMem_nil]; sep_perm) hCont

private theorem ro3c0_len : libcrux_ml_kem_cst16_off3c0Atom.bytes.length = 16 := by decide

private structure B0OutStack (ab0 sretPtr dkPtr : BitVec 64) (ct1Bs ct2Bs stack : List (BitVec 8)) : Prop where
  len : stack.length = 25792
  sret_eq : (stack.drop 136).take 8 = AsmCore.leBytes64 sretPtr
  ptr248_eq : (stack.drop 248).take 8 = AsmCore.leBytes64 (ab0 + 22792#64)
  hpkPtr_eq : (stack.drop 2032).take 8 = AsmCore.leBytes64 (dkPtr + 2336#64)
  zPtr_eq : (stack.drop 2048).take 8 = AsmCore.leBytes64 (dkPtr + 2368#64)
  ct2384_eq : (stack.drop 2384).take 1088 = ct1Bs ++ ct2Bs
  ct3472_eq : (stack.drop 3472).take 1088 = ct1Bs ++ ct2Bs

private def b1EntryArgs (ab0 dkPtr : BitVec 64) : List Val :=
  [ .int .w64 0#64, .int .w64 (ab0 + 8192#64), .int .w64 (dkPtr + 384#64), .int .w64 dkPtr, .int .w64 (dkPtr + 384#64),
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .v128 0xfffc0000fffc0000fffc0000fffc0000#128, .v128 0#128, .v128 0x0b0a0a09080707060504040302010100#128 ]

private def b0Senv52 (dkPtr : BitVec 64) (u : Nat → ExtVal) (rest : List ExtVal) : List ExtVal :=
  [ .ptr 1 64, u 1, u 2, u 3, .ptr 0 21096, u 5, .ptr 1 0, u 7, u 8, u 9, u 10, u 11, u 12, u 13, u 14,
    .val (.int .w64 (dkPtr + 384#64)), u 16, .val (.int .w64 (dkPtr + 384#64)), u 18, .ptr 0 20832, u 20, u 21,
    .val (.int .w64 dkPtr), u 23, .ptr 0 22528, u 25, u 26, u 27, u 28, u 29, u 30, u 31,
    u 32, u 33, u 34, u 35, u 36, u 37, u 38, u 39, u 40, u 41, .ptr 0 25856 ] ++ rest

private theorem polyOnStack_of_slice512_eq {s1 s2 : List (BitVec 8)} {off : Nat} {p : Poly16}
    (hU : (s2.drop off).take 512 = (s1.drop off).take 512) (hP : PolyOnStack s1 off p) : PolyOnStack s2 off p := fun j => by
  have hSub := congrArg (fun l => (l.drop (16 * j.val)).take 16) hU
  simp only [MlKemV5SymEngine.slice_of_slice (show 16 * j.val + 16 ≤ 512 by omega)] at hSub
  exact hSub.trans (hP j)

private theorem arm64WpFuncM_step_single_ext {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp} {F : SepProp}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List ExtVal} {eb0 eb' : ExtBuf}
    {bases : Nat → BitVec 64} {bs0 : List (BitVec 8)} {dq : Dfrac} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBase : eb0.base = bases 0)
    (hEx0 : extEnvAllExact senv = true) (hEx' : extEnvAllExact senv' = true)
    (hStep : stepExtOpsFast ecfgPlain (fun _ _ => none) alloca0Ext ops senv [eb0] = some (senv', [eb']))
    (hAlloca : bases 0 = ab 0)
    (hM0 : eb0.Matches bases (.init (bases 0) dq bs0))
    (hCont : ∀ bs', bs'.length = eb'.len → eb'.Matches bases (.init eb'.base eb'.dq bs') →
      (ptsTo eb'.base eb'.dq bs' ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (ExtVal.eval bases)) regs k)) :
    (ptsTo (bases 0) dq bs0 ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (ExtVal.eval bases)) regs k) := by
  refine AtomSep.Entails.trans (by rw [interpBufMem_singleton_init]; exact AtomSep.Entails.refl _ : _ ⊢ interpBufMem arm64V4Arch.logic [.init (bases 0) dq bs0] ∗ F) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun i eb h => by rcases i with _ | i <;> simp at h; subst h; exact hBase)
    (fun _ _ _ h => by cases h) (alloca0Ext_sound hAlloca) hEx0 hEx' hStep (extBufsMatch_cons hM0 (extBufsMatch_nil _)) fun m' hM' => ?_
  rcases extBufsMatch_cons_elim hM' with ⟨c1, mT, rfl, hC1, hMT⟩; cases extBufsMatch_nil_elim hMT
  rcases extBuf_matches_init_elim hC1 with ⟨bs', rfl, hL', hC1'⟩
  rw [interpBufMem_singleton_init]; exact hCont bs' hL' hC1'

private theorem ebSt2096_matches {bases : Nat → BitVec 64} {ab0 : BitVec 64} {stack : List (BitVec 8)}
    (hLen : stack.length = 25792)
    (h2096 : (stack.drop 2096).take 16 = Val.encodeLE .w128 (.v128 0x0b0a0a09080707060504040302010100#128)) :
    ExtBuf.Matches bases { base := ab0, len := 25792, constBytes := some stack, readConst := false, slots := [(2096, .w128, .val (.v128 0x0b0a0a09080707060504040302010100#128))] } (.init ab0 .full stack) := by
  simpa [hLen] using ExtBuf.Matches.init_slots (bases := bases) (base := ab0) (dq := .full) (bs := stack)
    (slots := [(2096, .w128, .val (.v128 0x0b0a0a09080707060504040302010100#128))]) (by omega) fun o w ev hMem => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl, rfl⟩
      exact ⟨by dsimp [MemW.bytes]; omega, by dsimp [MemW.bytes]; rw [h2096, Val.decodeLE_encodeLE .w128 rfl]; rfl⟩

private theorem b0_suffix52_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr ct1Ptr ct2Ptr ro3c0Ptr : BitVec 64}
    {dqCt1 dqCt2 : Dfrac} {ct1Bs ct2Bs stack0 : List (BitVec 8)} {F : SepProp}
    {u : Nat → ExtVal} {rest : List ExtVal}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hSym2 : envCtx.symAddr 2 = ro3c0Ptr)
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hCt2Len : ct2Bs.length = 128) (hSt0Len : stack0.length = 25792)
    (hSt0_136 : (stack0.drop 136).take 8 = AsmCore.leBytes64 sretPtr)
    (hSt0_248 : (stack0.drop 248).take 8 = AsmCore.leBytes64 (ab 0 + 22792#64))
    (hSt0_2384 : (stack0.drop 2384).take 960 = ct1Bs)
    (hExU : ∀ i, MlKemV5SymEngine.extValIsExact (u i) = true) (hExRest : extEnvAllExact rest = true)
    (hNext : ∀ stack, B0OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
       ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 1 (b1EntryArgs (ab 0) dkPtr) []) :
    let bases0 : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 | 1 => ct2Ptr | 2 => ro3c0Ptr | _ => 0#64
    (ptsTo (ab 0) .full stack0 ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
     ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (.load .w128 0 :: (decapsBlk 0).ops.drop 53)
        ((b0Senv52 dkPtr u rest).map (ExtVal.eval bases0))
        (fun env' => wpTerm arm64V4Arch .erased envCtx 0
          (wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab
            (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Decaps768_l1.allocas ab ∗ post rets))
            (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Decaps768_l1.allocas ab ∗ tailPost rets)) (fun o _ => onExit o))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Decaps768_l1.allocas ab ∗ post rets))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Decaps768_l1.allocas ab ∗ tailPost rets))
          (decapsBlk 0).term env') := by
  intro bases0
  refine wpOps_of_arm64WpFuncM_orig ?_
  rw [show (.load .w128 0 :: (decapsBlk 0).ops.drop 53).map PromotedOp.orig =
    (((decapsBlk 0).ops.drop 52).take 40).map .orig ++
    (.orig (.call 0 1 [27, 26, 24]) :: ((((decapsBlk 0).ops.drop 93).take 16).map .orig ++
      (.orig (.call 1 1 [10, 6, 1]) :: (((decapsBlk 0).ops.drop 110).map .orig ++ [])))) from rfl]
  let senv52 := b0Senv52 dkPtr u rest
  have hEx52 : extEnvAllExact senv52 = true := by simp [senv52, b0Senv52, extEnvAllExact, extValIsExact_val, extValIsExact_ptr, hExU, hExRest]
  let ebSt0 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack0, readConst := false }
  let ebCt2 : ExtBuf := { base := ct2Ptr, len := 128, dq := dqCt2, constBytes := some ct2Bs, readConst := false, chunk16 := some (vec128At ct2Bs) }
  let ebRo : ExtBuf := { base := ro3c0Ptr, len := 16, dq := .discarded, constBytes := some libcrux_ml_kem_cst16_off3c0Atom.bytes }
  have hMCt2 : ebCt2.Matches bases0 (.init ct2Ptr dqCt2 ct2Bs) := by
    simpa [ebCt2, hCt2Len] using ExtBuf.Matches.init_chunk16 (bases := bases0) (base := ct2Ptr) (dq := dqCt2) (bs := ct2Bs) (f := vec128At ct2Bs) (by omega) (fun k hk => (encodeLE_vec128At hk).symm) false
  have hMRo : ebRo.Matches bases0 (.init ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes) := by
    simpa [ebRo, ro3c0_len] using ExtBuf.Matches.init_constBytes (bases := bases0) (base := ro3c0Ptr) (dq := .discarded) (bs := libcrux_ml_kem_cst16_off3c0Atom.bytes) (by decide) true
  have hSym2Map : ∀ s addend ev, symMapOfBase (fun s => if s == 2 then some (.ptr 2 0) else none) s addend = some ev →
      ev.Matches bases0 (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)) :=
    symMapOfBase_sound fun s ev h => by
      split at h
      · rename_i hEq; cases h; rw [beq_iff_eq.mp hEq, hSym2]; simp [ExtVal.Matches, bases0]
      · cases h
  eval_ext_chunked hStep52 senv92 ebufs92 : ecfgPlain , (fun _ _ => none) , alloca0Ext , (((decapsBlk 0).ops.drop 52).take 40) , senv52 , [ebSt0, ebCt2, ebRo]
  have hEx92 : extEnvAllExact senv92 = true := by simp [senv92, extEnvAllExact, extValIsExact_val, extValIsExact_ptr, hExU, hExRest]
  have hCall92Args : envGetList (senv92.map (ExtVal.eval bases0)) [27, 26, 24] = [.int .w64 (ab 0 + 3472#64), .int .w64 (ab 0 + 2384#64), .int .w64 1088#64] := by
    dsimp only [envGetList, envGet, senv92, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0]; simp only [evalCorePureOp]; rfl
  refine AtomSep.Entails.trans (by rw [interpBufMem_triple_init]; sep_perm :
    _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0, .init ct2Ptr dqCt2 ct2Bs, .init ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes] ∗ (ptsTo ct1Ptr dqCt1 ct1Bs ∗ F)) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun i eb h => by rcases i with _ | _ | _ | i <;> simp [ebSt0, ebCt2, ebRo] at h <;> subst h <;> rfl)
    (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) hEx52 hEx92 hStep52
    (extBufsMatch_cons (by simpa [ebSt0, hSt0Len] using ExtBuf.Matches.init_constBytes (bases := bases0) (base := ab 0) (dq := .full) (bs := stack0) (by rw [hSt0Len]; decide) false) (extBufsMatch_cons hMCt2 (extBufsMatch_cons hMRo (extBufsMatch_nil _))))
    fun m92 hM92 => ?_
  dsimp only [ebufs92] at hM92
  rcases extBufsMatch_cons_elim hM92 with ⟨c1, m92a, rfl, hC1, hM92a⟩
  rcases extBufsMatch_cons_elim hM92a with ⟨c2, m92b, rfl, hC2, hM92b⟩
  rcases extBufsMatch_cons_elim hM92b with ⟨c3, m92c, rfl, hC3, hM92c⟩; cases extBufsMatch_nil_elim hM92c
  rcases extBuf_matches_init_elim hC1 with ⟨stack1, rfl, hSt1Len, hC1'⟩; dsimp only at hSt1Len
  rcases extBuf_matches_init_elim hC2 with ⟨ct2', rfl, _, hC2'⟩; have hCt2Eq := extBuf_constBytes_eq hC2' rfl hCt2Len rfl; subst ct2'
  rcases extBuf_matches_init_elim hC3 with ⟨ro', rfl, _, hC3'⟩; have hRoEq := extBuf_constBytes_eq hC3' rfl ro3c0_len rfl; subst ro'
  have hSt1_136 := (hC1'.get_untouched (qOff := 136) (qLen := 8) rfl rfl).trans hSt0_136
  have hSt1_248 := (hC1'.get_untouched (qOff := 248) (qLen := 8) rfl rfl).trans hSt0_248
  have hSt1_3344 : (stack1.drop 3344).take 128 = ct2Bs := by
    have hEq := slice_eq_of_chunk16_eq (bs := ct2Bs) (bs' := stack1.drop 3344) 0 8 fun j hj => by
      rw [Nat.zero_add, List.drop_drop]; interval_cases j <;> (rw [(hC1'.get_slot128 (off := _) rfl).2, encodeLE_vec128At (by rw [hCt2Len]; decide)]; first | done | rfl)
    simpa [← hCt2Len] using hEq
  have hSt1_2384 : (stack1.drop 2384).take 1088 = ct1Bs ++ ct2Bs := by
    rw [show (1088 : Nat) = 960 + 128 by decide, List.take_add, List.drop_drop, (hC1'.get_untouched (qOff := 2384) (qLen := 960) rfl rfl).trans hSt0_2384, hSt1_3344]
  rw [interpBufMem_triple_init]
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full stack1 ∗ (ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F)) ?_
  refine arm64WpFuncM_call_memcpy_stack_lr (srcOff := 2384) (dstOff := 3472) (n := 1088) hCalls.memcpy_full_ok hab hSt1Len (by decide) (by decide) hCall92Args ?_
  set stack2 := writeSlice stack1 3472 ((stack1.drop 2384).take 1088)
  have hSt2Len : stack2.length = 25792 := by dsimp [stack2]; rw [writeSlice_length (by simp [hSt1Len]), hSt1Len]
  let senv93 : List ExtVal := .ptr 0 3472 :: senv92
  let ebSt2 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack2, readConst := false }
  eval_ext_chunked hStep93 senv109 ebufs109 : ecfgPlain , (fun _ _ => none) , alloca0Ext , (((decapsBlk 0).ops.drop 93).take 16) , senv93 , [ebSt2]
  have hEx109 : extEnvAllExact senv109 = true := by simp [senv109, extEnvAllExact, extValIsExact_val, extValIsExact_ptr, hExU, hExRest]
  have hCall109Args : envGetList (senv109.map (ExtVal.eval bases0)) [10, 6, 1] = [.int .w64 (ab 0 + 23040#64), .int .w64 0#64, .int .w64 1024#64] := by
    dsimp only [envGetList, envGet, senv109, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt]
    rfl
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv93.map (ExtVal.eval bases0)) _ _)
  refine arm64WpFuncM_step_single_ext (bases := bases0) rfl (by simp [senv93, extEnvAllExact, extValIsExact_ptr, hEx92]) hEx109 hStep93 rfl
    (by have h := ExtBuf.Matches.init_constBytes (bases := bases0) (base := ab 0) (dq := .full) (bs := stack2) (by rw [hSt2Len]; decide) false; rwa [hSt2Len] at h)
    fun stack3 hSt3Len hC3' => ?_
  dsimp only at hSt3Len
  have h1088 : ((stack1.drop 2384).take 1088).length = 1088 := by simp [hSt1Len]
  have h3_136 := (hC3'.get_untouched (qOff := 136) (qLen := 8) rfl rfl).trans ((writeSlice_slice_disjoint_left (by decide) (by omega)).trans hSt1_136)
  have h3_248 := (hC3'.get_untouched (qOff := 248) (qLen := 8) rfl rfl).trans ((writeSlice_slice_disjoint_left (by decide) (by omega)).trans hSt1_248)
  have h3_2032 : (stack3.drop 2032).take 8 = AsmCore.leBytes64 (dkPtr + 2336#64) := by
    simpa only [evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte] using (hC3'.get_slot64 (off := 2032) rfl).2.trans (ProofLib.V4.Tactics.val_encodeLE_w64 _)
  have h3_2048 : (stack3.drop 2048).take 8 = AsmCore.leBytes64 (dkPtr + 2368#64) := by
    simpa only [evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte] using (hC3'.get_slot64 (off := 2048) rfl).2.trans (ProofLib.V4.Tactics.val_encodeLE_w64 _)
  have h3_2384 := (hC3'.get_untouched (qOff := 2384) (qLen := 1088) rfl rfl).trans ((writeSlice_slice_disjoint_left (by decide) (by omega)).trans hSt1_2384)
  have h2_3472 : (stack2.drop 3472).take 1088 = ct1Bs ++ ct2Bs :=
    (by simpa [stack2, h1088] using writeSlice_slice_eq (bs := stack1) (off := 3472) (val := (stack1.drop 2384).take 1088) (by rw [h1088]; omega) :
      (stack2.drop 3472).take 1088 = (stack1.drop 2384).take 1088).trans hSt1_2384
  have h3_3472 := (hC3'.get_untouched (qOff := 3472) (qLen := 1088) rfl rfl).trans h2_3472
  refine arm64WpFuncM_call_memset_stack (dstOff := 23040) (n := 1024) hCalls.memset_full_ok hab hSt3Len (by decide) hCall109Args ?_
  set stack4 := writeSlice stack3 23040 (List.replicate 1024 0#8)
  have hSt4Len : stack4.length = 25792 := (writeSlice_length (by rw [List.length_replicate]; omega)).trans hSt3Len
  let senv110 : List ExtVal := .ptr 0 23040 :: senv109
  let ebSt4 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack4, readConst := false }
  eval_ext_chunked hStep110 senvEnd ebufsEnd : ecfgPlain , (symMapOfBase fun s => if s == 2 then some (.ptr 2 0) else none) , alloca0Ext , ((decapsBlk 0).ops.drop 110) , senv110 , [ebSt4, ebCt2, ebRo]
  have hExEnd : extEnvAllExact senvEnd = true := by
    simp [senvEnd, extEnvAllExact, extValIsExact_val, extValIsExact_ptr, hExU, hExRest,
      show ∀ i o, MlKemV5SymEngine.extValIsExact (.ptrPage i o) = true from fun _ _ => rfl,
      show ∀ i o, MlKemV5SymEngine.extValIsExact (.ptrPageOff i o) = true from fun _ _ => rfl]
  have hArgsB1 : envGetList (senvEnd.map (ExtVal.eval bases0)) [0, 3, 77, 84, 79, 66, 81, 104, 9, 13, 4] = b1EntryArgs (ab 0) dkPtr := by
    dsimp only [envGetList, envGet, senvEnd, b1EntryArgs, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0]
    simp only [evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt]; rfl
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv110.map (ExtVal.eval bases0)) _ _)
  refine AtomSep.Entails.trans (by rw [interpBufMem_triple_init]; sep_perm :
    _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack4, .init ct2Ptr dqCt2 ct2Bs, .init ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes] ∗ (ptsTo ct1Ptr dqCt1 ct1Bs ∗ F)) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun i eb h => by rcases i with _ | _ | _ | i <;> simp [ebSt4, ebCt2, ebRo] at h <;> subst h <;> rfl)
    hSym2Map (alloca0Ext_sound rfl) (by simp [senv110, extEnvAllExact, extValIsExact_ptr, hEx109]) hExEnd hStep110
    (extBufsMatch_cons (by have h := ExtBuf.Matches.init_constBytes (bases := bases0) (base := ab 0) (dq := .full) (bs := stack4) (by rw [hSt4Len]; decide) false; rwa [hSt4Len] at h) (extBufsMatch_cons hMCt2 (extBufsMatch_cons hMRo (extBufsMatch_nil _))))
    fun mEnd hMEnd => ?_
  dsimp only [ebufsEnd] at hMEnd
  rcases extBufsMatch_cons_elim hMEnd with ⟨c0', mE1, rfl, hC0', hME1⟩
  rcases extBufsMatch_cons_elim hME1 with ⟨c1', mE2, rfl, hC1', hME2⟩
  rcases extBufsMatch_cons_elim hME2 with ⟨c2', mE3, rfl, hC2', hME3⟩; cases extBufsMatch_nil_elim hME3
  rcases extBuf_matches_init_elim hC0' with ⟨stack5, rfl, _, hS5M⟩; have := extBuf_constBytes_eq hS5M rfl hSt4Len rfl; subst stack5
  rcases extBuf_matches_init_elim hC1' with ⟨ct2'', rfl, _, hC2M⟩; have := extBuf_constBytes_eq hC2M rfl hCt2Len rfl; subst ct2''
  rcases extBuf_matches_init_elim hC2' with ⟨ro'', rfl, _, hRM⟩; have := extBuf_constBytes_eq hRM rfl ro3c0_len rfl; subst ro''
  rw [interpBufMem_triple_init]; change _ ⊢ arm64WpFuncM _ _ _ _ _ (.ret _); rw [arm64WpFuncM_ret]
  rw [show (decapsBlk 0).term = .br 1 [0, 3, 77, 84, 79, 66, 81, 104, 9, 13, 4] from rfl]
  refine wpTerm_br_erased (wpBlockTerm_of_arm64WpPromotedBlock_kept hab ?_); rw [hArgsB1]
  have hB0Out : B0OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs stack4 :=
    ⟨hSt4Len, (writeSlice_slice_disjoint_left (by decide) (by omega)).trans h3_136,
     (writeSlice_slice_disjoint_left (by decide) (by omega)).trans h3_248, (writeSlice_slice_disjoint_left (by decide) (by omega)).trans h3_2032,
     (writeSlice_slice_disjoint_left (by decide) (by omega)).trans h3_2048, (writeSlice_slice_disjoint_left (by decide) (by omega)).trans h3_2384,
     (writeSlice_slice_disjoint_left (by decide) (by omega)).trans h3_3472⟩
  exact AtomSep.Entails.trans (by sep_perm) (hNext stack4 hB0Out)

private theorem b0_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr ct1Ptr ct2Ptr ro3c0Ptr : BitVec 64}
    {dqCt1 dqCt2 : Dfrac} {ct1Bs ct2Bs : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hSym2 : envCtx.symAddr 2 = ro3c0Ptr)
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hCt1Bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64)
    (hCt1Len : ct1Bs.length = 960) (hCt2Len : ct2Bs.length = 128)
    (hNext : ∀ stack, B0OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
       ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 1 (b1EntryArgs (ab 0) dkPtr) []) :
    (ptsToUninit (ab 0) 25792 ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
     ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 0 [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr] [] := by
  refine arm64WpPromotedBlock_of_wpBlockTerm_kept (wpBlockTerm_step_erased (blk := decapsBlk 0) (decaps768_blk_eq 0 rfl) ?_)
  let bases0 : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 | 1 => ct2Ptr | 2 => ro3c0Ptr | _ => 0#64
  let senv0 : List ExtVal := [.ptr 1 0, .val (.int .w64 ct1Ptr), .val (.int .w64 dkPtr), .val (.int .w64 sretPtr)]
  rw [show ([.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr] : List Val).reverse = senv0.map (ExtVal.eval bases0) from rfl,
      show (decapsBlk 0).ops = (decapsBlk 0).ops.take 8 ++ (((decapsBlk 0).ops.drop 8).take 8 ++
        (((decapsBlk 0).ops.drop 16).take 8 ++ (((decapsBlk 0).ops.drop 24).take 8 ++
          (((decapsBlk 0).ops.drop 32).take 8 ++ (((decapsBlk 0).ops.drop 40).take 9 ++ (.call 0 1 [9, 7, 5] ::
            (.pure (.const .w64 64#64) [] :: .pure (.bin .add .w64) [5, 0] :: (.load .w128 0 :: (decapsBlk 0).ops.drop 53)))))))) from rfl]
  refine AtomSep.Entails.trans (by dsimp only [interpStackSegs, StackSeg.interp]; rw [BitVec.add_zero]; sep_perm :
    _ ⊢ interpStackSegs (bases0 0) [.uninit 0 25792] ∗ (ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F)) ?_
  eval_uninit_fast hStep8 senv8 segs8 : stepUninitOpsFast ecfgPlain bases0 (fun _ _ => none) alloca0Ext ((decapsBlk 0).ops.take 8) senv0 [.uninit 0 25792]
  have hWf8 : ∀ s ∈ segs8, s.wf := by simp [segs8, StackSeg.wf, Val.encodeLE_length, MemW.bytes]
  refine wpOps_of_stepUninitOpsFast (fun h => by cases h) (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl (by intro s hs; simp at hs; subst hs; simp [StackSeg.wf]) hStep8 ?_
  eval_uninit_fast hStep16 senv16 segs16 : stepUninitOpsFast ecfgPlain bases0 (fun _ _ => none) alloca0Ext (((decapsBlk 0).ops.drop 8).take 8) senv8 segs8
  have hWf16 : ∀ s ∈ segs16, s.wf := by simp [segs16, StackSeg.wf, Val.encodeLE_length, MemW.bytes]
  refine wpOps_of_stepUninitOpsFast (fun h => by cases h) (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl hWf8 hStep16 ?_
  eval_uninit_fast hStep24 senv24 segs24 : stepUninitOpsFast ecfgPlain bases0 (fun _ _ => none) alloca0Ext (((decapsBlk 0).ops.drop 16).take 8) senv16 segs16
  have hWf24 : ∀ s ∈ segs24, s.wf := by simp [segs24, StackSeg.wf, Val.encodeLE_length, MemW.bytes]
  refine wpOps_of_stepUninitOpsFast (fun h => by cases h) (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl hWf16 hStep24 ?_
  eval_uninit_fast hStep32 senv32 segs32 : stepUninitOpsFast ecfgPlain bases0 (fun _ _ => none) alloca0Ext (((decapsBlk 0).ops.drop 24).take 8) senv24 segs24
  have hWf32 : ∀ s ∈ segs32, s.wf := by simp [segs32, StackSeg.wf, Val.encodeLE_length, MemW.bytes]
  refine wpOps_of_stepUninitOpsFast (fun h => by cases h) (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl hWf24 hStep32 ?_
  eval_uninit_fast hStep40 senv40 segs40 : stepUninitOpsFast ecfgPlain bases0 (fun _ _ => none) alloca0Ext (((decapsBlk 0).ops.drop 32).take 8) senv32 segs32
  have hWf40 : ∀ s ∈ segs40, s.wf := by simp [segs40, StackSeg.wf, Val.encodeLE_length, MemW.bytes]
  refine wpOps_of_stepUninitOpsFast (fun h => by cases h) (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl hWf32 hStep40 ?_
  eval_uninit_fast hStep49 senv49 segs49 : stepUninitOpsFast ecfgPlain bases0 (fun _ _ => none) alloca0Ext (((decapsBlk 0).ops.drop 40).take 9) senv40 segs40
  have hWf49 : ∀ s ∈ segs49, s.wf := by simp [segs49, StackSeg.wf, Val.encodeLE_length, MemW.bytes]
  have hCall49Args : envGetList (senv49.map (ExtVal.eval bases0)) [9, 7, 5] = [.int .w64 (ab 0 + 2384#64), .int .w64 ct1Ptr, .int .w64 960#64] := by
    dsimp only [envGetList, envGet, senv49, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0]; simp only [evalCorePureOp]; rfl
  refine wpOps_of_stepUninitOpsFast (fun h => by cases h) (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl hWf40 hStep49 ?_
  eval_part_fast hPartEq49 pL pM pR : partitionSegs 2384 3344 segs49
  have hContig49 : segsContig 0 (pL ++ [.init 2384 960 ct1Bs] ++ pR) 25792 := by simp [pL, pR, segsContig, hCt1Len, Val.encodeLE_length]
  have hMatch49 : ∀ stk, stackMatchesSegs 0 stk (pL ++ [.init 2384 960 ct1Bs] ++ pR) →
      (stk.drop 136).take 8 = AsmCore.leBytes64 sretPtr ∧ (stk.drop 248).take 8 = AsmCore.leBytes64 (ab 0 + 22792#64) ∧ (stk.drop 2384).take 960 = ct1Bs := fun stk hM => by
    simp only [pL, pR, List.cons_append, List.nil_append, stackMatchesSegs, Nat.sub_zero, ProofLib.V4.Tactics.val_encodeLE_w64] at hM
    refine ⟨?_, ?_, ?_⟩ <;> (repeat (rcases hM with ⟨h1, hM⟩; try exact h1))
  have hPartEq := partitionSegs_interp (ab 0) 2384 3344 hWf49; rw [hPartEq49, show pM = [.uninit 2384 960] from rfl] at hPartEq
  have hPure49 : ct1Bs.length = (960#64 : BitVec 64).toNat ∧ (ab 0 + 2384#64).toNat + (960#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧ ct1Ptr.toNat + (960#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨by simpa using hCt1Len, bv64_add_toNat_le hab (by decide), by simpa using hCt1Bnd⟩
  refine AtomSep.Entails.trans (by change interpStackSegs (ab 0) segs49 ∗ _ ⊢ _; rw [hPartEq]; dsimp only [interpStackSegs, StackSeg.interp]; sep_perm :
    _ ⊢ (AtomSep.emp ∗ ptsToUninit (ab 0 + 2384#64) 960 ∗ ptsTo ct1Ptr dqCt1 ct1Bs) ∗
      (interpStackSegs (ab 0) pL ∗ interpStackSegs (ab 0) pR ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F)) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (AtomSep.pure_intro hPure49))) ?_
  refine wpOps_cons_call_erased_args (spec := decaps768MemcpyUninitV4Spec 1 dqCt1 ct1Bs) (args := [.int .w64 (ab 0 + 2384#64), .int .w64 ct1Ptr, .int .w64 960#64])
    hCall49Args (hCalls.memcpy_uninit_ok ct1Bs) fun retVals => ?_
  dsimp only [decaps768MemcpyUninitV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ⌜retVals = [.int .w64 (ab 0 + 2384#64)]⌝ ∗ _) (AtomSep.pure_sepConj_elim_left fun hRet => ?_)
  subst hRet; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  let senv50 : List ExtVal := .ptr 0 2384 :: senv49
  let senv52 : List ExtVal := .ptr 1 64 :: .val (.int .w64 64#64) :: senv50
  let u52 : Nat → ExtVal := fun i => senv52.getD i (.val (.int .w64 0#64))
  have hEx52All : extEnvAllExact senv52 = true := by simp [senv52, senv50, senv49, extEnvAllExact, MlKemV5SymEngine.extValIsExact]
  refine LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.wpOps_cons_pure_val_arm64 (.int .w64 64#64) rfl ?_
  refine LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.wpOps_cons_pure_val_arm64 (.int .w64 (ct2Ptr + 64#64)) (by
    simp only [envGetList, envGet, senv49, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt, ↓reduceDIte]) ?_
  have hEnv52 : .int .w64 (ct2Ptr + 64#64) :: .int .w64 64#64 :: .int .w64 (ab 0 + 2384#64) :: senv49.map (ExtVal.eval bases0) =
      (b0Senv52 dkPtr u52 (senv52.drop 43)).map (ExtVal.eval bases0) := by
    simp only [b0Senv52, u52, senv52, senv50, senv49, List.drop, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt, ↓reduceDIte]
  rw [hEnv52]
  let segs50 : List StackSeg := pL ++ [.init 2384 960 ct1Bs] ++ pR
  refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left trivial (AtomSep.Entails.refl _)) (AtomSep.pure_sepConj_elim_left fun _ => ?_)
  refine AtomSep.Entails.trans (by
    have hA : interpStackSegs (ab 0) segs50 = interpStackSegs (ab 0) pL ∗ (ptsTo (ab 0 + 2384#64) .full ct1Bs ∗ AtomSep.emp) ∗ interpStackSegs (ab 0) pR := by
      simp [segs50, interpStackSegs_append, interpStackSegs, StackSeg.interp]
    change _ ⊢ interpStackSegs (ab 0) segs50 ∗ _; rw [hA]; sep_perm :
    _ ⊢ interpStackSegs (bases0 0) segs50 ∗ (ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F)) ?_
  refine materializeStackSegs (ab 0) hContig49 (by decide) fun stack0 hSt0Len hSt0M => ?_
  rw [BitVec.add_zero]; obtain ⟨hSt0_136, hSt0_248, hSt0_2384⟩ := hMatch49 stack0 hSt0M
  exact b0_suffix52_ok hCalls hSym2 hab hCt2Len hSt0Len hSt0_136 hSt0_248 hSt0_2384 (extValIsExact_getD hEx52All) (extEnvAllExact_drop hEx52All 43) hNext

/-! ### Stage 1 (`b1..b6 -> b7`): 12-bit NEON Deserialize of `s_hat[0..2]` -/

private def sHatPoly (bs : List (BitVec 8)) : Poly16 :=
  (CryptoGames.MLKEM.byteDecodeRaw 12 bs).map fun c => BitVec.ofNat 16 c

private def valAs32 : Val → BitVec 32 | .int .w32 v => v | _ => 0#32

private theorem word64_take8_drop_eq (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word64OfBytesLE ((bs.drop off).take 8) 0 = AsmCore.word64OfBytesLE bs off := congrArg Val.as64 (val_decodeLE_w64_slice bs off)

private theorem word32_take4_drop_eq (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word32OfBytesLE ((bs.drop off).take 4) 0 = AsmCore.word32OfBytesLE bs off := congrArg valAs32 (val_decodeLE_w32_slice bs off)

private theorem deser12_hw_eq (lo64 : BitVec 64) (hi32 : BitVec 32) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshl8h
        (simdTbl16b (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32 (lo64.zeroExtend 128) 2 hi32)
          0x0b0a0a09080707060504040302010100#128)
        0xfffc0000fffc0000fffc0000fffc0000#128 &&& dup8x16 0x0fff#16 =
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base.deser12RawVec lo64 hi32 := by
  have hIns : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32 (lo64.zeroExtend 128) 2 hi32 =
      Arm64.setSimdLane (lo64.zeroExtend 128) 32 2 ((hi32.zeroExtend 64).zeroExtend 128) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hMask : ∀ k < 128, ((((1#128 <<< 32) - 1#128) <<< 64)).getLsbD k = decide (64 ≤ k ∧ k < 96) := by
      intro k hk
      have hC : (((1#128 <<< 32) - 1#128) <<< 64) = 0x00000000ffffffff0000000000000000#128 := by decide
      rw [hC, BitVec.getLsbD_ofNat]
      simp only [hk, decide_true, Bool.true_and]
      exact (by decide : ∀ j : Fin 128, (0x00000000ffffffff0000000000000000 : Nat).testBit j.val = decide (64 ≤ j.val ∧ j.val < 96)) ⟨k, hk⟩
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32, lane32, Arm64.setSimdLane]
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hMask i hi, hi, decide_true, Bool.true_and, Nat.reduceMul]
    by_cases h96 : i < 96
    · by_cases h64 : i < 64
      · by_cases h32 : i < 32
        · simp [hi, h64, h32, show ¬ (64 ≤ i) by omega]
        · simp [hi, h64, h32, show ¬ (64 ≤ i) by omega, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
      · simp [h96, h64, show 64 ≤ i by omega, show ¬ (i < 32) by omega, show ¬ (i - 32 < 32) by omega,
          show i - 32 - 32 = i - 64 by omega,
          show i - 64 < 32 by omega, show i - 64 < 64 by omega, show i - 64 < 128 by omega]
    · simp [hi, h96, show ¬ (i < 64) by omega, show ¬ (i < 32) by omega, show ¬ (i - 32 < 32) by omega,
        show ¬ (i - 32 - 32 < 32) by omega, show i - 32 - 32 - 32 < 32 by omega,
        show 96 + (i - 32 - 32 - 32) = i by omega]
  rw [hIns, show (0xfffc0000fffc0000fffc0000fffc0000#128 : BitVec 128) = LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.dup4x32 0xfffc0000#32 by decide]; rfl

private theorem deser12_chunk24_vecs_eq (bs : List (BitVec 8)) (c : Nat) (hc : c < 16) (hbs : 384 ≤ bs.length) :
    let chunk24 := (bs.drop (24 * c)).take 24
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base.deser12RawVec (AsmCore.word64OfBytesLE chunk24 0) (AsmCore.word32OfBytesLE chunk24 8) = PolyVec128 (sHatPoly bs) ⟨2 * c, by omega⟩ ∧
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base.deser12RawVec (AsmCore.word64OfBytesLE chunk24 12) (AsmCore.word32OfBytesLE chunk24 20) = PolyVec128 (sHatPoly bs) ⟨2 * c + 1, by omega⟩ := by
  intro chunk24
  have hSl : ∀ o l, o + l ≤ 24 → (chunk24.drop o).take l = ((AtomSep.Pure.readSlice bs (24 * c + o) l).drop 0).take l := fun o l ho => by
    simp only [chunk24, AtomSep.Pure.readSlice, List.drop_zero, MlKemV5SymEngine.slice_of_slice ho, List.take_take, Nat.min_self]
  have hW64 : ∀ o, o + 8 ≤ 24 → AsmCore.word64OfBytesLE chunk24 o = AsmCore.word64OfBytesLE (AtomSep.Pure.readSlice bs (24 * c + o) 8) 0 := fun o ho => by
    have h1 := val_decodeLE_w64_slice chunk24 o; rw [hSl o 8 ho, val_decodeLE_w64_slice] at h1; exact congrArg Val.as64 h1.symm
  have hW32 : ∀ o, o + 4 ≤ 24 → AsmCore.word32OfBytesLE chunk24 o = AsmCore.word32OfBytesLE (AtomSep.Pure.readSlice bs (24 * c + o) 4) 0 := fun o ho => by
    have h1 := val_decodeLE_w32_slice chunk24 o; rw [hSl o 4 ho, val_decodeLE_w32_slice] at h1; exact congrArg valAs32 h1.symm
  rw [hW64 0 (by decide), Nat.add_zero, hW32 8 (by decide), hW64 12 (by decide), hW32 20 (by decide)]
  change (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base.deser12RawPairAt bs c).1 = _ ∧ (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base.deser12RawPairAt bs c).2 = _
  constructor
  · apply ext_lane16; intro j
    rw [LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base.lane16_deser12RawPairAt_fst bs c hc hbs j, lane16_polyVec128]
    dsimp only [sHatPoly, Array.getD]
    simp [Decaps768DecodePure.byteDecodeRaw_size, show 8 * (2 * c) + j.val < 256 by omega,
      show 16 * c + j.val = 8 * (2 * c) + j.val by omega]
  · apply ext_lane16; intro j
    rw [LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base.lane16_deser12RawPairAt_snd bs c hc hbs j, lane16_polyVec128]
    dsimp only [sHatPoly, Array.getD]
    simp [Decaps768DecodePure.byteDecodeRaw_size, show 8 * (2 * c + 1) + j.val < 256 by omega,
      show 16 * c + (8 + j.val) = 8 * (2 * c + 1) + j.val by omega]

private def PolyPrefixOnStack (stack : List (BitVec 8)) (off : Nat) (p : Poly16) (c : Nat) : Prop :=
  ∀ j : Fin 32, j.val < 2 * c → (stack.drop (off + 16 * j.val)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p j))

private theorem polyPrefixOnStack_step2 {stack : List (BitVec 8)} {off c : Nat} {p : Poly16}
    (hLen : stack.length = 25792) (hOff : off + 512 ≤ 25792) (hc : c < 16) (hPrev : PolyPrefixOnStack stack off p c) :
    let stack1 := writeSlice stack (off + 32 * c) (Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨2 * c, by omega⟩)))
    PolyPrefixOnStack (writeSlice stack1 (off + 32 * c + 16) (Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨2 * c + 1, by omega⟩)))) off p (c + 1) := by
  intro stack1 j hj
  have hL1 : (Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨2 * c, by omega⟩))).length = 16 := Val.encodeLE_length _ _
  have hL2 : (Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨2 * c + 1, by omega⟩))).length = 16 := Val.encodeLE_length _ _
  have hSt1Len : stack1.length = 25792 := by dsimp [stack1]; rw [writeSlice_length (by omega), hLen]
  by_cases hLt : j.val < 2 * c
  · rw [writeSlice_slice_disjoint_left (by omega) (by omega), show stack1 = writeSlice stack _ _ from rfl, writeSlice_slice_disjoint_left (by omega) (by omega)]; exact hPrev j hLt
  · by_cases hEq0 : j.val = 2 * c
    · rw [writeSlice_slice_disjoint_left (by omega) (by omega), show off + 16 * j.val = off + 32 * c by omega, show j = ⟨2 * c, by omega⟩ from Fin.ext hEq0]
      simpa only [hL1] using writeSlice_slice_eq (bs := stack) (off := off + 32 * c) (val := Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨2 * c, by omega⟩))) (by omega)
    · rw [show off + 16 * j.val = off + 32 * c + 16 by omega, show j = ⟨2 * c + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
      simpa only [hL2] using writeSlice_slice_eq (bs := stack1) (off := off + 32 * c + 16) (val := Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨2 * c + 1, by omega⟩))) (by omega)

private structure B1OutStack (ab0 sretPtr dkPtr : BitVec 64) (ct1Bs ct2Bs stack : List (BitVec 8)) : Prop where
  b0 : B0OutStack ab0 sretPtr dkPtr ct1Bs ct2Bs stack
  slot2080 : (stack.drop 2080).take 8 = AsmCore.leBytes64 dkPtr

private structure B3OutStack (ab0 sretPtr dkPtr : BitVec 64) (dkBs ct1Bs ct2Bs stack : List (BitVec 8)) : Prop where
  b1 : B1OutStack ab0 sretPtr dkPtr ct1Bs ct2Bs stack
  slot2096 : (stack.drop 2096).take 16 = Val.encodeLE .w128 (.v128 0x0b0a0a09080707060504040302010100#128)
  sHat0 : PolyOnStack stack 22528 (sHatPoly (dkBs.take 384))

private structure B5OutStack (ab0 sretPtr dkPtr : BitVec 64) (dkBs ct1Bs ct2Bs stack : List (BitVec 8)) : Prop where
  b3 : B3OutStack ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack
  slot2064 : (stack.drop 2064).take 8 = AsmCore.leBytes64 (dkPtr + 384#64)
  sHat1 : PolyOnStack stack 23040 (sHatPoly ((dkBs.drop 384).take 384))

private structure Stage1OutStack (ab0 sretPtr dkPtr : BitVec 64) (dkBs ct1Bs ct2Bs stack : List (BitVec 8)) : Prop where
  b1 : B1OutStack ab0 sretPtr dkPtr ct1Bs ct2Bs stack
  slot2064 : (stack.drop 2064).take 8 = AsmCore.leBytes64 (dkPtr + 384#64)
  slot2096 : (stack.drop 2096).take 16 = Val.encodeLE .w128 (.v128 0x0b0a0a09080707060504040302010100#128)
  sHat0 : PolyOnStack stack 22528 (sHatPoly (dkBs.take 384))
  sHat1 : PolyOnStack stack 23040 (sHatPoly ((dkBs.drop 384).take 384))
  sHat2Tmp : PolyOnStack stack 11984 (sHatPoly ((dkBs.drop 768).take 384))

private theorem B0OutStack.of_pres {ab0 sretPtr dkPtr : BitVec 64} {ct1Bs ct2Bs stack stack' : List (BitVec 8)}
    (h0 : B0OutStack ab0 sretPtr dkPtr ct1Bs ct2Bs stack) (hLen : stack'.length = 25792)
    (hP : ∀ o n, (o = 136 ∧ n = 8) ∨ (o = 248 ∧ n = 8) ∨ (o = 2032 ∧ n = 8) ∨ (o = 2048 ∧ n = 8) ∨ (o = 2384 ∧ n = 1088) ∨ (o = 3472 ∧ n = 1088) →
      (stack'.drop o).take n = (stack.drop o).take n) : B0OutStack ab0 sretPtr dkPtr ct1Bs ct2Bs stack' :=
  ⟨hLen, (hP 136 8 (by omega)).trans h0.sret_eq, (hP 248 8 (by omega)).trans h0.ptr248_eq, (hP 2032 8 (by omega)).trans h0.hpkPtr_eq,
   (hP 2048 8 (by omega)).trans h0.zPtr_eq, (hP 2384 1088 (by omega)).trans h0.ct2384_eq, (hP 3472 1088 (by omega)).trans h0.ct3472_eq⟩

private def b2IterArgs (ab0 dkPtr : BitVec 64) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (ab0 + 11984#64), .int .w64 (dkPtr + 384#64), .int .w64 (dkPtr + 384#64),
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .v128 0xfffc0000fffc0000fffc0000fffc0000#128, .v128 0x0b0a0a09080707060504040302010100#128, .int .w64 (dkPtr + BitVec.ofNat 64 (0 + 24 * c)) ]

private def b3EntryArgs (ab0 dkPtr : BitVec 64) : List Val :=
  [ .int .w64 (dkPtr + 384#64), .int .w64 (dkPtr + 384#64), .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64),
    .int .w64 (ab0 + 25856#64), .v128 0x0b0a0a09080707060504040302010100#128 ]

private def b4IterArgs (ab0 dkPtr : BitVec 64) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (dkPtr + BitVec.ofNat 64 (384 + 24 * c)), .int .w64 (dkPtr + 384#64),
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .v128 0xfffc0000fffc0000fffc0000fffc0000#128, .v128 0x0b0a0a09080707060504040302010100#128, .int .w64 (ab0 + 11984#64) ]

private def b5EntryArgs (ab0 dkPtr : BitVec 64) : List Val :=
  [ .int .w64 (dkPtr + 384#64), .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64) ]

private def b6IterArgs (ab0 dkPtr : BitVec 64) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (dkPtr + BitVec.ofNat 64 (768 + 24 * c)), .int .w64 (ab0 + 11984#64),
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .v128 0xfffc0000fffc0000fffc0000fffc0000#128, .v128 0x0b0a0a09080707060504040302010100#128 ]

private def b7EntryArgs (ab0 : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64) ]

private theorem deser12_loop_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr : BitVec 64} {dqDk : Dfrac} {dkBs stack0 : List (BitVec 8)} {F : SepProp}
    (blkId exitBlk : BlockId) (dkOff : Nat) (tIdxs eIdxs : List VarId)
    (iterArgs : Nat → List Val) (exitArgs : List Val) (StackKeep : List (BitVec 8) → Prop)
    (hBlk : mlkemV5Decaps768_l1.blocks[blkId]? = some (decapsBlk blkId))
    (hDrop32 : (decapsBlk blkId).ops.drop 32 = [.store .w128 15 1, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [16, 0], .store .w128 0 2, .pure .boolNot [10]])
    (hTerm : (decapsBlk blkId).term = .condBr 0 blkId tIdxs exitBlk eIdxs)
    (hDkLen : dkBs.length = 2400) (hDkOff : dkOff + 384 ≤ 2400)
    (hKeepLen : ∀ s, StackKeep s → s.length = 25792)
    (hKeepUpd : ∀ s o v, StackKeep s → 11984 ≤ o → o + 16 ≤ 12496 → v.length = 16 → StackKeep (writeSlice s o v))
    (hKeep0 : StackKeep stack0)
    (hStep32 : ∀ (c : Nat) (chunk24 : List (BitVec 8)), chunk24.length = 24 →
      let baseC := dkPtr + BitVec.ofNat 64 (dkOff + 24 * c)
      let ebC : ExtBuf := { base := baseC, len := 24, dq := dqDk, constBytes := some chunk24 }
      let bases0 : Nat → BitVec 64 := fun _ => baseC
      let v0 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshl8h
        (simdTbl16b (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32 ((AsmCore.word64OfBytesLE chunk24 0).zeroExtend 128) 2 (AsmCore.word32OfBytesLE chunk24 8)) 0x0b0a0a09080707060504040302010100#128)
        0xfffc0000fffc0000fffc0000fffc0000#128 &&& dup8x16 0x0fff#16
      let v1 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshl8h
        (simdTbl16b (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32 ((AsmCore.word64OfBytesLE chunk24 12).zeroExtend 128) 2 (AsmCore.word32OfBytesLE chunk24 20)) 0x0b0a0a09080707060504040302010100#128)
        0xfffc0000fffc0000fffc0000fffc0000#128 &&& dup8x16 0x0fff#16
      ∃ senv0 senv32, senv0.map (ExtVal.eval bases0) = (iterArgs c).reverse ∧ extEnvAllExact senv0 = true ∧ extEnvAllExact senv32 = true ∧
        stepExtOpsFast ecfgPlain (fun _ _ => none) (fun _ _ => none) ((decapsBlk blkId).ops.take 32) senv0 [ebC] = some (senv32, [ebC]) ∧
        let env32 := senv32.map (ExtVal.eval bases0)
        envGet env32 0 = .v128 v1 ∧ envGet env32 1 = .v128 v0 ∧
        envGet env32 8 = .bool (((BitVec.ofNat 64 (32 * c) + 32#64) - 512#64) == 0#64) ∧
        envGet env32 15 = .int .w64 ((ab 0 + 11984#64) + BitVec.ofNat 64 (32 * c)) ∧
        (∀ x0 x1 x2, c < 16 → envGetList (x0 :: x1 :: x2 :: env32) tIdxs = iterArgs (c + 1) ∧ envGetList (x0 :: x1 :: x2 :: env32) eIdxs = exitArgs))
    (hNext : ∀ stack1, StackKeep stack1 → PolyOnStack stack1 11984 (sHatPoly ((dkBs.drop dkOff).take 384)) →
      (ptsTo (ab 0) .full stack1 ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost exitBlk exitArgs []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost blkId (iterArgs 0) [] := by
  let pTarget := sHatPoly ((dkBs.drop dkOff).take 384)
  let Inv : Nat → List Val → RegEnv → SepProp := fun rem args regs =>
    ∃ₛ c : Nat, ∃ₛ stack : List (BitVec 8), ⌜c + rem = 16 ∧ rem > 0 ∧ args = iterArgs c ∧ regs = [] ∧ StackKeep stack ∧ PolyPrefixOnStack stack 11984 pTarget c⌝ ∗
      ptsTo (ab 0) .full stack ∗ ptsTo dkPtr dqDk dkBs ∗ F
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_loop_nat (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (fn := mlkemV5Decaps768_l1) (plan := keptAllocaPlan 25792) (post := post) (tailPost := tailPost) blkId Inv ?_ 16 (iterArgs 0) [])
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ 0)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ stack0)
    exact AtomSep.Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _) (AtomSep.sepConj_mono_left _ (AtomSep.pure_intro ⟨rfl, by omega, rfl, rfl, hKeep0, fun _ h => by omega⟩))
  · intro rem args regs hRec
    refine AtomSep.sepExists_elim fun c => AtomSep.sepExists_elim fun stack => AtomSep.pure_sepConj_elim_left fun ⟨hSum, hRemPos, hArgs, hRegs, hKeep, hPref⟩ => ?_
    subst hArgs; subst hRegs; have hc : c < 16 := by omega
    have hSt0Len : stack.length = 25792 := hKeepLen stack hKeep
    refine stepBlk_decaps768 blkId hBlk ?_
    rw [show (decapsBlk blkId).ops.map PromotedOp.orig = ((decapsBlk blkId).ops.take 32).map .orig ++ ((decapsBlk blkId).ops.drop 32).map .orig by rw [← List.map_append, List.take_append_drop]]
    let chunk24 := (dkBs.drop (dkOff + 24 * c)).take 24
    have hChunkLen : chunk24.length = 24 := by dsimp [chunk24]; simp [hDkLen]; omega
    have hDkSplit := MlKemV5SymEngine.ptsTo_split_slice (base := dkPtr) (dq := dqDk) (bs := dkBs) (show dkOff + 24 * c + 24 ≤ dkBs.length by omega) (by omega)
    obtain ⟨senv0, senv32, hEnv0, hEx0, hEx32, hStepEq, hE0, hE1, hE8, hE15, hBranchArgs⟩ := hStep32 c chunk24 hChunkLen
    rw [← hEnv0]; let baseC := dkPtr + BitVec.ofNat 64 (dkOff + 24 * c)
    let ebC : ExtBuf := { base := baseC, len := 24, dq := dqDk, constBytes := some chunk24 }
    refine AtomSep.Entails.trans (by rw [hDkSplit, interpBufMem_singleton_init]; sep_perm :
      _ ⊢ interpBufMem arm64V4Arch.logic [.init baseC dqDk chunk24] ∗ (ptsTo (ab 0) .full stack ∗ ptsTo dkPtr dqDk (dkBs.take (dkOff + 24 * c)) ∗ ptsTo (dkPtr + BitVec.ofNat 64 (dkOff + 24 * c + 24)) dqDk (dkBs.drop (dkOff + 24 * c + 24)) ∗ F)) ?_
    refine arm64WpFuncM_of_stepExtOpsFast (bases := fun _ => baseC) (fun h => by cases h) (fun i eb h => by rcases i with _ | i <;> simp at h; subst h; rfl)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hEx0 hEx32 hStepEq
      (extBufsMatch_cons (by simpa [ebC, hChunkLen] using ExtBuf.Matches.init_constBytes (bases := fun _ => baseC) (base := baseC) (dq := dqDk) (bs := chunk24) (by omega) true) (extBufsMatch_nil _)) fun m' hM' => ?_
    rcases extBufsMatch_cons_elim hM' with ⟨cDk, mTail, rfl, hDkM, hTailM⟩; cases extBufsMatch_nil_elim hTailM
    rcases extBuf_matches_init_elim hDkM with ⟨chunk24', rfl, _, hDkM'⟩; have hChEq := extBuf_constBytes_eq hDkM' rfl hChunkLen rfl; subst hChEq; rw [interpBufMem_singleton_init]
    refine AtomSep.Entails.trans (by rw [hDkSplit]; sep_perm : _ ⊢ ptsTo (ab 0) .full stack ∗ ptsTo dkPtr dqDk dkBs ∗ F) ?_
    have hVecs := deser12_chunk24_vecs_eq ((dkBs.drop dkOff).take 384) c hc (by simp [hDkLen]; omega)
    dsimp only at hVecs; rw [show (((dkBs.drop dkOff).take 384).drop (24 * c)).take 24 = chunk24 from MlKemV5SymEngine.slice_of_slice (by omega)] at hVecs
    have hv0 : envGet (senv32.map (ExtVal.eval fun _ => baseC)) 1 = .v128 (PolyVec128 pTarget ⟨2 * c, by omega⟩) := by rw [hE1, deser12_hw_eq, hVecs.1]
    have hv1 : envGet (senv32.map (ExtVal.eval fun _ => baseC)) 0 = .v128 (PolyVec128 pTarget ⟨2 * c + 1, by omega⟩) := by rw [hE0, deser12_hw_eq, hVecs.2]
    rw [hDrop32]; simp only [List.map_cons, List.map_nil]
    have hAddr0 : (ab 0 + 11984#64) + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (11984 + 32 * c) := bv64_add_ofNat_add (ab 0) 11984 (32 * c)
    refine arm64WpFuncM_store_stack (off := 11984 + 32 * c) (v := .v128 (PolyVec128 pTarget ⟨2 * c, by omega⟩)) hSt0Len (by dsimp [MemW.bytes]; omega) (by rw [hE15]; exact hAddr0) hv0 ?_
    set stack1 := writeSlice stack (11984 + 32 * c) (Val.encodeLE .w128 (.v128 (PolyVec128 pTarget ⟨2 * c, by omega⟩)))
    have hSt1Len : stack1.length = 25792 := by dsimp [stack1]; rw [writeSlice_length (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega), hSt0Len]
    refine arm64WpFuncM_pure (arm64WpFuncM_pure (arm64WpFuncM_store_stack (off := 11984 + 32 * c + 16) (v := .v128 (PolyVec128 pTarget ⟨2 * c + 1, by omega⟩)) hSt1Len (by dsimp [MemW.bytes]; omega)
      (by simp only [envGet, envGetList, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, ProofLib.V4.argAt, evalBinOp, Val.asInt, Val.as64]
          rw [show (senv32.map (ExtVal.eval fun _ => baseC)).getD 15 (.int .w64 0#64) = _ from hE15, hAddr0]; exact bv64_add_ofNat_add (ab 0) (11984 + 32 * c) 16)
      (by simpa [envGet] using hv1) (arm64WpFuncM_pure ?_)))
    set stack2 := writeSlice stack1 (11984 + 32 * c + 16) (Val.encodeLE .w128 (.v128 (PolyVec128 pTarget ⟨2 * c + 1, by omega⟩)))
    rw [hTerm]
    have hL16 : ∀ v : BitVec 128, (Val.encodeLE .w128 (.v128 v)).length = 16 := fun v => Val.encodeLE_length _ _
    have hKeep1 : StackKeep stack1 := hKeepUpd stack (11984 + 32 * c) _ hKeep (by omega) (by omega) (hL16 _)
    have hKeep2 : StackKeep stack2 := hKeepUpd stack1 (11984 + 32 * c + 16) _ hKeep1 (by omega) (by omega) (hL16 _)
    have hPref2 := polyPrefixOnStack_step2 (off := 11984) (c := c) hSt0Len (by decide) hc hPref
    refine arm64WpFuncM_term_condBr (cond := decide (c + 1 < 16)) (by
      simp only [envGet, envGetList, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, ProofLib.V4.argAt]
      rw [show (senv32.map (ExtVal.eval fun _ => baseC)).getD 8 (.int .w64 0#64) = _ from hE8]; simp [Val.asBool, cond_mul_lt16 (step := 32) (by decide) (by decide) hc]) ?_
    by_cases hLt : c + 1 < 16
    · simp only [hLt, decide_true, ↓reduceIte]; rw [(hBranchArgs _ _ _ hc).1]
      refine AtomSep.Entails.trans ?_ (hRec (rem - 1) (by omega) (iterArgs (c + 1)) [])
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (c + 1))
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ stack2)
      exact AtomSep.Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _) (AtomSep.sepConj_mono_left _ (AtomSep.pure_intro ⟨by omega, by omega, rfl, rfl, hKeep2, hPref2⟩))
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [(hBranchArgs _ _ _ hc).2]; exact hNext stack2 hKeep2 (fun j => hPref2 j (by omega))

private theorem b1_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr : BitVec 64} {ct1Bs ct2Bs stack0 : List (BitVec 8)} {F : SepProp}
    (hB0 : B0OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs stack0)
    (hNext : ∀ stack1, B1OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs stack1 →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 2 (b2IterArgs (ab 0) dkPtr 0) []) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 1 (b1EntryArgs (ab 0) dkPtr) [] := by
  refine stepBlk_decaps768 1 (decaps768_blk_eq 1 rfl) ?_
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  let ebSt0 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack0, readConst := false }
  let senv0 : List ExtVal := [.val (.v128 0x0b0a0a09080707060504040302010100#128), .val (.v128 0#128), .val (.v128 0xfffc0000fffc0000fffc0000fffc0000#128),
    .ptr 0 25856, .ptr 0 20832, .ptr 0 21096, .val (.int .w64 (dkPtr + 384#64)), .val (.int .w64 dkPtr), .val (.int .w64 (dkPtr + 384#64)), .ptr 0 8192, .val (.int .w64 0#64)]
  eval_ext_chunked hStepEq senvEnd ebEnd : ecfgPlain , (fun _ _ => none) , alloca0Ext , (decapsBlk 1).ops , senv0 , [ebSt0]
  have hArgs2 : envGetList (senvEnd.map (ExtVal.eval bases0)) [47, 35, 45, 43, 42, 41, 40, 39, 37, 33] = b2IterArgs (ab 0) dkPtr 0 := by
    dsimp only [envGetList, envGet, senvEnd, b2IterArgs, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0]; simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero]; rfl
  rw [show (b1EntryArgs (ab 0) dkPtr).reverse = senv0.map (ExtVal.eval bases0) from rfl, show (decapsBlk 1).ops.map PromotedOp.orig = (decapsBlk 1).ops.map .orig ++ [] from (List.append_nil _).symm]
  refine arm64WpFuncM_step_single_ext (bases := bases0) rfl rfl rfl hStepEq rfl
    (by simpa [ebSt0, hB0.len] using ExtBuf.Matches.init_constBytes (bases := bases0) (base := ab 0) (dq := .full) (bs := stack0) (by rw [hB0.len]; decide) false)
    fun stack1 hL1 hC1' => arm64WpFuncM_term_br hArgs2 (hNext stack1
      ⟨hB0.of_pres hL1 fun o n h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hC1'.get_untouched rfl rfl,
       (hC1'.get_slot64 (off := 2080) rfl).2.trans (ProofLib.V4.Tactics.val_encodeLE_w64 _)⟩)

private theorem b3_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr : BitVec 64} {dqCt1 : Dfrac} {dkBs ct1Bs ct2Bs stack0 : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hB1 : B1OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs stack0) (hSH0 : PolyOnStack stack0 11984 (sHatPoly (dkBs.take 384)))
    (hNext : ∀ stack1, B3OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack1 →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 4 (b4IterArgs (ab 0) dkPtr 0) []) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 3 (b3EntryArgs (ab 0) dkPtr) [] := by
  refine stepBlk_decaps768 3 (decaps768_blk_eq 3 rfl) ?_
  rw [show (decapsBlk 3).ops.map PromotedOp.orig = ((decapsBlk 3).ops.take 13).map .orig ++ (.orig (.call 0 1 [6, 4, 8]) :: (((decapsBlk 3).ops.drop 14).map .orig ++ [])) from rfl]
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  let ebSt0 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack0, readConst := false }
  let senv0 : List ExtVal := [.val (.v128 0x0b0a0a09080707060504040302010100#128), .ptr 0 25856, .ptr 0 20832, .ptr 0 21096, .val (.int .w64 (dkPtr + 384#64)), .val (.int .w64 (dkPtr + 384#64))]
  eval_ext_fast hStep13 senv13 ebufs13 : stepExtOpsFast ecfgPlain (fun _ _ => none) alloca0Ext ((decapsBlk 3).ops.take 13) senv0 [ebSt0]
  have hEx13 : extEnvAllExact senv13 = true := rfl
  have hCallArgs : envGetList (senv13.map (ExtVal.eval bases0)) [6, 4, 8] = [.int .w64 (ab 0 + 22528#64), .int .w64 (ab 0 + 11984#64), .int .w64 512#64] := by
    dsimp only [envGetList, envGet, senv13, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt]; rfl
  rw [show (b3EntryArgs (ab 0) dkPtr).reverse = senv0.map (ExtVal.eval bases0) from rfl]
  refine arm64WpFuncM_step_single_ext (bases := bases0) rfl rfl hEx13 hStep13 rfl
    (by simpa [ebSt0, hB1.b0.len] using ExtBuf.Matches.init_constBytes (bases := bases0) (base := ab 0) (dq := .full) (bs := stack0) (by rw [hB1.b0.len]; decide) false) fun stack1 hL1 hC1' => ?_
  have hB1_1 : B1OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs stack1 :=
    ⟨hB1.b0.of_pres hL1 fun o n h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hC1'.get_untouched rfl rfl,
     (hC1'.get_untouched (qOff := 2080) (qLen := 8) rfl rfl).trans hB1.slot2080⟩
  have h2096_1 := (hC1'.get_slot128 (off := 2096) rfl).2
  have hSH0_1 := polyOnStack_of_slice512_eq (hC1'.get_untouched (qOff := 11984) (qLen := 512) rfl rfl) hSH0
  refine arm64WpFuncM_call_memcpy_stack_lr (srcOff := 11984) (dstOff := 22528) (n := 512) hCalls.memcpy_full_ok hab hB1_1.b0.len (by decide) (by decide) hCallArgs ?_
  set stack2 := writeSlice stack1 22528 ((stack1.drop 11984).take 512)
  have hSt2Len : stack2.length = 25792 := by dsimp [stack2]; rw [writeSlice_length (by simp [hB1_1.b0.len]), hB1_1.b0.len]
  have h2096_2 : (stack2.drop 2096).take 16 = Val.encodeLE .w128 (.v128 0x0b0a0a09080707060504040302010100#128) := (writeSlice_slice_disjoint_left (by decide) (by simp [hB1_1.b0.len])).trans h2096_1
  let senv14 : List ExtVal := .ptr 0 22528 :: senv13
  let ebSt2 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack2, readConst := false, slots := [(2096, .w128, .val (.v128 0x0b0a0a09080707060504040302010100#128))] }
  eval_ext_chunked hStep14 senvEnd ebEnd : ecfgPlain , (fun _ _ => none) , alloca0Ext , ((decapsBlk 3).ops.drop 14) , senv14 , [ebSt2]
  have hArgs4 : envGetList (senvEnd.map (ExtVal.eval bases0)) [32, 57, 56, 55, 54, 53, 37, 35, 41] = b4IterArgs (ab 0) dkPtr 0 := by
    dsimp only [envGetList, envGet, senvEnd, b4IterArgs, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0]; simp only [Nat.mul_zero, Nat.add_zero]; rfl
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv14.map (ExtVal.eval bases0)) _ _)
  refine arm64WpFuncM_step_single_ext (bases := bases0) rfl (by simp [senv14, extEnvAllExact, extValIsExact_ptr, hEx13]) rfl hStep14 rfl (ebSt2096_matches hSt2Len h2096_2) fun stack3 hL3 hC3' => ?_
  exact arm64WpFuncM_term_br hArgs4 (hNext stack3
    ⟨⟨hB1_1.b0.of_pres hL3 fun o n h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hC3'.get_untouched rfl rfl).trans (writeSlice_slice_disjoint_left (by decide) (by have := hB1_1.b0.len; omega)),
      (hC3'.get_untouched (qOff := 2080) (qLen := 8) rfl rfl).trans ((writeSlice_slice_disjoint_left (by decide) (by have := hB1_1.b0.len; omega)).trans hB1_1.slot2080)⟩,
     (hC3'.get_untouched (qOff := 2096) (qLen := 16) rfl rfl).trans h2096_2,
     polyOnStack_of_slice512_eq (hC3'.get_untouched (qOff := 22528) (qLen := 512) rfl rfl) (polyOnStack_of_memcpy hB1_1.b0.len (by decide) (by decide) hSH0_1)⟩)

private theorem val_asInt_w64 (v : BitVec 64) : Val.asInt .w64 (.int .w64 v) = v := rfl
private theorem val_asInt_w32 (v : BitVec 32) : Val.asInt .w32 (.int .w32 v) = v := rfl
private theorem val_as64_w64 (v : BitVec 64) : Val.as64 (.int .w64 v) = v := rfl
private theorem val_asBool_bool (b : Bool) : Val.asBool (.bool b) = b := rfl

private theorem b5_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr : BitVec 64} {dqCt1 : Dfrac} {dkBs ct1Bs ct2Bs stack0 : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hB3 : B3OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack0) (hSH1 : PolyOnStack stack0 11984 (sHatPoly ((dkBs.drop 384).take 384)))
    (hNext : ∀ stack1, B5OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack1 →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 6 (b6IterArgs (ab 0) dkPtr 0) []) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 5 (b5EntryArgs (ab 0) dkPtr) [] := by
  refine stepBlk_decaps768 5 (decaps768_blk_eq 5 rfl) ?_
  rw [show (decapsBlk 5).ops.map PromotedOp.orig = ((decapsBlk 5).ops.take 13).map .orig ++ (.orig (.call 0 1 [2, 5, 9]) :: (((decapsBlk 5).ops.drop 14).map .orig ++ [])) from rfl]
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  let senv0 : List ExtVal := [.ptr 0 25856, .ptr 0 20832, .ptr 0 21096, .val (.int .w64 (dkPtr + 384#64))]
  eval_ext_fast hStep13 senv13 ebufs13 : stepExtOpsFast ecfgPlain (fun _ _ => none) alloca0Ext ((decapsBlk 5).ops.take 13) senv0 []
  have hEx13 : extEnvAllExact senv13 = true := rfl
  have hCallArgs : envGetList (senv13.map (ExtVal.eval bases0)) [2, 5, 9] = [.int .w64 (ab 0 + 23040#64), .int .w64 (ab 0 + 11984#64), .int .w64 512#64] := by
    dsimp only [envGetList, envGet, senv13, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt]; rfl
  rw [show (b5EntryArgs (ab 0) dkPtr).reverse = senv0.map (ExtVal.eval bases0) from rfl]
  refine AtomSep.Entails.trans (by rw [interpBufMem_nil]; sep_perm : _ ⊢ interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack0 ∗ F)) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl hEx13 hStep13 (extBufsMatch_nil _) fun m1 hM1 => ?_
  dsimp only [ebufs13] at hM1; cases extBufsMatch_nil_elim hM1; rw [interpBufMem_nil]
  refine AtomSep.Entails.trans (by sep_perm : AtomSep.emp ∗ _ ⊢ ptsTo (ab 0) .full stack0 ∗ F) ?_
  refine arm64WpFuncM_call_memcpy_stack_lr (srcOff := 11984) (dstOff := 23040) (n := 512) hCalls.memcpy_full_ok hab hB3.b1.b0.len (by decide) (by decide) hCallArgs ?_
  set stack1 := writeSlice stack0 23040 ((stack0.drop 11984).take 512)
  have hSt1Len : stack1.length = 25792 := by dsimp [stack1]; rw [writeSlice_length (by simp [hB3.b1.b0.len]), hB3.b1.b0.len]
  have h2096_1 : (stack1.drop 2096).take 16 = Val.encodeLE .w128 (.v128 0x0b0a0a09080707060504040302010100#128) := (writeSlice_slice_disjoint_left (by decide) (by have := hB3.b1.b0.len; omega)).trans hB3.slot2096
  let senv14 : List ExtVal := .ptr 0 23040 :: senv13
  let ebSt1 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack1, readConst := false, slots := [(2096, .w128, .val (.v128 0x0b0a0a09080707060504040302010100#128))] }
  eval_ext_chunked hStep14 senvEnd ebEnd : ecfgPlain , (fun _ _ => none) , alloca0Ext , ((decapsBlk 5).ops.drop 14) , senv14 , [ebSt1]
  have hArgs6 : envGetList (senvEnd.map (ExtVal.eval bases0)) [35, 33, 43, 58, 57, 56, 40, 38] = b6IterArgs (ab 0) dkPtr 0 := by
    rw [envGetList_map_extVal rfl]
    dsimp only [senvEnd, b6IterArgs, List.map, extEnvGet, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_assoc]; rfl
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv14.map (ExtVal.eval bases0)) _ _)
  refine arm64WpFuncM_step_single_ext (bases := bases0) rfl (by simp [senv14, extEnvAllExact, extValIsExact_ptr, hEx13]) rfl hStep14 rfl (ebSt2096_matches hSt1Len h2096_1) fun stack2 hL2 hC2' => ?_
  exact arm64WpFuncM_term_br hArgs6 (hNext stack2
    ⟨⟨⟨hB3.b1.b0.of_pres hL2 fun o n h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hC2'.get_untouched rfl rfl).trans (writeSlice_slice_disjoint_left (by decide) (by have := hB3.b1.b0.len; omega)),
       (hC2'.get_untouched (qOff := 2080) (qLen := 8) rfl rfl).trans ((writeSlice_slice_disjoint_left (by decide) (by have := hB3.b1.b0.len; omega)).trans hB3.b1.slot2080)⟩,
      (hC2'.get_untouched (qOff := 2096) (qLen := 16) rfl rfl).trans h2096_1,
      polyOnStack_of_slice512_eq (hC2'.get_untouched (qOff := 22528) (qLen := 512) rfl rfl) (polyOnStack_writeSlice_disjoint_left hB3.sHat0 (by decide) (by have := hB3.b1.b0.len; omega))⟩,
     (hC2'.get_slot64 (off := 2064) rfl).2.trans (ProofLib.V4.Tactics.val_encodeLE_w64 _),
     polyOnStack_of_slice512_eq (hC2'.get_untouched (qOff := 23040) (qLen := 512) rfl rfl) (polyOnStack_of_memcpy hB3.b1.b0.len (by decide) (by decide) hSH1)⟩)

private theorem stage1_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr ct1Ptr ct2Ptr ro3c0Ptr : BitVec 64} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkBs ct1Bs ct2Bs : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hSym2 : envCtx.symAddr 2 = ro3c0Ptr)
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hCt1Bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64)
    (hDkLen : dkBs.length = 2400) (hCt1Len : ct1Bs.length = 960) (hCt2Len : ct2Bs.length = 128)
    (hNext : ∀ stack, Stage1OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 7 (b7EntryArgs (ab 0)) []) :
    (ptsToUninit (ab 0) 25792 ∗ ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 0 [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr] [] := by
  have hStepOff : ∀ (k0 c : Nat), dkPtr + BitVec.ofNat 64 (k0 + 24 * c) + 24#64 = dkPtr + BitVec.ofNat 64 (k0 + 24 * (c + 1)) := fun k0 c => by rw [bv64_add_ofNat_add]; congr 1
  have hStep32 : ∀ c : Nat, BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := fun c => by rw [← BitVec.ofNat_add]; congr 1
  have hB1Upd : ∀ s o v, B1OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs s → 11984 ≤ o → o + 16 ≤ 12496 → v.length = 16 → B1OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs (writeSlice s o v) := fun s o v h hLo hHi hLv =>
    ⟨h.b0.of_pres (by rw [writeSlice_length (by have := h.b0.len; omega), h.b0.len]) (fun _ _ hp => by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact writeSlice_slice_disjoint_left (by omega) (by have := h.b0.len; omega)),
     (writeSlice_slice_disjoint_left (by omega) (by have := h.b0.len; omega)).trans h.slot2080⟩
  have hB3Upd : ∀ s o v, B3OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs s → 11984 ≤ o → o + 16 ≤ 12496 → v.length = 16 → B3OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs (writeSlice s o v) := fun s o v h hLo hHi hLv =>
    ⟨hB1Upd s o v h.b1 hLo hHi hLv, (writeSlice_slice_disjoint_left (by omega) (by have := h.b1.b0.len; omega)).trans h.slot2096, polyOnStack_writeSlice_disjoint_right h.sHat0 (by omega) (by have := h.b1.b0.len; omega)⟩
  let Frest := ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ F
  refine AtomSep.Entails.trans (by sep_perm) (b0_ok (dqCt2 := dqCt2) (F := ptsTo dkPtr dqDk dkBs ∗ F) hCalls hSym2 hab hCt1Bnd hCt1Len hCt2Len fun stack0 hB0 => ?_)
  refine AtomSep.Entails.trans (by dsimp only [Frest]; sep_perm) (b1_ok (F := ptsTo dkPtr dqDk dkBs ∗ Frest) hB0 fun stack1 hB1 => ?_)
  refine AtomSep.Entails.trans (by sep_perm) (deser12_loop_ok (dkPtr := dkPtr) (dqDk := dqDk) (F := Frest) 2 3 0 [16, 43, 42, 41, 40, 39, 38, 37, 36, 23] [42, 41, 40, 39, 38, 36]
    (b2IterArgs (ab 0) dkPtr) (b3EntryArgs (ab 0) dkPtr) (B1OutStack (ab 0) sretPtr dkPtr ct1Bs ct2Bs) (decaps768_blk_eq 2 rfl) rfl rfl hDkLen (by decide) (fun _ h => h.b0.len) hB1Upd hB1
    (fun c chunk24 _ => by
      let baseC := dkPtr + BitVec.ofNat 64 (0 + 24 * c); let ebC : ExtBuf := { base := baseC, len := 24, dq := dqDk, constBytes := some chunk24 }
      let s0 : List ExtVal := [.ptr 0 0, .val (.v128 0x0b0a0a09080707060504040302010100#128), .val (.v128 0xfffc0000fffc0000fffc0000fffc0000#128), .val (.int .w64 (ab 0 + 25856#64)), .val (.int .w64 (ab 0 + 20832#64)), .val (.int .w64 (ab 0 + 21096#64)), .val (.int .w64 (dkPtr + 384#64)), .val (.int .w64 (dkPtr + 384#64)), .val (.int .w64 (ab 0 + 11984#64)), .val (.int .w64 (BitVec.ofNat 64 (32 * c)))]
      eval_ext_fast hSt s32 eb32 : stepExtOpsFast ecfgPlain (fun _ _ => none) (fun _ _ => none) ((decapsBlk 2).ops.take 32) s0 [ebC]
      refine ⟨s0, s32, by simp [s0, b2IterArgs, ExtVal.eval], rfl, rfl, hSt, ?_, ?_, ?_, ?_, fun _ _ _ _ => ⟨?_, ?_⟩⟩
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
        simp only [word64_take8_drop_eq, word32_take4_drop_eq, Nat.zero_add]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
        simp only [word64_take8_drop_eq, word32_take4_drop_eq, Nat.zero_add]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
      · rw [envGetList_cons3_map_extVal rfl]; dsimp only [s32, List.map, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ, b2IterArgs]
        simp only [hStep32, hStepOff 0]
      · rw [envGetList_cons3_map_extVal rfl]; dsimp only [s32, List.map, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]; rfl)
    fun stack2 hB1_2 hSH0 => ?_)
  refine AtomSep.Entails.trans (by sep_perm) (b3_ok (F := ptsTo dkPtr dqDk dkBs ∗ Frest) hCalls hab hB1_2 hSH0 fun stack3 hB3 => ?_)
  refine AtomSep.Entails.trans (by sep_perm) (deser12_loop_ok (dkPtr := dkPtr) (dqDk := dqDk) (F := Frest) 4 5 384 [16, 23, 41, 40, 39, 38, 37, 36, 35] [41, 40, 39, 38]
    (b4IterArgs (ab 0) dkPtr) (b5EntryArgs (ab 0) dkPtr) (B3OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs) (decaps768_blk_eq 4 rfl) rfl rfl hDkLen (by decide) (fun _ h => h.b1.b0.len) hB3Upd hB3
    (fun c chunk24 _ => by
      let baseC := dkPtr + BitVec.ofNat 64 (384 + 24 * c); let ebC : ExtBuf := { base := baseC, len := 24, dq := dqDk, constBytes := some chunk24 }
      let s0 : List ExtVal := [.val (.int .w64 (ab 0 + 11984#64)), .val (.v128 0x0b0a0a09080707060504040302010100#128), .val (.v128 0xfffc0000fffc0000fffc0000fffc0000#128), .val (.int .w64 (ab 0 + 25856#64)), .val (.int .w64 (ab 0 + 20832#64)), .val (.int .w64 (ab 0 + 21096#64)), .val (.int .w64 (dkPtr + 384#64)), .ptr 0 0, .val (.int .w64 (BitVec.ofNat 64 (32 * c)))]
      eval_ext_fast hSt s32 eb32 : stepExtOpsFast ecfgPlain (fun _ _ => none) (fun _ _ => none) ((decapsBlk 4).ops.take 32) s0 [ebC]
      refine ⟨s0, s32, by simp [s0, b4IterArgs, ExtVal.eval], rfl, rfl, hSt, ?_, ?_, ?_, ?_, fun _ _ _ _ => ⟨?_, ?_⟩⟩
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
        simp only [word64_take8_drop_eq, word32_take4_drop_eq, Nat.zero_add]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
        simp only [word64_take8_drop_eq, word32_take4_drop_eq, Nat.zero_add]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
      · rw [envGetList_cons3_map_extVal rfl]; dsimp only [s32, List.map, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ, b4IterArgs]
        simp only [hStep32, hStepOff 384]
      · rw [envGetList_cons3_map_extVal rfl]; dsimp only [s32, List.map, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]; rfl)
    fun stack4 hB3_4 hSH1 => ?_)
  refine AtomSep.Entails.trans (by sep_perm) (b5_ok (F := ptsTo dkPtr dqDk dkBs ∗ Frest) hCalls hab hB3_4 hSH1 fun stack5 hB5 => ?_)
  refine AtomSep.Entails.trans (by sep_perm) (deser12_loop_ok (dkPtr := dkPtr) (dqDk := dqDk) (F := Frest) 6 7 768 [16, 23, 40, 39, 38, 37, 36, 35] [39, 38, 37]
    (b6IterArgs (ab 0) dkPtr) (b7EntryArgs (ab 0)) (B5OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs) (decaps768_blk_eq 6 rfl) rfl rfl hDkLen (by decide) (fun _ h => h.b3.b1.b0.len)
    (fun s o v h hLo hHi hLv => ⟨hB3Upd s o v h.b3 hLo hHi hLv, (writeSlice_slice_disjoint_left (by omega) (by have := h.b3.b1.b0.len; omega)).trans h.slot2064, polyOnStack_writeSlice_disjoint_right h.sHat1 (by omega) (by have := h.b3.b1.b0.len; omega)⟩) hB5
    (fun c chunk24 _ => by
      let baseC := dkPtr + BitVec.ofNat 64 (768 + 24 * c); let ebC : ExtBuf := { base := baseC, len := 24, dq := dqDk, constBytes := some chunk24 }
      let s0 : List ExtVal := [.val (.v128 0x0b0a0a09080707060504040302010100#128), .val (.v128 0xfffc0000fffc0000fffc0000fffc0000#128), .val (.int .w64 (ab 0 + 25856#64)), .val (.int .w64 (ab 0 + 20832#64)), .val (.int .w64 (ab 0 + 21096#64)), .val (.int .w64 (ab 0 + 11984#64)), .ptr 0 0, .val (.int .w64 (BitVec.ofNat 64 (32 * c)))]
      eval_ext_fast hSt s32 eb32 : stepExtOpsFast ecfgPlain (fun _ _ => none) (fun _ _ => none) ((decapsBlk 6).ops.take 32) s0 [ebC]
      refine ⟨s0, s32, by simp [s0, b6IterArgs, ExtVal.eval], rfl, rfl, hSt, ?_, ?_, ?_, ?_, fun _ _ _ _ => ⟨?_, ?_⟩⟩
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
        simp only [word64_take8_drop_eq, word32_take4_drop_eq, Nat.zero_add]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
        simp only [word64_take8_drop_eq, word32_take4_drop_eq, Nat.zero_add]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]; rfl
      · rw [envGet_map_extVal rfl]; dsimp only [s32, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
      · rw [envGetList_cons3_map_extVal rfl]; dsimp only [s32, List.map, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ, b6IterArgs]
        simp only [hStep32, hStepOff 768]
      · rw [envGetList_cons3_map_extVal rfl]; dsimp only [s32, List.map, extEnvGet, ExtVal.eval, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]; rfl)
    fun stack6 hB5_6 hSH2 => ?_)
  exact AtomSep.Entails.trans (by dsimp only [Frest]; sep_perm) (hNext stack6 ⟨hB5_6.b3.b1, hB5_6.slot2064, hB5_6.b3.slot2096, hB5_6.b3.sHat0, hB5_6.sHat1, hSH2⟩)

/-! ## Section 4: Fast Meta Stepper + Stage 2 (`b7..b31 -> b32`: `deser10(ct1)` + `FwdNTT(u)`) -/

private meta def reduceNatExpr (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  Lean.Meta.whnf e

private meta partial def unwrapBaseProj (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnfCore e
  match e with
  | .proj tyName 0 inner =>
    if tyName == ``SymBuf then
      let inner ← Lean.Meta.whnf inner
      if inner.isAppOfArity ``SymBuf.mk 7 then unwrapBaseProj (inner.getArg! 0)
      else pure e
    else pure e
  | _ =>
    if e.isAppOfArity ``SymBuf.base 1 then
      let inner ← Lean.Meta.whnf (e.getArg! 0)
      if inner.isAppOfArity ``SymBuf.mk 7 then unwrapBaseProj (inner.getArg! 0)
      else pure e
    else pure e

private meta def lookupConcreteList? : Lean.Expr → Nat → Option Lean.Expr
  | e, 0 => if e.isAppOfArity ``List.cons 3 then some (e.getArg! 1) else none
  | e, n + 1 => if e.isAppOfArity ``List.cons 3 then lookupConcreteList? (e.getArg! 2) n else none

private meta def cleanSymExpr (e : Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.Meta.transform e (post := fun sub => do
    if sub.isHeadBetaTarget then
      return .done sub.headBeta
    if sub.isAppOfArity ``ProofLib.V4.argAt 2 then
      let xs := sub.getArg! 0
      let kE ← reduceNatExpr (sub.getArg! 1)
      if let some k := kE.rawNatLit? then
        if let some elem := lookupConcreteList? xs k then
          return .done elem
    if sub.isAppOfArity ``ProofLib.V4.Val.as128 1 then
      let arg := sub.getArg! 0
      if arg.isAppOfArity ``Val.v128 1 then
        return .done (arg.getArg! 0)
    if sub.isAppOfArity ``ProofLib.V4.Val.asInt 2 then
      let wTy := sub.getArg! 0
      let arg := sub.getArg! 1
      if arg.isAppOfArity ``Val.int 2 && arg.getArg! 0 == wTy then
        return .done (arg.getArg! 1)
    if sub.isAppOfArity ``ProofLib.V4.Val.asBool 1 then
      let arg := sub.getArg! 0
      if arg.isAppOfArity ``Val.bool 1 then
        return .done (arg.getArg! 0)
    if sub.isAppOfArity ``ProofLib.V4.evalCorePureOp 5 then
      let op := sub.getArg! 3
      if op.isAppOfArity ``ProofLib.V4.CorePureOp.const 2 then
        return .done (Lean.mkApp2 (Lean.mkConst ``Val.int) (op.getArg! 0) (op.getArg! 1))
      if op.isAppOfArity ``ProofLib.V4.CorePureOp.const128 1 then
        return .done (Lean.mkApp (Lean.mkConst ``Val.v128) (op.getArg! 0))
      if op.isAppOfArity ``ProofLib.V4.CorePureOp.bin 2 then
        let args := sub.getArg! 4
        if let (some a, some b) := (lookupConcreteList? args 0, lookupConcreteList? args 1) then
          if a.isAppOfArity ``Val.int 2 && b.isAppOfArity ``Val.int 2 then
            return .done (Lean.mkApp2 (Lean.mkConst ``Val.int) (op.getArg! 1)
              (Lean.mkApp4 (Lean.mkConst ``ProofLib.V4.evalBinOp) (op.getArg! 0) (op.getArg! 1)
                (a.getArg! 1) (b.getArg! 1)))
    if sub.isAppOfArity ``List.drop 3 then
      let n := sub.getArg! 1
      if !n.hasFVar && n.rawNatLit?.isNone then
        let n' ← Lean.Meta.whnf n
        return .done (Lean.mkApp3 (Lean.mkConst ``List.drop [Lean.Level.zero]) (sub.getArg! 0) n' (sub.getArg! 2))
    if sub.isAppOfArity ``List.take 3 then
      let n := sub.getArg! 1
      if !n.hasFVar && n.rawNatLit?.isNone then
        let n' ← Lean.Meta.whnf n
        return .done (Lean.mkApp3 (Lean.mkConst ``List.take [Lean.Level.zero]) (sub.getArg! 0) n' (sub.getArg! 2))
    if sub.isAppOfArity ``HDiv.hDiv 6 && !sub.hasFVar then
      let w ← Lean.Meta.whnf sub
      if w.rawNatLit?.isSome then return .done w
    if sub.isAppOfArity ``BitVec.truncate 3 && !sub.hasFVar then
      let nE ← reduceNatExpr (sub.getArg! 1)
      if nE.rawNatLit? == some 16 then
        let valNat ← Lean.Meta.whnf (Lean.mkApp2 (Lean.mkConst ``BitVec.toNat) (Lean.mkNatLit 16) sub)
        if let some v := valNat.rawNatLit? then
          return .done (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 16) (Lean.mkNatLit v))
    return .done sub)

private meta def reduceSymValFlat (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  if e.isAppOfArity ``SymVal.ptr 2 then
    return Lean.mkApp2 (Lean.mkConst ``SymVal.ptr)
      (← reduceNatExpr (e.getArg! 0)) (← reduceNatExpr (e.getArg! 1))
  else if e.isAppOfArity ``SymVal.ptrPage 2 then
    return Lean.mkApp2 (Lean.mkConst ``SymVal.ptrPage)
      (← reduceNatExpr (e.getArg! 0)) (← reduceNatExpr (e.getArg! 1))
  else if e.isAppOfArity ``SymVal.ptrPageOff 2 then
    return Lean.mkApp2 (Lean.mkConst ``SymVal.ptrPageOff)
      (← reduceNatExpr (e.getArg! 0)) (← reduceNatExpr (e.getArg! 1))
  else if e.isAppOfArity ``SymVal.val 1 then
    let v ← Lean.Meta.whnf (e.getArg! 0)
    if v.isAppOfArity ``Val.int 2 then
      let w ← Lean.Meta.whnf (v.getArg! 0)
      let bv ← cleanSymExpr (v.getArg! 1)
      return Lean.mkApp (Lean.mkConst ``SymVal.val) (Lean.mkApp2 (Lean.mkConst ``Val.int) w bv)
    else if v.isAppOfArity ``Val.bool 1 then
      let b ← cleanSymExpr (v.getArg! 0)
      let b ← if !b.hasFVar then Lean.Meta.whnf b else pure b
      return Lean.mkApp (Lean.mkConst ``SymVal.val) (Lean.mkApp (Lean.mkConst ``Val.bool) b)
    else if v.isAppOfArity ``Val.v128 1 then
      let bv ← cleanSymExpr (v.getArg! 0)
      return Lean.mkApp (Lean.mkConst ``SymVal.val) (Lean.mkApp (Lean.mkConst ``Val.v128) bv)
    else
      return Lean.mkApp (Lean.mkConst ``SymVal.val) v
  else
    return e

private meta def reduceCacheEntryFlat (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  if e.isAppOfArity ``Prod.mk 4 then
    let k ← reduceNatExpr (e.getArg! 2)
    let v ← cleanSymExpr (e.getArg! 3)
    return Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero])
      (e.getArg! 0) (e.getArg! 1) k v
  else
    return e

private meta def reduceSymBufFlat (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  if e.isAppOfArity ``SymBuf.mk 7 then
    let base ← unwrapBaseProj (e.getArg! 0)
    let len ← reduceNatExpr (e.getArg! 1)
    let dq ← Lean.Meta.whnf (e.getArg! 2)
    let constBytes ← Lean.Meta.whnf (e.getArg! 3)
    let chunk16 ← Lean.Meta.whnf (e.getArg! 4)
    let cache16 ← reduceListWith reduceCacheEntryFlat (e.getArg! 5)
    let cache8 ← reduceListWith reduceCacheEntryFlat (e.getArg! 6)
    return Lean.mkAppN (Lean.mkConst ``SymBuf.mk) #[base, len, dq, constBytes, chunk16, cache16, cache8]
  else
    return e

private abbrev arm64WpFuncM_preserveLow64 := @MlKemV5SymEngine.arm64WpFuncM_isaRaw_preserveLow64

private structure Deser10SimdInvV5 (v9 v10 v11 v12 v21 : BitVec 128) : Prop where
  hv9 : v9.truncate 64 = 0x000003f003c00300#64
  hv10 : v10.truncate 64 = 0x000203f003c00300#64
  hv11 : v11.truncate 64 = 0xfffafffcfffe0000#64
  hv12 : v12.truncate 64 = 0x0d010d010d010d01#64
  hv21 : v21.truncate 64 = 0x0000000400060008#64

private theorem lane16_of_trunc64 {v : BitVec 128} {c : BitVec 64}
    (h : v.truncate 64 = c) (k : Fin 4) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16 v ⟨k.val, by omega⟩ =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (c.zeroExtend 128) ⟨k.val, by omega⟩ := by
  subst h
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16,
    BitVec.truncate, BitVec.zeroExtend, hr, show 16 * k.val + r < 64 by omega, show 16 * k.val + r < 128 by omega]

private theorem lane16_or (a b : BitVec 128) (i : Fin 8) :
    lane16 (a ||| b) i = lane16 a i ||| lane16 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr; simp [lane16, hr]

private theorem decodeCoeff16_10_bit (x0 x1 x2 x3 x4 : BitVec 8) (j : Fin 4) :
    decodeCoeff16 10 [x0, x1, x2, x3, x4] j.val =
      match j with
      | ⟨0, _⟩ => x0.zeroExtend 16 ||| ((x1.zeroExtend 16 &&& 0x3#16) <<< 8)
      | ⟨1, _⟩ => (x1.zeroExtend 16 >>> 2) ||| ((x2.zeroExtend 16 &&& 0xf#16) <<< 6)
      | ⟨2, _⟩ => (x2.zeroExtend 16 >>> 4) ||| ((x3.zeroExtend 16 &&& 0x3f#16) <<< 4)
      | ⟨3, _⟩ => (x3.zeroExtend 16 >>> 6) ||| (x4.zeroExtend 16 <<< 2) := by
  have hMask : ∀ (m : BitVec 16) (w : Nat),
      (∀ k : Fin 16, m.getLsbD k.val = decide (k.val < w)) →
      ∀ r < 16, m.getLsbD r = decide (r < w) := fun _ _ h r hr => h ⟨r, hr⟩
  have hM2 : ∀ r < 16, (0x3#16 : BitVec 16).getLsbD r = decide (r < 2) := hMask 0x3#16 2 (by decide)
  have hM4 : ∀ r < 16, (0xf#16 : BitVec 16).getLsbD r = decide (r < 4) := hMask 0xf#16 4 (by decide)
  have hM6 : ∀ r < 16, (0x3f#16 : BitVec 16).getLsbD r = decide (r < 6) := hMask 0x3f#16 6 (by decide)
  have hZ : ∀ (x : BitVec 8) (r : Nat), r < 16 → (x.zeroExtend 16).getLsbD r = x.getLsbD r := fun x r hr => by
    simp [BitVec.zeroExtend, hr]
  have hGe : ∀ (x : BitVec 8) (r : Nat), 8 ≤ r → x.getLsbD r = false := fun x r hr => BitVec.getLsbD_of_ge x r hr
  rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> try omega
  · apply BitVec.eq_of_getLsbD_eq; intro r hr
    rw [getLsbD_decodeCoeff16 10 _ _ r (by decide) (by simp)]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hZ _ _ hr, hr, decide_true, Bool.true_and]
    by_cases h8 : r < 8
    · simp [show r < 10 by omega, show r / 8 = 0 by omega, show r % 8 = r by omega, h8]
    · by_cases h10 : r < 10
      · simp [h10, h8, show r / 8 = 1 by omega, show r % 8 = r - 8 by omega, hGe x0 r (by omega),
          hZ x1 (r - 8) (by omega), hM2 (r - 8) (by omega), show r - 8 < 2 by omega]
      · simp [h10, h8, hGe x0 r (by omega), hM2 (r - 8) (by omega), show ¬ (r - 8 < 2) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro r hr
    rw [getLsbD_decodeCoeff16 10 _ _ r (by decide) (by simp)]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hr, decide_true, Bool.true_and]
    by_cases h6 : r < 6
    · simp [show r < 10 by omega, show (10 + r) / 8 = 1 by omega, show (10 + r) % 8 = 2 + r by omega, h6, hZ x1 (2 + r) (by omega)]
    · by_cases h10 : r < 10
      · simp [h10, h6, show (10 + r) / 8 = 2 by omega, show (10 + r) % 8 = r - 6 by omega,
          hZ x1 (2 + r) (by omega), hGe x1 (2 + r) (by omega),
          hZ x2 (r - 6) (by omega), hM4 (r - 6) (by omega), show r - 6 < 4 by omega]
      · by_cases h14 : 2 + r < 16
        · simp [h10, h6, hZ x1 (2 + r) h14, hGe x1 (2 + r) (by omega),
            hM4 (r - 6) (by omega), show ¬ (r - 6 < 4) by omega]
        · simp [h10, h6, BitVec.getLsbD_of_ge (x1.zeroExtend 16) (2 + r) (by omega),
            hM4 (r - 6) (by omega), show ¬ (r - 6 < 4) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro r hr
    rw [getLsbD_decodeCoeff16 10 _ _ r (by decide) (by simp)]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hr, decide_true, Bool.true_and]
    by_cases h4 : r < 4
    · simp [show r < 10 by omega, show (20 + r) / 8 = 2 by omega, show (20 + r) % 8 = 4 + r by omega, h4, hZ x2 (4 + r) (by omega)]
    · by_cases h10 : r < 10
      · simp [h10, h4, show (20 + r) / 8 = 3 by omega, show (20 + r) % 8 = r - 4 by omega,
          hZ x2 (4 + r) (by omega), hGe x2 (4 + r) (by omega),
          hZ x3 (r - 4) (by omega), hM6 (r - 4) (by omega), show r - 4 < 6 by omega]
      · by_cases h12 : 4 + r < 16
        · simp [h10, h4, hZ x2 (4 + r) h12, hGe x2 (4 + r) (by omega),
            hM6 (r - 4) (by omega), show ¬ (r - 4 < 6) by omega]
        · simp [h10, h4, BitVec.getLsbD_of_ge (x2.zeroExtend 16) (4 + r) (by omega),
            hM6 (r - 4) (by omega), show ¬ (r - 4 < 6) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro r hr
    rw [getLsbD_decodeCoeff16 10 _ _ r (by decide) (by simp)]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hr, decide_true, Bool.true_and]
    by_cases h2 : r < 2
    · simp [show r < 10 by omega, show (30 + r) / 8 = 3 by omega, show (30 + r) % 8 = 6 + r by omega, h2, hZ x3 (6 + r) (by omega)]
    · by_cases h10 : r < 10
      · simp [h10, h2, show (30 + r) / 8 = 4 by omega, show (30 + r) % 8 = r - 2 by omega,
          hZ x3 (6 + r) (by omega), hGe x3 (6 + r) (by omega), hZ x4 (r - 2) (by omega)]
      · by_cases h10' : 6 + r < 16
        · simp [h10, h2, hZ x3 (6 + r) h10', hGe x3 (6 + r) (by omega),
            hZ x4 (r - 2) (by omega), hGe x4 (r - 2) (by omega)]
        · simp [h10, h2, BitVec.getLsbD_of_ge (x3.zeroExtend 16) (6 + r) (by omega),
            hZ x4 (r - 2) (by omega), hGe x4 (r - 2) (by omega)]

private theorem deser10_group4_eq
    (x0 x1 x2 x3 x4 : BitVec 8) (v9 v10 v11 v21 : BitVec 128)
    (hv9 : v9.truncate 64 = 0x000003f003c00300#64) (hv10 : v10.truncate 64 = 0x000203f003c00300#64)
    (hv11 : v11.truncate 64 = 0xfffafffcfffe0000#64) (hv21 : v21.truncate 64 = 0x0000000400060008#64) (j : Fin 4) :
    let wLo := AsmCore.word32OfBytesLE [x0, x1, x2, x3] 0
    let wHi := AsmCore.word32OfBytesLE [x1, x2, x3, x4] 0
    let lo := simdUshl4h (simdUshll8h0 (wLo.zeroExtend 128)) v11
    let hi0 := simdUshl4h (simdUshll8h0 (wHi.zeroExtend 128)) v21
    let hi := simdIns16 (((hi0 &&& v9).truncate 64).zeroExtend 128) 3 (lane16 (simdUshl4h hi0 v10) 3)
    lane16 (hi ||| lo) ⟨j.val, by omega⟩ = decodeCoeff16 10 [x0, x1, x2, x3, x4] j.val := by
  intro wLo wHi lo hi0 hi
  have hT : ∀ {v : BitVec 128} {c : BitVec 64}, v.truncate 64 = c → ∀ (i : Fin 8), i.val < 4 →
      lane16 v i = lane16 (c.zeroExtend 128) i := fun h i hi4 => lane16_of_trunc64 h ⟨i.val, hi4⟩
  have h10_3 : lane16 v10 3 = 2#16 := by rw [hT hv10 3 (by decide)]; decide
  have hAnd64 : ∀ (a : BitVec 128) (i : Fin 8), i.val < 4 →
      lane16 (((a &&& v9).truncate 64).zeroExtend 128) i = lane16 a i &&& lane16 ((0x000003f003c00300#64).zeroExtend 128) i := fun a i hi4 => by
    rw [← hT hv9 i hi4]; apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp [lane16, BitVec.truncate, BitVec.zeroExtend, hr, show 16 * i.val + r < 64 by omega, show 16 * i.val + r < 128 by omega]
  have hLane8 : ∀ (b0 b1 b2 b3 : BitVec 8) (i : Fin 16), i.val < 4 →
      lane8 ((AsmCore.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 128) i = [b0, b1, b2, b3].getD i.val 0#8 := fun b0 b1 b2 b3 ⟨k, hk⟩ hk4 => by
    dsimp only at hk4
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    have h8 : 8 * k + r < 32 := by omega
    simp only [lane8, AsmCore.word32OfBytesLE, BitVec.zeroExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hr, decide_true, Bool.true_and,
      show 8 * k + r < 128 by omega, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rcases k with _ | _ | _ | _ | k <;> try omega
    · simp [hr]
    · simp [hr, show ¬ (8 + r < 8) by omega]
    · simp [hr, show ¬ (16 + r < 8) by omega, show ¬ (16 + r - 8 < 8) by omega, show 16 + r - 8 - 8 = r by omega]
    · simp [show ¬ (24 + r < 8) by omega, show ¬ (24 + r - 8 < 8) by omega, show ¬ (24 + r - 8 - 8 < 8) by omega, show 24 + r - 8 - 8 - 8 = r by omega]
  have hC : lane16 ((0xfffafffcfffe0000#64).zeroExtend 128) 0 = 0x0000#16 ∧ lane16 ((0xfffafffcfffe0000#64).zeroExtend 128) 1 = 0xfffe#16 ∧
      lane16 ((0xfffafffcfffe0000#64).zeroExtend 128) 2 = 0xfffc#16 ∧ lane16 ((0xfffafffcfffe0000#64).zeroExtend 128) 3 = 0xfffa#16 ∧
      lane16 ((0x0000000400060008#64).zeroExtend 128) 0 = 0x0008#16 ∧ lane16 ((0x0000000400060008#64).zeroExtend 128) 1 = 0x0006#16 ∧
      lane16 ((0x0000000400060008#64).zeroExtend 128) 2 = 0x0004#16 ∧ lane16 ((0x0000000400060008#64).zeroExtend 128) 3 = 0x0000#16 ∧
      lane16 ((0x000003f003c00300#64).zeroExtend 128) 0 = 0x0300#16 ∧ lane16 ((0x000003f003c00300#64).zeroExtend 128) 1 = 0x03c0#16 ∧
      lane16 ((0x000003f003c00300#64).zeroExtend 128) 2 = 0x03f0#16 := by decide
  have hSh : (∀ x : BitVec 16, simdUshlElem16 x 0x0000#16 = x) ∧ (∀ x : BitVec 16, simdUshlElem16 x 0xfffe#16 = x >>> 2) ∧
      (∀ x : BitVec 16, simdUshlElem16 x 0xfffc#16 = x >>> 4) ∧ (∀ x : BitVec 16, simdUshlElem16 x 0xfffa#16 = x >>> 6) ∧
      (∀ x : BitVec 16, simdUshlElem16 x 0x0008#16 = x <<< 8) ∧ (∀ x : BitVec 16, simdUshlElem16 x 0x0006#16 = x <<< 6) ∧
      (∀ x : BitVec 16, simdUshlElem16 x 0x0004#16 = x <<< 4) ∧ (∀ x : BitVec 16, simdUshlElem16 x 0x0002#16 = x <<< 2) :=
    ⟨fun _ => by simp [simdUshlElem16], fun _ => by simp [simdUshlElem16],
     fun _ => by simp [simdUshlElem16], fun _ => by simp [simdUshlElem16],
     fun _ => by simp [simdUshlElem16], fun _ => by simp [simdUshlElem16],
     fun _ => by simp [simdUshlElem16], fun _ => by simp [simdUshlElem16]⟩
  have hShlAnd : ∀ (x : BitVec 16) (m : BitVec 16) (s : Nat), (x <<< s) &&& (m <<< s) = (x &&& m) <<< s := fun x m s => by
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hr, decide_true, Bool.true_and]
    by_cases hs : r < s <;> simp [hs]
  rw [decodeCoeff16_10_bit]; dsimp only [hi, lo, wLo, wHi]; rw [lane16_or, lane16_simdIns16]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, show (0 : Nat) ≠ 3 by decide, ↓reduceIte, hAnd64 hi0 0 (by decide),
      hi0, wHi, lane16_simdUshl4h, lane16_simdUshll8h0, show (0 : Nat) < 4 by decide, show (⟨0, by omega⟩ : Fin 16) = 0 from rfl,
      hLane8 x1 x2 x3 x4 0 (by decide), hLane8 x0 x1 x2 x3 0 (by decide), hT hv11 0 (by decide), hT hv21 0 (by decide), hC,
      hSh, List.getD_cons_zero]
    rw [BitVec.or_comm, show (0x0300#16 : BitVec 16) = 0x3#16 <<< 8 by decide, hShlAnd]
  · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, show (1 : Nat) ≠ 3 by decide, ↓reduceIte, hAnd64 hi0 1 (by decide),
      hi0, wHi, lane16_simdUshl4h, lane16_simdUshll8h0, show (1 : Nat) < 4 by decide, show (⟨1, by omega⟩ : Fin 16) = 1 from rfl,
      hLane8 x1 x2 x3 x4 1 (by decide), hLane8 x0 x1 x2 x3 1 (by decide), hT hv11 1 (by decide), hT hv21 1 (by decide), hC,
      hSh, List.getD_cons_zero, List.getD_cons_succ]
    rw [BitVec.or_comm, show (0x03c0#16 : BitVec 16) = 0xf#16 <<< 6 by decide, hShlAnd]
  · simp only [show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, Fin.isValue, Fin.val_two, show (2 : Nat) ≠ 3 by decide, ↓reduceIte, hAnd64 hi0 2 (by decide),
      hi0, wHi, lane16_simdUshl4h, lane16_simdUshll8h0, show (2 : Nat) < 4 by decide, show (⟨2, by omega⟩ : Fin 16) = 2 from rfl,
      hLane8 x1 x2 x3 x4 2 (by decide), hLane8 x0 x1 x2 x3 2 (by decide), hT hv11 2 (by decide), hT hv21 2 (by decide), hC,
      hSh, List.getD_cons_zero, List.getD_cons_succ]
    rw [BitVec.or_comm, show (0x03f0#16 : BitVec 16) = 0x3f#16 <<< 4 by decide, hShlAnd]
  · simp only [show (⟨3, by omega⟩ : Fin 8) = 3 from rfl, Fin.isValue, show (3 : Fin 8).val = 3 from rfl, eq_self, ↓reduceIte,
      hi0, wHi, lane16_simdUshl4h, lane16_simdUshll8h0, show (3 : Nat) < 4 by decide, show (⟨3, by omega⟩ : Fin 16) = 3 from rfl,
      hLane8 x1 x2 x3 x4 3 (by decide), hLane8 x0 x1 x2 x3 3 (by decide), hT hv11 3 (by decide), hT hv21 3 (by decide), h10_3, hC,
      hSh]; exact BitVec.or_comm _ _

private theorem decomp10_hw_vec_eq
    (raw v12 : BitVec 128) (hv12 : v12.truncate 64 = 0x0d010d010d010d01#64)
    (hRaw : ∀ i : Fin 8, (lane16 raw i).toNat < 1024) :
    simdTrn1_8h
      (simdUshr4s (simdUmlal4s 0x00000200000002000000020000000200#128 (simdXtn4h (raw &&& 0x000003ff000003ff000003ff000003ff#128)) v12) 10)
      (simdUshr4s (simdUmlal4s 0x00000200000002000000020000000200#128 (simdShrn4h16 raw) v12) 10) =
    pack8x16 fun i => neonDecompressLane16 10 (lane16 raw i) := by
  have h12 : ∀ k : Fin 4, lane16 v12 ⟨k.val, by omega⟩ = 3329#16 := fun k => by rw [lane16_of_trunc64 hv12 k]; fin_cases k <;> decide
  have h512 : ∀ k : Fin 4, lane32 0x00000200000002000000020000000200#128 k = 512#32 := fun k => by fin_cases k <;> decide
  have hM : ∀ k : Fin 4, (lane32 0x000003ff000003ff000003ff000003ff#128 k).truncate 16 = 0x03ff#16 := fun k => by fin_cases k <;> decide
  have hTrn : ∀ (a b : BitVec 128) (i : Fin 8), lane16 (simdTrn1_8h a b) i =
      if i.val % 2 = 0 then (lane32 a ⟨i.val / 2, by omega⟩).truncate 16 else (lane32 b ⟨i.val / 2, by omega⟩).truncate 16 := fun a b i => by
    rw [lane16_simdTrn1_8h]
    by_cases hEv : i.val % 2 = 0 <;> (
      simp only [hEv, beq_iff_eq, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro r hr
      simp only [lane16, lane32, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and,
        show r < 32 by omega, show 32 * (i.val / 2) + r = 16 * (i.val / 2 * 2) + r by omega])
  have hEven : ∀ k : Fin 4, (lane32 (raw &&& 0x000003ff000003ff000003ff000003ff#128) k).truncate 16 = lane16 raw ⟨2 * k.val, by omega⟩ := fun k => by
    have hMask : lane16 raw ⟨2 * k.val, by omega⟩ &&& 0x03ff#16 = lane16 raw ⟨2 * k.val, by omega⟩ := by
      have hB : lane16 raw ⟨2 * k.val, by omega⟩ < 1024#16 := by simpa [BitVec.lt_def] using hRaw ⟨2 * k.val, by omega⟩
      bv_solve
    rw [← hMask, ← hM k]; apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [lane16, lane32, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      hr, decide_true, Bool.true_and, show r < 32 by omega, show 16 * (2 * k.val) + r = 32 * k.val + r by omega]
  have hOdd : ∀ k : Fin 4, (lane32 raw k >>> 16).truncate 16 = lane16 raw ⟨2 * k.val + 1, by omega⟩ := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [lane16, lane32, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
      hr, decide_true, Bool.true_and, show 16 + r < 32 by omega, show 32 * k.val + (16 + r) = 16 * (2 * k.val + 1) + r by omega]
  have hSingle : ∀ y : BitVec 16, ((512#32 + y.zeroExtend 32 * 3329#32) >>> 10).truncate 16 = neonDecompressLane16 10 y := fun y => by
    unfold neonDecompressLane16; rw [BitVec.add_comm]; rfl
  apply ext_lane16; intro i; rw [lane16_pack8x16, hTrn]
  by_cases hEv : i.val % 2 = 0
  · simp only [hEv, ↓reduceIte, lane32_simdUshr4s, lane32_simdUmlal4s, lane16_simdXtn4h, h512, hEven, show i.val / 2 < 4 by omega, ↓reduceDIte]
    have hV12 := h12 ⟨i.val / 2, by omega⟩; dsimp only at hV12; rw [hV12, show (⟨2 * (i.val / 2), by omega⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)]; exact hSingle _
  · simp only [hEv, ↓reduceIte, lane32_simdUshr4s, lane32_simdUmlal4s, lane16_simdShrn4h16, h512, hOdd, show i.val / 2 < 4 by omega, ↓reduceDIte]
    have hV12 := h12 ⟨i.val / 2, by omega⟩; dsimp only at hV12; rw [hV12, show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)]; exact hSingle _

/-- Full 8-lane `deserialize_10 + decompress_10` bridge on a 10-byte half-chunk of a 20-byte chunk. -/
private theorem deser10_hw_half_eq
    (chunk20 : List (BitVec 8)) (hLen : chunk20.length = 20)
    (v9 v10 v11 v12 v21 : BitVec 128) (hInv : Deser10SimdInvV5 v9 v10 v11 v12 v21) (half : Nat) (hHalf : half < 2) :
    let off0 := 10 * half
    let grp := fun (wLo wHi : BitVec 32) =>
      let lo := simdUshl4h (simdUshll8h0 (wLo.zeroExtend 128)) v11
      let hi0 := simdUshl4h (simdUshll8h0 (wHi.zeroExtend 128)) v21
      (simdIns16 (((hi0 &&& v9).truncate 64).zeroExtend 128) 3 (lane16 (simdUshl4h hi0 v10) 3), lo)
    let raw :=
      bvInsertBits 64 64 (grp (AsmCore.word32OfBytesLE chunk20 off0) (AsmCore.word32OfBytesLE chunk20 (off0 + 1))).1
        (grp (AsmCore.word32OfBytesLE chunk20 (off0 + 5)) (AsmCore.word32OfBytesLE chunk20 (off0 + 6))).1 |||
      bvInsertBits 64 64 (grp (AsmCore.word32OfBytesLE chunk20 off0) (AsmCore.word32OfBytesLE chunk20 (off0 + 1))).2
        (grp (AsmCore.word32OfBytesLE chunk20 (off0 + 5)) (AsmCore.word32OfBytesLE chunk20 (off0 + 6))).2
    simdTrn1_8h
      (simdUshr4s (simdUmlal4s 0x00000200000002000000020000000200#128 (simdXtn4h (raw &&& 0x000003ff000003ff000003ff000003ff#128)) v12) 10)
      (simdUshr4s (simdUmlal4s 0x00000200000002000000020000000200#128 (simdShrn4h16 raw) v12) 10) =
    pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 chunk20 (8 * half + i.val)) := by
  intro off0 grp raw
  have hInsLane : ∀ (a b : BitVec 128) (i : Fin 8), lane16 (bvInsertBits 64 64 a b) i =
      if h : i.val < 4 then lane16 a ⟨i.val, by omega⟩ else lane16 b ⟨i.val - 4, by omega⟩ := fun a b i => by
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [lane16, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
    rw [ProofLib.V4.bvInsertBits_getLsbD 64 64 a b (by omega)]
    by_cases h1 : i.val < 4
    · have hF : ¬(64 ≤ 16 * i.val + r ∧ 16 * i.val + r < 64 + 64) := by omega
      simp only [h1, hF, ↓reduceDIte, ↓reduceIte, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
    · have hT : 64 ≤ 16 * i.val + r ∧ 16 * i.val + r < 64 + 64 := by omega
      simp only [h1, hT, and_self, ↓reduceDIte, ↓reduceIte, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]; congr 1; omega
  have hWord5 : ∀ k, AsmCore.word32OfBytesLE chunk20 k = AsmCore.word32OfBytesLE [chunk20.getD k 0#8, chunk20.getD (k + 1) 0#8, chunk20.getD (k + 2) 0#8, chunk20.getD (k + 3) 0#8] 0 ∧
      AsmCore.word32OfBytesLE chunk20 (k + 1) = AsmCore.word32OfBytesLE [chunk20.getD (k + 1) 0#8, chunk20.getD (k + 2) 0#8, chunk20.getD (k + 3) 0#8, chunk20.getD (k + 4) 0#8] 0 := fun k => by
    constructor <;> simp [AsmCore.word32OfBytesLE, List.getD, Nat.add_assoc]
  have hSub5 : ∀ g j, g < 4 → j < 4 → decodeCoeff16 10 [chunk20.getD (5 * g) 0#8, chunk20.getD (5 * g + 1) 0#8, chunk20.getD (5 * g + 2) 0#8, chunk20.getD (5 * g + 3) 0#8, chunk20.getD (5 * g + 4) 0#8] j = decodeCoeff16 10 chunk20 (4 * g + j) := fun g j hg hj => by
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    rw [getLsbD_decodeCoeff16 10 _ j r (by decide) (by simp; omega), getLsbD_decodeCoeff16 10 _ (4 * g + j) r (by decide) (by omega)]
    by_cases hr10 : r < 10
    · simp only [decide_eq_true hr10, Bool.true_and, show ((4 * g + j) * 10 + r) / 8 = 5 * g + (j * 10 + r) / 8 by omega, show ((4 * g + j) * 10 + r) % 8 = (j * 10 + r) % 8 by omega]
      have hQ : (j * 10 + r) / 8 < 5 := by omega
      set q := (j * 10 + r) / 8; interval_cases q <;> simp [List.getD]
    · simp [hr10]
  have hGrpAt : ∀ (g : Nat) (j : Fin 4), g < 4 →
      lane16 ((grp (AsmCore.word32OfBytesLE chunk20 (5 * g)) (AsmCore.word32OfBytesLE chunk20 (5 * g + 1))).1 |||
              (grp (AsmCore.word32OfBytesLE chunk20 (5 * g)) (AsmCore.word32OfBytesLE chunk20 (5 * g + 1))).2) ⟨j.val, by omega⟩ =
      decodeCoeff16 10 chunk20 (4 * g + j.val) := fun g j hg => by
    have hw := hWord5 (5 * g)
    have hG := deser10_group4_eq (chunk20.getD (5 * g) 0#8) (chunk20.getD (5 * g + 1) 0#8) (chunk20.getD (5 * g + 2) 0#8)
      (chunk20.getD (5 * g + 3) 0#8) (chunk20.getD (5 * g + 4) 0#8) v9 v10 v11 v21 hInv.hv9 hInv.hv10 hInv.hv11 hInv.hv21 j
    dsimp only [grp] at *; rw [hw.1, hw.2]; exact hG.trans (hSub5 g j.val hg j.isLt)
  have hRawLane : ∀ i : Fin 8, lane16 raw i = decodeCoeff16 10 chunk20 (8 * half + i.val) := fun i => by
    dsimp only [raw]; rw [lane16_or, hInsLane, hInsLane]
    by_cases hi : i.val < 4
    · simp only [hi, ↓reduceDIte, ← lane16_or, show off0 = 5 * (2 * half) by omega]
      simpa [show 4 * (2 * half) + i.val = 8 * half + i.val by omega] using hGrpAt (2 * half) ⟨i.val, hi⟩ (by omega)
    · simp only [hi, ↓reduceDIte, ← lane16_or, show off0 + 5 = 5 * (2 * half + 1) by omega, show off0 + 6 = 5 * (2 * half + 1) + 1 by omega]
      simpa [show 4 * (2 * half + 1) + (i.val - 4) = 8 * half + i.val by omega] using hGrpAt (2 * half + 1) ⟨i.val - 4, by omega⟩ (by omega)
  have hRawLt : ∀ i : Fin 8, (lane16 raw i).toNat < 1024 := fun i => by
    rw [hRawLane i]; set y := decodeCoeff16 10 chunk20 (8 * half + i.val)
    have hMask : y &&& 0x03ff#16 = y := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      by_cases h10 : r < 10
      · have : (0x03ff#16 : BitVec 16).getLsbD r = true := by interval_cases r <;> decide
        simp [this]
      · have h0 : (0x03ff#16 : BitVec 16).getLsbD r = false := by interval_cases r <;> decide
        have hb : y.getLsbD r = false := by
          rw [show y = decodeCoeff16 10 chunk20 (8 * half + i.val) from rfl, getLsbD_decodeCoeff16 10 chunk20 _ r (by decide) (by omega)]; simp [h10]
        simp [h0, hb]
    rw [← hMask]; have hB : (y &&& 0x03ff#16) < 1024#16 := by bv_solve
    simpa [BitVec.lt_def] using hB
  exact (decomp10_hw_vec_eq raw v12 hInv.hv12 hRawLt).trans
    (congrArg pack8x16 (funext fun i => congrArg (neonDecompressLane16 10) (hRawLane i)))

/-! ### Section 4B: Chunked Meta Stepper + Buffer Flush + `b7..b11` (`deser10` loop) -/

private meta def reduceSymBufsSharing (e : Lean.Expr) (g : Lean.MVarId)
    (prevC16 : Array (Option Lean.Expr)) : Lean.MetaM (Lean.Expr × Lean.MVarId × Array (Option Lean.Expr)) := do
  let (_, bufArr) ← collectListElems e
  let cache16Ty := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero])
    (Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) (Lean.mkConst ``Nat)
      (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 128)))
  let mut gCur := g
  let mut outBufs : Array Lean.Expr := #[]
  let mut nextC16 : Array (Option Lean.Expr) := #[]
  for i in [0:bufArr.size] do
    let stop? := prevC16.getD i none
    let (sbE, newStop?, gNext) ← gCur.withContext do
      let b ← Lean.Meta.whnf bufArr[i]!
      if b.isAppOfArity ``SymBuf.mk 7 then
        let base ← unwrapBaseProj (b.getArg! 0)
        let len ← reduceNatExpr (b.getArg! 1)
        let dq ← Lean.Meta.whnf (b.getArg! 2)
        let constBytes ← Lean.Meta.whnf (b.getArg! 3)
        let chunk16 ← Lean.Meta.whnf (b.getArg! 4)
        let (c16Raw, grew) ← reduceListWithUntil stop? reduceCacheEntryFlat (b.getArg! 5)
        let (c16Use, newStop?, g1) ←
          if grew then do
            let (fId, g1) ← gCur.let (Lean.Name.mkSimple s!"_cc{i}") c16Raw (some cache16Ty)
            let fv := Lean.mkFVar fId
            pure (fv, some fv, g1)
          else
            pure (c16Raw, if c16Raw.isFVar then some c16Raw else stop?, gCur)
        let c8 ← reduceListWith reduceCacheEntryFlat (b.getArg! 6)
        pure (Lean.mkAppN (Lean.mkConst ``SymBuf.mk) #[base, len, dq, constBytes, chunk16, c16Use, c8], newStop?, g1)
      else
        pure (b, none, gCur)
    gCur := gNext
    outBufs := outBufs.push sbE
    nextC16 := nextC16.push newStop?
  return (mkExprList (Lean.mkConst ``SymBuf) outBufs, gCur, nextC16)

private structure CpaChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def CpaChunk8.get {α : Type} (c : CpaChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def cpaChunksToList {α : Type} : List (CpaChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: cpaChunksToList rest

private def cpaChunksGetD {α : Type} (dflt : α) : List (CpaChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => cpaChunksGetD dflt rest q m

private theorem cpaChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (CpaChunk8 α)) (j : Nat),
      cpaChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (cpaChunksToList cs).getD j dflt
  | [], j => by simp [cpaChunksGetD, cpaChunksToList]
  | c :: rest, j => by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · have hDiv : Nat.div (k + 8) 8 = Nat.div k 8 + 1 := by change (k + 8) / 8 = k / 8 + 1; omega
        have hMod : Nat.mod (k + 8) 8 = Nat.mod k 8 := by change (k + 8) % 8 = k % 8; omega
        rw [hDiv, hMod]; exact cpaChunksGetD_eq dflt rest k

private inductive CpaChunkEnv (α : Type) where
  | c0 (r : List (CpaChunk8 α))
  | c1 (a0 : α) (r : List (CpaChunk8 α))
  | c2 (a0 a1 : α) (r : List (CpaChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (CpaChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (CpaChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (CpaChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (CpaChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (CpaChunk8 α))

private def CpaChunkEnv.push {α : Type} (e : CpaChunkEnv α) (v : α) : CpaChunkEnv α :=
  match e with
  | .c0 r => .c1 v r | .c1 a0 r => .c2 v a0 r | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def CpaChunkEnv.pushList {α : Type} (e : CpaChunkEnv α) : List α → CpaChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def CpaChunkEnv.ofList {α : Type} : List α → CpaChunkEnv α
  | [] => .c0 []
  | [a0] => .c1 a0 []
  | [a0, a1] => .c2 a0 a1 []
  | [a0, a1, a2] => .c3 a0 a1 a2 []
  | [a0, a1, a2, a3] => .c4 a0 a1 a2 a3 []
  | [a0, a1, a2, a3, a4] => .c5 a0 a1 a2 a3 a4 []
  | [a0, a1, a2, a3, a4, a5] => .c6 a0 a1 a2 a3 a4 a5 []
  | [a0, a1, a2, a3, a4, a5, a6] => .c7 a0 a1 a2 a3 a4 a5 a6 []
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
      match ofList rest with
      | .c0 r => .c0 (⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ :: r)
      | .c1 b0 r => .c1 a0 (⟨a1, a2, a3, a4, a5, a6, a7, b0⟩ :: r)
      | .c2 b0 b1 r => .c2 a0 a1 (⟨a2, a3, a4, a5, a6, a7, b0, b1⟩ :: r)
      | .c3 b0 b1 b2 r => .c3 a0 a1 a2 (⟨a3, a4, a5, a6, a7, b0, b1, b2⟩ :: r)
      | .c4 b0 b1 b2 b3 r => .c4 a0 a1 a2 a3 (⟨a4, a5, a6, a7, b0, b1, b2, b3⟩ :: r)
      | .c5 b0 b1 b2 b3 b4 r => .c5 a0 a1 a2 a3 a4 (⟨a5, a6, a7, b0, b1, b2, b3, b4⟩ :: r)
      | .c6 b0 b1 b2 b3 b4 b5 r => .c6 a0 a1 a2 a3 a4 a5 (⟨a6, a7, b0, b1, b2, b3, b4, b5⟩ :: r)
      | .c7 b0 b1 b2 b3 b4 b5 b6 r => .c7 a0 a1 a2 a3 a4 a5 a6 (⟨a7, b0, b1, b2, b3, b4, b5, b6⟩ :: r)

private def CpaChunkEnv.getD {α : Type} (e : CpaChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => cpaChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => cpaChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => cpaChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => cpaChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => cpaChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => cpaChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => cpaChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => cpaChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def CpaChunkEnv.toList {α : Type} : CpaChunkEnv α → List α
  | .c0 r => cpaChunksToList r
  | .c1 a0 r => a0 :: cpaChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: cpaChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: cpaChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: cpaChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: cpaChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: cpaChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: cpaChunksToList r

private theorem CpaChunkEnv.toList_push {α : Type} (e : CpaChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by cases e <;> rfl

private theorem CpaChunkEnv.toList_pushList {α : Type} :
    ∀ (e : CpaChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [CpaChunkEnv.pushList, toList_pushList, toList_push, List.reverse_cons, List.append_assoc]

private theorem CpaChunkEnv.toList_ofList {α : Type} : ∀ (xs : List α), (CpaChunkEnv.ofList xs).toList = xs
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => rfl
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest => by
      have ih := toList_ofList rest
      unfold CpaChunkEnv.ofList
      cases h : CpaChunkEnv.ofList rest <;> (rw [h] at ih; simpa only [CpaChunkEnv.toList, cpaChunksToList] using congrArg (fun t => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: t) ih)

private theorem CpaChunkEnv.getD_eq {α : Type} (e : CpaChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e with
  | c0 _ => exact cpaChunksGetD_eq dflt _ i
  | c1 _ _ => rcases i with _ | j <;> first | rfl | exact cpaChunksGetD_eq dflt _ j
  | c2 _ _ _ => rcases i with _ | _ | j <;> first | rfl | exact cpaChunksGetD_eq dflt _ j
  | c3 _ _ _ _ => rcases i with _ | _ | _ | j <;> first | rfl | exact cpaChunksGetD_eq dflt _ j
  | c4 _ _ _ _ _ => rcases i with _ | _ | _ | _ | j <;> first | rfl | exact cpaChunksGetD_eq dflt _ j
  | c5 _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact cpaChunksGetD_eq dflt _ j
  | c6 _ _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact cpaChunksGetD_eq dflt _ j
  | c7 _ _ _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact cpaChunksGetD_eq dflt _ j

private def cpaEnvGetFE (fe : CpaChunkEnv SymVal) (v : VarId) : SymVal :=
  fe.getD v (.val (.int .w64 0#64))

private theorem cpaEnvGet_toList (fe : CpaChunkEnv SymVal) :
    symEnvGet fe.toList = cpaEnvGetFE fe :=
  funext fun v => (fe.getD_eq v (.val (.int .w64 0#64))).symm

private def strictCpaFE {β : Type} (fe : CpaChunkEnv SymVal) (k : CpaChunkEnv SymVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r) | .c2 a0 a1 r => k (.c2 a0 a1 r)
  | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r) | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r)
  | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r) | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictCpaFE_eq {β : Type} (fe : CpaChunkEnv SymVal) (k : CpaChunkEnv SymVal → β) :
    strictCpaFE fe k = k fe := by cases fe <;> rfl

private theorem cpaStrictSymBufs_eq {β : Type} (l : List SymBuf) (k : List SymBuf → β) :
    MlKemV5BufSim.strictSymBufs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons sb rs ih =>
      dsimp only [MlKemV5BufSim.strictSymBufs]
      have hB : ∀ (b : SymBuf) (k' : SymBuf → β), MlKemV5BufSim.strictSymBuf b k' = k' b := by
        intro b k'; cases b; dsimp only [MlKemV5BufSim.strictSymBuf]
        have hL : ∀ {γ : Type} (xs : List γ) (k'' : List γ → β), MlKemV5BufSim.strictList xs k'' = k'' xs := by
          intro γ xs; induction xs with
          | nil => intro _; rfl
          | cons x xs ihx => intro k''; exact ihx (fun xs' => k'' (x :: xs'))
        rw [hL, hL]
      rw [hB, ih]

private def stepMlKemOpFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (fe : CpaChunkEnv SymVal) (sbufs : List SymBuf) :
    Option (CpaChunkEnv SymVal × List SymBuf) :=
  match op with
  | .pure p argVars =>
      (MlKemV5BufSim.stepMlKemPure symMap allocaMap p (argVars.map (cpaEnvGetFE fe))).map fun sv => (fe.push sv, sbufs)
  | .assert condVar =>
      match cpaEnvGetFE fe condVar with | .val (.bool true) => some (fe, sbufs) | _ => none
  | .isaRaw id argVars =>
      (MlKemV5BufSim.extractVals (argVars.map (cpaEnvGetFE fe))).bind fun vals =>
        (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), sbufs)
  | .load w addrVar =>
      match cpaEnvGetFE fe addrVar with
      | .ptr i off =>
          (sbufs[i]?).bind fun sb => (MlKemV5BufSim.symBufLoad sb w off).map fun v => (fe.push (.val v), sbufs)
      | _ => none
  | .store w addrVar valVar =>
      match cpaEnvGetFE fe addrVar with
      | .ptr i off =>
          (sbufs[i]?).bind fun sb =>
            (MlKemV5BufSim.symBufStore sb w off (cpaEnvGetFE fe valVar)).map fun sb' => (fe, sbufs.set i sb')
      | _ => none
  | _ => none

private def stepMlKemOpsFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → CpaChunkEnv SymVal → List SymBuf → Option (CpaChunkEnv SymVal × List SymBuf)
  | [], fe, sbufs => some (fe, sbufs)
  | op :: rest, fe, sbufs =>
      match stepMlKemOpFE symMap allocaMap op fe sbufs with
      | none => none
      | some (fe', sbufs') =>
          match op with
          | .store _ _ _ => MlKemV5BufSim.strictSymBufs sbufs' fun sbufs'' =>
              stepMlKemOpsFE symMap allocaMap rest fe' sbufs''
          | _ => strictCpaFE fe' fun fe'' =>
              stepMlKemOpsFE symMap allocaMap rest fe'' sbufs'

private theorem stepMlKemOpFE_map_toList
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (fe : CpaChunkEnv SymVal) (sbufs : List SymBuf) :
    MlKemV5BufSim.stepMlKemOp symMap allocaMap op fe.toList sbufs =
      (stepMlKemOpFE symMap allocaMap op fe sbufs).map fun p => (p.1.toList, p.2) := by
  have hGet : ∀ v, symEnvGet fe.toList v = cpaEnvGetFE fe v := fun v => (fe.getD_eq v (.val (.int .w64 0#64))).symm
  have hMap : ∀ vs : List VarId, vs.map (symEnvGet fe.toList) = vs.map (cpaEnvGetFE fe) := fun vs =>
    List.map_congr_left fun v _ => hGet v
  cases op with
  | pure p argVars =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, hMap]
      cases MlKemV5BufSim.stepMlKemPure symMap allocaMap p (argVars.map (cpaEnvGetFE fe)) with
      | none => rfl
      | some sv => simp only [Option.map_some, CpaChunkEnv.toList_push]
  | assert condVar =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, hGet]
      cases cpaEnvGetFE fe condVar with
      | val v => cases v with | bool b => cases b <;> rfl | _ => rfl
      | _ => rfl
  | isaRaw id argVars =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, hMap]
      cases MlKemV5BufSim.extractVals (argVars.map (cpaEnvGetFE fe)) with
      | none => rfl
      | some vals =>
          dsimp only [Option.bind]
          cases MlKemV5BufSim.evalMlKemRaw id vals with
          | none => rfl
          | some outs => simp only [Option.map_some, CpaChunkEnv.toList_pushList, List.map_reverse]
  | load w addrVar =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, hGet]
      cases cpaEnvGetFE fe addrVar with
      | ptr i off =>
          dsimp only
          cases sbufs[i]? with
          | none => rfl
          | some sb =>
              dsimp only [Option.bind, Option.map]
              cases MlKemV5BufSim.symBufLoad sb w off with
              | none => rfl
              | some v => simp only [CpaChunkEnv.toList_push]
      | _ => rfl
  | store w addrVar valVar =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, hGet]
      cases cpaEnvGetFE fe addrVar with
      | ptr i off =>
          dsimp only
          cases sbufs[i]? with
          | none => rfl
          | some sb =>
              dsimp only [Option.bind, Option.map]
              cases MlKemV5BufSim.symBufStore sb w off (cpaEnvGetFE fe valVar) with
              | none => rfl
              | some sb' => rfl
      | _ => rfl
  | _ => rfl

private theorem stepMlKemOpsFast_eq_FE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    ∀ (ops : List Op) (fe : CpaChunkEnv SymVal) (sbufs : List SymBuf),
      stepMlKemOpsFast symMap allocaMap ops fe.toList sbufs =
        (stepMlKemOpsFE symMap allocaMap ops fe sbufs).map fun p => (p.1.toList, p.2)
  | [], _, _ => rfl
  | op :: rest, fe, sbufs => by
      rw [MlKemV5BufSim.stepMlKemOpsFast_eq]
      dsimp only [MlKemV5BufSim.stepMlKemOps, stepMlKemOpsFE]
      rw [stepMlKemOpFE_map_toList]
      cases stepMlKemOpFE symMap allocaMap op fe sbufs with
      | none => rfl
      | some p =>
          rcases p with ⟨fe1, sb1⟩
          dsimp only [Option.map, Option.bind]
          rw [← MlKemV5BufSim.stepMlKemOpsFast_eq]
          cases op with
          | store _ _ _ =>
              dsimp only; rw [cpaStrictSymBufs_eq]
              exact stepMlKemOpsFast_eq_FE symMap allocaMap rest fe1 sb1
          | _ =>
              dsimp only; rw [strictCpaFE_eq]
              exact stepMlKemOpsFast_eq_FE symMap allocaMap rest fe1 sb1

private def stepMlKemOpsFEList
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) : Option (List SymVal × List SymBuf) :=
  (stepMlKemOpsFE symMap allocaMap ops (CpaChunkEnv.ofList senv) sbufs).map fun p => (p.1.toList, p.2)

private theorem stepMlKemOpsFEList_eq_fast
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOpsFEList symMap allocaMap ops senv sbufs =
      stepMlKemOpsFast symMap allocaMap ops senv sbufs := by
  dsimp only [stepMlKemOpsFEList]
  have h := stepMlKemOpsFast_eq_FE symMap allocaMap ops (CpaChunkEnv.ofList senv) sbufs
  rw [CpaChunkEnv.toList_ofList] at h
  exact h.symm

private theorem stepMlKemOpsFEList_drop_split {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {start len : Nat} {senv₀ senv₁ senv₂ : List SymVal} {sbufs₀ sbufs₁ sbufs₂ : List SymBuf}
    (h1 : stepMlKemOpsFEList symMap allocaMap ((ops.drop start).take len) senv₀ sbufs₀ = some (senv₁, sbufs₁))
    (h2 : stepMlKemOpsFEList symMap allocaMap (ops.drop (start + len)) senv₁ sbufs₁ = some (senv₂, sbufs₂)) :
    stepMlKemOpsFEList symMap allocaMap (ops.drop start) senv₀ sbufs₀ = some (senv₂, sbufs₂) := by
  rw [stepMlKemOpsFEList_eq_fast] at h1 h2 ⊢
  rw [← List.take_append_drop len (ops.drop start), stepMlKemOpsFast_append, h1]
  dsimp only [Option.bind]; rw [List.drop_drop]; exact h2

private theorem stepMlKemOpsFast_drop_split {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {start len : Nat} {senv₀ senv₁ senv₂ : List SymVal} {sbufs₀ sbufs₁ sbufs₂ : List SymBuf}
    (h1 : stepMlKemOpsFast symMap allocaMap ((ops.drop start).take len) senv₀ sbufs₀ = some (senv₁, sbufs₁))
    (h2 : stepMlKemOpsFast symMap allocaMap (ops.drop (start + len)) senv₁ sbufs₁ = some (senv₂, sbufs₂)) :
    stepMlKemOpsFast symMap allocaMap (ops.drop start) senv₀ sbufs₀ = some (senv₂, sbufs₂) := by
  rw [← List.take_append_drop len (ops.drop start), stepMlKemOpsFast_append, h1]
  dsimp only [Option.bind]; rw [List.drop_drop]; exact h2

local elab "eval_step_chunked " hName:ident senvName:ident sbufsName:ident " : "
    symMapT:term " , " allocaMapT:term " , " opsT:term " , " senvT:term " , " sbufsT:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let symMapE ← Lean.Elab.Tactic.elabTerm symMapT none; let allocaMapE ← Lean.Elab.Tactic.elabTerm allocaMapT none
    let opsE ← Lean.Elab.Tactic.elabTerm opsT none; let senv0E ← Lean.Elab.Tactic.elabTerm senvT none
    let sbufs0E ← Lean.Elab.Tactic.elabTerm sbufsT none
    let hTmpId ← Lean.mkFreshUserName `hStepFE_
    let hTmpIdent := Lean.mkIdent hTmpId
    evalChunkedTactic ``stepMlKemOpsFEList ``stepMlKemOpsFEList_drop_split (Lean.mkConst ``SymVal) (Lean.mkConst ``SymBuf)
      reduceSymValFlat reduceSymBufsSharing 40 true hTmpIdent senvName sbufsName #[symMapE, allocaMapE] opsE senv0E sbufs0E
    Lean.Elab.Tactic.withMainContext do
      let lctx ← Lean.getLCtx
      let some hTmpDecl := lctx.findFromUserName? hTmpId | throwError "eval_step_chunked: missing {hTmpId}"
      let hTmpTy := hTmpDecl.type
      let rhs := hTmpTy.getArg! 2
      let fastLhs := Lean.mkAppN (Lean.mkConst ``MlKemV5BufSim.stepMlKemOpsFast) #[symMapE, allocaMapE, opsE, senv0E, sbufs0E]
      let eqConv := Lean.mkAppN (Lean.mkConst ``stepMlKemOpsFEList_eq_fast) #[symMapE, allocaMapE, opsE, senv0E, sbufs0E]
      let prf ← Lean.Meta.mkEqTrans (← Lean.Meta.mkEqSymm eqConv) hTmpDecl.toExpr
      let eqTy ← Lean.Meta.mkEq fastLhs rhs
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g) ← g.note hName.getId prf eqTy
      let g ← g.clear hTmpDecl.fvarId
      Lean.Elab.Tactic.replaceMainGoal [g]

/-- Fast O(N) MetaM extraction of `idxs.map (symEnvGet senv) = outList` by `rfl`,
    avoiding O(N²) tactic-level `dsimp [List.getElem?_cons_succ]` on large symbolic environments. -/
local elab "extract_senv_args " hName:ident " : " senvT:term " , " idxsT:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let senvE ← Lean.Elab.Tactic.elabTerm senvT none
    let idxsE ← Lean.Elab.Tactic.elabTerm idxsT (some (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``Nat)))
    let (_, senvArr) ← collectListElems senvE
    let (_, idxArr) ← collectListElems idxsE
    let symValTy := Lean.mkConst ``SymVal
    let mut outElems : Array Lean.Expr := #[]
    for ie in idxArr do
      let iw ← Lean.Meta.whnf ie
      let some k := iw.rawNatLit? | throwError "extract_senv_args: non-literal index {iw}"
      if h : k < senvArr.size then
        outElems := outElems.push senvArr[k]
      else
        throwError "extract_senv_args: index {k} out of bounds ({senvArr.size})"
    let outList := mkExprList symValTy outElems
    let symGetFn := Lean.mkApp (Lean.mkConst ``MlKemV5BufSim.symEnvGet) senvE
    let lhs := Lean.mkApp4 (Lean.mkConst ``List.map [Lean.Level.zero, Lean.Level.zero])
      (Lean.mkConst ``Nat) symValTy symGetFn idxsE
    let eqTy ← Lean.Meta.mkEq lhs outList
    let prf ← Lean.Meta.mkEqRefl outList
    let g ← Lean.Elab.Tactic.getMainGoal
    let (_, g) ← g.note hName.getId prf eqTy
    Lean.Elab.Tactic.replaceMainGoal [g]

/-- Flush `cache16` into a clean `chunk16 := some fNew` with empty caches on a matching `SymBuf`. -/
private theorem symBuf_flush_chunk16 {base : BitVec 64} {dq : Dfrac} {len : Nat}
    {fOld fNew : Nat → BitVec 128} {c16 : List (Nat × BitVec 128)} {c8 : List (Nat × BitVec 64)}
    {c : BufCell}
    (hM : SymBuf.Matches
      { base := base, len := len, dq := dq, constBytes := none, chunk16 := some fOld, cache16 := c16, cache8 := c8 } c)
    (hEq : ∀ k : Nat, 16 * k + 16 ≤ len →
      (match lookupNat c16 (16 * k) with
       | some v => v
       | none => fOld k) = fNew k) :
    SymBuf.Matches
      { base := base, len := len, dq := dq, constBytes := none, chunk16 := some fNew, cache16 := [], cache8 := [] } c := by
  rcases hM with ⟨bs, rfl, hLen, hBnd, _, hC16, _, hCh⟩
  refine ⟨bs, rfl, hLen, hBnd, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
  intro f k hf _ hLt
  injection hf with hf; subst hf
  have hSpec := hEq k hLt
  cases hLk : lookupNat c16 (16 * k) with
  | none =>
      rw [hLk] at hSpec; rw [← hSpec]
      exact hCh fOld k rfl hLk hLt
  | some v =>
      rw [hLk] at hSpec; rw [← hSpec]
      exact (hC16 (16 * k) v hLk).2.2

/-- Convert a `Poly16` into a `Nat → BitVec 128` vector table for `SymBuf.chunk16`. -/
private def polyVec128Fn (p : Array (BitVec 16)) (k : Nat) : BitVec 128 :=
  if h : k < 32 then
    PolyVec128 p ⟨k, h⟩
  else 0#128

/-- The 16 read-only `.w128` constants spilled into `stack[0..2384)` by `b7..b8` for FwdNTT. -/
private def stage2ConstCache16 : List (Nat × BitVec 128) :=
  [ (576,  AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0),
    (592,  AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0),
    (2112, dup8x16 48842#16),
    (2128, dup8x16 28191#16),
    (2144, dup8x16 287#16),
    (2160, dup8x16 53134#16),
    (2176, dup8x16 1422#16),
    (2192, dup8x16 13525#16),
    (2208, dup8x16 1493#16),
    (2224, dup8x16 787#16),
    (2240, dup8x16 64019#16),
    (2256, dup8x16 14745#16),
    (2272, dup8x16 65177#16),
    (2304, dup8x16 3329#16),
    (2320, dup8x16 31498#16),
    (2336, dup8x16 64778#16) ]

/-- Stack invariant upon entering the Stage 2 outer loop `b9` at iteration `i ∈ {0, 1, 2}` (or exit `b32`). -/
private structure Stage2StackInv (ab0 sretPtr dkPtr : BitVec 64)
    (dkBs ct1Bs ct2Bs stack : List (BitVec 8)) (doneCount : Nat) : Prop where
  b1 : B1OutStack ab0 sretPtr dkPtr ct1Bs ct2Bs stack
  slot2064 : (stack.drop 2064).take 8 = AsmCore.leBytes64 (dkPtr + 384#64)
  slot2096 : (stack.drop 2096).take 16 =
    Val.encodeLE .w128 (.v128 0x0b0a0a09080707060504040302010100#128)
  sHat0 : PolyOnStack stack 22528 (sHatPoly (dkBs.take 384))
  sHat1 : PolyOnStack stack 23040 (sHatPoly ((dkBs.drop 384).take 384))
  sHat2 : PolyOnStack stack 23552 (sHatPoly ((dkBs.drop 768).take 384))
  consts16 : ∀ p ∈ stage2ConstCache16,
    (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2)
  const2288 : (stack.drop 2288).take 8 = AsmCore.leBytes64 0x0000000400060008#64
  uHatDone : ∀ j : Nat, j < doneCount → j < 3 →
    PolyOnStack stack (11984 + 512 * j)
      (neonPolyNtt16
        ((CryptoGames.MLKEM.decodeAndDecompress 10
          ((ct1Bs.drop (320 * j)).take 320)).map fun c => BitVec.ofNat 16 c))

/-- Exact 16 arguments passed to `b9` at outer iteration `i ∈ {0, 1, 2}`. -/
private def b9EntryArgs (ab0 zetasPtr : BitVec 64) (i : Nat) (v9 v10 v11 v12 v21 : BitVec 128) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 i), .int .w64 62209#64, .int .w64 zetasPtr, .int .w64 (ab0 + BitVec.ofNat 64 (12000 + 512 * i)),
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64), .int .w64 20159#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 (ab0 + 5808#64), .v128 v9, .v128 v10, .v128 v11, .v128 v12,
    .v128 0x000003ff000003ff000003ff000003ff#128, .v128 v21 ]

private theorem append_drop_take_lo {α : Type} (xs ys : List α) {k off n : Nat}
    (hLen : xs.length = k) (hn : off + n ≤ k) :
    ((xs ++ ys).drop off).take n = (xs.drop off).take n := by
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp [List.length_drop, hLen]; omega)]

private theorem append_drop_take_hi {α : Type} (xs ys : List α) {k off n : Nat}
    (hLen : xs.length = k) (hoff : k ≤ off) :
    ((xs ++ ys).drop off).take n = (ys.drop (off - k)).take n := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hLen]

/-- Blocks `b7 -> b8 -> b9`: copy `sHat2` to `23552`, zero `11984..13520`, load & spill Stage 2 constants. -/
private theorem b7_b8_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr ro3d0Ptr ro3e0Ptr : BitVec 64}
    {dqCt1 : Dfrac} {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1)
    (hSym3 : envCtx.symAddr 3 = cst18Ptr) (hSym4 : envCtx.symAddr 4 = cst20Ptr)
    (hSym5 : envCtx.symAddr 5 = cst28Ptr) (hSym6 : envCtx.symAddr 6 = cst30Ptr)
    (hSym7 : envCtx.symAddr 7 = zetasPtr) (hSym8 : envCtx.symAddr 8 = ro3d0Ptr)
    (hSym9 : envCtx.symAddr 9 = ro3e0Ptr) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hS1 : Stage1OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hNext : ∀ stack' v9 v10 v11 v12 v21,
      Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' 0 →
      Deser10SimdInvV5 v9 v10 v11 v12 v21 →
      (ptsTo (ab 0) .full stack' ∗ ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗
       ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗ ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗
       ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗ ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
       ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1
          (keptAllocaPlan 25792) post tailPost 9 (b9EntryArgs (ab 0) zetasPtr 0 v9 v10 v11 v12 v21) []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗
     ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗ ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗
     ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗ ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
     ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1
        (keptAllocaPlan 25792) post tailPost 7 (b7EntryArgs (ab 0)) [] := by
  have hLen0 : stack.length = 25792 := hS1.b1.b0.len
  refine stepBlk_decaps768 7 (decaps768_blk_eq 7 rfl) ?_
  rw [show (decapsBlk 7).ops.map PromotedOp.orig = ((decapsBlk 7).ops.take 13).map .orig ++
    (.orig (.call 0 1 [2, 5, 9]) :: (((decapsBlk 7).ops.drop 14).take 9).map .orig ++
     (.orig (.call 1 1 [0, 4, 2]) :: (((decapsBlk 7).ops.drop 24).map .orig ++ []))) from rfl]
  let bases7 : Nat → BitVec 64 := fun i =>
    match i with | 0 => ab 0 | 1 => cst18Ptr | 2 => cst20Ptr | 3 => cst28Ptr | 4 => cst30Ptr | 5 => ro3d0Ptr | 6 => ro3e0Ptr | _ => 0#64
  let senv0 : List ExtVal := [.ptr 0 25856, .ptr 0 20832, .ptr 0 21096]
  eval_ext_chunked hStep13 senv13 ebufs13 : ecfgPlain , (fun _ _ => none) , alloca0Ext , ((decapsBlk 7).ops.take 13) , senv0 , []
  have hCall1Args : envGetList (senv13.map (ExtVal.eval bases7)) [2, 5, 9] =
      [.int .w64 (ab 0 + 23552#64), .int .w64 (ab 0 + 11984#64), .int .w64 512#64] := by
    dsimp only [envGetList, envGet, senv13, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases7, evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt]
    rfl
  rw [show (b7EntryArgs (ab 0)).reverse = senv0.map (ExtVal.eval bases7) from rfl]
  refine AtomSep.Entails.trans (by rw [interpBufMem_nil]; sep_perm : _ ⊢ interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack ∗ _)) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl rfl hStep13 (extBufsMatch_nil _) fun m1 hM1 => ?_
  dsimp only [ebufs13] at hM1; cases extBufsMatch_nil_elim hM1; rw [interpBufMem_nil]
  refine AtomSep.Entails.trans (by sep_perm : AtomSep.emp ∗ _ ⊢ ptsTo (ab 0) .full stack ∗ _) ?_
  refine arm64WpFuncM_call_memcpy_stack_lr (srcOff := 11984) (dstOff := 23552) (n := 512)
    hCalls.memcpy_full_ok hab hLen0 (by decide) (by decide) hCall1Args ?_
  set stack1 := writeSlice stack 23552 ((stack.drop 11984).take 512)
  have hLen1 : stack1.length = 25792 := by dsimp [stack1]; rw [writeSlice_length (by simp [hLen0]), hLen0]
  let senv14 : List ExtVal := .ptr 0 23552 :: senv13
  eval_ext_chunked hStep23 senv23 ebufs23 : ecfgPlain , (fun _ _ => none) , alloca0Ext , (((decapsBlk 7).ops.drop 14).take 9) , senv14 , []
  have hCall2Args : envGetList (senv23.map (ExtVal.eval bases7)) [0, 4, 2] =
      [.int .w64 (ab 0 + 11984#64), .int .w64 0#64, .int .w64 1536#64] := by
    dsimp only [envGetList, envGet, senv23, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases7, evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt]
    rfl
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv14.map (ExtVal.eval bases7)) _ _)
  refine AtomSep.Entails.trans (by rw [interpBufMem_nil]; sep_perm : _ ⊢ interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack1 ∗ _)) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl rfl hStep23 (extBufsMatch_nil _) fun m2 hM2 => ?_
  dsimp only [ebufs23] at hM2; cases extBufsMatch_nil_elim hM2; rw [interpBufMem_nil]
  refine AtomSep.Entails.trans (by sep_perm : AtomSep.emp ∗ _ ⊢ ptsTo (ab 0) .full stack1 ∗ _) ?_
  refine arm64WpFuncM_call_memset_stack (dstOff := 11984) (n := 1536) hCalls.memset_full_ok hab hLen1 (by decide) hCall2Args ?_
  set stack2 := writeSlice stack1 11984 (List.replicate 1536 0#8)
  have hLen2 : stack2.length = 25792 := (writeSlice_length (by rw [List.length_replicate]; omega)).trans hLen1
  let symMap7 := symMapOfBase fun s =>
    match s with | 3 => some (.ptr 1 0) | 4 => some (.ptr 2 0) | 5 => some (.ptr 3 0) | 6 => some (.ptr 4 0)
                 | 7 => some (.val (.int .w64 zetasPtr)) | 8 => some (.ptr 5 0) | 9 => some (.ptr 6 0) | _ => none
  have hSym7Ok : ∀ s addend ev, symMap7 s addend = some ev →
      ev.Matches bases7 (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)) :=
    symMapOfBase_sound fun s ev h => by
      match s with
      | 3 => cases h; simp [ExtVal.Matches, bases7, hSym3] | 4 => cases h; simp [ExtVal.Matches, bases7, hSym4]
      | 5 => cases h; simp [ExtVal.Matches, bases7, hSym5] | 6 => cases h; simp [ExtVal.Matches, bases7, hSym6]
      | 7 => cases h; simp [ExtVal.Matches, hSym7] | 8 => cases h; simp [ExtVal.Matches, bases7, hSym8]
      | 9 => cases h; simp [ExtVal.Matches, bases7, hSym9] | 0 | 1 | 2 | 10 | _ + 11 => cases h
  let ebSt2 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack2, readConst := false }
  let ebufs7 : List ExtBuf := [ebSt2,
    { base := cst18Ptr, len := 8, dq := .discarded, constBytes := some cst8_off18Atom.bytes, readConst := false, slots := [(0, .w64, .val (.int .w64 0x0000000400060008#64))] },
    { base := cst20Ptr, len := 8, dq := .discarded, constBytes := some cst8_off20Atom.bytes, readConst := false, slots := [(0, .w64, .val (.int .w64 0x000003f003c00300#64))] },
    { base := cst28Ptr, len := 8, dq := .discarded, constBytes := some cst8_off28Atom.bytes, readConst := false, slots := [(0, .w64, .val (.int .w64 0x000203f003c00300#64))] },
    { base := cst30Ptr, len := 8, dq := .discarded, constBytes := some cst8_off30Atom.bytes, readConst := false, slots := [(0, .w64, .val (.int .w64 0xfffafffcfffe0000#64))] },
    { base := ro3d0Ptr, len := 16, dq := .discarded, constBytes := some libcrux_ml_kem_cst16_off3d0Atom.bytes, readConst := false, slots := [(0, .w128, .val (.v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)))] },
    { base := ro3e0Ptr, len := 16, dq := .discarded, constBytes := some libcrux_ml_kem_cst16_off3e0Atom.bytes, readConst := false, slots := [(0, .w128, .val (.v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)))] }]
  have hBases7 : ∀ i eb, ebufs7[i]? = some eb → eb.base = bases7 i := fun i eb h => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [ebufs7, ebSt2] at h <;> subst h <;> rfl
  let initCells7 : List BufCell := [.init (ab 0) .full stack2, .init cst18Ptr .discarded cst8_off18Atom.bytes,
    .init cst20Ptr .discarded cst8_off20Atom.bytes, .init cst28Ptr .discarded cst8_off28Atom.bytes,
    .init cst30Ptr .discarded cst8_off30Atom.bytes, .init ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes,
    .init ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes]
  have hMatch7 : ExtBufsMatch bases7 ebufs7 initCells7 :=
    extBufsMatch_cons (by simpa [ebSt2, hLen2] using ExtBuf.Matches.init_constBytes (bases := bases7) (base := ab 0) (dq := .full) (bs := stack2) (by rw [hLen2]; decide) false)
      (extBufsMatch_cons (extBuf_matches_ro64 (by decide) (by decide)) (extBufsMatch_cons (extBuf_matches_ro64 (by decide) (by decide))
      (extBufsMatch_cons (extBuf_matches_ro64 (by decide) (by decide)) (extBufsMatch_cons (extBuf_matches_ro64 (by decide) (by decide))
      (extBufsMatch_cons (extBuf_matches_ro128 (by decide) (by decide)) (extBufsMatch_cons (extBuf_matches_ro128 (by decide) (by decide)) (extBufsMatch_nil _)))))))
  let senv24 : List ExtVal := .ptr 0 11984 :: senv23
  eval_ext_chunked hStep7End senv7End ebufs7End : ecfgPlain , symMap7 , alloca0Ext , ((decapsBlk 7).ops.drop 24) , senv24 , ebufs7
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv24.map (ExtVal.eval bases7)) _ _)
  refine AtomSep.Entails.trans (by simp only [initCells7, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    _ ⊢ interpBufMem arm64V4Arch.logic initCells7 ∗ F) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) hBases7 hSym7Ok (alloca0Ext_sound rfl) rfl rfl hStep7End hMatch7 fun m7End hM7End => ?_
  refine arm64WpFuncM_term_br rfl (stepBlk_decaps768 8 (decaps768_blk_eq 8 rfl) ?_)
  let senv8In : List ExtVal := ([39, 1, 30, 34, 37, 122, 121, 120, 9, 28, 88, 35, 73, 62, 52, 58, 43, 79].map (fun k => senv7End.getD k (.val (.int .w64 0#64)))).reverse
  rw [show (envGetList (senv7End.map (ExtVal.eval bases7)) [39, 1, 30, 34, 37, 122, 121, 120, 9, 28, 88, 35, 73, 62, 52, 58, 43, 79]).reverse = senv8In.map (ExtVal.eval bases7) from rfl,
      show (decapsBlk 8).ops.map PromotedOp.orig = (decapsBlk 8).ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  eval_ext_chunked hStep8End senv8End ebufs8End : ecfgPlain , symMap7 , alloca0Ext , (decapsBlk 8).ops , senv8In , ebufs7End
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (MlKemV5SymEngine.stepExtOpsFast_preserves_bases hStep7End hBases7) hSym7Ok (alloca0Ext_sound rfl) rfl rfl hStep8End hM7End fun m8End hM8End => ?_
  dsimp only [ebufs8End] at hM8End
  rcases extBufsMatch_cons_elim hM8End with ⟨c0, m8_1, rfl, hC0, hM8_1⟩
  rcases extBufsMatch_cons_elim hM8_1 with ⟨c1, m8_2, rfl, hC1, hM8_2⟩
  rcases extBufsMatch_cons_elim hM8_2 with ⟨c2, m8_3, rfl, hC2, hM8_3⟩
  rcases extBufsMatch_cons_elim hM8_3 with ⟨c3, m8_4, rfl, hC3, hM8_4⟩
  rcases extBufsMatch_cons_elim hM8_4 with ⟨c4, m8_5, rfl, hC4, hM8_5⟩
  rcases extBufsMatch_cons_elim hM8_5 with ⟨c5, m8_6, rfl, hC5, hM8_6⟩
  rcases extBufsMatch_cons_elim hM8_6 with ⟨c6, m8_7, rfl, hC6, hM8_7⟩
  cases extBufsMatch_nil_elim hM8_7
  rcases extBuf_matches_init_elim hC0 with ⟨stack', rfl, hLen', hC0'⟩
  rcases extBuf_matches_init_elim hC1 with ⟨b1, rfl, _, hC1'⟩; have hb1 := extBuf_constBytes_eq hC1' rfl rfl rfl; subst b1
  rcases extBuf_matches_init_elim hC2 with ⟨b2, rfl, _, hC2'⟩; have hb2 := extBuf_constBytes_eq hC2' rfl rfl rfl; subst b2
  rcases extBuf_matches_init_elim hC3 with ⟨b3, rfl, _, hC3'⟩; have hb3 := extBuf_constBytes_eq hC3' rfl rfl rfl; subst b3
  rcases extBuf_matches_init_elim hC4 with ⟨b4, rfl, _, hC4'⟩; have hb4 := extBuf_constBytes_eq hC4' rfl rfl rfl; subst b4
  rcases extBuf_matches_init_elim hC5 with ⟨b5, rfl, _, hC5'⟩; have hb5 := extBuf_constBytes_eq hC5' rfl rfl rfl; subst b5
  rcases extBuf_matches_init_elim hC6 with ⟨b6, rfl, _, hC6'⟩; have hb6 := extBuf_constBytes_eq hC6' rfl rfl rfl; subst b6
  have hB9Args : ∃ v9 v10 v11 v12 v21, Deser10SimdInvV5 v9 v10 v11 v12 v21 ∧
      envGetList (senv8End.map (ExtVal.eval bases7)) [51, 49, 48, 47, 46, 45, 44, 42, 41, 40, 39, 38, 37, 36, 35, 34] =
        b9EntryArgs (ab 0) zetasPtr 0 v9 v10 v11 v12 v21 := by
    refine ⟨?v9, ?v10, ?v11, ?v12, ?v21, ?hSimd, ?hEq⟩
    case hEq =>
      rw [envGetList_map_extVal rfl]
      dsimp only [senv8End, b9EntryArgs, List.map, extEnvGet, ExtVal.eval, bases7, evalCorePureOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
      simp only [Nat.mul_zero, Nat.add_zero, show BitVec.zeroExtend W.w64.bits 62209#32 = 62209#64 by decide, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
    case hSimd =>
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  rcases hB9Args with ⟨v9, v10, v11, v12, v21, hSimd, hArgs9⟩
  have hPresSt2 : ∀ off n, off + n ≤ 11984 → (stack2.drop off).take n = (stack.drop off).take n := fun off n hn =>
    (writeSlice_slice_disjoint_left (by omega) (by omega)).trans (writeSlice_slice_disjoint_left (by omega) (by omega))
  have hPolyPres : ∀ {off p}, (stack'.drop off).take 512 = (stack2.drop off).take 512 → PolyOnStack stack2 off p → PolyOnStack stack' off p := fun hU hP j => by
    have hSub := congrArg (fun l => (l.drop (16 * j.val)).take 16) hU
    simp only [MlKemV5SymEngine.slice_of_slice (show 16 * j.val + 16 ≤ 512 by omega)] at hSub; exact hSub.trans (hP j)
  have hS2 : Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' 0 :=
    ⟨⟨hS1.b1.b0.of_pres hLen' fun o n h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hC0'.get_untouched rfl rfl).trans (hPresSt2 _ _ (by decide)),
      (hC0'.get_untouched (qOff := 2080) (qLen := 8) rfl rfl).trans ((hPresSt2 2080 8 (by decide)).trans hS1.b1.slot2080)⟩,
     (hC0'.get_untouched (qOff := 2064) (qLen := 8) rfl rfl).trans ((hPresSt2 2064 8 (by decide)).trans hS1.slot2064),
     (hC0'.get_untouched (qOff := 2096) (qLen := 16) rfl rfl).trans ((hPresSt2 2096 16 (by decide)).trans hS1.slot2096),
     hPolyPres (hC0'.get_untouched (qOff := 22528) (qLen := 512) rfl rfl) (polyOnStack_writeSlice_disjoint_right (polyOnStack_writeSlice_disjoint_left hS1.sHat0 (by decide) (by simp [hLen0])) (by rw [List.length_replicate]; decide) (by rw [List.length_replicate]; omega)),
     hPolyPres (hC0'.get_untouched (qOff := 23040) (qLen := 512) rfl rfl) (polyOnStack_writeSlice_disjoint_right (polyOnStack_writeSlice_disjoint_left hS1.sHat1 (by decide) (by simp [hLen0])) (by rw [List.length_replicate]; decide) (by rw [List.length_replicate]; omega)),
     hPolyPres (hC0'.get_untouched (qOff := 23552) (qLen := 512) rfl rfl) (polyOnStack_writeSlice_disjoint_right (polyOnStack_of_memcpy hLen0 (by decide) (by decide) hS1.sHat2Tmp) (by rw [List.length_replicate]; decide) (by rw [List.length_replicate]; omega)),
     fun p hp => by simp only [stage2ConstCache16, List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hC0'.get_slot128 (off := _) rfl).2,
     (hC0'.get_slot64 (off := 2288) rfl).2.trans (ProofLib.V4.Tactics.val_encodeLE_w64 _),
     fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
  refine arm64WpFuncM_term_br hArgs9 (AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (hNext stack' v9 v10 v11 v12 v21 hS2 hSimd))

/-- Decoded & decompressed 10-bit ciphertext polynomial `u[i]`. -/
private def uPoly16 (ct1Bs : List (BitVec 8)) (i : Nat) : Array (BitVec 16) :=
  (CryptoGames.MLKEM.decodeAndDecompress 10 ((ct1Bs.drop (320 * i)).take 320)).map fun c => BitVec.ofNat 16 c

private theorem deser10_half_eq_polyVec128 (bs320 : List (BitVec 8)) (hLen : bs320.length = 320)
    (c half : Nat) (hc : c < 16) (hh : half < 2) :
    pack8x16 (fun j => neonDecompressLane16 10 (decodeCoeff16 10 ((bs320.drop (20 * c)).take 20) (8 * half + j.val))) =
    PolyVec128 ((CryptoGames.MLKEM.decodeAndDecompress 10 bs320).map fun v => BitVec.ofNat 16 v) ⟨2 * c + half, by omega⟩ := by
  dsimp only [PolyVec128]; congr 1; funext j
  set chunk := (bs320.drop (20 * c)).take 20
  have hChunkLen : chunk.length = 20 := by simp [chunk, List.length_take, List.length_drop, hLen]; omega
  set raw := decodeCoeff16 10 chunk (8 * half + j.val)
  have hRawLt : raw.toNat < 2 ^ 10 := by
    have hMask : raw &&& 0x03ff#16 = raw := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      by_cases h10 : r < 10
      · have : (0x03ff#16 : BitVec 16).getLsbD r = true := by interval_cases r <;> decide
        simp [this]
      · have h0 : (0x03ff#16 : BitVec 16).getLsbD r = false := by interval_cases r <;> decide
        have hb : raw.getLsbD r = false := by rw [show raw = decodeCoeff16 10 chunk (8 * half + j.val) from rfl, getLsbD_decodeCoeff16 10 chunk _ r (by decide) (by omega)]; simp [h10]
        simp [h0, hb]
    rw [← hMask]; have hB : (raw &&& 0x03ff#16) < 1024#16 := by bv_solve
    simpa [BitVec.lt_def] using hB
  rw [(neonDecompressLane16_spec (d := 10) (y := raw) (Or.inr (Or.inr (Or.inl rfl))) hRawLt).1,
      show raw.toNat = (CryptoGames.MLKEM.byteDecodeRaw 10 bs320).getD (16 * c + (8 * half + j.val)) 0 by
        simpa [raw, chunk] using decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 10 bs320 c (8 * half + j.val) (by decide) (by omega) (by omega) (by omega)]
  have hIdxLt : 16 * c + (8 * half + j.val) < (CryptoGames.MLKEM.byteDecodeRaw 10 bs320).size := by
    simp [byteDecodeRaw_size]; omega
  simp only [show 8 * (2 * c + half) + j.val = 16 * c + (8 * half + j.val) by omega,
    CryptoGames.MLKEM.decodeAndDecompress, Array.getD, Array.size_map, hIdxLt, ↓reduceDIte, Array.getInternal_eq_getElem, Array.getElem_map]

private theorem stage2StackInv_of_outside_5808 {ab0 sretPtr dkPtr : BitVec 64}
    {dkBs ct1Bs ct2Bs stack stack' : List (BitVec 8)} {doneCount : Nat}
    (hS2 : Stage2StackInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack doneCount) (hLen' : stack'.length = 25792)
    (hLo : ∀ off n, off + n ≤ 5808 → (stack'.drop off).take n = (stack.drop off).take n)
    (hHi : ∀ off n, 6320 ≤ off → off + n ≤ 25792 → (stack'.drop off).take n = (stack.drop off).take n) :
    Stage2StackInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack' doneCount :=
  ⟨⟨hS2.b1.b0.of_pres hLen' fun o n h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hLo _ _ (by decide),
    (hLo 2080 8 (by decide)).trans hS2.b1.slot2080⟩,
   (hLo 2064 8 (by decide)).trans hS2.slot2064, (hLo 2096 16 (by decide)).trans hS2.slot2096,
   fun j => (hHi (22528 + 16 * j.val) 16 (by omega) (by omega)).trans (hS2.sHat0 j),
   fun j => (hHi (23040 + 16 * j.val) 16 (by omega) (by omega)).trans (hS2.sHat1 j),
   fun j => (hHi (23552 + 16 * j.val) 16 (by omega) (by omega)).trans (hS2.sHat2 j),
   fun p hp => (hLo p.1 16 (by simp only [stage2ConstCache16, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hS2.consts16 p hp),
   (hLo 2288 8 (by decide)).trans hS2.const2288,
   fun idx hIdx h3 k => (hHi (11984 + 512 * idx + 16 * k.val) 16 (by omega) (by omega)).trans (hS2.uHatDone idx hIdx h3 k)⟩

private def b10EntryArgs (ab0 zetasPtr : BitVec 64) (i c : Nat) (v9 v10 v11 v12 v21 : BitVec 128) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 i), .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i + 20 * c)),
    .int .w64 62209#64, .int .w64 zetasPtr, .int .w64 (ab0 + BitVec.ofNat 64 (12000 + 512 * i)),
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .int .w64 (BitVec.ofNat 64 (16 + 32 * c)), .int .w64 20159#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 (ab0 + 5808#64),
    .v128 v9, .v128 v10, .v128 v11, .v128 v12, .v128 0x000003ff000003ff000003ff000003ff#128,
    .v128 v21, .int .w64 (BitVec.ofNat 64 (i + 1)) ]

private def b11EntryArgs (ab0 zetasPtr : BitVec 64) (i c : Nat) (v9 v10 v11 v12 v21 w8 w9 w22 : BitVec 128) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 i), .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i + 20 * (c + 1))),
    .int .w64 62209#64, .int .w64 zetasPtr, .int .w64 (ab0 + BitVec.ofNat 64 (12000 + 512 * i)),
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .v128 w8, .v128 w9, .int .w64 (BitVec.ofNat 64 (16 + 32 * (c + 1))), .int .w64 20159#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 (ab0 + 5808#64),
    .v128 v9, .v128 v10, .v128 v11, .v128 v12, .v128 0x000003ff000003ff000003ff000003ff#128,
    .v128 v21, .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 ((ab0 + BitVec.ofNat 64 (5808 + 32 * c)) + 16#64),
    .v128 w22, .bool (decide (c + 1 = 16)) ]

private def b12EntryArgs (ab0 zetasPtr : BitVec 64) (i : Nat) (v9 v10 v11 v12 : BitVec 128) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 i), .int .w64 62209#64, .int .w64 zetasPtr,
    .int .w64 (ab0 + BitVec.ofNat 64 (12000 + 512 * i)), .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64), .int .w64 20159#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 (ab0 + 5808#64),
    .v128 v9, .v128 v10, .v128 v11, .v128 v12, .int .w64 (BitVec.ofNat 64 (i + 1)) ]

/-- Block `b9`: zeroes `5808..6320` on the stack and branches to `b10` with `c = 0`. -/
private theorem b9_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    {i : Nat} {v9 v10 v11 v12 v21 : BitVec 128}
    (hS2 : Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack i)
    (hNext : ∀ stack', Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' i →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1
          (keptAllocaPlan 25792) post tailPost 10 (b10EntryArgs (ab 0) zetasPtr i 0 v9 v10 v11 v12 v21) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1
        (keptAllocaPlan 25792) post tailPost 9 (b9EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12 v21) [] := by
  have hLen0 : stack.length = 25792 := hS2.b1.b0.len
  refine stepBlk_decaps768 9 (decaps768_blk_eq 9 rfl) ?_
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  let ebSt0 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack, readConst := false }
  let senv9 : List ExtVal := (b9EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12 v21).reverse.map ExtVal.val
  eval_ext_chunked hStep9 senv9End eb9End : ecfgPlain , (fun _ _ => none) , alloca0Ext , (decapsBlk 9).ops , senv9 , [ebSt0]
  rw [show (b9EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12 v21).reverse = senv9.map (ExtVal.eval bases0) from rfl,
      show (decapsBlk 9).ops.map PromotedOp.orig = (decapsBlk 9).ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine AtomSep.Entails.trans (by rw [interpBufMem_singleton_init]; exact AtomSep.Entails.refl _ : _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun idx eb h => by rcases idx with _ | idx <;> simp [ebSt0] at h; subst h; rfl)
    (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl rfl hStep9
    (extBufsMatch_cons (by simpa [ebSt0, hLen0] using ExtBuf.Matches.init_constBytes (bases := bases0) (base := ab 0) (dq := .full) (bs := stack) (by rw [hLen0]; decide) false) (extBufsMatch_nil _))
    fun m9End hM9End => ?_
  dsimp only [eb9End] at hM9End
  rcases extBufsMatch_cons_elim hM9End with ⟨c0, m9Tail, rfl, hC0, hMTail⟩; cases extBufsMatch_nil_elim hMTail
  rcases extBuf_matches_init_elim hC0 with ⟨stack', rfl, hLen', hC0'⟩
  have hRange : ((eb9End.headD ebSt0).clobbered.all fun p => decide (5808 ≤ p.1 ∧ p.1 + p.2 ≤ 6320)) = true := by dsimp only [eb9End, List.headD]; decide
  have hB10ArgsEq : envGetList (senv9End.map (ExtVal.eval bases0)) [54, 34, 53, 52, 51, 50, 49, 48, 32, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36] =
      b10EntryArgs (ab 0) zetasPtr i 0 v9 v10 v11 v12 v21 := by
    dsimp only [envGetList, envGet, senv9End, b10EntryArgs, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0, Nat.mul_zero, Nat.add_zero]
    simp only [evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt, BitVec.ofNat_add]; rfl
  rw [interpBufMem_singleton_init]
  exact arm64WpFuncM_term_br hB10ArgsEq (hNext stack' (stage2StackInv_of_outside_5808 hS2 hLen'
    (fun off n hn => hC0'.get_untouched rfl (allDisjoint_of_range (lo := 5808) (hi := 6320) hRange (Or.inl hn)))
    (fun off n hlo _ => hC0'.get_untouched rfl (allDisjoint_of_range (lo := 5808) (hi := 6320) hRange (Or.inr hlo)))))

/-- Block `b11`: stores two 128-bit decompressed vectors at `5808 + 32 * c` and `+16`, then loops to `b10` or exits to `b12`. -/
private theorem b11_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {stack : List (BitVec 8)} {F : SepProp}
    {i c : Nat} {v9 v10 v11 v12 v21 w8 w9 w22 : BitVec 128}
    (hc : c < 16) (hLen : stack.length = 25792)
    (hNext : ∀ stack', stack'.length = 25792 →
      (stack'.drop (5808 + 32 * c)).take 16 = Val.encodeLE .w128 (.v128 w8) →
      (stack'.drop (5808 + 32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 (simdTrn1_8h w9 w22)) →
      (∀ off n, off + n ≤ 5808 + 32 * c → (stack'.drop off).take n = (stack.drop off).take n) →
      (∀ off n, 5808 + 32 * c + 32 ≤ off → (stack'.drop off).take n = (stack.drop off).take n) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        if c + 1 < 16 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 10 (b10EntryArgs (ab 0) zetasPtr i (c + 1) v9 v10 v11 v12 v21) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 12 (b12EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1
        (keptAllocaPlan 25792) post tailPost 11 (b11EntryArgs (ab 0) zetasPtr i c v9 v10 v11 v12 v21 w8 w9 w22) [] := by
  refine stepBlk_decaps768 11 (decaps768_blk_eq 11 rfl) ?_
  let baseOut : BitVec 64 := ab 0 + BitVec.ofNat 64 (5808 + 32 * c)
  let bases11 : Nat → BitVec 64 := fun _ => baseOut
  let ebOut : ExtBuf := { base := baseOut, len := 32 }
  let senv11 : List ExtVal :=
    ([ .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i + 20 * (c + 1)))),
       .val (.int .w64 62209#64), .val (.int .w64 zetasPtr), .val (.int .w64 (ab 0 + BitVec.ofNat 64 (12000 + 512 * i))),
       .val (.int .w64 (ab 0 + 21096#64)), .val (.int .w64 (ab 0 + 20832#64)), .val (.int .w64 (ab 0 + 25856#64)),
       .val (.v128 w8), .val (.v128 w9), .val (.int .w64 (BitVec.ofNat 64 (16 + 32 * (c + 1)))), .val (.int .w64 20159#64),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i))), .val (.int .w64 (ab 0 + 5808#64)),
       .val (.v128 v9), .val (.v128 v10), .val (.v128 v11), .val (.v128 v12),
       .val (.v128 0x000003ff000003ff000003ff000003ff#128), .val (.v128 v21),
       .val (.int .w64 (BitVec.ofNat 64 (i + 1))), .ptr 0 16, .val (.v128 w22), .val (.bool (decide (c + 1 = 16))) ]).reverse
  eval_ext_chunked hStep11 senv11End ebufs11End : ecfgPlain , (fun _ _ => none) , (fun _ _ => none) , (decapsBlk 11).ops , senv11 , [ebOut]
  rw [show (b11EntryArgs (ab 0) zetasPtr i c v9 v10 v11 v12 v21 w8 w9 w22).reverse = senv11.map (ExtVal.eval bases11) from rfl,
      show (decapsBlk 11).ops.map PromotedOp.orig = (decapsBlk 11).ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  set outSlice := (stack.drop (5808 + 32 * c)).take 32
  have hOutLen : outSlice.length = 32 := by simp [outSlice, hLen]; omega
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left F (ptsTo_slice_split (base := ab 0) (dq := .full) (bs := stack) (5808 + 32 * c) 32 (by omega) (by omega))) ?_
  refine AtomSep.Entails.trans (by rw [interpBufMem_singleton_init]; sep_perm :
    _ ⊢ interpBufMem arm64V4Arch.logic [.init baseOut .full outSlice] ∗
      (ptsTo (ab 0) .full (stack.take (5808 + 32 * c)) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (5808 + 32 * c + 32)) .full (stack.drop (5808 + 32 * c + 32)) ∗ F)) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (fun h => by cases h) (fun idx eb h => by rcases idx with _ | idx <;> simp [ebOut] at h; subst h; rfl)
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl rfl hStep11
    (extBufsMatch_cons (by simpa [ebOut, hOutLen] using ExtBuf.Matches.init_scratch (bases := bases11) (base := baseOut) (bs := outSlice) (by omega)) (extBufsMatch_nil _))
    fun m11End hM11End => ?_
  dsimp only [ebufs11End] at hM11End
  rcases extBufsMatch_cons_elim hM11End with ⟨c0, m11Tail, rfl, hC0, hMTail⟩; cases extBufsMatch_nil_elim hMTail
  rcases extBuf_matches_init_elim hC0 with ⟨outNew, rfl, hOutNew32, hC0'⟩; dsimp only [ebOut] at hOutNew32
  set stack' := writeSlice stack (5808 + 32 * c) outNew
  have hLen' : stack'.length = 25792 := by rw [writeSlice_length (by omega), hLen]
  have hSliceOut : (stack'.drop (5808 + 32 * c)).take 32 = outNew := by simpa [stack', hOutNew32] using writeSlice_slice_eq (bs := stack) (off := 5808 + 32 * c) (val := outNew) (by omega)
  have hSlot0 : (stack'.drop (5808 + 32 * c)).take 16 = Val.encodeLE .w128 (.v128 w8) := by
    have hSub := congrArg (fun l => (l.drop 0).take 16) hSliceOut; simp only [List.drop_zero, List.take_take, show min 16 32 = 16 by decide] at hSub
    exact hSub.trans (by simpa using (hC0'.get_slot128 (off := 0) rfl).2)
  have hSlot1 : (stack'.drop (5808 + 32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 (simdTrn1_8h w9 w22)) := by
    have hSub := congrArg (fun l => (l.drop 16).take 16) hSliceOut; simp only [List.drop_take, List.drop_drop, List.take_take, show min 16 (32 - 16) = 16 by decide] at hSub
    exact hSub.trans (hC0'.get_slot128 (off := 16) rfl).2
  have hCondEq : envGet (senv11End.map (ExtVal.eval bases11)) 0 = .bool (decide (c + 1 < 16)) := by
    simp only [envGet, senv11End, List.map_cons, List.getD_cons_zero, ExtVal.eval, evalCorePureOp, ProofLib.V4.argAt]
    congr 1; by_cases hlt : c + 1 < 16 <;> simp [hlt, show c + 1 = 16 ↔ ¬(c + 1 < 16) by omega]
  refine arm64WpFuncM_term_condBr hCondEq ?_
  have hReasm : interpBufMem arm64V4Arch.logic [.init baseOut .full outNew] ∗
        (ptsTo (ab 0) .full (stack.take (5808 + 32 * c)) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (5808 + 32 * c + 32)) .full (stack.drop (5808 + 32 * c + 32)) ∗ F) ⊢
      ptsTo (ab 0) .full stack' ∗ F :=
    AtomSep.Entails.trans (by rw [interpBufMem_singleton_init, hOutNew32]; sep_perm :
      _ ⊢ (ptsTo (ab 0) .full (stack.take (5808 + 32 * c)) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (5808 + 32 * c)) .full outNew ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (5808 + 32 * c + outNew.length)) .full (stack.drop (5808 + 32 * c + outNew.length))) ∗ F)
      (AtomSep.sepConj_mono_left F (ptsTo_slice_merge (base := ab 0) (dq := .full) (bs := stack) (val := outNew) (5808 + 32 * c) (by omega) (by omega)))
  have hTrueArgs : envGetList (senv11End.map (ExtVal.eval bases11)) [29, 28, 27, 26, 25, 24, 23, 22, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] = b10EntryArgs (ab 0) zetasPtr i (c + 1) v9 v10 v11 v12 v21 := rfl
  have hFalseArgs : envGetList (senv11End.map (ExtVal.eval bases11)) [29, 27, 26, 25, 24, 23, 22, 18, 17, 16, 15, 14, 13, 12, 9] = b12EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12 := rfl
  have hCont := hNext stack' hLen' hSlot0 hSlot1 (fun _ _ hle => writeSlice_slice_disjoint_left hle (by omega)) (fun _ _ hle => writeSlice_slice_disjoint_right (by omega) (by omega))
  by_cases hlt : c + 1 < 16 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hTrueArgs, hFalseArgs] at hCont ⊢ <;> exact AtomSep.Entails.trans hReasm hCont

/-- One iteration of the `deser10` loop (`b10 -> b11 -> b10/b12`) for chunk `c < 16`. -/
private theorem b10_b11_iter_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    {i c : Nat} {v9 v10 v11 v12 v21 : BitVec 128}
    (hi : i < 3) (hc : c < 16) (hCt1Len : ct1Bs.length = 960)
    (hS2 : Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack i)
    (hSimd : Deser10SimdInvV5 v9 v10 v11 v12 v21)
    (hDone : ∀ (k : Nat) (hk : k < 2 * c), (stack.drop (5808 + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (uPoly16 ct1Bs i) ⟨k, by omega⟩)))
    (hNext : ∀ stack', Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' i →
      (∀ (k : Nat) (hk : k < 2 * (c + 1)), (stack'.drop (5808 + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (uPoly16 ct1Bs i) ⟨k, by omega⟩))) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        if c + 1 < 16 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 10 (b10EntryArgs (ab 0) zetasPtr i (c + 1) v9 v10 v11 v12 v21) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 12 (b12EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1
        (keptAllocaPlan 25792) post tailPost 10 (b10EntryArgs (ab 0) zetasPtr i c v9 v10 v11 v12 v21) [] := by
  have hLen0 : stack.length = 25792 := hS2.b1.b0.len
  refine stepBlk_decaps768 10 (decaps768_blk_eq 10 rfl) ?_
  let symMapNone : SymId → Option SymVal := fun _ => none
  let allocaMapNone : AllocaId → Option SymVal := fun _ => none
  let inOff : Nat := 3472 + 320 * i + 20 * c
  let baseIn : BitVec 64 := ab 0 + BitVec.ofNat 64 inOff
  let bases10 : Nat → BitVec 64 := fun _ => baseIn
  set chunk20 := (stack.drop inOff).take 20
  have hChunk20Len : chunk20.length = 20 := by simp [chunk20, List.length_take, List.length_drop, hLen0]; omega
  let sbIn : SymBuf := { base := baseIn, len := 20, dq := .full, constBytes := some chunk20 }
  let senv10 : List SymVal :=
    ([ .val (.int .w64 (BitVec.ofNat 64 i)), .ptr 0 10, .val (.int .w64 62209#64), .val (.int .w64 zetasPtr),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (12000 + 512 * i))), .val (.int .w64 (ab 0 + 21096#64)),
       .val (.int .w64 (ab 0 + 20832#64)), .val (.int .w64 (ab 0 + 25856#64)),
       .val (.int .w64 (BitVec.ofNat 64 (16 + 32 * c))), .val (.int .w64 20159#64),
       .val (.int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i))), .val (.int .w64 (ab 0 + 5808#64)),
       .val (.v128 v9), .val (.v128 v10), .val (.v128 v11), .val (.v128 v12),
       .val (.v128 0x000003ff000003ff000003ff000003ff#128), .val (.v128 v21), .val (.int .w64 (BitVec.ofNat 64 (i + 1))) ]).reverse
  have hInPtrEq : baseIn + 10#64 = ab 0 + BitVec.ofNat 64 (3482 + 320 * i + 20 * c) := by
    dsimp only [baseIn, inOff]; rw [BitVec.add_assoc, show BitVec.ofNat 64 (3472 + 320 * i + 20 * c) + 10#64 = BitVec.ofNat 64 (3482 + 320 * i + 20 * c) by rw [show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add]; congr 1; omega]
  have hArgs10Eq : (b10EntryArgs (ab 0) zetasPtr i c v9 v10 v11 v12 v21).reverse = senv10.map (SymVal.eval bases10) := by
    simp [b10EntryArgs, senv10, SymVal.eval, bases10, hInPtrEq]
  have hSplitIn := ptsTo_slice_split (base := ab 0) (dq := .full) (bs := stack) inOff 20 (by omega) (by omega)
  have hMatch10 : SymBufsMatch [sbIn] [.init baseIn .full chunk20] :=
    symBufsMatch_cons (by simpa [sbIn, hChunk20Len] using SymBuf.Matches.init_constBytes (base := baseIn) (dq := .full) (bs := chunk20) (by omega)) symBufsMatch_nil
  have hBases10 : ∀ idx sb, ([sbIn] : List SymBuf)[idx]? = some sb → sb.base = bases10 idx := fun idx sb h => by rcases idx with _ | idx <;> simp at h; rw [← h]
  have hMergeIn := ptsTo_slice_merge (base := ab 0) (dq := .full) (bs := stack) (val := chunk20) inOff (by omega) (by omega)
  rw [writeSlice_self stack inOff 20 (by omega)] at hMergeIn
  have hInNext : baseIn + BitVec.ofNat 64 30 = ab 0 + BitVec.ofNat 64 (3482 + 320 * i + 20 * (c + 1)) := by
    dsimp only [baseIn, inOff]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
  have hOffNext : BitVec.ofNat 64 (16 + 32 * c) + 32#64 = BitVec.ofNat 64 (16 + 32 * (c + 1)) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]; congr 1
  have hOutPtrEq : (ab 0 + 5808#64) + BitVec.ofNat 64 (16 + 32 * c) = (ab 0 + BitVec.ofNat 64 (5808 + 32 * c)) + 16#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, show (5808#64 : BitVec 64) = BitVec.ofNat 64 5808 from rfl, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
  have hDoneEq : (BitVec.ofNat 64 (16 + 32 * c) + 32#64 - 528#64 == 0#64) = decide (c + 1 = 16) := by
    rw [hOffNext]; by_cases h16 : c + 1 = 16
    · have hc15 : c = 15 := by omega
      subst hc15; decide
    · simp only [h16, decide_false, beq_eq_false_iff_ne]; intro hEq
      have hNat := congrArg BitVec.toNat hEq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hNat; omega
  have hChunkEqCt1 : chunk20 = (((ct1Bs.drop (320 * i)).take 320).drop (20 * c)).take 20 := by
    have hSub := congrArg (fun l => (l.drop (320 * i + 20 * c)).take 20) hS2.b1.b0.ct3472_eq
    simp only [List.drop_take, List.drop_drop, List.take_take, show min 20 (1088 - (320 * i + 20 * c)) = 20 by omega] at hSub
    rw [append_drop_take_lo ct1Bs ct2Bs hCt1Len (by omega)] at hSub
    simpa [chunk20, inOff, Nat.add_assoc, List.drop_take, List.drop_drop, List.take_take, show min 20 (320 - 20 * c) = 20 by omega] using hSub
  have hW32' : ∀ off, AsmCore.word32OfBytesLE ((chunk20.drop off).take 4) 0 = AsmCore.word32OfBytesLE chunk20 off := fun off => by simp [AsmCore.word32OfBytesLE, List.getD]
  have hVecEq : ∀ (half : Nat) (hh : half < 2),
      let off0 := 10 * half
      let grp := fun (wLo wHi : BitVec 32) =>
        let lo := simdUshl4h (simdUshll8h0 (wLo.zeroExtend 128)) v11
        let hi0 := simdUshl4h (simdUshll8h0 (wHi.zeroExtend 128)) v21
        (simdIns16 (((hi0 &&& v9).truncate 64).zeroExtend 128) 3 (lane16 (simdUshl4h hi0 v10) 3), lo)
      let raw :=
        bvInsertBits 64 64 (grp (AsmCore.word32OfBytesLE chunk20 off0) (AsmCore.word32OfBytesLE chunk20 (off0 + 1))).1
          (grp (AsmCore.word32OfBytesLE chunk20 (off0 + 5)) (AsmCore.word32OfBytesLE chunk20 (off0 + 6))).1 |||
        bvInsertBits 64 64 (grp (AsmCore.word32OfBytesLE chunk20 off0) (AsmCore.word32OfBytesLE chunk20 (off0 + 1))).2
          (grp (AsmCore.word32OfBytesLE chunk20 (off0 + 5)) (AsmCore.word32OfBytesLE chunk20 (off0 + 6))).2
      simdTrn1_8h
        (simdUshr4s (simdUmlal4s 0x00000200000002000000020000000200#128 (simdXtn4h (raw &&& 0x000003ff000003ff000003ff000003ff#128)) v12) 10)
        (simdUshr4s (simdUmlal4s 0x00000200000002000000020000000200#128 (simdShrn4h16 raw) v12) 10) =
      PolyVec128 (uPoly16 ct1Bs i) ⟨2 * c + half, by omega⟩ := fun half hh =>
    (deser10_hw_half_eq chunk20 hChunk20Len v9 v10 v11 v12 v21 hSimd half hh).trans
      (by rw [hChunkEqCt1]; exact deser10_half_eq_polyVec128 ((ct1Bs.drop (320 * i)).take 320) (by simp [List.length_take, List.length_drop, hCt1Len]; omega) c half hc hh)
  have hVec0Eq := hVecEq 0 (by decide); have hVec1Eq := hVecEq 1 (by decide); dsimp only at hVec0Eq hVec1Eq
  have h2cLt : 2 * c < 32 := by omega
  have h2c1Lt : 2 * c + 1 < 32 := by omega
  eval_step_chunked hStep10 senv10End sbufs10End : symMapNone , allocaMapNone , (decapsBlk 10).ops , senv10 , [sbIn]
  rw [hArgs10Eq, show (decapsBlk 10).ops.map PromotedOp.orig = (decapsBlk 10).ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left F hSplitIn) ?_
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    _ ⊢ interpBufMem arm64V4Arch.logic [.init baseIn .full chunk20] ∗
      (ptsTo (ab 0) .full (stack.take inOff) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (inOff + 20)) .full (stack.drop (inOff + 20)) ∗ F)) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases10) (symMap := symMapNone) (allocaMap := allocaMapNone)
    hBases10 (fun _ _ h => by simp [symMapNone] at h) (fun _ _ h => by simp [allocaMapNone] at h) hStep10 hMatch10 fun m10End hM10End => ?_
  dsimp only [evalPromotedOps]; refine arm64WpFuncM_term_br rfl ?_
  rcases symBufsMatch_cons_elim hM10End with ⟨c0, m10Tail, rfl, hC0, hMTail⟩; have hNil := symBufsMatch_nil_elim hMTail; subst hNil
  rcases hC0 with ⟨inBs', rfl, _, _, hInConst, _, _, _⟩; have hInEq : inBs' = chunk20 := hInConst _ rfl; subst hInEq
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, hChunk20Len]; sep_perm :
    _ ⊢ (ptsTo (ab 0) .full (stack.take inOff) ∗ ptsTo (ab 0 + BitVec.ofNat 64 inOff) .full chunk20 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (inOff + chunk20.length)) .full (stack.drop (inOff + chunk20.length))) ∗ F) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left F hMergeIn) ?_
  have hPtr30 : SymVal.eval bases10 (.ptr 0 30) = .int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i + 20 * (c + 1))) := congrArg (Val.int .w64) hInNext
  have hE10 : ProofLib.V4.evalBinOp .add .w64 (BitVec.ofNat 64 (16 + 32 * c)) 32#64 = BitVec.ofNat 64 (16 + 32 * (c + 1)) := hOffNext
  have hE21 : ProofLib.V4.evalBinOp .add .w64 (ab 0 + 5808#64) (BitVec.ofNat 64 (16 + 32 * c)) = (ab 0 + BitVec.ofNat 64 (5808 + 32 * c)) + 16#64 := hOutPtrEq
  have hE23 : ProofLib.V4.evalCmpPred .eq .w64 (ProofLib.V4.evalBinOp .sub .w64 (ProofLib.V4.evalBinOp .add .w64 (BitVec.ofNat 64 (16 + 32 * c)) 32#64) 528#64) 0#64 = decide (c + 1 = 16) := hDoneEq
  extract_senv_args hArgs11 : senv10End , [115, 47, 113, 112, 111, 110, 109, 108, 0, 1, 78, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 88, 3, 65]
  have hB11Match : ∃ w8 w9 w22, w8 = PolyVec128 (uPoly16 ct1Bs i) ⟨2 * c, h2cLt⟩ ∧
      simdTrn1_8h w9 w22 = PolyVec128 (uPoly16 ct1Bs i) ⟨2 * c + 1, h2c1Lt⟩ ∧
      envGetList (senv10End.map (SymVal.eval bases10)) [115, 47, 113, 112, 111, 110, 109, 108, 0, 1, 78, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 88, 3, 65] =
        b11EntryArgs (ab 0) zetasPtr i c v9 v10 v11 v12 v21 w8 w9 w22 := by
    refine ⟨?w8, ?w9, ?w22, ?hw8, ?hw9, ?hList⟩
    case hList => rw [envGetList_map_symVal, hArgs11]; dsimp only [List.map, b11EntryArgs]; rw [hPtr30]; dsimp only [SymVal.eval]; rw [hE23, hE10, hE21]
    case hw8 => rw [hW32' 0, hW32' 1, hW32' 5, hW32' 6]; exact hVec0Eq
    case hw9 => rw [hW32' 10, hW32' 11, hW32' 15, hW32' 16]; exact hVec1Eq
  rcases hB11Match with ⟨w8, w9, w22, hw8, hw9, hList11⟩; rw [hList11]
  clear hM10End hInConst hList11 hArgs11 hPtr30 hE10 hE21 hE23 hStep10 senv10End sbufs10End hArgs10Eq hMatch10 hBases10
    hSplitIn hMergeIn hInPtrEq hInNext hOffNext hOutPtrEq hDoneEq hChunkEqCt1 hW32' hVecEq hVec0Eq hVec1Eq sbIn symMapNone allocaMapNone bases10
  refine b11_ok hc hLen0 fun stack' hLen' hSlot0 hSlot1 hLeft hRight => ?_
  refine hNext stack' (stage2StackInv_of_outside_5808 hS2 hLen' (fun _ _ hn => hLeft _ _ (by omega)) (fun _ _ hlo _ => hRight _ _ (by omega))) fun k hk => ?_
  by_cases hkOld : k < 2 * c
  · exact (hLeft (5808 + 16 * k) 16 (by omega)).trans (hDone k hkOld)
  · by_cases hkEq : k = 2 * c
    · subst hkEq; rw [show 5808 + 16 * (2 * c) = 5808 + 32 * c by omega, ← hw8]; exact hSlot0
    · have hkEq1 : k = 2 * c + 1 := by omega
      subst hkEq1; rw [show 5808 + 16 * (2 * c + 1) = 5808 + 32 * c + 16 by omega, ← hw9]; exact hSlot1

/-- Complete 16-chunk `deser10` loop (`b10 -> ... -> b12`), filling `PolyOnStack stack' 5808 (uPoly16 ct1Bs i)`. -/
private theorem b10_b11_loop_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dkBs ct1Bs ct2Bs : List (BitVec 8)} {F : SepProp}
    {i : Nat} {v9 v10 v11 v12 v21 : BitVec 128}
    (hi : i < 3) (hCt1Len : ct1Bs.length = 960) (hSimd : Deser10SimdInvV5 v9 v10 v11 v12 v21)
    (hNext : ∀ stack', Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' i → PolyOnStack stack' 5808 (uPoly16 ct1Bs i) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 12 (b12EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12) []) :
    ∀ (rem c : Nat), (hPos : 0 < rem) → (hSum : c + rem = 16) → ∀ stack, Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack i →
      (∀ (k : Nat) (hk : k < 2 * c), (stack.drop (5808 + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (uPoly16 ct1Bs i) ⟨k, by omega⟩))) →
      (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 10 (b10EntryArgs (ab 0) zetasPtr i c v9 v10 v11 v12 v21) [] := by
  intro rem; induction rem with
  | zero => intro _ hRem; omega
  | succ r ih =>
    intro c _ hc stack hS2 hDone
    refine b10_b11_iter_ok hi (by omega) hCt1Len hS2 hSimd hDone fun stack' hS2' hDone' => ?_
    cases r with
    | zero => simp only [show ¬(c + 1 < 16) by omega, ↓reduceIte]; exact hNext stack' hS2' (fun k => hDone' k.val (by have := k.isLt; omega))
    | succ r' => simp only [show c + 1 < 16 by omega, ↓reduceIte]; exact ih (c + 1) (by omega) (by omega) stack' hS2' hDone'

/-! ### Stage 2 FwdNTT (`b12..b31 -> b9/b32`) -/

/-- Like `extract_senv_args`, but also `let`-binds the extracted `List SymVal` to `outName`. -/
local elab "extract_senv_let " hName:ident outName:ident " : " senvT:term " , " idxsT:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let senvE ← Lean.Elab.Tactic.elabTerm senvT none
    let idxsE ← Lean.Elab.Tactic.elabTerm idxsT (some (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``Nat)))
    let (_, senvArr) ← collectListElems senvE
    let (_, idxArr) ← collectListElems idxsE
    let symValTy := Lean.mkConst ``SymVal
    let listSymValTy := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) symValTy
    let mut outElems : Array Lean.Expr := #[]
    for ie in idxArr do
      let iw ← Lean.Meta.whnf ie
      let some k := iw.rawNatLit? | throwError "extract_senv_let: non-literal index {iw}"
      if h : k < senvArr.size then
        outElems := outElems.push senvArr[k]
      else
        throwError "extract_senv_let: index {k} out of bounds ({senvArr.size})"
    let outList := mkExprList symValTy outElems
    let g ← Lean.Elab.Tactic.getMainGoal
    let (fOut, g) ← g.let outName.getId outList (some listSymValTy)
    Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.withMainContext do
      let symGetFn := Lean.mkApp (Lean.mkConst ``MlKemV5BufSim.symEnvGet) senvE
      let lhs := Lean.mkApp4 (Lean.mkConst ``List.map [Lean.Level.zero, Lean.Level.zero])
        (Lean.mkConst ``Nat) symValTy symGetFn idxsE
      let eqTy ← Lean.Meta.mkEq lhs (Lean.mkFVar fOut)
      let prf ← Lean.Meta.mkEqRefl (Lean.mkFVar fOut)
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g) ← g.note hName.getId prf eqTy
      Lean.Elab.Tactic.replaceMainGoal [g]

private def memNat (k : Nat) : List Nat → Bool
  | [] => false
  | a :: rest => if Nat.beq k a then true else memNat k rest

private def dedupCacheGo {α : Type} (seen : List Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | (k, v) :: rest =>
    if memNat k seen then dedupCacheGo seen rest
    else (k, v) :: dedupCacheGo (k :: seen) rest

private def dedupCache {α : Type} (l : List (Nat × α)) : List (Nat × α) := dedupCacheGo [] l

private theorem lookupNat_dedupCacheGo {α : Type} :
    ∀ (l : List (Nat × α)) (seen : List Nat) (key : Nat),
      memNat key seen = false → lookupNat (dedupCacheGo seen l) key = lookupNat l key
  | [], _, _, _ => rfl
  | (k, v) :: rest, seen, key, hNot => by
    dsimp only [dedupCacheGo, lookupNat]
    cases hMem : memNat k seen
    · simp only [Bool.false_eq_true, ↓reduceIte, lookupNat]
      cases hEq : Nat.beq k key
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine lookupNat_dedupCacheGo rest (k :: seen) key ?_
        dsimp only [memNat]
        have hNe : Nat.beq key k = false := by
          cases h : Nat.beq key k
          · rfl
          · rw [Nat.eq_of_beq_eq_true h, Nat.beq_refl] at hEq; cases hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte, hNot]
      · simp only [↓reduceIte]
    · simp only [↓reduceIte]
      have hNe : Nat.beq k key = false := by
        cases h : Nat.beq k key
        · rfl
        · rw [Nat.eq_of_beq_eq_true h] at hMem; rw [hNot] at hMem; cases hMem
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      exact lookupNat_dedupCacheGo rest seen key hNot

private theorem lookupNat_dedupCache {α : Type} (l : List (Nat × α)) (key : Nat) :
    lookupNat (dedupCache l) key = lookupNat l key :=
  lookupNat_dedupCacheGo l [] key rfl

private def dedupSymBuf (sb : SymBuf) : SymBuf :=
  { sb with cache16 := dedupCache sb.cache16 }

private def dedupSymBufs (mask : List Bool) (sbufs : List SymBuf) : List SymBuf :=
  match mask, sbufs with
  | true :: ms, sb :: rest => dedupSymBuf sb :: dedupSymBufs ms rest
  | false :: ms, sb :: rest => sb :: dedupSymBufs ms rest
  | _, rest => rest

private theorem symBuf_matches_dedup {sb : SymBuf} {c : BufCell} (hM : sb.Matches c) :
    (dedupSymBuf sb).Matches c := by
  rcases hM with ⟨bs, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨bs, h1, h2, h3, h4,
    fun off v h => h5 off v (by rwa [← lookupNat_dedupCache]),
    h6,
    fun f k hf hNone => h7 f k hf (by rwa [← lookupNat_dedupCache])⟩

private theorem symBufsMatch_dedup {mask : List Bool} {sbufs sbufs' : List SymBuf} {m : BufMem}
    (hEq : dedupSymBufs mask sbufs = sbufs') (hM : SymBufsMatch sbufs m) :
    SymBufsMatch sbufs' m := by
  subst hEq
  induction mask generalizing sbufs m with
  | nil => exact hM
  | cons b ms ih =>
    cases sbufs with
    | nil => cases b <;> exact hM
    | cons sb rest =>
      rcases symBufsMatch_cons_elim hM with ⟨c, m1, rfl, hHead, hTail⟩
      cases b
      · exact symBufsMatch_cons hHead (ih hTail)
      · exact symBufsMatch_cons (symBuf_matches_dedup hHead) (ih hTail)

private theorem symBufs_dedup_preserves_bases {bases : Nat → BitVec 64} {mask : List Bool}
    {sbufs sbufs' : List SymBuf}
    (hEq : dedupSymBufs mask sbufs = sbufs')
    (hB : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  subst hEq
  induction mask generalizing sbufs bases with
  | nil => exact hB
  | cons b ms ih =>
    intro i
    cases sbufs with
    | nil => cases b <;> exact hB i
    | cons sb rest =>
      cases i with
      | zero =>
        intro sb' h
        cases b <;> (simp only [dedupSymBufs, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; exact hB 0 sb rfl)
      | succ n =>
        intro sb' h
        cases b <;> (simp only [dedupSymBufs, List.getElem?_cons_succ] at h; exact ih (bases := fun k => bases (k + 1)) (fun k s hk => hB (k + 1) s hk) n sb' h)

private theorem symVal_v128_congr {a b : BitVec 128} (h : a = b) :
    SymVal.val (.v128 a) = SymVal.val (.v128 b) := congrArg (fun v => SymVal.val (.v128 v)) h

private theorem cache16_entry_congr (k : Nat) {a b : BitVec 128} (h : a = b) :
    (k, a) = (k, b) := congrArg (Prod.mk k) h

private theorem list_cons_congr_head {α : Type} {a b : α} (tl : List α) (h : a = b) :
    a :: tl = b :: tl := congrArg (· :: tl) h

private theorem list_cons_congr_tail {α : Type} (a : α) {tl1 tl2 : List α} (h : tl1 = tl2) :
    a :: tl1 = a :: tl2 := congrArg (a :: ·) h

private theorem list_cons_congr_both {α : Type} {a b : α} {tl1 tl2 : List α} (h1 : a = b) (h2 : tl1 = tl2) :
    a :: tl1 = b :: tl2 := h1 ▸ h2 ▸ rfl

private theorem symBuf_cache16_congr (base : BitVec 64) (len : Nat) (dq : AtomSep.Dfrac)
    (cb : Option (List (BitVec 8))) (ch : Option (Nat → BitVec 128))
    {c16 c16' : List (Nat × BitVec 128)} (c8 : List (Nat × BitVec 64)) (h : c16 = c16') :
    SymBuf.mk base len dq cb ch c16 c8 = SymBuf.mk base len dq cb ch c16' c8 :=
  congrArg (fun c => SymBuf.mk base len dq cb ch c c8) h

private meta partial def unfoldLetFVar (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  match e with
  | .fvar fv =>
    match (← Lean.getLCtx).get! fv |>.value? with
    | some v => unfoldLetFVar v
    | none => return e
  | _ => return e

private meta partial def collectSyntacticList (e : Lean.Expr) : Lean.MetaM (Array Lean.Expr × Lean.Expr) := do
  let rec go (cur : Lean.Expr) (acc : Array Lean.Expr) : Lean.MetaM (Array Lean.Expr × Lean.Expr) := do
    let u ← unfoldLetFVar cur
    if u.isAppOfArity ``List.cons 3 then
      go (u.getArg! 2) (acc.push (u.getArg! 1))
    else
      return (acc, cur)
  go e #[]

local elab "dedup_sbufs " hDedup:ident sbDedup:ident " : " sbT:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let sbE ← Lean.Elab.Tactic.elabTerm sbT none
    let (bufArr, tail) ← collectSyntacticList sbE
    let listBufTy := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``SymBuf)
    if !tail.isAppOfArity ``List.nil 1 then
      let g ← Lean.Elab.Tactic.getMainGoal
      let (fNew, g) ← g.let sbDedup.getId sbE (some listBufTy)
      Lean.Elab.Tactic.replaceMainGoal [g]
      Lean.Elab.Tactic.withMainContext do
        let maskE := Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``Bool)
        let lhs := Lean.mkApp2 (Lean.mkConst ``dedupSymBufs) maskE sbE
        let eqTy ← Lean.Meta.mkEq lhs (Lean.mkFVar fNew)
        let prf ← Lean.Meta.mkEqRefl (Lean.mkFVar fNew)
        let g ← Lean.Elab.Tactic.getMainGoal
        let (_, g) ← g.note hDedup.getId prf eqTy
        Lean.Elab.Tactic.replaceMainGoal [g]
      return
    let mut maskArr : Array Bool := #[]
    let mut outBufs : Array Lean.Expr := #[]
    let mut anyDup := false
    let prodNatBv128 := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero])
      (Lean.mkConst ``Nat) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 128))
    for b in bufArr do
      let bu ← unfoldLetFVar b
      if bu.isAppOfArity ``SymBuf.mk 7 then
        let (c16Arr, c16Tail) ← collectSyntacticList (bu.getArg! 5)
        if c16Tail.isAppOfArity ``List.nil 1 then
          let mut seen : Std.HashSet Nat := {}
          let mut deduped : Array Lean.Expr := #[]
          let mut hasDup := false
          let mut allLit := true
          for entry in c16Arr do
            let eu ← unfoldLetFVar entry
            if eu.isAppOfArity ``Prod.mk 4 then
              let kw ← Lean.Meta.whnf (eu.getArg! 2)
              if let some k := kw.rawNatLit? then
                if seen.contains k then
                  hasDup := true
                else
                  seen := seen.insert k
                  deduped := deduped.push eu
              else
                allLit := false
            else
              allLit := false
          if allLit && hasDup then
            anyDup := true
            maskArr := maskArr.push true
            let c16New := mkExprList prodNatBv128 deduped
            outBufs := outBufs.push (Lean.mkAppN (Lean.mkConst ``SymBuf.mk)
              #[bu.getArg! 0, bu.getArg! 1, bu.getArg! 2, bu.getArg! 3, bu.getArg! 4, c16New, bu.getArg! 6])
          else
            maskArr := maskArr.push false
            outBufs := outBufs.push b
        else
          maskArr := maskArr.push false
          outBufs := outBufs.push b
      else
        maskArr := maskArr.push false
        outBufs := outBufs.push b
    let maskE := if anyDup then
        mkExprList (Lean.mkConst ``Bool) (maskArr.map fun fl => if fl then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false)
      else
        Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``Bool)
    let outE ← if anyDup then pure (mkExprList (Lean.mkConst ``SymBuf) outBufs) else unfoldLetFVar sbE
    let g ← Lean.Elab.Tactic.getMainGoal
    let (fNew, g) ← g.let sbDedup.getId outE (some listBufTy)
    Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.withMainContext do
      let lhs := Lean.mkApp2 (Lean.mkConst ``dedupSymBufs) maskE sbE
      let eqTy ← Lean.Meta.mkEq lhs (Lean.mkFVar fNew)
      let prf ← Lean.Meta.mkEqRefl (Lean.mkFVar fNew)
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g) ← g.note hDedup.getId prf eqTy
      Lean.Elab.Tactic.replaceMainGoal [g]

private meta def simpOneTerm (ctx : Lean.Meta.Simp.Context)
    (simprocs : Lean.Meta.Simp.SimprocsArray)
    (e : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (res, _) ← Lean.Meta.simp e ctx (simprocs := simprocs)
  if res.expr == e then return none
  let prf ← res.getProof
  return some (res.expr, prf)

private meta def isAlreadyCleanBv128 (e : Lean.Expr) : Bool :=
  e.isFVar || e.isAppOfArity ``PolyVec128 2 || e.isAppOfArity ``dup8x16 1

private meta def simpListElems (elemTy : Lean.Expr)
    (simpElem : Lean.Expr → Lean.MetaM (Option (Lean.Expr × Lean.Expr)))
    (e : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (elems, tail) ← collectSyntacticList e
  let mut results : Array (Lean.Expr × Option (Lean.Expr × Lean.Expr)) := #[]
  let mut anyChg := false
  for el in elems do
    let r ← simpElem el
    if r.isSome then anyChg := true
    results := results.push (el, r)
  if !anyChg then return none
  let mut curOld := tail
  let mut curNew := tail
  let mut curPrf? : Option Lean.Expr := none
  for rev in [0:results.size] do
    let idx := results.size - 1 - rev
    let (elOld, r?) := results[idx]!
    let nextOld := Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) elemTy elOld curOld
    match r?, curPrf? with
    | none, none =>
      curOld := nextOld
      curNew := nextOld
    | none, some hTl =>
      let nextNew := Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) elemTy elOld curNew
      curPrf? := some (Lean.mkApp5 (Lean.mkConst ``list_cons_congr_tail) elemTy elOld curOld curNew hTl)
      curOld := nextOld
      curNew := nextNew
    | some (elNew, hHd), none =>
      let nextNew := Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) elemTy elNew curNew
      curPrf? := some (Lean.mkApp5 (Lean.mkConst ``list_cons_congr_head) elemTy elOld elNew curOld hHd)
      curOld := nextOld
      curNew := nextNew
    | some (elNew, hHd), some hTl =>
      let nextNew := Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) elemTy elNew curNew
      curPrf? := some (Lean.mkApp7 (Lean.mkConst ``list_cons_congr_both) elemTy elOld elNew curOld curNew hHd hTl)
      curOld := nextOld
      curNew := nextNew
  match curPrf? with
  | some p => return some (curNew, p)
  | none => return none

/-- Simplify `e` with `simp (config := { decide := true }) only [rws...]`, binding the simplified
    result as a transparent `let newName` together with `hEq : e = newName`.
    For `List SymVal` and `List SymBuf`, builds `Simp.Context` once and operates element-wise on
    only changed `BitVec 128` entries so unchanged list tails and wrapper constructors contribute
    0 proof nodes. -/
local elab "simp_bind " hEq:ident newName:ident " : " eT:term " using " "[" rws:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let eRaw ← Lean.Elab.Tactic.elabTerm eT none
    let eVal ← unfoldLetFVar eRaw
    let ty ← Lean.Meta.inferType eRaw
    let tyW ← Lean.Meta.whnf ty
    let simpStx ← `(tactic| simp +decide only [$rws,*])
    let { ctx, simprocs, .. } ← Lean.withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
      Lean.Elab.Tactic.mkSimpContext simpStx (eraseLocal := false)
    let res? : Option (Lean.Expr × Lean.Expr) ←
      if tyW.isAppOfArity ``List 1 && (tyW.getArg! 0).isConstOf ``SymVal then
        simpListElems (Lean.mkConst ``SymVal) (fun el => do
          let elu ← unfoldLetFVar el
          if elu.isAppOfArity ``SymVal.ptr 2 || elu.isAppOfArity ``SymVal.ptrPage 2 || elu.isAppOfArity ``SymVal.ptrPageOff 2 then
            return none
          if elu.isAppOfArity ``SymVal.val 1 then
            let v := elu.getArg! 0
            if v.isAppOfArity ``Val.v128 1 then
              let bv := v.getArg! 0
              if isAlreadyCleanBv128 bv then return none
              match ← simpOneTerm ctx simprocs bv with
              | none => return none
              | some (bv', hBv) =>
                return some (Lean.mkApp (Lean.mkConst ``SymVal.val) (Lean.mkApp (Lean.mkConst ``Val.v128) bv'),
                  Lean.mkApp3 (Lean.mkConst ``symVal_v128_congr) bv bv' hBv)
            else if v.isAppOfArity ``Val.int 2 then
              let bv := v.getArg! 1
              if bv.isFVar || bv.isAppOfArity ``BitVec.ofNat 2 || bv.isAppOfArity ``OfNat.ofNat 3 then return none
              simpOneTerm ctx simprocs elu
            else
              simpOneTerm ctx simprocs elu
          else
            simpOneTerm ctx simprocs elu) eVal
      else if tyW.isAppOfArity ``List 1 && (tyW.getArg! 0).isConstOf ``SymBuf then
        let prodNatBv128 := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero])
          (Lean.mkConst ``Nat) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 128))
        simpListElems (Lean.mkConst ``SymBuf) (fun el => do
          let bu ← unfoldLetFVar el
          if bu.isAppOfArity ``SymBuf.mk 7 then
            let c16 := bu.getArg! 5
            let c16Res? ← simpListElems prodNatBv128 (fun entry => do
              let eu ← unfoldLetFVar entry
              if eu.isAppOfArity ``Prod.mk 4 then
                let k := eu.getArg! 2
                let bv := eu.getArg! 3
                if isAlreadyCleanBv128 bv then return none
                match ← simpOneTerm ctx simprocs bv with
                | none => return none
                | some (bv', hBv) =>
                  let newEntry := Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero])
                    (eu.getArg! 0) (eu.getArg! 1) k bv'
                  return some (newEntry, Lean.mkApp4 (Lean.mkConst ``cache16_entry_congr) k bv bv' hBv)
              else
                simpOneTerm ctx simprocs eu) c16
            match c16Res? with
            | none => return none
            | some (c16', hC16) =>
              let newSb := Lean.mkAppN (Lean.mkConst ``SymBuf.mk)
                #[bu.getArg! 0, bu.getArg! 1, bu.getArg! 2, bu.getArg! 3, bu.getArg! 4, c16', bu.getArg! 6]
              let prf := Lean.mkAppN (Lean.mkConst ``symBuf_cache16_congr)
                #[bu.getArg! 0, bu.getArg! 1, bu.getArg! 2, bu.getArg! 3, bu.getArg! 4, c16, c16', bu.getArg! 6, hC16]
              return some (newSb, prf)
          else
            simpOneTerm ctx simprocs bu) eVal
      else
        simpOneTerm ctx simprocs eVal
    let (eClean, prf?) := match res? with
      | some (ec, p) => (ec, some p)
      | none => (eVal, none)
    let g ← Lean.Elab.Tactic.getMainGoal
    let (fNew, g) ← g.let newName.getId eClean (some ty)
    Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.withMainContext do
      let fullEqTy ← Lean.Meta.mkEq eRaw (Lean.mkFVar fNew)
      let prf ← match prf? with
        | some p => pure p
        | none => Lean.Meta.mkEqRefl (Lean.mkFVar fNew)
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g) ← g.note hEq.getId prf fullEqTy
      Lean.Elab.Tactic.replaceMainGoal [g]

private theorem bufReaches_br_rw_dedup {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' sargsClean : List SymVal} {sbufs sbufs' sbufsClean : List SymBuf}
    {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hArgsEq : nextArgs.map (symEnvGet senv') = sargsClean)
    (hBufsM : ∀ m', SymBufsMatch sbufs' m' → SymBufsMatch sbufsClean m')
    (hNext : ∀ m', SymBufsMatch sbufsClean m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty)
        symAddr ab tls Stop nextBlk (sargsClean.map (SymVal.eval bases)) rs m'
        arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty)
      symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine bufReaches_br_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hStep hMatch fun m' hM' => ?_
  rw [hArgsEq]
  exact hNext m' (hBufsM m' hM')

private theorem bufReaches_br_rw {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' sargsClean : List SymVal} {sbufs sbufs' sbufsClean : List SymBuf}
    {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hArgsEq : nextArgs.map (symEnvGet senv') = sargsClean) (hBufsEq : sbufs' = sbufsClean)
    (hNext : ∀ m', SymBufsMatch sbufsClean m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty)
        symAddr ab tls Stop nextBlk (sargsClean.map (SymVal.eval bases)) rs m'
        arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty)
      symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_br_rw_dedup hBlk hTerm hBases hSym hAlloca hStep hMatch hArgsEq
    (fun _ hM' => hBufsEq ▸ hM') hNext

private def stepBrMapDedup (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) (nextArgs : List VarId) (mask : List Bool) :
    Option (List SymVal × List SymBuf) :=
  (stepMlKemOpsFast symMap allocaMap ops senv sbufs).map
    fun p => (nextArgs.map (symEnvGet p.1), dedupSymBufs mask p.2)

private def stepBrMapDedupFE (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) (nextArgs : List VarId) (mask : List Bool) :
    Option (List SymVal × List SymBuf) :=
  (stepMlKemOpsFE symMap allocaMap ops (CpaChunkEnv.ofList senv) sbufs).map
    fun p => (nextArgs.map (cpaEnvGetFE p.1), dedupSymBufs mask p.2)

private theorem stepBrMapDedup_eq_FE (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) (nextArgs : List VarId) (mask : List Bool) :
    stepBrMapDedup symMap allocaMap ops senv sbufs nextArgs mask =
      stepBrMapDedupFE symMap allocaMap ops senv sbufs nextArgs mask := by
  dsimp only [stepBrMapDedup, stepBrMapDedupFE]
  rw [← stepMlKemOpsFEList_eq_fast]
  dsimp only [stepMlKemOpsFEList]
  cases stepMlKemOpsFE symMap allocaMap ops (CpaChunkEnv.ofList senv) sbufs with
  | none => rfl
  | some p => simp only [Option.map_some, cpaEnvGet_toList]

private def stepCondBrMapDedup (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf)
    (condVar : VarId) (tArgs eArgs : List VarId) (mask : List Bool) :
    Option (SymVal × List SymVal × List SymVal × List SymBuf) :=
  (stepMlKemOpsFast symMap allocaMap ops senv sbufs).map
    fun p => (symEnvGet p.1 condVar, tArgs.map (symEnvGet p.1), eArgs.map (symEnvGet p.1), dedupSymBufs mask p.2)

private def stepCondBrMapDedupFE (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf)
    (condVar : VarId) (tArgs eArgs : List VarId) (mask : List Bool) :
    Option (SymVal × List SymVal × List SymVal × List SymBuf) :=
  (stepMlKemOpsFE symMap allocaMap ops (CpaChunkEnv.ofList senv) sbufs).map
    fun p => (cpaEnvGetFE p.1 condVar, tArgs.map (cpaEnvGetFE p.1), eArgs.map (cpaEnvGetFE p.1), dedupSymBufs mask p.2)

private theorem stepCondBrMapDedup_eq_FE (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf)
    (condVar : VarId) (tArgs eArgs : List VarId) (mask : List Bool) :
    stepCondBrMapDedup symMap allocaMap ops senv sbufs condVar tArgs eArgs mask =
      stepCondBrMapDedupFE symMap allocaMap ops senv sbufs condVar tArgs eArgs mask := by
  dsimp only [stepCondBrMapDedup, stepCondBrMapDedupFE]
  rw [← stepMlKemOpsFEList_eq_fast]
  dsimp only [stepMlKemOpsFEList]
  cases stepMlKemOpsFE symMap allocaMap ops (CpaChunkEnv.ofList senv) sbufs with
  | none => rfl
  | some p => simp only [Option.map_some, cpaEnvGet_toList]

private meta def dedupSymBufsMeta (bufArr : Array Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let prodNatBv128 := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero])
    (Lean.mkConst ``Nat) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 128))
  let mut maskArr : Array Bool := #[]
  let mut outBufs : Array Lean.Expr := #[]
  let mut anyDup := false
  for b in bufArr do
    let bu ← reduceSymBufFlat b
    if bu.isAppOfArity ``SymBuf.mk 7 then
      let (c16Arr, c16Tail) ← collectSyntacticList (bu.getArg! 5)
      if c16Tail.isAppOfArity ``List.nil 1 then
        let mut seen : Std.HashSet Nat := {}
        let mut deduped : Array Lean.Expr := #[]
        let mut hasDup := false
        let mut allLit := true
        for eu in c16Arr do
          if eu.isAppOfArity ``Prod.mk 4 then
            if let some k := (eu.getArg! 2).rawNatLit? then
              if seen.contains k then
                hasDup := true
              else
                seen := seen.insert k
                deduped := deduped.push eu
            else
              allLit := false
          else
            allLit := false
        if allLit && hasDup then
          anyDup := true
          maskArr := maskArr.push true
          let c16New := mkExprList prodNatBv128 deduped
          outBufs := outBufs.push (Lean.mkAppN (Lean.mkConst ``SymBuf.mk)
            #[bu.getArg! 0, bu.getArg! 1, bu.getArg! 2, bu.getArg! 3, bu.getArg! 4, c16New, bu.getArg! 6])
        else
          maskArr := maskArr.push false
          outBufs := outBufs.push bu
      else
        maskArr := maskArr.push false
        outBufs := outBufs.push bu
    else
      maskArr := maskArr.push false
      outBufs := outBufs.push bu
  let maskE := if anyDup then
      mkExprList (Lean.mkConst ``Bool) (maskArr.map fun fl => if fl then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false)
    else
      Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``Bool)
  return (maskE, mkExprList (Lean.mkConst ``SymBuf) outBufs)

private meta def extractSymArgsFlat (senvArr : Array Lean.Expr) (idxsE : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let (_, idxArr) ← collectListElems idxsE
  let mut outElems : Array Lean.Expr := #[]
  for ie in idxArr do
    let iw ← Lean.Meta.whnf ie
    let some k := iw.rawNatLit? | throwError "extractSymArgsFlat: non-literal index {iw}"
    if h : k < senvArr.size then
      outElems := outElems.push (← reduceSymValFlat senvArr[k])
    else
      throwError "extractSymArgsFlat: index {k} out of bounds ({senvArr.size})"
  return mkExprList (Lean.mkConst ``SymVal) outElems

local elab "eval_step_map_dedup " hMap:ident rawA:ident sbDed:ident " : "
    symMapT:term " , " allocaMapT:term " , " opsT:term " , " senvT:term " , " sbufsT:term " , " idxsT:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let symMapE ← Lean.Elab.Tactic.elabTerm symMapT none
    let allocaMapE ← Lean.Elab.Tactic.elabTerm allocaMapT none
    let opsE ← Lean.Elab.Tactic.elabTerm opsT none
    let senv0E ← Lean.Elab.Tactic.elabTerm senvT none
    let sbufs0E ← Lean.Elab.Tactic.elabTerm sbufsT none
    let idxsE ← Lean.Elab.Tactic.elabTerm idxsT (some (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``Nat)))
    let callE := Lean.mkAppN (Lean.mkConst ``MlKemV5BufSim.stepMlKemOpsFast) #[symMapE, allocaMapE, opsE, senv0E, sbufs0E]
    let w ← Lean.Meta.whnf callE
    if !w.isAppOfArity ``Option.some 2 then throwError "eval_step_map_dedup: not Option.some: {w}"
    let pair ← Lean.Meta.whnf (w.getArg! 1)
    if !pair.isAppOfArity ``Prod.mk 4 then throwError "eval_step_map_dedup: not Prod.mk: {pair}"
    let (_, senvArr) ← collectListElems (pair.getArg! 2)
    let rawAFlat ← extractSymArgsFlat senvArr idxsE
    let (_, bufArr) ← collectListElems (pair.getArg! 3)
    let (maskE, sbDedFlat) ← dedupSymBufsMeta bufArr
    let listSymVal := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``SymVal)
    let listSymBuf := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``SymBuf)
    let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) listSymVal listSymBuf
    let g ← Lean.Elab.Tactic.getMainGoal
    let (fA, g) ← g.let rawA.getId rawAFlat (some listSymVal)
    let (fB, g) ← g.let sbDed.getId sbDedFlat (some listSymBuf)
    Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.withMainContext do
      let lhs := Lean.mkAppN (Lean.mkConst ``stepBrMapDedup) #[symMapE, allocaMapE, opsE, senv0E, sbufs0E, idxsE, maskE]
      let rhs := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) prodTy
        (Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) listSymVal listSymBuf (Lean.mkFVar fA) (Lean.mkFVar fB))
      let eqTy ← Lean.Meta.mkEq lhs rhs
      let hConv := Lean.mkAppN (Lean.mkConst ``stepBrMapDedup_eq_FE) #[symMapE, allocaMapE, opsE, senv0E, sbufs0E, idxsE, maskE]
      let prf ← Lean.Meta.mkEqTrans hConv (← Lean.Meta.mkEqRefl rhs)
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g) ← g.note hMap.getId prf eqTy
      Lean.Elab.Tactic.replaceMainGoal [g]

local elab "eval_condBr_map_dedup " hMap:ident condName:ident tRaw:ident eRaw:ident sbDed:ident " : "
    symMapT:term " , " allocaMapT:term " , " opsT:term " , " senvT:term " , " sbufsT:term " , "
    condVarT:term " , " tIdxsT:term " , " eIdxsT:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let symMapE ← Lean.Elab.Tactic.elabTerm symMapT none
    let allocaMapE ← Lean.Elab.Tactic.elabTerm allocaMapT none
    let opsE ← Lean.Elab.Tactic.elabTerm opsT none
    let senv0E ← Lean.Elab.Tactic.elabTerm senvT none
    let sbufs0E ← Lean.Elab.Tactic.elabTerm sbufsT none
    let condVarE ← Lean.Elab.Tactic.elabTerm condVarT (some (Lean.mkConst ``Nat))
    let tIdxsE ← Lean.Elab.Tactic.elabTerm tIdxsT (some (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``Nat)))
    let eIdxsE ← Lean.Elab.Tactic.elabTerm eIdxsT (some (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``Nat)))
    let callE := Lean.mkAppN (Lean.mkConst ``MlKemV5BufSim.stepMlKemOpsFast) #[symMapE, allocaMapE, opsE, senv0E, sbufs0E]
    let w ← Lean.Meta.whnf callE
    if !w.isAppOfArity ``Option.some 2 then throwError "eval_condBr_map_dedup: not Option.some: {w}"
    let pair ← Lean.Meta.whnf (w.getArg! 1)
    if !pair.isAppOfArity ``Prod.mk 4 then throwError "eval_condBr_map_dedup: not Prod.mk: {pair}"
    let (_, senvArr) ← collectListElems (pair.getArg! 2)
    let cw ← Lean.Meta.whnf condVarE
    let some ck := cw.rawNatLit? | throwError "eval_condBr_map_dedup: non-literal condVar {cw}"
    let condFlat ← reduceSymValFlat senvArr[ck]!
    let tRawFlat ← extractSymArgsFlat senvArr tIdxsE
    let eRawFlat ← extractSymArgsFlat senvArr eIdxsE
    let (_, bufArr) ← collectListElems (pair.getArg! 3)
    let (maskE, sbDedFlat) ← dedupSymBufsMeta bufArr
    let symValTy := Lean.mkConst ``SymVal
    let listSymVal := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) symValTy
    let listSymBuf := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``SymBuf)
    let p3Ty := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) listSymVal listSymBuf
    let p2Ty := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) listSymVal p3Ty
    let p1Ty := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) symValTy p2Ty
    let g ← Lean.Elab.Tactic.getMainGoal
    let (fC, g) ← g.let condName.getId condFlat (some symValTy)
    let (fT, g) ← g.let tRaw.getId tRawFlat (some listSymVal)
    let (fE, g) ← g.let eRaw.getId eRawFlat (some listSymVal)
    let (fB, g) ← g.let sbDed.getId sbDedFlat (some listSymBuf)
    Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.withMainContext do
      let lhs := Lean.mkAppN (Lean.mkConst ``stepCondBrMapDedup) #[symMapE, allocaMapE, opsE, senv0E, sbufs0E, condVarE, tIdxsE, eIdxsE, maskE]
      let mkP (t1 t2 a b : Lean.Expr) := Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) t1 t2 a b
      let rhs := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) p1Ty
        (mkP symValTy p2Ty (Lean.mkFVar fC) (mkP listSymVal p3Ty (Lean.mkFVar fT) (mkP listSymVal listSymBuf (Lean.mkFVar fE) (Lean.mkFVar fB))))
      let eqTy ← Lean.Meta.mkEq lhs rhs
      let hConv := Lean.mkAppN (Lean.mkConst ``stepCondBrMapDedup_eq_FE) #[symMapE, allocaMapE, opsE, senv0E, sbufs0E, condVarE, tIdxsE, eIdxsE, maskE]
      let prf ← Lean.Meta.mkEqTrans hConv (← Lean.Meta.mkEqRefl rhs)
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g) ← g.note hMap.getId prf eqTy
      Lean.Elab.Tactic.replaceMainGoal [g]

private theorem bufReaches_br_map_dedup
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId} {mask : List Bool}
    {sargs sargsRaw sargsClean : List SymVal} {sbufs sbufsDedup sbufsClean : List SymBuf}
    {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hMap : stepBrMapDedup symMap allocaMap blk.ops sargs.reverse sbufs nextArgs mask = some (sargsRaw, sbufsDedup))
    (hMatch : SymBufsMatch sbufs m)
    (hArgsEq : sargsRaw = sargsClean) (hBufsEq : sbufsDedup = sbufsClean)
    (hNext : ∀ m', SymBufsMatch sbufsClean m' →
      (∀ i sb, sbufsClean[i]? = some sb → sb.base = bases i) →
      BufReaches (promoteFn fn Mem2RegPlan.empty)
        symAddr ab tls Stop nextBlk (sargsClean.map (SymVal.eval bases)) rs m'
        arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty)
      symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  unfold stepBrMapDedup at hMap
  cases hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | none => rw [hStep] at hMap; cases hMap
  | some p =>
      rw [hStep] at hMap
      have hPair := Option.some.inj hMap
      have hA : nextArgs.map (symEnvGet p.1) = sargsClean := (congrArg Prod.fst hPair).trans hArgsEq
      have hB : dedupSymBufs mask p.2 = sbufsClean := (congrArg Prod.snd hPair).trans hBufsEq
      have hBasesOut := symBufs_dedup_preserves_bases hB (stepMlKemOpsFast_preserves_bases hStep hBases)
      exact bufReaches_br_rw_dedup hBlk hTerm hBases hSym hAlloca hStep hMatch hA
        (fun m' hM' => symBufsMatch_dedup hB hM') (fun m' hM' => hNext m' hM' hBasesOut)

private theorem bufReaches_condBr_map_dedup
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {Stop : StepOutcome → BufMem → Prop}
    {b tb eb : BlockId} {blk : V4Block} {condVar : VarId} {tArgs eArgs : List VarId} {mask : List Bool}
    {sargs tRaw tClean eRaw : List SymVal} {sbufs sbufsDedup sbufsClean : List SymBuf}
    {condSv : SymVal} {cond : Bool} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hMap : stepCondBrMapDedup symMap allocaMap blk.ops sargs.reverse sbufs condVar tArgs eArgs mask =
      some (condSv, tRaw, eRaw, sbufsDedup))
    (hCond : condSv.eval bases = .bool cond)
    (hMatch : SymBufsMatch sbufs m)
    (hTEq : tRaw = tClean) (hBufsEq : sbufsDedup = sbufsClean)
    (hNext : ∀ m', SymBufsMatch sbufsClean m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb (tClean.map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb (eRaw.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  unfold stepCondBrMapDedup at hMap
  cases hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | none => rw [hStep] at hMap; cases hMap
  | some p =>
      rw [hStep] at hMap
      have hTup := Option.some.inj hMap
      have hC : symEnvGet p.1 condVar = condSv := congrArg Prod.fst hTup
      have hT : tArgs.map (symEnvGet p.1) = tClean := (congrArg (fun x => x.2.1) hTup).trans hTEq
      have hE : eArgs.map (symEnvGet p.1) = eRaw := congrArg (fun x => x.2.2.1) hTup
      have hB : dedupSymBufs mask p.2 = sbufsClean := (congrArg (fun x => x.2.2.2) hTup).trans hBufsEq
      refine bufReaches_condBr_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hStep
        (hC ▸ hCond) hMatch fun m' hM' => ?_
      rw [hT, hE]
      exact hNext m' (symBufsMatch_dedup hB hM')

private theorem polyVec128Fn_lt (p : Array (BitVec 16)) (k : Nat) (hk : decide (k < 32) = true) :
    polyVec128Fn p k = PolyVec128 p ⟨k, of_decide_eq_true hk⟩ := by simp [polyVec128Fn, of_decide_eq_true hk]

private theorem simdSqdmulh8h_comm (x y : BitVec 128) : simdSqdmulh8h x y = simdSqdmulh8h y x :=
  ext_lane16 fun i => by simp only [lane16_simdSqdmulh8h, CryptoGames.MLKEM.sqdmulh16, Bool.and_comm, BitVec.mul_comm]

private theorem simdMul8h_dup_poly (c : BitVec 16) (p : Array (BitVec 16)) (idx : Fin 32) :
    simdMul8h (dup8x16 c) (PolyVec128 p idx) = simdMul8h (PolyVec128 p idx) (dup8x16 c) :=
  ext_lane16 fun i => by simp only [lane16_simdMul8h, BitVec.mul_comm]

private theorem simdSqdmulh8h_dup_poly (c : BitVec 16) (p : Array (BitVec 16)) (idx : Fin 32) :
    simdSqdmulh8h (dup8x16 c) (PolyVec128 p idx) = simdSqdmulh8h (PolyVec128 p idx) (dup8x16 c) := simdSqdmulh8h_comm _ _

private theorem simdSqdmulh8h_q_mul (x y : BitVec 128) :
    simdSqdmulh8h (dup8x16 3329#16) (simdMul8h x y) = simdSqdmulh8h (simdMul8h x y) (dup8x16 3329#16) := simdSqdmulh8h_comm _ _

private theorem const128_eq_dup_00b6 : 0x00b600b600b600b600b600b600b600b6#128 = dup8x16 0x00b6#16 := by decide
private theorem const128_eq_dup_00ca : 0x00ca00ca00ca00ca00ca00ca00ca00ca#128 = dup8x16 0x00ca#16 := by decide
private theorem const128_eq_dup_ff33 : 0xff33ff33ff33ff33ff33ff33ff33ff33#128 = dup8x16 0xff33#16 := by decide
private theorem const128_eq_dup_ff55 : 0xff55ff55ff55ff55ff55ff55ff55ff55#128 = dup8x16 0xff55#16 := by decide
private theorem const128_eq_dup_ff7e : 0xff7eff7eff7eff7eff7eff7eff7eff7e#128 = dup8x16 0xff7e#16 := by decide

private theorem fwd_montMul_mk (k : Nat) (hk : k < 128) (c cInv : BitVec 16) (b : BitVec 128)
    (hc : c = montZetaAt k) (hinv : cInv = c * 0xf301#16) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 c)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 cInv)) (dup8x16 3329#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt k)) :=
  hwMontMul128_eq b _ _ _ c k hk hc rfl (by rw [hinv]) rfl

local macro "def_fm " nm:ident " : " k:num " , " c:term " , " ci:term : command =>
  `(private theorem $nm (b : BitVec 128) :
      simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 $c)) 1)
        (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 $ci)) (dup8x16 3329#16)) 1) =
      simdMontMul8h b (dup8x16 (zetaTableAt $k)) := fwd_montMul_mk $k (by decide) $c $ci b (by decide) (by decide))

def_fm fm1 : 1 , 64778#16 , 31498#16
def_fm fm2 : 2 , 65177#16 , 14745#16
def_fm fm3 : 3 , 64019#16 , 787#16
def_fm fm4 : 4 , 1493#16 , 13525#16
def_fm fm5 : 5 , 1422#16 , 53134#16
def_fm fm6 : 6 , 287#16 , 28191#16
def_fm fm7 : 7 , 0x00ca#16 , 48842#16
def_fm fm8 : 8 , 0xff55#16 , 0xae55#16
def_fm fm9 : 9 , 0x026e#16 , 0x6c6e#16
def_fm fm10 : 10 , 0x0629#16 , 0xf129#16
def_fm fm11 : 11 , 0x00b6#16 , 0xc2b6#16
def_fm fm12 : 12 , 0x03c2#16 , 0x29c2#16
def_fm fm13 : 13 , 0xfb4e#16 , 0x054e#16
def_fm fm14 : 14 , 0xfa3e#16 , 0xd43e#16
def_fm fm15 : 15 , 0x05bc#16 , 0x79bc#16
def_fm fm16 : 16 , 0x023d#16 , 0xe93d#16
def_fm fm17 : 17 , 0xfad3#16 , 0x43d3#16
def_fm fm18 : 18 , 0x0108#16 , 0x9908#16
def_fm fm19 : 19 , 0x017f#16 , 0x8e7f#16
def_fm fm20 : 20 , 0xfcc3#16 , 0x15c3#16
def_fm fm21 : 21 , 0x05b2#16 , 0xfbb2#16
def_fm fm22 : 22 , 0xf9be#16 , 0x53be#16
def_fm fm23 : 23 , 0xff7e#16 , 0x997e#16
def_fm fm24 : 24 , 0xfd57#16 , 0x9257#16
def_fm fm25 : 25 , 0x03f9#16 , 0x5ef9#16
def_fm fm26 : 26 , 0x02dc#16 , 0xd6dc#16
def_fm fm27 : 27 , 0x0260#16 , 0x2260#16
def_fm fm28 : 28 , 0xf9fa#16 , 0x47fa#16
def_fm fm29 : 29 , 0x019b#16 , 0x229b#16
def_fm fm30 : 30 , 0xff33#16 , 0x6833#16
def_fm fm31 : 31 , 0xf9dd#16 , 0xc0dd#16

private theorem fwd_stage_pair {len dVec kInit : Nat} {p s' : Array (BitVec 16)}
    (hp : p.size = 256) (hs : s' = (neonNttStage16 len kInit p).1)
    (hstage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (hkInit : kInit + 16 / dVec ≤ 128) (lo hi : Fin 32) (k : Nat)
    (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec) && decide (k = kInit + lo.val / (2 * dVec))) = true) :
    let t := simdMontMul8h (PolyVec128 p hi) (dup8x16 (zetaTableAt k))
    simdAdd8h (PolyVec128 p lo) t = PolyVec128 s' lo ∧ simdAdd8h t (PolyVec128 p lo) = PolyVec128 s' lo ∧
    simdSub8h (PolyVec128 p lo) t = PolyVec128 s' hi := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; rcases hCond with ⟨⟨hMod, hHi⟩, hK⟩
  have hdPos : 0 < dVec := by rcases hstage with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  set blk := lo.val / (2 * dVec); set offVec := lo.val % (2 * dVec)
  have hLoEq : blk * 2 * dVec + offVec = lo.val := by rw [show blk * 2 * dVec = 2 * dVec * blk by ring]; exact Nat.div_add_mod lo.val (2 * dVec)
  have hBlkLt : blk < 16 / dVec := by rcases hstage with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hPair := nttStage8h_vec_pair hp hs hstage blk offVec hBlkLt hMod (by omega) (by omega) (by omega)
  rw [show (⟨blk * 2 * dVec + offVec, by omega⟩ : Fin 32) = lo from Fin.ext hLoEq,
      show (⟨blk * 2 * dVec + offVec + dVec, by omega⟩ : Fin 32) = hi from Fin.ext (by dsimp only; omega), ← hK] at hPair
  exact hPair

private theorem fwd_stage_add {len dVec kInit : Nat} {p s' : Array (BitVec 16)}
    (hp : p.size = 256) (hs : s' = (neonNttStage16 len kInit p).1)
    (hstage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (hkInit : kInit + 16 / dVec ≤ 128) (lo hi : Fin 32) (k : Nat)
    (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec) && decide (k = kInit + lo.val / (2 * dVec))) = true) :
    simdAdd8h (PolyVec128 p lo) (simdMontMul8h (PolyVec128 p hi) (dup8x16 (zetaTableAt k))) = PolyVec128 s' lo :=
  (fwd_stage_pair hp hs hstage hkInit lo hi k hCond).1

private theorem fwd_stage_add_comm {len dVec kInit : Nat} {p s' : Array (BitVec 16)}
    (hp : p.size = 256) (hs : s' = (neonNttStage16 len kInit p).1)
    (hstage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (hkInit : kInit + 16 / dVec ≤ 128) (lo hi : Fin 32) (k : Nat)
    (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec) && decide (k = kInit + lo.val / (2 * dVec))) = true) :
    simdAdd8h (simdMontMul8h (PolyVec128 p hi) (dup8x16 (zetaTableAt k))) (PolyVec128 p lo) = PolyVec128 s' lo :=
  (fwd_stage_pair hp hs hstage hkInit lo hi k hCond).2.1

private theorem fwd_stage_sub {len dVec kInit : Nat} {p s' : Array (BitVec 16)}
    (hp : p.size = 256) (hs : s' = (neonNttStage16 len kInit p).1)
    (hstage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (hkInit : kInit + 16 / dVec ≤ 128) (lo hi : Fin 32) (k : Nat)
    (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec) && decide (k = kInit + lo.val / (2 * dVec))) = true) :
    simdSub8h (PolyVec128 p lo) (simdMontMul8h (PolyVec128 p hi) (dup8x16 (zetaTableAt k))) = PolyVec128 s' hi :=
  (fwd_stage_pair hp hs hstage hkInit lo hi k hCond).2.2

/-- Exact 19 arguments passed to `b26` (Layer 6 loop) at chunk `b < 16`. -/
private def b26EntryArgs (ab0 zetasPtr polyBase : BitVec 64) (i b : Nat) (v9' v10' v11' v12' : BitVec 128) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (4 * b)), .int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * b)),
    .int .w64 62209#64, .int .w64 zetasPtr, .int .w64 (polyBase + 16#64), .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64), .int .w64 20159#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 (ab0 + 5808#64),
    .v128 v9', .v128 v10', .v128 v11', .v128 v12', .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 polyBase, .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0), .v128 (dup8x16 3329#16) ]

local macro "step_br_clean " blkNum:num idxs:term ";"
    symM:ident allM:ident bases:ident hSym:ident hAll:ident
    saIn:ident sbufsIn:ident hBasesIn:ident hMIn:ident
    saOut:ident sbufsOut:ident hBasesOut:ident mOut:ident hMOut:ident
    ";" "[" rws:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    eval_step_map_dedup hMap_ rawA_ sbDed_ : $symM , $allM , (decapsBlk $blkNum).ops , ($saIn).reverse , $sbufsIn , $idxs
    simp_bind hClA_ $saOut : rawA_ using [$rws,*]
    simp_bind hClB_ $sbufsOut : sbDed_ using [$rws,*]
    refine bufReaches_br_map_dedup (bases := $bases) (decaps768_blk_eq $blkNum rfl) rfl $hBasesIn $hSym $hAll hMap_ $hMIn hClA_ hClB_
      fun $mOut $hMOut $hBasesOut => ?_
    clear hMap_ hClA_ hClB_ $hBasesIn $hMIn $saIn $sbufsIn))

set_option maxRecDepth 2048 in
/-- Tier-1 `BufReaches` proof for FwdNTT Layers 1–5 (`b12[18..]..b25 -> b26`) over arbitrary
    `uPoly` (`uPoly.size = 256`), producing `s5 = Layer5(Layer4(Layer3(Layer2(Layer1 uPoly))))` in `buf 1`. -/
private theorem fwdNtt_b12_to_b26_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr polyBase : BitVec 64} {i : Nat}
    {uPoly : Array (BitVec 16)} {loChunk : Nat → BitVec 128}
    {v9 v10 v11 v12 v9' v10' v11' v12' : BitVec 128}
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u11 u12 u13 : Val}
    {m0 : BufMem}
    (huSize : uPoly.size = 256)
    (hMatch0 : SymBufsMatch
      [ { base := ab 0, len := 2384, dq := .full, constBytes := none, chunk16 := some loChunk, cache16 := stage2ConstCache16, cache8 := [] },
        { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn uPoly), cache16 := [], cache8 := [] } ] m0)
    (hNext : ∀ m26,
      let s1 := (neonNttStage16 128 1 uPoly).1
      let s2 := (neonNttStage16 64 2 s1).1
      let s3 := (neonNttStage16 32 4 s2).1
      let s4 := (neonNttStage16 16 8 s3).1
      let s5 := (neonNttStage16 8 16 s4).1
      ∀ (sb0Cache16 : List (Nat × BitVec 128)),
        (∀ p ∈ stage2ConstCache16, lookupNat sb0Cache16 p.1 = some p.2) →
        (∀ p ∈ sb0Cache16, p.1 < 2352 → (p.1, p.2) ∈ stage2ConstCache16) →
        (∀ k : Nat, k < 147 → lookupNat sb0Cache16 (16 * k) = none ∨
          ∃ v, (16 * k, v) ∈ stage2ConstCache16) →
        SymBufsMatch
          [ { base := ab 0, len := 2384, dq := .full, constBytes := none, chunk16 := some loChunk, cache16 := sb0Cache16, cache8 := [] },
            { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s5), cache16 := [], cache8 := [] } ] m26 →
        BufReaches
          (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty)
          symAddr ab tls Stop 26 (b26EntryArgs (ab 0) zetasPtr polyBase i 0 v9' v10' v11' v12') [] m26
          arm64BufRawSem) :
    let env18 : List Val :=
      [ .v128 v12', .v128 v11', .v128 v10', .v128 v9', u13, u12, u11, .int .w64 polyBase,
        u9, u8, u7, u6, u5, u4, u3, u2, u1, u0 ] ++
      [ .int .w64 (BitVec.ofNat 64 (i + 1)), .v128 v12, .v128 v11, .v128 v10, .v128 v9,
        .int .w64 (ab 0 + 5808#64), .int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i)),
        .int .w64 20159#64, .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 20832#64),
        .int .w64 (ab 0 + 21096#64), .int .w64 (polyBase + 16#64), .int .w64 zetasPtr,
        .int .w64 62209#64, .int .w64 (BitVec.ofNat 64 i) ]
    BufFuncMReaches m0
      (evalPromotedOps symAddr ab tls (((decapsBlk 12).ops.drop 18).map .orig)
        env18 [] fun env' regs' => evalPromotedTerm (decapsBlk 12).term env' regs')
      (fun out m1 => match out with
        | .ret vals nrs => Stop (.ret vals nrs) m1
        | .jump nb nvs nrs =>
            BufReaches
              (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty)
              symAddr ab tls Stop nb nvs nrs m1 arm64BufRawSem)
      arm64BufRawSem := by
  set s1 := (neonNttStage16 128 1 uPoly).1; set s2 := (neonNttStage16 64 2 s1).1; set s3 := (neonNttStage16 32 4 s2).1
  set s4 := (neonNttStage16 16 8 s3).1; set s5 := (neonNttStage16 8 16 s4).1
  have hs1Sz : s1.size = 256 := neonNttStage16_size 1 huSize (by decide) (by decide)
  have hs2Sz : s2.size = 256 := neonNttStage16_size 2 hs1Sz (by decide) (by decide)
  have hs3Sz : s3.size = 256 := neonNttStage16_size 4 hs2Sz (by decide) (by decide)
  have hs4Sz : s4.size = 256 := neonNttStage16_size 8 hs3Sz (by decide) (by decide)
  have h1A := fwd_stage_add (len := 128) (dVec := 16) (kInit := 1) (s' := s1) huSize rfl (Or.inl ⟨rfl, rfl⟩) (by decide)
  have h1AC := fwd_stage_add_comm (len := 128) (dVec := 16) (kInit := 1) (s' := s1) huSize rfl (Or.inl ⟨rfl, rfl⟩) (by decide)
  have h1S := fwd_stage_sub (len := 128) (dVec := 16) (kInit := 1) (s' := s1) huSize rfl (Or.inl ⟨rfl, rfl⟩) (by decide)
  have h2A := fwd_stage_add (len := 64) (dVec := 8) (kInit := 2) (s' := s2) hs1Sz rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide)
  have h2AC := fwd_stage_add_comm (len := 64) (dVec := 8) (kInit := 2) (s' := s2) hs1Sz rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide)
  have h2S := fwd_stage_sub (len := 64) (dVec := 8) (kInit := 2) (s' := s2) hs1Sz rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide)
  have h3A := fwd_stage_add (len := 32) (dVec := 4) (kInit := 4) (s' := s3) hs2Sz rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)
  have h3AC := fwd_stage_add_comm (len := 32) (dVec := 4) (kInit := 4) (s' := s3) hs2Sz rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)
  have h3S := fwd_stage_sub (len := 32) (dVec := 4) (kInit := 4) (s' := s3) hs2Sz rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)
  have h4A := fwd_stage_add (len := 16) (dVec := 2) (kInit := 8) (s' := s4) hs3Sz rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)
  have h4AC := fwd_stage_add_comm (len := 16) (dVec := 2) (kInit := 8) (s' := s4) hs3Sz rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)
  have h4S := fwd_stage_sub (len := 16) (dVec := 2) (kInit := 8) (s' := s4) hs3Sz rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)
  have h5A := fwd_stage_add (len := 8) (dVec := 1) (kInit := 16) (s' := s5) hs4Sz rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by decide)
  have h5AC := fwd_stage_add_comm (len := 8) (dVec := 1) (kInit := 16) (s' := s5) hs4Sz rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by decide)
  have h5S := fwd_stage_sub (len := 8) (dVec := 1) (kInit := 16) (s' := s5) hs4Sz rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by decide)
  let symMapNone : SymId → Option SymVal := fun _ => none
  let allocaMap0 : AllocaId → Option SymVal := fun s => if s = 0 then some (.ptr 0 0) else none
  let bases : Nat → BitVec 64 := fun k => if k = 0 then ab 0 else polyBase
  have hSymOk : ∀ s sv, symMapNone s = some sv → sv.eval bases = .int .w64 (symAddr s) :=
    fun _ _ h => by simp [symMapNone] at h
  have hAllocaOk : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; dsimp only [allocaMap0] at h
    by_cases hs : slot = 0
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h; rw [← h, hs]; rfl
    · simp [hs] at h
  let sbufs12 : List SymBuf :=
    [ { base := ab 0, len := 2384, dq := .full, constBytes := none, chunk16 := some loChunk, cache16 := stage2ConstCache16, cache8 := [] },
      { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn uPoly), cache16 := [], cache8 := [] } ]
  let senv18 : List SymVal :=
    [ .val (.v128 v12'), .val (.v128 v11'), .val (.v128 v10'), .val (.v128 v9'),
      .val u13, .val u12, .val u11, .ptr 1 0,
      .val u9, .val u8, .val u7, .val u6, .val u5, .val u4, .val u3, .val u2, .val u1, .val u0,
      .val (.int .w64 (BitVec.ofNat 64 (i + 1))), .val (.v128 v12), .val (.v128 v11), .val (.v128 v10), .val (.v128 v9),
      .val (.int .w64 (ab 0 + 5808#64)), .val (.int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i))),
      .val (.int .w64 20159#64), .val (.int .w64 (ab 0 + 25856#64)), .val (.int .w64 (ab 0 + 20832#64)),
      .val (.int .w64 (ab 0 + 21096#64)), .val (.int .w64 (polyBase + 16#64)), .val (.int .w64 zetasPtr),
      .val (.int .w64 62209#64), .val (.int .w64 (BitVec.ofNat 64 i)) ]
  have hBases12 : ∀ idx sb, sbufs12[idx]? = some sb → sb.base = bases idx := by
    intro idx sb h; rcases idx with _ | _ | idx
    · simp only [sbufs12, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
    · simp only [sbufs12, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
    · simp [sbufs12] at h
  -- Step `b12[18..]`
  eval_step_chunked hStep12 se12 sb12 : symMapNone , allocaMap0 , ((decapsBlk 12).ops.drop 18) , senv18 , sbufs12
  extract_senv_let hRaw13 rawA13 : se12 ,
    [80, 93, 132, 131, 130, 129, 128, 127, 9, 126, 125, 124, 104, 103, 102, 101, 14, 119, 8, 108, 23, 5, 12, 78, 60, 74, 4, 17, 10, 25, 20, 37, 34, 83, 91]
  simp_bind hClA13 sa13 : rawA13 using [polyVec128Fn_lt, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm1, h1A, h1AC, h1S]
  simp_bind hClB13 sbufs13 : sb12 using [polyVec128Fn_lt, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm1, h1A, h1AC, h1S]
  have hBases13 : ∀ idx sb, sbufs13[idx]? = some sb → sb.base = bases idx := by
    rw [← hClB13]; exact stepMlKemOpsFast_preserves_bases hStep12 hBases12
  have hRest12 : ((decapsBlk 12).ops.drop 18).map PromotedOp.orig =
      ((decapsBlk 12).ops.drop 18).map PromotedOp.orig ++ [] := (List.append_nil _).symm
  have hEnv18Eq :
      ([ .v128 v12', .v128 v11', .v128 v10', .v128 v9', u13, u12, u11, .int .w64 polyBase,
        u9, u8, u7, u6, u5, u4, u3, u2, u1, u0 ] ++
       [ .int .w64 (BitVec.ofNat 64 (i + 1)), .v128 v12, .v128 v11, .v128 v10, .v128 v9,
         .int .w64 (ab 0 + 5808#64), .int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i)),
         .int .w64 20159#64, .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 20832#64),
         .int .w64 (ab 0 + 21096#64), .int .w64 (polyBase + 16#64), .int .w64 zetasPtr,
         .int .w64 62209#64, .int .w64 (BitVec.ofNat 64 i) ]) = senv18.map (SymVal.eval bases) := rfl
  dsimp only
  rw [hRest12, hEnv18Eq]
  refine bufFuncMReaches_of_stepMlKemOpsFast
    (bases := bases) (symMap := symMapNone) (allocaMap := allocaMap0)
    hBases12 hSymOk hAllocaOk hStep12 hMatch0 fun m13 hM13 => ?_
  have hT12 : (decapsBlk 12).term = .br 13 [80, 93, 132, 131, 130, 129, 128, 127, 9, 126, 125, 124, 104, 103, 102, 101, 14, 119, 8, 108, 23, 5, 12, 78, 60, 74, 4, 17, 10, 25, 20, 37, 34, 83, 91] := rfl
  dsimp only [evalPromotedOps]
  rw [hT12]
  dsimp only [evalPromotedTerm]
  refine BufFuncMReaches.ret ?_
  dsimp only
  rw [envGetList_map_symVal, hRaw13, hClA13]
  rw [hClB13] at hM13
  clear hT12 hStep12 se12 sb12 hRaw13 rawA13 hClA13 hClB13 hEnv18Eq hRest12 hBases12 sbufs12 hMatch0
  step_br_clean 13 [146, 145, 144, 143, 142, 141, 140, 139, 1, 3, 137, 136, 135, 134, 133, 132, 131, 4, 129, 2, 127, 0, 19, 123, 122, 121, 25, 12, 18, 106, 115, 114, 113, 112, 20, 5]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa13 sbufs13 hBases13 hM13 sa14 sbufs14 hBases14 m14 hM14; [polyVec128Fn_lt, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm1, fm2, h1A, h1AC, h1S, h2A, h2AC, h2S]
  step_br_clean 14 [122, 121, 120, 119, 118, 117, 116, 115, 62, 37, 113, 112, 111, 110, 109, 108, 107, 106, 14, 13, 104, 103, 102, 58, 23, 99, 98, 97, 36, 15, 6, 12, 8, 16, 3, 0, 11, 33, 32, 7, 19, 10, 9]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa14 sbufs14 hBases14 hM14 sa15 sbufs15 hBases15 m15 hM15; [polyVec128Fn_lt, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm1, fm2, h1A, h1AC, h1S, h2A, h2AC, h2S]
  step_br_clean 15 [134, 133, 132, 131, 130, 129, 128, 127, 125, 5, 123, 122, 121, 120, 119, 118, 117, 74, 7, 114, 6, 112, 3, 2, 109, 79, 4, 17, 1, 0, 28, 68, 97, 12, 11, 8, 46]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa15 sbufs15 hBases15 hM15 sa16 sbufs16 hBases16 m16 hM16; [polyVec128Fn_lt, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm1, fm2, fm3, h1A, h1AC, h1S, h2A, h2AC, h2S]
  step_br_clean 16 [144, 143, 142, 141, 140, 139, 138, 137, 24, 53, 13, 134, 133, 132, 131, 130, 129, 128, 5, 125, 16, 123, 30, 94, 67, 120, 14, 2, 19, 0, 1, 93, 4, 10, 68, 3, 6, 15, 7]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa16 sbufs16 hBases16 hM16 sa17 sbufs17 hBases17 m17 hM17; [polyVec128Fn_lt, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm1, fm2, fm3, fm4, fm5, fm6, fm7, h1A, h1AC, h1S, h2A, h2AC, h2S, h3A, h3AC, h3S]
  step_br_clean 17 [152, 151, 150, 149, 148, 147, 146, 145, 48, 8, 11, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 16, 128, 127, 22, 51, 124, 123, 122, 14, 120, 7, 4, 0, 15, 19, 10, 13, 1]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa17 sbufs17 hBases17 hM17 sa18 sbufs18 hBases18 m18 hM18; [polyVec128Fn_lt, const128_eq_dup_00ca, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm2, fm3, fm4, fm5, fm6, fm7, h2A, h2AC, h2S, h3A, h3AC, h3S, h4A, h4AC, h4S]
  step_br_clean 18 [146, 22, 144, 143, 142, 141, 140, 139, 138, 105, 30, 135, 134, 133, 132, 131, 130, 129, 17, 32, 127, 25, 125, 124, 27, 69, 121, 120, 33, 117, 18, 3, 0, 24, 10, 13, 54, 20, 16, 19]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa18 sbufs18 hBases18 hM18 sa19 sbufs19 hBases19 m19 hM19; [const128_eq_dup_00ca, const128_eq_dup_ff55, const128_eq_dup_00b6, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm3, fm4, fm5, fm6, fm7, fm8, fm9, fm10, fm11, h2A, h2AC, h2S, h3A, h3AC, h3S, h4A, h4AC, h4S]
  step_br_clean 19 [131, 129, 128, 127, 126, 125, 124, 123, 122, 20, 120, 119, 118, 117, 116, 115, 114, 13, 23, 111, 44, 109, 43, 22, 34, 105, 104, 17, 6, 1, 21, 0, 10, 50, 30, 16, 7]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa19 sbufs19 hBases19 hM19 sa20 sbufs20 hBases20 m20 hM20; [const128_eq_dup_00ca, const128_eq_dup_ff55, const128_eq_dup_00b6, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm5, fm6, fm7, fm8, fm9, fm10, fm11, fm12, fm13, h2A, h2AC, h2S, h3A, h3AC, h3S, h4A, h4AC, h4S, h5A, h5AC, h5S]
  step_br_clean 20 [143, 0, 142, 141, 140, 139, 138, 137, 136, 135, 36, 133, 132, 131, 130, 129, 128, 127, 13, 2, 124, 123, 122, 121, 37, 50, 118, 27, 3, 22, 12, 8, 5, 53, 110, 11, 4]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa20 sbufs20 hBases20 hM20 sa21 sbufs21 hBases21 m21 hM21; [const128_eq_dup_00ca, const128_eq_dup_ff55, const128_eq_dup_00b6, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm7, fm8, fm9, fm10, fm11, fm12, fm13, fm14, fm15, h3A, h3AC, h3S, h4A, h4AC, h4S, h5A, h5AC, h5S]
  step_br_clean 21 [132, 3, 130, 129, 128, 127, 126, 125, 124, 70, 0, 121, 120, 119, 118, 117, 116, 115, 1, 112, 111, 110, 109, 108, 9, 106, 16, 8, 2, 15, 98, 7, 6, 5]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa21 sbufs21 hBases21 hM21 sa22 sbufs22 hBases22 m22 hM22; [const128_eq_dup_00b6, const128_eq_dup_ff33, const128_eq_dup_ff7e, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm7, fm11, fm12, fm13, fm14, fm15, fm16, fm17, fm18, fm19, h3A, h3AC, h3S, h4A, h4AC, h4S, h5A, h5AC, h5S]
  step_br_clean 22 [141, 25, 139, 138, 137, 136, 135, 134, 64, 74, 130, 129, 128, 127, 126, 125, 124, 20, 122, 120, 44, 6, 116, 0, 7, 19, 18, 107, 15, 29, 1]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa22 sbufs22 hBases22 hM22 sa23 sbufs23 hBases23 m23 hM23; [const128_eq_dup_ff33, const128_eq_dup_ff7e, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm13, fm14, fm15, fm16, fm17, fm18, fm19, fm20, fm21, fm22, fm23, h3A, h3AC, h3S, h4A, h4AC, h4S, h5A, h5AC, h5S]
  step_br_clean 23 [138, 13, 136, 135, 134, 133, 132, 131, 70, 1, 33, 128, 127, 126, 125, 124, 123, 122, 11, 23, 120, 43, 119, 0, 116, 4, 5, 20, 2, 15, 111, 8, 3]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa23 sbufs23 hBases23 hM23 sa24 sbufs24 hBases24 m24 hM24; [const128_eq_dup_ff7e, const128_eq_dup_ff33, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm14, fm15, fm16, fm17, fm18, fm19, fm20, fm21, fm22, fm23, fm24, fm25, h4A, h4AC, h4S, h5A, h5AC, h5S]
  step_br_clean 24 [152, 19, 150, 149, 148, 147, 146, 145, 73, 42, 11, 141, 140, 139, 138, 137, 136, 135, 1, 132, 130, 0, 30, 128, 7, 34, 8, 22, 122, 4, 21, 25]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa24 sbufs24 hBases24 hM24 sa25 sbufs25 hBases25 m25 hM25; [const128_eq_dup_ff7e, const128_eq_dup_ff33, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm15, fm20, fm21, fm22, fm23, fm24, fm25, fm26, fm27, fm28, fm29, h4A, h4AC, h4S, h5A, h5AC, h5S]
  step_br_clean 25 [118, 56, 116, 115, 114, 113, 112, 111, 107, 106, 105, 104, 103, 102, 101, 99, 98, 16, 95]; symMapNone allocaMap0 bases hSymOk hAllocaOk sa25 sbufs25 hBases25 hM25 sa26 sbufs26 hBases26 m26 hM26; [const128_eq_dup_ff33, simdMul8h_dup_poly, simdSqdmulh8h_dup_poly, simdSqdmulh8h_q_mul, fm26, fm27, fm28, fm29, fm30, fm31, h4A, h4AC, h4S, h5A, h5AC, h5S]
  rw [show sa26.map (SymVal.eval bases) = b26EntryArgs (ab 0) zetasPtr polyBase i 0 v9' v10' v11' v12' by
    dsimp only [sa26, b26EntryArgs, List.map, SymVal.eval, bases, Nat.mul_zero, Nat.add_zero]; simp only [ProofLib.V4.evalBinOp, BitVec.zero_or, BitVec.or_zero]; rfl]
  rcases symBufsMatch_cons_elim hM26 with ⟨c0, m26_1, rfl, hC0, hM26_1⟩
  rcases symBufsMatch_cons_elim hM26_1 with ⟨c1, m26_2, rfl, hC1, hM26_2⟩; have hNil := symBufsMatch_nil_elim hM26_2; subst hNil
  have hC1Flush : SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s5), cache16 := [], cache8 := [] } c1 :=
    symBuf_flush_chunk16 hC1 fun k hk => by
      have hk32 : k < 32 := by omega
      interval_cases k <;> rfl
  refine hNext _ _
    (fun p hp => by simp only [stage2ConstCache16, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun p hp hLt => by
      rcases List.mem_cons.mp hp with rfl | hp
      · change 2352 < 2352 at hLt; omega
      · rcases List.mem_cons.mp hp with rfl | hp
        · change 2368 < 2352 at hLt; omega
        · exact hp)
    (fun k hk => by
      by_cases hMem : (stage2ConstCache16.any fun p => Nat.beq p.1 (16 * k)) = true
      · rcases List.any_eq_true.mp hMem with ⟨p, hpMem, hpEq⟩; exact Or.inr ⟨p.2, Nat.eq_of_beq_eq_true hpEq ▸ hpMem⟩
      · refine Or.inl (lookupNat_none_of_forall_ne fun p hp => ?_)
        rcases List.mem_cons.mp hp with rfl | hp; · intro h; change 2352 = 16 * k at h; omega
        rcases List.mem_cons.mp hp with rfl | hp; · intro h; change 2368 = 16 * k at h; omega
        exact fun hEq => hMem (List.any_eq_true.mpr ⟨p, hp, by rw [hEq]; exact Nat.beq_refl _⟩))
    (symBufsMatch_cons hC0 (symBufsMatch_cons hC1Flush symBufsMatch_nil))

/-! ### Section 4D: Tier-1 `BufReaches` Symbolic-Offset Helpers + Stage 2 Tail (`b26..b31 -> b32`) & `stage2_ok` -/

private theorem symBuf_read_chunk16 {base addr : BitVec 64} {len k : Nat} {dq : Dfrac} {fn : Nat → BitVec 128} {c : BufCell}
    (hC : SymBuf.Matches { base := base, len := len, dq := dq, constBytes := none, chunk16 := some fn, cache16 := [], cache8 := [] } c)
    (hAddr : addr = base + BitVec.ofNat 64 (16 * k)) (hk : 16 * k + 16 ≤ len) :
    c.read addr .w128 = some (.v128 (fn k)) := by
  rcases hC with ⟨bs, rfl, hLen, hBound, _, _, _, hChunk⟩; dsimp only at hLen hBound hChunk
  rw [bufCell_read_of_addr_eq hAddr (BufCell.read_init_at base dq bs (16 * k) .w128 (by omega) (by dsimp [MemW.bytes]; omega))]
  dsimp [MemW.bytes]; rw [hChunk fn k rfl rfl hk]; exact congrArg some (val_decodeLE_leBytes128 (fn k))

private theorem updateBytes_eq_writeSlice (bs patch : List (BitVec 8)) (off : Nat) :
    updateBytes bs off patch = writeSlice bs off patch := rfl

private theorem symBuf_write_chunk16 {base addr : BitVec 64} {len k : Nat} {fn : Nat → BitVec 128} {v : BitVec 128} {c : BufCell}
    (hC : SymBuf.Matches { base := base, len := len, dq := .full, constBytes := none, chunk16 := some fn, cache16 := [], cache8 := [] } c)
    (hAddr : addr = base + BitVec.ofNat 64 (16 * k)) (hk : 16 * k + 16 ≤ len) :
    ∃ c', c.write addr .w128 (.v128 v) = some [c'] ∧
      SymBuf.Matches { base := base, len := len, dq := .full, constBytes := none, chunk16 := some (fun j => if j = k then v else fn j), cache16 := [], cache8 := [] } c' := by
  rcases hC with ⟨bs, rfl, hLen, hBound, _, _, _, hChunk⟩; dsimp only at hLen hBound hChunk
  refine ⟨_, bufCell_write_of_addr_eq hAddr (BufCell.write_init_at base bs (16 * k) .w128 (.v128 v) (by omega) (by dsimp [MemW.bytes]; omega)),
    _, rfl, by dsimp only; rw [updateBytes_eq_writeSlice, writeSlice_length]; exact hLen; simp only [Val.encodeLE, leBytes128_len_eq]; omega,
    hBound, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun f j hf _ hj => by
      dsimp only at hf hj; cases hf; rw [updateBytes_eq_writeSlice]
      have hE : (Val.encodeLE .w128 (.v128 v)).length = 16 := leBytes128_len_eq v
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; simpa only [hE] using writeSlice_slice_eq (bs := bs) (off := 16 * j) (val := Val.encodeLE .w128 (.v128 v)) (by omega)
      · simp only [hjk, ↓reduceIte]; have hOld := hChunk fn j rfl rfl hj
        by_cases hLt : j < k
        · rw [writeSlice_slice_disjoint_left (by omega) (by omega)]; exact hOld
        · rw [writeSlice_slice_disjoint_right (by omega) (by omega)]; exact hOld⟩

private theorem symBuf_chunk16_congr {base : BitVec 64} {len : Nat} {dq : Dfrac} {fn1 fn2 : Nat → BitVec 128} {c : BufCell}
    (hC : SymBuf.Matches { base := base, len := len, dq := dq, constBytes := none, chunk16 := some fn1, cache16 := [], cache8 := [] } c)
    (hEq : ∀ k, 16 * k + 16 ≤ len → fn1 k = fn2 k) :
    SymBuf.Matches { base := base, len := len, dq := dq, constBytes := none, chunk16 := some fn2, cache16 := [], cache8 := [] } c := by
  rcases hC with ⟨bs, rfl, hLen, hBound, _, _, _, hChunk⟩; dsimp only at hLen hBound hChunk
  exact ⟨bs, rfl, hLen, hBound, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
    fun f k hf _ hk => by dsimp only at hf hk; cases hf; rw [← hEq k hk]; exact hChunk fn1 k rfl rfl hk⟩

private theorem symBuf_attach_cache8_2288 {base : BitVec 64} {loChunk : Nat → BitVec 128} {cache16 : List (Nat × BitVec 128)} {c : BufCell}
    (hC : SymBuf.Matches { base := base, len := 2384, dq := .full, constBytes := none, chunk16 := some loChunk, cache16 := cache16, cache8 := [] } c)
    (hNo2288 : lookupNat cache16 2288 = none) (hLo143 : (AsmCore.leBytes128 (loChunk 143)).take 8 = AsmCore.leBytes64 0x0000000400060008#64) :
    SymBuf.Matches { base := base, len := 2384, dq := .full, constBytes := none, chunk16 := some loChunk, cache16 := cache16, cache8 := [(2288, 0x0000000400060008#64)] } c := by
  rcases hC with ⟨bs, rfl, hLen, hBound, _, hC16, _, hChunk⟩; dsimp only at hLen hBound hC16 hChunk
  refine ⟨bs, rfl, hLen, hBound, (fun _ h => by cases h), hC16, fun off v hLk => ?_, hChunk⟩
  dsimp only [lookupNat] at hLk; by_cases h0 : Nat.beq 2288 off = true
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hLk
    have hoff : off = 2288 := (Nat.eq_of_beq_eq_true h0).symm; subst hoff; subst hLk
    refine ⟨by omega, by dsimp only; omega, ?_⟩
    rw [show (bs.drop 2288).take 8 = ((bs.drop (16 * 143)).take 16).take 8 by rw [List.take_take]; rfl, hChunk loChunk 143 rfl hNo2288 (by omega)]; exact hLo143
  · simp [h0] at hLk

private theorem word32OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0 = AsmCore.word32OfBytesLE bs off := by
  simp only [AsmCore.word32OfBytesLE, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    show (0 : Nat) < 4 by omega, show (1 : Nat) < 4 by omega, show (2 : Nat) < 4 by omega, show (3 : Nat) < 4 by omega, ↓reduceIte, Nat.add_zero]

private theorem word64OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = AsmCore.word64OfBytesLE bs off := by
  simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    show (0 : Nat) < 8 by omega, show (1 : Nat) < 8 by omega, show (2 : Nat) < 8 by omega, show (3 : Nat) < 8 by omega,
    show (4 : Nat) < 8 by omega, show (5 : Nat) < 8 by omega, show (6 : Nat) < 8 by omega, show (7 : Nat) < 8 by omega, ↓reduceIte, Nat.add_zero]

private theorem buf_step_ops_prefix {α : Type} {raw : BufRawSem} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {m : BufMem} {ops pre post : List Op} {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hSplit : ops = pre ++ post) (h : BufFuncMReaches m (evalPromotedOps symAddr ab tls (pre.map .orig ++ post.map .orig) env regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig) env regs k) Q raw := by rw [hSplit, List.map_append]; exact h

private theorem bufFuncMReaches_of_nil_bind {α β : Type} {raw : BufRawSem} {m0 m : BufMem} {prog : FuncM α} {f : α → FuncM β}
    {Q1 : α → BufMem → Prop} {Q2 : β → BufMem → Prop} (hm0 : m0 = []) (h1 : BufFuncMReaches m0 prog Q1 raw)
    (h2 : ∀ a, Q1 a [] → BufFuncMReaches m (f a) Q2 raw) : BufFuncMReaches m (prog.bind f) Q2 raw := by
  induction h1 with
  | ret hQ => subst hm0; exact h2 _ hQ
  | assert hC _ ih => exact BufFuncMReaches.assert hC (ih hm0 h2)
  | undef _ ih => exact BufFuncMReaches.undef fun v hv => ih v hv hm0 h2
  | isaRaw hTab _ ih => exact BufFuncMReaches.isaRaw hTab fun outs hRel hLen => ih outs hRel hLen hm0 h2
  | load_at hAt _ _ => subst hm0; cases hAt
  | load_uninit_at hAt _ _ _ _ => subst hm0; cases hAt
  | store_at hAt _ _ => subst hm0; cases hAt

private theorem buf_step_pure_ops_fast_senv {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {m : BufMem} {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hStep : stepMlKemOpsFast (fun _ => none) (fun _ => none) ops senv [] = some (senv', []))
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval (fun _ => 0#64))) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval (fun _ => 0#64))) regs k) Q arm64BufRawSem := by
  rw [evalPromotedOps_append_bind]
  have hPure : BufFuncMReaches [] (evalPromotedOps symAddr ab tls (ops.map .orig ++ []) (senv.map (SymVal.eval (fun _ => 0#64))) regs (fun e r => FuncM.ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval (fun _ => 0#64)), regs) ∧ m' = []) arm64BufRawSem :=
    bufFuncMReaches_of_stepMlKemOpsFast (bases := fun _ => 0#64) (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep symBufsMatch_nil fun m' hM' => BufFuncMReaches.ret ⟨rfl, symBufsMatch_nil_elim hM'⟩
  rw [List.append_nil] at hPure; exact bufFuncMReaches_of_nil_bind rfl hPure fun p ⟨hp, _⟩ => by cases hp; exact hCont

private theorem buf_step_pure_ops_fast {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {m : BufMem} {ops : List Op} {rest : List PromotedOp} {env : List Val} {senv' : List SymVal} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hStep : stepMlKemOpsFast (fun _ => none) (fun _ => none) ops (env.map SymVal.val) [] = some (senv', []))
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval (fun _ => 0#64))) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) env regs k) Q arm64BufRawSem := by
  rw [show env = (env.map SymVal.val).map (SymVal.eval (fun _ => 0#64)) by simp [List.map_map, Function.comp_def, SymVal.eval]]
  exact buf_step_pure_ops_fast_senv hStep hCont

private theorem symBuf_chunk16_step2 {base : BitVec 64} {len b : Nat} {dq : Dfrac} {fOld fNew : Nat → BitVec 128} {v0 v1 : BitVec 128} {c : BufCell}
    (hC : SymBuf.Matches { base := base, len := len, dq := dq, constBytes := none, chunk16 := some (fun k => if k = 2 * b + 1 then v1 else if k = 2 * b then v0 else if k < 2 * b then fNew k else fOld k), cache16 := [], cache8 := [] } c)
    (hv0 : v0 = fNew (2 * b)) (hv1 : v1 = fNew (2 * b + 1)) :
    SymBuf.Matches { base := base, len := len, dq := dq, constBytes := none, chunk16 := some (fun k => if k < 2 * (b + 1) then fNew k else fOld k), cache16 := [], cache8 := [] } c :=
  symBuf_chunk16_congr hC fun k _ => by
    by_cases h1 : k = 2 * b + 1
    · subst h1; simp [hv1, show 2 * b + 1 < 2 * (b + 1) by omega]
    · by_cases h0 : k = 2 * b
      · subst h0; simp [hv0, show 2 * b < 2 * (b + 1) by omega]
      · simp only [h1, h0, ↓reduceIte]; by_cases hlt : k < 2 * b <;> simp [hlt, show k < 2 * (b + 1) ↔ k < 2 * b by omega]

local macro "buf_pure_load_init " blk:num "," k:num "," mw:term "," aIdx:num "," bIdx:num "," hR:term "," seOut:ident "," initL:term : tactic =>
  `(tactic| (
    refine buf_step_ops_prefix (show (decapsBlk $blk).ops = (decapsBlk $blk).ops.take $k ++ (decapsBlk $blk).ops.drop $k from rfl) ?_
    eval_step_chunked hP_ $seOut sb_ : (fun _ => none) , (fun _ => none) , ((decapsBlk $blk).ops.take $k) , (($initL).map SymVal.val) , []
    refine buf_step_pure_ops_fast hP_ ?_; rw [show ((decapsBlk $blk).ops.drop $k).map PromotedOp.orig = .orig (.load $mw $aIdx) :: ((decapsBlk $blk).ops.drop ($k + 1)).map PromotedOp.orig from rfl]
    refine buf_step_load_at $bIdx (by rfl) rfl $hR ?_))

local macro "buf_pure_load " blk:num "," d:num "," n:num "," mw:term "," aIdx:num "," bIdx:num "," hR:term "," sIn:term "," seOut:ident : tactic =>
  `(tactic| (
    refine buf_step_ops_prefix (show (decapsBlk $blk).ops.drop $d = ((decapsBlk $blk).ops.drop $d).take $n ++ (decapsBlk $blk).ops.drop ($d + $n) from rfl) ?_
    eval_step_chunked hP_ $seOut sb_ : (fun _ => none) , (fun _ => none) , (((decapsBlk $blk).ops.drop $d).take $n) , $sIn , []
    refine buf_step_pure_ops_fast_senv hP_ ?_; rw [show ((decapsBlk $blk).ops.drop ($d + $n)).map PromotedOp.orig = .orig (.load $mw $aIdx) :: ((decapsBlk $blk).ops.drop ($d + $n + 1)).map PromotedOp.orig from rfl]
    refine buf_step_load_at $bIdx (by rfl) rfl $hR ?_))

local macro "buf_pure_step " blk:num "," d:num "," n:num "," sIn:term "," seOut:ident : tactic =>
  `(tactic| (
    refine buf_step_ops_prefix (show (decapsBlk $blk).ops.drop $d = ((decapsBlk $blk).ops.drop $d).take $n ++ (decapsBlk $blk).ops.drop ($d + $n) from rfl) ?_
    eval_step_chunked hP_ $seOut sb_ : (fun _ => none) , (fun _ => none) , (((decapsBlk $blk).ops.drop $d).take $n) , $sIn , []
    refine buf_step_pure_ops_fast_senv hP_ ?_))

local macro "buf_do_store " blk:num "," k:num "," mw:term "," aIdx:num "," vIdx:num "," bIdx:num "," hA:term "," hV:term "," hW:term : tactic =>
  `(tactic| (
    rw [show ((decapsBlk $blk).ops.drop $k).map PromotedOp.orig = .orig (.store $mw $aIdx $vIdx) :: ((decapsBlk $blk).ops.drop ($k + 1)).map PromotedOp.orig from rfl]
    refine buf_step_store_at $bIdx $hA $hV rfl $hW ?_; dsimp only [BufMem.replaceAt_singleton_succ, BufMem.replaceAt_singleton_zero]))

local macro "buf_pure_tail " blk:num "," d:num "," sIn:term "," seOut:ident : tactic =>
  `(tactic| (
    rw [show ((decapsBlk $blk).ops.drop $d).map PromotedOp.orig = ((decapsBlk $blk).ops.drop $d).map PromotedOp.orig ++ [] from (List.append_nil _).symm]
    eval_step_chunked hP_ $seOut sb_ : (fun _ => none) , (fun _ => none) , ((decapsBlk $blk).ops.drop $d) , $sIn , []
    refine buf_step_pure_ops_fast_senv hP_ ?_))

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a :=
  ext_lane16 fun i => by simp only [lane16_simdAdd8h, BitVec.add_comm]

private theorem b26_hw_layer4_eq (vLo vHi : BitVec 128) (b : Nat) (hb : b < 16) :
    let z32 := AsmCore.word32OfBytesLE zetasAtom.bytes (64 + 4 * b)
    let a := simdZip1_2d vLo vHi
    let bv := simdZip2_2d vLo vHi
    let zVec := simdTbl16b (z32.zeroExtend 128) (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bv zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bv (dup8x16 62209#16)) zVec) (dup8x16 3329#16)) 1)
    let a' := simdAdd8h t a
    let b' := simdSub8h a t
    ProofLib.V4.bvInsertBits 64 64 (a' ||| a') b' = (nttLayer4VecPair vLo vHi (32 + 2 * b)).1 ∧
    simdZip2_2d a' b' = (nttLayer4VecPair vLo vHi (32 + 2 * b)).2 := by
  intro z32 a bv zVec t a' b'
  have hzTbl : zVec = pack8x16 (fun i => if i.val < 4 then zetaTableAt (32 + 2 * b) else zetaTableAt (32 + 2 * b + 1)) := by
    dsimp only [zVec, z32]; rw [← word32OfBytesLE_readSlice zetasAtom.bytes (64 + 4 * b)]
    exact hwStage6_tbl_eq b hb
  have ht : t = simdMontMul8h bv zVec := hwMontMulRuntime_eq bv zVec _ _ rfl rfl
  have ha' : a' = simdAdd8h a (simdMontMul8h bv zVec) := by dsimp only [a']; rw [ht, simdAdd8h_comm]
  have hb' : b' = simdSub8h a (simdMontMul8h bv zVec) := by dsimp only [b']; rw [ht]
  have haEq : a = pack2x64 (fun c => if c.val = 0 then lane64 vLo 0 else lane64 vHi 0) := rfl
  have hbvEq : bv = pack2x64 (fun c => if c.val = 0 then lane64 vLo 1 else lane64 vHi 1) := rfl
  dsimp only [nttLayer4VecPair]
  rw [← haEq, ← hbvEq, ← hzTbl, ← ha', ← hb']
  exact ⟨by
    rw [BitVec.or_self]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hMask : ∀ n < 128, ((BitVec.ofNat 128 (2 ^ 64 - 1) <<< 64)).getLsbD n = decide (64 ≤ n) := by
      intro n hn
      have hC : (BitVec.ofNat 128 (2 ^ 64 - 1) <<< 64) = 0xffffffffffffffff0000000000000000#128 := by decide
      rw [hC, BitVec.getLsbD_ofNat]
      simp only [hn, decide_true, Bool.true_and]
      exact (by decide : ∀ j : Fin 128, (0xffffffffffffffff0000000000000000 : Nat).testBit j.val = decide (64 ≤ j.val)) ⟨n, hn⟩
    dsimp only [ProofLib.V4.bvInsertBits, pack2x64, lane64]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_append, hMask k hk, hk, decide_true, Bool.true_and]
    by_cases h64 : k < 64
    · simp [h64, show ¬ (64 ≤ k) by omega]
    · have hk64 : k - 64 < 64 := by omega
      simp [h64, show 64 ≤ k by omega, hk64], rfl⟩

private theorem b28_hw_layer2_eq (vLo vHi : BitVec 128) (b : Nat) (hb : b < 16) :
    let z64 := AsmCore.word64OfBytesLE zetasAtom.bytes (128 + 8 * b)
    let a := simdTrn1_4s vLo vHi
    let bv := simdTrn2_4s vLo vHi
    let zVec := simdTbl16b (z64.zeroExtend 128) (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bv zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bv (dup8x16 62209#16)) zVec) (dup8x16 3329#16)) 1)
    let a' := simdAdd8h t a
    let b' := simdSub8h a t
    simdTrn1_4s a' b' =
      (nttLayer2VecPair vLo vHi (64 + 4 * b)).1 ∧
    simdTrn2_4s a' b' =
      (nttLayer2VecPair vLo vHi (64 + 4 * b)).2 := by
  intro z64 a bv zVec t a' b'
  have hzTbl : zVec = pack8x16 (fun i =>
      if i.val / 2 = 0 then zetaTableAt (64 + 4 * b) else if i.val / 2 = 1 then zetaTableAt (64 + 4 * b + 2)
      else if i.val / 2 = 2 then zetaTableAt (64 + 4 * b + 1) else zetaTableAt (64 + 4 * b + 3)) := by
    dsimp only [zVec, z64]; rw [← word64OfBytesLE_readSlice zetasAtom.bytes (128 + 8 * b)]
    exact hwStage7_tbl_eq b hb
  have ht : t = simdMontMul8h bv zVec := hwMontMulRuntime_eq bv zVec _ _ rfl rfl
  have ha' : a' = simdAdd8h a (simdMontMul8h bv zVec) := by dsimp only [a']; rw [ht, simdAdd8h_comm]
  have hb' : b' = simdSub8h a (simdMontMul8h bv zVec) := by dsimp only [b']; rw [ht]
  dsimp only [nttLayer2VecPair]
  rw [← hzTbl, ← ha', ← hb']; exact ⟨rfl, rfl⟩

private def b27EntryArgs (ab0 zetasPtr polyBase : BitVec 64) (i : Nat) (v9' v10' v11' v12' : BitVec 128) : List Val :=
  [ .int .w64 62209#64, .int .w64 zetasPtr, .int .w64 (polyBase + 16#64), .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64), .v128 (dup8x16 62209#16), .int .w64 20159#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 (ab0 + 5808#64),
    .v128 v9', .v128 v10', .v128 v11', .v128 v12', .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 polyBase, .v128 (dup8x16 3329#16) ]

private def b28EntryArgs (ab0 zetasPtr polyBase : BitVec 64) (i b : Nat) (v9' v10' v11' v12' : BitVec 128) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (8 * b)), .int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * b)),
    .int .w64 62209#64, .int .w64 zetasPtr, .int .w64 (polyBase + 16#64), .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64), .v128 (dup8x16 62209#16), .int .w64 20159#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 (ab0 + 5808#64),
    .v128 v9', .v128 v10', .v128 v11', .v128 v12', .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 polyBase,
    .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0), .v128 (dup8x16 3329#16) ]

private def b29EntryArgs (ab0 zetasPtr polyBase : BitVec 64) (i : Nat) (v9' v10' v11' v12' : BitVec 128) : List Val :=
  [ .int .w64 62209#64, .int .w64 zetasPtr, .int .w64 (polyBase + 16#64), .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64), .int .w64 20159#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 (ab0 + 5808#64),
    .v128 v9', .v128 v10', .v128 v11', .v128 v12', .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 polyBase ]

set_option maxRecDepth 2048 in
private theorem zetasAtom_bytes_len : zetasAtom.bytes.length = 256 := rfl

private theorem envGet_of_extract1 {bases : Nat → BitVec 64} {se : List SymVal} {idx : Nat} {sv : SymVal}
    (h : List.map (symEnvGet se) [idx] = [sv]) : envGet (se.map (SymVal.eval bases)) idx = sv.eval bases := by
  have h2 := congrArg List.head? ((envGetList_map_symVal (bases := bases) se [idx]).trans (congrArg (List.map (SymVal.eval bases)) h))
  dsimp only [envGetList, List.map, List.head?] at h2; exact Option.some.inj h2

private theorem b26_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {zetasPtr polyBase : BitVec 64} {dqZ : Dfrac} {i b : Nat}
    {s5 s6 : Array (BitVec 16)} {v9' v10' v11' v12' : BitVec 128} {c0 c1 : BufCell}
    (hb : b < 16) (hs5Sz : s5.size = 256) (hs6Eq : s6 = (neonNttStage16 4 32 s5).1)
    (hC1 : SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (fun k => if k < 2 * b then polyVec128Fn s6 k else polyVec128Fn s5 k), cache16 := [], cache8 := [] } c1)
    (hNext : ∀ c1', SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (fun k => if k < 2 * (b + 1) then polyVec128Fn s6 k else polyVec128Fn s5 k), cache16 := [], cache8 := [] } c1' →
      if b + 1 < 16 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 26
          (b26EntryArgs (ab 0) zetasPtr polyBase i (b + 1) v9' v10' v11' v12') [] [c0, c1', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 27
          (b27EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12') [] [c0, c1', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 26
      (b26EntryArgs (ab 0) zetasPtr polyBase i b v9' v10' v11' v12') [] [c0, c1, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  have hZetaLen : zetasAtom.bytes.length = 256 := zetasAtom_bytes_len
  have hAddr0 : (polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 18446744073709551600#64 = polyBase + BitVec.ofNat 64 (16 * (2 * b)) := by
    rw [BitVec.add_assoc, show 16 + 32 * b = 16 * (2 * b) + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc,
      show (BitVec.ofNat 64 16 + 18446744073709551600#64) = 0#64 by decide, BitVec.add_zero]
  have hAddr1 : (polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 18446744073709551600#64 + 16#64 = polyBase + BitVec.ofNat 64 (16 * (2 * b + 1)) := by
    rw [hAddr0, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (polyBase + BitVec.ofNat 64 ·) (by omega)
  have hAddrZ : (zetasPtr + BitVec.ofNat 64 (4 * b)) + 64#64 = zetasPtr + BitVec.ofNat 64 (64 + 4 * b) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (zetasPtr + BitVec.ofNat 64 ·) (by omega)
  have hRead0 : c1.read ((polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 18446744073709551600#64) .w128 = some (.v128 (PolyVec128 s5 ⟨2 * b, by omega⟩)) := by
    simpa [polyVec128Fn, show ¬ (2 * b < 2 * b) by omega, show 2 * b < 32 by omega] using symBuf_read_chunk16 hC1 hAddr0 (by omega)
  have hRead1 : c1.read ((polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 18446744073709551600#64 + 16#64) .w128 = some (.v128 (PolyVec128 s5 ⟨2 * b + 1, by omega⟩)) := by
    simpa [polyVec128Fn, show ¬ (2 * b + 1 < 2 * b) by omega, show 2 * b + 1 < 32 by omega] using symBuf_read_chunk16 hC1 hAddr1 (by omega)
  have hReadZ := bufCell_read_of_addr_eq hAddrZ (BufCell.read_init_w32 zetasPtr dqZ zetasAtom.bytes (64 + 4 * b) (by omega) (by omega))
  have hNextB : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hNextPtr : (polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 32#64 = polyBase + BitVec.ofNat 64 (16 + 32 * (b + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (polyBase + BitVec.ofNat 64 ·) (by omega)
  generalize hvLo : PolyVec128 s5 ⟨2 * b, by omega⟩ = vLo at hRead0
  generalize hvHi : PolyVec128 s5 ⟨2 * b + 1, by omega⟩ = vHi at hRead1
  generalize hz32 : AsmCore.word32OfBytesLE zetasAtom.bytes (64 + 4 * b) = z32 at hReadZ
  have hHw :
      let a := simdZip1_2d vLo vHi; let bv := simdZip2_2d vLo vHi
      let zVec := simdTbl16b (z32.zeroExtend 128) (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
      let t := simdSub8h (simdSshr8h (simdSqdmulh8h bv zVec) 1)
        (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bv (dup8x16 62209#16)) zVec) (dup8x16 3329#16)) 1)
      let a' := simdAdd8h t a; let b' := simdSub8h a t
      ProofLib.V4.bvInsertBits 64 64 (a' ||| a') b' = PolyVec128 s6 ⟨2 * b, by omega⟩ ∧
      simdZip2_2d a' b' = PolyVec128 s6 ⟨2 * b + 1, by omega⟩ := by
    have h1 := b26_hw_layer4_eq vLo vHi b hb
    have h2 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.nttStage4_vec_pair hs5Sz hs6Eq b hb
    dsimp only; rw [← hz32]
    exact ⟨h1.1.trans (by rw [← hvLo, ← hvHi]; exact h2.1), h1.2.trans (by rw [← hvLo, ← hvHi]; exact h2.2)⟩
  generalize hc3d0 : AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 = c3d0 at hHw
  generalize ho0 : PolyVec128 s6 ⟨2 * b, by omega⟩ = out0 at hHw
  generalize ho1 : PolyVec128 s6 ⟨2 * b + 1, by omega⟩ = out1 at hHw
  refine BufReaches.step_blk_eq (decaps768_blk_eq 26 rfl) rfl ?_
  dsimp only [b26EntryArgs, List.reverse, List.reverseAux]; rw [hc3d0]
  let b26InitRev : List Val :=
    [ .v128 (dup8x16 3329#16), .v128 c3d0, .int .w64 polyBase, .int .w64 (BitVec.ofNat 64 (i + 1)),
      .v128 v12', .v128 v11', .v128 v10', .v128 v9', .int .w64 (ab 0 + 5808#64),
      .int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 20159#64, .int .w64 (ab 0 + 25856#64),
      .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 21096#64), .int .w64 (polyBase + 16#64),
      .int .w64 zetasPtr, .int .w64 62209#64, .int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * b)), .int .w64 (BitVec.ofNat 64 (4 * b)) ]
  buf_pure_load_init 26, 2, .w128, 0, 1, hRead0, se0, b26InitRev
  buf_pure_load 26, 3, 2, .w128, 0, 1, hRead1, (SymVal.val (.v128 vLo) :: se0), se1
  buf_pure_load 26, 6, 4, .w32, 0, 2, hReadZ, (SymVal.val (.v128 vHi) :: se1), se2
  buf_pure_step 26, 11, 27, (SymVal.val (.int .w32 z32) :: se2), se3
  extract_senv_let hOut0S out0S : se3 , [3]
  have hOut0 : envGet (se3.map (SymVal.eval (fun _ => 0#64))) 3 = .v128 out0 := by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hOut0S)]
    dsimp only [SymVal.eval, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, Val.as128]; exact congrArg Val.v128 hHw.1
  rcases symBuf_write_chunk16 hC1 hAddr0 (by omega) (v := out0) with ⟨c1a, hWr0, hC1a⟩
  buf_do_store 26, 38, .w128, 0, 3, 1, (by rfl), hOut0, hWr0
  buf_pure_step 26, 39, 2, se3, se4
  extract_senv_let hOut1S out1S : se4 , [4]
  have hOut1' : envGet (se4.map (SymVal.eval (fun _ => 0#64))) 4 = .v128 out1 := by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hOut1S)]; dsimp only [SymVal.eval]; exact congrArg Val.v128 hHw.2
  rcases symBuf_write_chunk16 hC1a hAddr1 (by omega) (v := out1) with ⟨c1b, hWr1, hC1b⟩
  buf_do_store 26, 41, .w128, 0, 4, 1, (by rfl), hOut1', hWr1
  buf_pure_tail 26, 42, se4, se5
  extract_senv_let hT26Args t26Args : se5 , [29, 1, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43]
  extract_senv_let hE26Args e26Args : se5 , [59, 58, 57, 56, 55, 54, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 43]
  extract_senv_let hC26Arg c26Arg : se5 , [0]
  dsimp only [evalPromotedOps]
  rw [show (decapsBlk 26).term = .condBr 0 26 [29, 1, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43]
    27 [59, 58, 57, 56, 55, 54, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 43] from rfl]
  dsimp only [evalPromotedTerm]
  have hC1Final := symBuf_chunk16_step2 hC1b (by simp [polyVec128Fn, show 2 * b < 32 by omega, ho0]) (by simp [polyVec128Fn, show 2 * b + 1 < 32 by omega, ho1])
  rw [show (envGet (se5.map (SymVal.eval (fun _ => 0#64))) 0).asBool = decide (b + 1 < 16) by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hC26Arg)]; dsimp only [SymVal.eval, Val.asBool]
    exact cond_mul_lt16 (step := 4) (by decide) (by decide) hb]
  have hCont := hNext c1b hC1Final
  by_cases hLt : b + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte] at hCont ⊢
    refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hT26Args]
    have hArgs26 : t26Args.map (SymVal.eval (fun _ => 0#64)) = b26EntryArgs (ab 0) zetasPtr polyBase i (b + 1) v9' v10' v11' v12' := by
      dsimp only [t26Args, b26EntryArgs, List.map, SymVal.eval]; simp only [ProofLib.V4.evalBinOp, hNextB, hNextPtr, hc3d0]
    rw [hArgs26]; exact hCont
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
    refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hE26Args]
    have hArgs27 : e26Args.map (SymVal.eval (fun _ => 0#64)) = b27EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12' := rfl
    rw [hArgs27]; exact hCont

private theorem b26_loop_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {zetasPtr polyBase : BitVec 64} {dqZ : Dfrac} {i : Nat}
    {s5 s6 : Array (BitVec 16)} {v9' v10' v11' v12' : BitVec 128} {c0 c1 : BufCell}
    (hs5Sz : s5.size = 256) (hs6Eq : s6 = (neonNttStage16 4 32 s5).1)
    (hC1 : SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s5), cache16 := [], cache8 := [] } c1)
    (hNext : ∀ c1', SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s6), cache16 := [], cache8 := [] } c1' →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 27
        (b27EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12') [] [c0, c1', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 26
      (b26EntryArgs (ab 0) zetasPtr polyBase i 0 v9' v10' v11' v12') [] [c0, c1, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  suffices hGen : ∀ rem b c1_, b + rem = 16 → rem > 0 →
      SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (fun k => if k < 2 * b then polyVec128Fn s6 k else polyVec128Fn s5 k), cache16 := [], cache8 := [] } c1_ →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 26
        (b26EntryArgs (ab 0) zetasPtr polyBase i b v9' v10' v11' v12') [] [c0, c1_, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem from
    hGen 16 0 c1 rfl (by omega) (symBuf_chunk16_congr hC1 (fun _ _ => by simp))
  intro rem; induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ rem' ih =>
    intro b c1_ hSum _ hC1_
    refine b26_iter_buf (by omega) hs5Sz hs6Eq hC1_ fun c1' hC1' => ?_
    by_cases hLt : b + 1 < 16
    · simp only [hLt, ↓reduceIte]; exact ih (b + 1) c1' (by omega) (by omega) hC1'
    · simp only [hLt, ↓reduceIte]; exact hNext c1' (symBuf_chunk16_congr hC1' fun k hk => by simp [show k < 2 * (b + 1) by omega])

private theorem b28_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {zetasPtr polyBase : BitVec 64} {dqZ : Dfrac} {i b : Nat}
    {s6 s7 : Array (BitVec 16)} {v9' v10' v11' v12' : BitVec 128} {c0 c1 : BufCell}
    (hb : b < 16) (hs6Sz : s6.size = 256) (hs7Eq : s7 = (neonNttStage16 2 64 s6).1)
    (hC1 : SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (fun k => if k < 2 * b then polyVec128Fn s7 k else polyVec128Fn s6 k), cache16 := [], cache8 := [] } c1)
    (hNext : ∀ c1', SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (fun k => if k < 2 * (b + 1) then polyVec128Fn s7 k else polyVec128Fn s6 k), cache16 := [], cache8 := [] } c1' →
      if b + 1 < 16 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 28
          (b28EntryArgs (ab 0) zetasPtr polyBase i (b + 1) v9' v10' v11' v12') [] [c0, c1', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 29
          (b29EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12') [] [c0, c1', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 28
      (b28EntryArgs (ab 0) zetasPtr polyBase i b v9' v10' v11' v12') [] [c0, c1, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  have hZetaLen : zetasAtom.bytes.length = 256 := zetasAtom_bytes_len
  have hAddr0 : (polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 18446744073709551600#64 = polyBase + BitVec.ofNat 64 (16 * (2 * b)) := by
    rw [BitVec.add_assoc, show 16 + 32 * b = 16 * (2 * b) + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc,
      show (BitVec.ofNat 64 16 + 18446744073709551600#64) = 0#64 by decide, BitVec.add_zero]
  have hAddr1 : (polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 18446744073709551600#64 + 16#64 = polyBase + BitVec.ofNat 64 (16 * (2 * b + 1)) := by
    rw [hAddr0, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (polyBase + BitVec.ofNat 64 ·) (by omega)
  have hAddrZ : (zetasPtr + BitVec.ofNat 64 (8 * b)) + 128#64 = zetasPtr + BitVec.ofNat 64 (128 + 8 * b) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (zetasPtr + BitVec.ofNat 64 ·) (by omega)
  have hRead0 : c1.read ((polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 18446744073709551600#64) .w128 = some (.v128 (PolyVec128 s6 ⟨2 * b, by omega⟩)) := by
    simpa [polyVec128Fn, show ¬ (2 * b < 2 * b) by omega, show 2 * b < 32 by omega] using symBuf_read_chunk16 hC1 hAddr0 (by omega)
  have hRead1 : c1.read ((polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 18446744073709551600#64 + 16#64) .w128 = some (.v128 (PolyVec128 s6 ⟨2 * b + 1, by omega⟩)) := by
    simpa [polyVec128Fn, show ¬ (2 * b + 1 < 2 * b) by omega, show 2 * b + 1 < 32 by omega] using symBuf_read_chunk16 hC1 hAddr1 (by omega)
  have hReadZ := bufCell_read_of_addr_eq hAddrZ (BufCell.read_init_w64 zetasPtr dqZ zetasAtom.bytes (128 + 8 * b) (by omega) (by omega))
  have hNextB : BitVec.ofNat 64 (8 * b) + 8#64 = BitVec.ofNat 64 (8 * (b + 1)) := by rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hNextPtr : (polyBase + BitVec.ofNat 64 (16 + 32 * b)) + 32#64 = polyBase + BitVec.ofNat 64 (16 + 32 * (b + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (polyBase + BitVec.ofNat 64 ·) (by omega)
  generalize hvLo : PolyVec128 s6 ⟨2 * b, by omega⟩ = vLo at hRead0
  generalize hvHi : PolyVec128 s6 ⟨2 * b + 1, by omega⟩ = vHi at hRead1
  generalize hz64 : AsmCore.word64OfBytesLE zetasAtom.bytes (128 + 8 * b) = z64 at hReadZ
  have hHw :
      let a := simdTrn1_4s vLo vHi
      let bv := simdTrn2_4s vLo vHi
      let zVec := simdTbl16b (z64.zeroExtend 128) (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
      let t := simdSub8h (simdSshr8h (simdSqdmulh8h bv zVec) 1)
        (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bv (dup8x16 62209#16)) zVec) (dup8x16 3329#16)) 1)
      let a' := simdAdd8h t a; let b' := simdSub8h a t
      simdTrn1_4s a' b' = PolyVec128 s7 ⟨2 * b, by omega⟩ ∧
      simdTrn2_4s a' b' = PolyVec128 s7 ⟨2 * b + 1, by omega⟩ := by
    have h1 := b28_hw_layer2_eq vLo vHi b hb
    have h2 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.nttStage2_vec_pair hs6Sz hs7Eq b hb
    dsimp only; rw [← hz64]
    exact ⟨h1.1.trans (by rw [← hvLo, ← hvHi]; exact h2.1), h1.2.trans (by rw [← hvLo, ← hvHi]; exact h2.2)⟩
  generalize hc3e0 : AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 = c3e0 at hHw
  generalize ho0 : PolyVec128 s7 ⟨2 * b, by omega⟩ = out0 at hHw
  generalize ho1 : PolyVec128 s7 ⟨2 * b + 1, by omega⟩ = out1 at hHw
  refine BufReaches.step_blk_eq (decaps768_blk_eq 28 rfl) rfl ?_
  dsimp only [b28EntryArgs, List.reverse, List.reverseAux]; rw [hc3e0]
  let b28InitRev : List Val :=
    [ .v128 (dup8x16 3329#16), .v128 c3e0, .int .w64 polyBase, .int .w64 (BitVec.ofNat 64 (i + 1)),
      .v128 v12', .v128 v11', .v128 v10', .v128 v9', .int .w64 (ab 0 + 5808#64),
      .int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 20159#64, .v128 (dup8x16 62209#16),
      .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 21096#64),
      .int .w64 (polyBase + 16#64), .int .w64 zetasPtr, .int .w64 62209#64,
      .int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * b)), .int .w64 (BitVec.ofNat 64 (8 * b)) ]
  buf_pure_load_init 28, 2, .w128, 0, 1, hRead0, se0, b28InitRev
  buf_pure_load 28, 3, 2, .w128, 0, 1, hRead1, (SymVal.val (.v128 vLo) :: se0), se1
  buf_pure_load 28, 6, 3, .w64, 0, 2, hReadZ, (SymVal.val (.v128 vHi) :: se1), se2
  buf_pure_step 28, 10, 26, (SymVal.val (.int .w64 z64) :: se2), se3
  extract_senv_let hOut0S out0S : se3 , [3]
  have hOut0 : envGet (se3.map (SymVal.eval (fun _ => 0#64))) 3 = .v128 out0 := by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hOut0S)]; dsimp only [SymVal.eval]; exact congrArg Val.v128 hHw.1
  rcases symBuf_write_chunk16 hC1 hAddr0 (by omega) (v := out0) with ⟨c1a, hWr0, hC1a⟩
  buf_do_store 28, 36, .w128, 0, 3, 1, (by rfl), hOut0, hWr0
  buf_pure_step 28, 37, 2, se3, se4
  extract_senv_let hOut1S out1S : se4 , [4]
  have hOut1' : envGet (se4.map (SymVal.eval (fun _ => 0#64))) 4 = .v128 out1 := by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hOut1S)]; dsimp only [SymVal.eval]; exact congrArg Val.v128 hHw.2
  rcases symBuf_write_chunk16 hC1a hAddr1 (by omega) (v := out1) with ⟨c1b, hWr1, hC1b⟩
  buf_do_store 28, 39, .w128, 0, 4, 1, (by rfl), hOut1', hWr1
  buf_pure_tail 28, 40, se4, se5
  extract_senv_let hT28Args t28Args : se5 , [28, 1, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41]
  extract_senv_let hE28Args e28Args : se5 , [58, 57, 56, 55, 54, 53, 51, 50, 49, 48, 47, 46, 45, 44, 43]
  extract_senv_let hC28Arg c28Arg : se5 , [0]
  dsimp only [evalPromotedOps]
  rw [show (decapsBlk 28).term = .condBr 0 28 [28, 1, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41]
    29 [58, 57, 56, 55, 54, 53, 51, 50, 49, 48, 47, 46, 45, 44, 43] from rfl]
  dsimp only [evalPromotedTerm]
  have hC1Final := symBuf_chunk16_step2 hC1b (by simp [polyVec128Fn, show 2 * b < 32 by omega, ho0]) (by simp [polyVec128Fn, show 2 * b + 1 < 32 by omega, ho1])
  rw [show (envGet (se5.map (SymVal.eval (fun _ => 0#64))) 0).asBool = decide (b + 1 < 16) by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hC28Arg)]; dsimp only [SymVal.eval, Val.asBool]
    exact cond_mul_lt16 (step := 8) (by decide) (by decide) hb]
  have hCont := hNext c1b hC1Final
  by_cases hLt : b + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte] at hCont ⊢
    refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hT28Args]
    have hArgs28 : t28Args.map (SymVal.eval (fun _ => 0#64)) = b28EntryArgs (ab 0) zetasPtr polyBase i (b + 1) v9' v10' v11' v12' := by
      dsimp only [t28Args, b28EntryArgs, List.map, SymVal.eval]; simp only [ProofLib.V4.evalBinOp, hNextB, hNextPtr, hc3e0]
    rw [hArgs28]; exact hCont
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
    refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hE28Args]
    have hArgs29 : e28Args.map (SymVal.eval (fun _ => 0#64)) = b29EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12' := rfl
    rw [hArgs29]; exact hCont

private theorem b27_b28_loop_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {zetasPtr polyBase : BitVec 64} {dqZ : Dfrac} {i : Nat}
    {s6 s7 : Array (BitVec 16)} {loChunk : Nat → BitVec 128} {sb0Cache16 : List (Nat × BitVec 128)}
    {v9' v10' v11' v12' : BitVec 128} {c0 c1 : BufCell}
    (hs6Sz : s6.size = 256) (hs7Eq : s7 = (neonNttStage16 2 64 s6).1)
    (hC0 : SymBuf.Matches { base := ab 0, len := 2384, dq := .full, constBytes := none, chunk16 := some loChunk, cache16 := sb0Cache16, cache8 := [(2288, 0x0000000400060008#64)] } c0)
    (h576 : lookupNat sb0Cache16 576 = some (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0))
    (hC1 : SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s6), cache16 := [], cache8 := [] } c1)
    (hNext : ∀ c1', SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s7), cache16 := [], cache8 := [] } c1' →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 29
        (b29EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12') [] [c0, c1', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 27
      (b27EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12') [] [c0, c1, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  have hRead576 : c0.read (ab 0 + 576#64) .w128 = some (.v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)) := by
    rcases hC0 with ⟨bs, rfl, hLen, hBound, _, hC16, _, _⟩
    dsimp only at hLen hBound hC16; rcases hC16 576 _ h576 with ⟨_, hRng, hSl⟩
    rw [BufCell.read_init_at (ab 0) .full bs 576 .w128 (by omega) (by dsimp [MemW.bytes]; omega)]
    dsimp [MemW.bytes]; rw [hSl]; exact congrArg some (val_decodeLE_leBytes128 _)
  refine BufReaches.step_blk_eq (decaps768_blk_eq 27 rfl) rfl ?_
  rw [show (promoteBlock Mem2RegPlan.empty 27 (decapsBlk 27)).ops =
    .orig (.pure (.allocaAddr 0 576) []) :: .orig (.load .w128 0) :: ((decapsBlk 27).ops.drop 2).map PromotedOp.orig from rfl]
  dsimp only [evalPromotedOps, evalCorePureOp]
  refine buf_step_load_at 0 (by rfl) rfl hRead576 ?_
  rw [show ((decapsBlk 27).ops.drop 2).map PromotedOp.orig = ((decapsBlk 27).ops.drop 2).map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  eval_step_chunked hP27 se27 sb27 : (fun _ => none) , (fun _ => none) , ((decapsBlk 27).ops.drop 2) ,
    ((.v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) :: .int .w64 (ab 0 + 576#64) ::
      (b27EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12').reverse).map SymVal.val) , []
  refine buf_step_pure_ops_fast hP27 ?_
  dsimp only [evalPromotedOps]
  rw [show (decapsBlk 27).term = .br 28 [2, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 5, 7] from rfl]
  dsimp only [evalPromotedTerm]; refine BufFuncMReaches.ret ?_; dsimp only
  extract_senv_let hA28Raw rawA28 : se27 , [2, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 5, 7]
  rw [show envGetList (se27.map (SymVal.eval (fun _ => 0#64))) [2, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 5, 7] =
      b28EntryArgs (ab 0) zetasPtr polyBase i 0 v9' v10' v11' v12' by
    rw [envGetList_map_symVal, hA28Raw]; dsimp only [rawA28, b28EntryArgs, List.map, SymVal.eval]
    simp only [ProofLib.V4.evalBinOp, BitVec.zero_or, Nat.mul_zero, Nat.add_zero]]
  suffices hGen : ∀ rem b c1_, b + rem = 16 → rem > 0 →
      SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (fun k => if k < 2 * b then polyVec128Fn s7 k else polyVec128Fn s6 k), cache16 := [], cache8 := [] } c1_ →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 28
        (b28EntryArgs (ab 0) zetasPtr polyBase i b v9' v10' v11' v12') [] [c0, c1_, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem from
    hGen 16 0 c1 rfl (by omega) (symBuf_chunk16_congr hC1 (fun _ _ => by simp))
  intro rem; induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ rem' ih =>
    intro b c1_ hSum _ hC1_
    refine b28_iter_buf (by omega) hs6Sz hs7Eq hC1_ fun c1' hC1' => ?_
    by_cases hLt : b + 1 < 16
    · simp only [hLt, ↓reduceIte]; exact ih (b + 1) c1' (by omega) (by omega) hC1'
    · simp only [hLt, ↓reduceIte]; exact hNext c1' (symBuf_chunk16_congr hC1' fun k hk => by simp [show k < 2 * (b + 1) by omega])

private theorem const128_eq_dup_0400 : (0x04000400040004000400040004000400#128 : BitVec 128) = dup8x16 1024#16 := by decide
private theorem const128_eq_dup_f2ff : (0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 : BitVec 128) = dup8x16 0xf2ff#16 := by decide

private theorem barrett_vec_rw {p : Array (BitVec 16)} (hp : p.size = 256) (idx : Fin 32) :
    simdMla8h (PolyVec128 p idx) (simdSshr8h (simdAdd8h (simdSqdmulh8h (PolyVec128 p idx) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (dup8x16 0xf2ff#16) =
      PolyVec128 (p.map CryptoGames.MLKEM.neonBarrettReduce16) idx :=
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.hwBarrettVec_eq hp idx (dup8x16 20159#16) (dup8x16 1024#16) (dup8x16 0xf2ff#16) rfl rfl rfl

private theorem barrett_vec_rw_add_comm {p : Array (BitVec 16)} (hp : p.size = 256) (idx : Fin 32) :
    simdMla8h (PolyVec128 p idx) (simdSshr8h (simdAdd8h (dup8x16 1024#16) (simdSqdmulh8h (PolyVec128 p idx) (dup8x16 20159#16))) 11) (dup8x16 0xf2ff#16) =
      PolyVec128 (p.map CryptoGames.MLKEM.neonBarrettReduce16) idx := by
  rw [simdAdd8h_comm (dup8x16 1024#16)]; exact barrett_vec_rw hp idx

private theorem cond_lt3_eq {i : Nat} (hi : i < 3) :
    ProofLib.V4.evalCmpPred .ne .w64 (BitVec.ofNat 64 (i + 1)) 3#64 = decide (i + 1 < 3) := by
  interval_cases i <;> decide

set_option maxRecDepth 2048 in
private theorem b29_to_b31_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {zetasPtr : BitVec 64} {dqZ : Dfrac} {i : Nat}
    {s7 : Array (BitVec 16)} {bs0 : List (BitVec 8)} {v9' v10' v11' v12' : BitVec 128} {c1 : BufCell}
    (hi : i < 3) (hs7Sz : s7.size = 256) (hBs0Len : bs0.length = 2384)
    (hBs0_2288 : (bs0.drop 2288).take 8 = AsmCore.leBytes64 0x0000000400060008#64)
    (hC1 : SymBuf.Matches { base := ab 0 + BitVec.ofNat 64 (11984 + 512 * i), len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s7), cache16 := [], cache8 := [] } c1)
    (hNext : ∀ c1', SymBuf.Matches { base := ab 0 + BitVec.ofNat 64 (11984 + 512 * i), len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn (s7.map CryptoGames.MLKEM.neonBarrettReduce16)), cache16 := [], cache8 := [] } c1' →
      if i + 1 < 3 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 9
          (b9EntryArgs (ab 0) zetasPtr (i + 1) v9' v10' v11' v12' ((0x0000000400060008#64).zeroExtend 128)) []
          [.init (ab 0) .full bs0, c1', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 32
          [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []
          [.init (ab 0) .full bs0, c1', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 29
      (b29EntryArgs (ab 0) zetasPtr (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) i v9' v10' v11' v12') []
      [.init (ab 0) .full bs0, c1, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let polyBase := ab 0 + BitVec.ofNat 64 (11984 + 512 * i)
  have hB : ∀ idx : Fin 32, _ = _ := barrett_vec_rw hs7Sz
  have hBC : ∀ idx : Fin 32, _ = _ := barrett_vec_rw_add_comm hs7Sz
  have hC0 : SymBuf.Matches { base := ab 0, len := 2384, dq := .full, constBytes := some bs0, chunk16 := none, cache16 := [], cache8 := [(2288, 0x0000000400060008#64)] } (.init (ab 0) .full bs0) :=
    ⟨bs0, rfl, hBs0Len, by dsimp; omega, (fun _ h => Option.some.inj h), (fun _ _ h => by cases h),
     (fun off v hLk => by
       simp only [lookupNat] at hLk; split at hLk
       · rename_i h0; cases hLk; rw [show off = 2288 from (Nat.eq_of_beq_eq_true h0).symm]; exact ⟨by omega, by dsimp; omega, hBs0_2288⟩
       · cases hLk),
     (fun _ _ h => by cases h)⟩
  have hC2 : SymBuf.Matches { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] }
      (.init zetasPtr dqZ zetasAtom.bytes) :=
    ⟨zetasAtom.bytes, rfl, zetasAtom_bytes_len, by dsimp; omega, (fun _ h => Option.some.inj h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  let symMapNone : SymId → Option SymVal := fun _ => none
  let allocaMap0 : AllocaId → Option SymVal := fun s => if s = 0 then some (.ptr 0 0) else none
  let bases : Nat → BitVec 64 := fun k => if k = 0 then ab 0 else if k = 1 then polyBase else zetasPtr
  have hSymOk : ∀ s sv, symMapNone s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => by cases h
  have hAllocaOk : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun slot sv h => by
    dsimp only [allocaMap0] at h; split_ifs at h with hs; cases h; rw [hs]; rfl
  let sbufs29 : List SymBuf :=
    [ { base := ab 0, len := 2384, dq := .full, constBytes := some bs0, chunk16 := none, cache16 := [], cache8 := [(2288, 0x0000000400060008#64)] },
      { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s7), cache16 := [], cache8 := [] },
      { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ]
  let sa29 : List SymVal :=
    [ .val (.int .w64 62209#64), .val (.int .w64 zetasPtr), .val (.int .w64 (polyBase + 16#64)), .val (.int .w64 (ab 0 + 21096#64)),
      .val (.int .w64 (ab 0 + 20832#64)), .val (.int .w64 (ab 0 + 25856#64)), .val (.int .w64 20159#64),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i))), .val (.int .w64 (ab 0 + 5808#64)),
      .val (.v128 v9'), .val (.v128 v10'), .val (.v128 v11'), .val (.v128 v12'), .val (.int .w64 (BitVec.ofNat 64 (i + 1))), .ptr 1 0 ]
  have hBases29 : ∀ idx sb, sbufs29[idx]? = some sb → sb.base = bases idx := fun idx sb h => by
    rcases idx with _ | _ | _ | idx
    · simp only [sbufs29, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
    · simp only [sbufs29, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
    · simp only [sbufs29, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
    · simp [sbufs29] at h
  have hMatch29 : SymBufsMatch sbufs29 [.init (ab 0) .full bs0, c1, .init zetasPtr dqZ zetasAtom.bytes] :=
    symBufsMatch_cons hC0 (symBufsMatch_cons hC1 (symBufsMatch_cons hC2 symBufsMatch_nil))
  rw [show b29EntryArgs (ab 0) zetasPtr polyBase i v9' v10' v11' v12' = sa29.map (SymVal.eval bases) from rfl]
  step_br_clean 29 [77, 135, 134, 85, 132, 131, 130, 120, 45, 19, 129, 89, 127, 126, 125, 124, 123, 5, 42, 95, 121, 14, 12, 9, 6, 13, 4, 16, 109, 102];
    symMapNone allocaMap0 bases hSymOk hAllocaOk sa29 sbufs29 hBases29 hMatch29 sa30 sbufs30 hBases30 m30 hM30;
    [polyVec128Fn_lt, const128_eq_dup_0400, const128_eq_dup_f2ff, simdSqdmulh8h_dup_poly, hB, hBC]
  step_br_clean 30 [149, 148, 147, 146, 145, 144, 143, 142, 49, 22, 139, 138, 137, 136, 135, 134, 133, 36, 46, 130, 129, 4, 1, 12, 11, 0, 33, 18, 19, 13, 121, 120];
    symMapNone allocaMap0 bases hSymOk hAllocaOk sa30 sbufs30 hBases30 hM30 sa31 sbufs31 hBases31 m31 hM31;
    [polyVec128Fn_lt, const128_eq_dup_0400, const128_eq_dup_f2ff, simdSqdmulh8h_dup_poly, hB, hBC]
  eval_step_chunked hStep31 se31 sb31 : symMapNone , allocaMap0 , (decapsBlk 31).ops , sa31.reverse , sbufs31
  extract_senv_let hRawT rawT : se31 , [95, 94, 93, 92, 91, 90, 89, 85, 84, 83, 82, 81, 80, 79, 5, 21]
  extract_senv_let hRawE rawE : se31 , [93, 91, 90, 89]
  extract_senv_let hRawC rawC : se31 , [0]
  simp_bind hClB32 sbufs32 : sb31 using [polyVec128Fn_lt, const128_eq_dup_0400, const128_eq_dup_f2ff, simdSqdmulh8h_dup_poly, hB, hBC]
  have hCond31 : (symEnvGet se31 0).eval bases = .bool (decide (i + 1 < 3)) := by
    have h0 := congrArg List.head? hRawC; dsimp only [rawC, List.map, List.head?] at h0
    rw [Option.some.inj h0]; dsimp only [SymVal.eval, ProofLib.V4.evalCmpPred]; interval_cases i <;> decide
  refine bufReaches_condBr_of_stepMlKemOpsFast (decaps768_blk_eq 31 rfl) rfl hBases31 hSymOk hAllocaOk hStep31 hCond31 hM31 fun m32 hM32 => ?_
  rw [hClB32] at hM32
  rcases symBufsMatch_cons_elim hM32 with ⟨c0', m32_1, rfl, hC0', hM32_1⟩
  rcases symBufsMatch_cons_elim hM32_1 with ⟨c1', m32_2, rfl, hC1', hM32_2⟩
  rcases symBufsMatch_cons_elim hM32_2 with ⟨c2', m32_3, rfl, hC2', hM32_3⟩
  have hNil3 := symBufsMatch_nil_elim hM32_3; subst hNil3
  rcases hC0' with ⟨bs0', rfl, _, _, hConst0, _, _, _⟩; dsimp only at hConst0; have hEq0 := hConst0 _ rfl; subst hEq0
  rcases hC2' with ⟨bs2', rfl, _, _, hConst2, _, _, _⟩; dsimp only at hConst2; have hEq2 := hConst2 _ rfl; subst hEq2
  have hC1Flush : SymBuf.Matches { base := polyBase, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn (s7.map CryptoGames.MLKEM.neonBarrettReduce16)), cache16 := [], cache8 := [] } c1' :=
    symBuf_flush_chunk16 hC1' fun k hk => by
      have hk32 : k < 32 := by omega
      interval_cases k <;> rfl
  have hCont := hNext c1' hC1Flush
  by_cases hLt : i + 1 < 3
  · simp only [hLt, decide_true, ↓reduceIte] at hCont ⊢
    rw [hRawT]
    clear hCond31 hStep31 se31 sb31 hClB32 hBases31 sa31 sbufs31 hM31 hC1' hC2 hB hBC hRawT hRawE hRawC rawE rawC
    have hTArgs : rawT.map (SymVal.eval bases) = b9EntryArgs (ab 0) zetasPtr (i + 1) v9' v10' v11' v12' ((0x0000000400060008#64).zeroExtend 128) := by
      dsimp only [rawT, b9EntryArgs, List.map, SymVal.eval, bases, polyBase]
      have hP12000 : ab 0 + BitVec.ofNat 64 (11984 + 512 * i) + 16#64 + 512#64 = ab 0 + BitVec.ofNat 64 (12000 + 512 * (i + 1)) := by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
      have hCt320 : ab 0 + BitVec.ofNat 64 (3482 + 320 * i) + 320#64 = ab 0 + BitVec.ofNat 64 (3482 + 320 * (i + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
      simp only [ProofLib.V4.evalBinOp, BitVec.zero_or, hP12000, hCt320]
    rw [hTArgs]; exact hCont
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
    rw [hRawE]
    clear hCond31 hStep31 se31 sb31 hClB32 hBases31 sa31 sbufs31 hM31 hC1' hC2 hB hBC hRawT hRawE hRawC rawT rawC
    have hEArgs : rawE.map (SymVal.eval bases) = [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] := by
      dsimp only [rawE, List.map, SymVal.eval, bases]
    rw [hEArgs]; exact hCont

private theorem symBuf_matches_init_poly {base : BitVec 64} {bs : List (BitVec 8)} {p : Array (BitVec 16)}
    (hLen : bs.length = 512) (hPoly : ∀ k : Fin 32, (bs.drop (16 * k.val)).take 16 = AsmCore.leBytes128 (PolyVec128 p k)) :
    SymBuf.Matches { base := base, len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn p), cache16 := [], cache8 := [] } (.init base .full bs) :=
  ⟨bs, rfl, hLen, by dsimp; omega, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ k hf _ hk => by
      cases hf; dsimp only at hk
      have hk' : k < 32 := by omega
      simpa [polyVec128Fn, hk', Val.encodeLE] using hPoly ⟨k, hk'⟩)⟩

private theorem mem_of_lookupNat_eq_some {α : Type} : ∀ {l : List (Nat × α)} {k : Nat} {v : α}, lookupNat l k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    dsimp only [lookupNat] at h; split_ifs at h with heq
    · cases h; rw [Nat.eq_of_beq_eq_true heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookupNat_eq_some h)

private theorem symBuf_matches_init_lo {base : BitVec 64} {bs : List (BitVec 8)}
    (hLen : bs.length = 2384) (hConsts : ∀ p ∈ stage2ConstCache16, (bs.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2)) :
    SymBuf.Matches { base := base, len := 2384, dq := .full, constBytes := none, chunk16 := some (fun k => AsmCore.word128OfBytesLE bs (16 * k)), cache16 := stage2ConstCache16, cache8 := [] } (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, by dsimp; omega, (fun _ h => by cases h), fun off v hLk => ?_, (fun _ _ h => by cases h),
    fun _ k hf _ hk => by cases hf; dsimp only at hk; exact (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm⟩
  have hMem := mem_of_lookupNat_eq_some hLk
  have hBounds : off % 16 = 0 ∧ off + 16 ≤ 2384 := by
    simp only [stage2ConstCache16, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; dsimp only at h1; rw [h1]; decide)
  exact ⟨hBounds.1, hBounds.2, hConsts (off, v) hMem⟩

private theorem ptsTo_stack4_eq {ab0 : BitVec 64} {i : Nat} {lo mid poly tail : List (BitVec 8)}
    (hLo : lo.length = 2384) (hMid : mid.length = 9600 + 512 * i) (hPoly : poly.length = 512)
    (hTail : tail.length = 23408 - (9600 + 512 * i) - 512) (hi : i < 3) :
    ptsTo ab0 .full (lo ++ (mid ++ (poly ++ tail))) =
      ptsTo ab0 .full lo ∗ (ptsTo (ab0 + 2384#64) .full mid ∗
        (ptsTo (ab0 + BitVec.ofNat 64 (11984 + 512 * i)) .full poly ∗ ptsTo (ab0 + BitVec.ofNat 64 (12496 + 512 * i)) .full tail)) := by
  have hA2 : ab0 + 2384#64 + BitVec.ofNat 64 mid.length = ab0 + BitVec.ofNat 64 (11984 + 512 * i) := by
    rw [hMid, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab0 + BitVec.ofNat 64 ·) (by omega)
  have hA3 : ab0 + BitVec.ofNat 64 (11984 + 512 * i) + BitVec.ofNat 64 poly.length = ab0 + BitVec.ofNat 64 (12496 + 512 * i) := by
    rw [hPoly, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab0 + BitVec.ofNat 64 ·) (by omega)
  rw [AtomSep.ptsTo_append (by simp [hLo, hMid, hPoly, hTail]; omega), hLo,
    AtomSep.ptsTo_append (by simp [hMid, hPoly, hTail]; omega), hA2,
    AtomSep.ptsTo_append (by simp [hPoly, hTail]; omega), hA3]

private theorem fwdNtt_b12_to_b31_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dqCt1 dqZ : Dfrac}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {i : Nat} {v9 v10 v11 v12 : BitVec 128} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hi : i < 3)
    (hInv : Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack i)
    (hU : PolyOnStack stack 5808 (uPoly16 ct1Bs i))
    (hNext : ∀ (stack' : List (BitVec 8)) (v9' v10' v11' v12' : BitVec 128),
      v9'.truncate 64 = v9.truncate 64 → v10'.truncate 64 = v10.truncate 64 →
      v11'.truncate 64 = v11.truncate 64 → v12'.truncate 64 = v12.truncate 64 →
      Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' (i + 1) →
      if i + 1 < 3 then
        (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 9
            (b9EntryArgs (ab 0) zetasPtr (i + 1) v9' v10' v11' v12' ((0x0000000400060008#64).zeroExtend 128)) []
      else
        (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 32
            [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 12
        (b12EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12) [] := by
  have hLen : stack.length = 25792 := hInv.b1.b0.len
  have hUsize : (uPoly16 ct1Bs i).size = 256 := by dsimp only [uPoly16]; simp [decodeAndDecompress_size]
  refine stepBlk_decaps768 12 (decaps768_blk_eq 12 rfl) ?_
  rw [show (decapsBlk 12).ops.map PromotedOp.orig = ((decapsBlk 12).ops.take 13).map .orig ++
    (.orig (.call 0 1 [0, 5, 9]) :: .orig (.isaRaw 280 [18]) :: .orig (.isaRaw 280 [18]) ::
     .orig (.isaRaw 280 [18]) :: .orig (.isaRaw 280 [18]) :: ((decapsBlk 12).ops.drop 18).map .orig) from rfl]
  let senv12Init : List SymVal := (b12EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12).reverse.map SymVal.val
  let allocaMap0 : AllocaId → Option SymVal := fun s => if s = 0 then some (.val (.int .w64 (ab 0))) else none
  have hAllocaOk0 : ∀ slot sv, allocaMap0 slot = some sv → sv.eval (fun _ => 0#64) = .int .w64 (ab slot) := fun slot sv h => by
    dsimp only [allocaMap0] at h; split_ifs at h with hs; cases h; rw [hs]; rfl
  eval_step_chunked hStep12Pre se12Pre sb12Pre : (fun _ => none) , allocaMap0 , ((decapsBlk 12).ops.take 13) , senv12Init , []
  rw [show (b12EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12).reverse = senv12Init.map (SymVal.eval (fun _ => 0#64)) by
    simp [senv12Init, List.map_map, Function.comp_def, SymVal.eval]]
  refine AtomSep.Entails.trans (by rw [interpBufMem_nil]; sep_perm :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
    interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F)) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := fun _ => 0#64) (symMap := fun _ => none) (allocaMap := allocaMap0)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hAllocaOk0 hStep12Pre symBufsMatch_nil fun m' hM' => ?_
  have hNil' := symBufsMatch_nil_elim hM'; subst hNil'
  refine AtomSep.Entails.trans (by rw [interpBufMem_nil]; sep_perm :
    (interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F)) ⊢
    ptsTo (ab 0) .full stack ∗ (ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F)) ?_
  have hPolyBaseEq : ab 0 + 8192#64 + 3792#64 + (BitVec.ofNat 64 i <<< 9#64) = ab 0 + BitVec.ofNat 64 (11984 + 512 * i) := by
    rw [show BitVec.ofNat 64 i <<< 9#64 = BitVec.ofNat 64 (512 * i) by interval_cases i <;> decide,
      BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
  have hArg0 : envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 0 = .int .w64 (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) := by
    change Val.int .w64 (0#64 ||| (ab 0 + 8192#64 + 3792#64 + (BitVec.ofNat 64 i <<< 9#64))) = _; rw [BitVec.zero_or, hPolyBaseEq]
  have hArg5 : envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 5 = .int .w64 (ab 0 + 5808#64) := by
    change Val.int .w64 (ab 0 + 4096#64 + 1712#64) = _; rw [BitVec.add_assoc]; rfl
  refine arm64WpFuncM_call_memcpy_stack_lr hCalls.memcpy_full_ok hab hLen (srcOff := 5808) (dstOff := 11984 + 512 * i) (n := 512)
    (by omega) (by omega) (by dsimp only [envGetList, List.map]; rw [hArg0, hArg5]; rfl) ?_
  set stack1 := writeSlice stack (11984 + 512 * i) ((stack.drop 5808).take 512)
  have hLen1 : stack1.length = 25792 := by rw [writeSlice_length (by simp [hLen]; omega), hLen]
  refine arm64WpFuncM_preserveLow64 (v := v9) (by rfl) fun v9' hv9' => ?_
  refine arm64WpFuncM_preserveLow64 (v := v10) (by rfl) fun v10' hv10' => ?_
  refine arm64WpFuncM_preserveLow64 (v := v11) (by rfl) fun v11' hv11' => ?_
  refine arm64WpFuncM_preserveLow64 (v := v12) (by rfl) fun v12' hv12' => ?_
  set loBs := stack1.take 2384; set rest1 := stack1.drop 2384; set midLen := 9600 + 512 * i
  set midBs := rest1.take midLen; set rest2 := rest1.drop midLen; set polyBs := rest2.take 512; set tailBs := rest2.drop 512
  have hLoLen : loBs.length = 2384 := by simp [loBs, hLen1]
  have hRest1Len : rest1.length = 23408 := by simp [rest1, hLen1]
  have hMidLen : midBs.length = midLen := by simp [midBs, hRest1Len, midLen]; omega
  have hRest2Len : rest2.length = 23408 - midLen := by simp [rest2, hRest1Len, midLen]
  have hPolyLen : polyBs.length = 512 := by simp [polyBs, hRest2Len, midLen]; omega
  have hTailLen : tailBs.length = 23408 - midLen - 512 := by simp [tailBs, hRest2Len]
  have hLoEqStack : loBs = stack.take 2384 := by
    simpa [loBs, stack1] using writeSlice_slice_disjoint_left (bs := stack) (off := 11984 + 512 * i)
      (val := (stack.drop 5808).take 512) (p := 0) (len := 2384) (by omega) (by omega)
  have hPolyEqU : ∀ k : Fin 32, (polyBs.drop (16 * k.val)).take 16 = AsmCore.leBytes128 (PolyVec128 (uPoly16 ct1Bs i) k) := fun k => by
    have hPolySlice : polyBs = (stack.drop 5808).take 512 := by
      rw [show polyBs = (stack1.drop (11984 + 512 * i)).take 512 by simp only [polyBs, rest2, rest1, List.drop_drop, midLen]; congr 1; congr 1; omega]
      simpa only [show ((stack.drop 5808).take 512).length = 512 by simp [List.length_take, List.length_drop, hLen]] using
        writeSlice_slice_eq (bs := stack) (off := 11984 + 512 * i) (val := (stack.drop 5808).take 512) (by simp [hLen]; omega)
    rw [hPolySlice, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]; simpa [Nat.add_assoc, Val.encodeLE] using hU k
  have hC0Init : SymBuf.Matches { base := ab 0, len := 2384, dq := .full, constBytes := none, chunk16 := some (fun k => AsmCore.word128OfBytesLE loBs (16 * k)), cache16 := stage2ConstCache16, cache8 := [] } (.init (ab 0) .full loBs) :=
    symBuf_matches_init_lo hLoLen fun p hp => by
      have hP : p.1 + 16 ≤ 2384 := by
        simp only [stage2ConstCache16, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hLoEqStack, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hInv.consts16 p hp
  have hC1Init := symBuf_matches_init_poly (base := ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) hPolyLen hPolyEqU
  have hSplitStack1 : ptsTo (ab 0) .full stack1 ⊢
      ptsTo (ab 0) .full loBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) .full polyBs ∗
      (ptsTo (ab 0 + 2384#64) .full midBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 (12496 + 512 * i)) .full tailBs) := by
    rw [show stack1 = loBs ++ (midBs ++ (polyBs ++ tailBs)) by dsimp only [loBs, rest1, midBs, rest2, polyBs, tailBs]; rw [List.take_append_drop, List.take_append_drop, List.take_append_drop],
      ptsTo_stack4_eq hLoLen hMidLen hPolyLen hTailLen hi]; sep_perm
  set s1 := (neonNttStage16 128 1 (uPoly16 ct1Bs i)).1; set s2 := (neonNttStage16 64 2 s1).1
  set s3 := (neonNttStage16 32 4 s2).1; set s4 := (neonNttStage16 16 8 s3).1
  set s5 := (neonNttStage16 8 16 s4).1; set s6 := (neonNttStage16 4 32 s5).1; set s7 := (neonNttStage16 2 64 s6).1
  have hs1Sz : s1.size = 256 := neonNttStage16_size 1 hUsize (by decide) (by decide)
  have hs2Sz : s2.size = 256 := neonNttStage16_size 2 hs1Sz (by decide) (by decide)
  have hs3Sz : s3.size = 256 := neonNttStage16_size 4 hs2Sz (by decide) (by decide)
  have hs4Sz : s4.size = 256 := neonNttStage16_size 8 hs3Sz (by decide) (by decide)
  have hs5Sz : s5.size = 256 := neonNttStage16_size 16 hs4Sz (by decide) (by decide)
  have hs6Sz : s6.size = 256 := neonNttStage16_size 32 hs5Sz (by decide) (by decide)
  have hs7Sz : s7.size = 256 := neonNttStage16_size 64 hs6Sz (by decide) (by decide)
  set loChunk : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE loBs (16 * k)
  let Stop26 : StepOutcome → BufMem → Prop := fun out m26 =>
    out = .jump 26 (b26EntryArgs (ab 0) zetasPtr (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) i 0 v9' v10' v11' v12') [] ∧
    ∃ sb0Cache16, (∀ p ∈ stage2ConstCache16, lookupNat sb0Cache16 p.1 = some p.2) ∧
      (∀ p ∈ sb0Cache16, p.1 < 2352 → (p.1, p.2) ∈ stage2ConstCache16) ∧
      (∀ k < 147, lookupNat sb0Cache16 (16 * k) = none ∨ ∃ v, (16 * k, v) ∈ stage2ConstCache16) ∧
      SymBufsMatch [{ base := ab 0, len := 2384, dq := .full, constBytes := none, chunk16 := some loChunk, cache16 := sb0Cache16, cache8 := [] },
        { base := ab 0 + BitVec.ofNat 64 (11984 + 512 * i), len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn s5), cache16 := [], cache8 := [] }] m26
  have hBuf12To26 := fwdNtt_b12_to_b26_buf (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase) (Stop := Stop26)
    (zetasPtr := zetasPtr) (polyBase := ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) (i := i)
    (uPoly := uPoly16 ct1Bs i) (loChunk := loChunk) (v9 := v9) (v10 := v10) (v11 := v11) (v12 := v12)
    (v9' := v9') (v10' := v10') (v11' := v11') (v12' := v12')
    (u0 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 12) (u1 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 11)
    (u2 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 10) (u3 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 9)
    (u4 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 8) (u5 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 7)
    (u6 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 6) (u7 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 5)
    (u8 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 4) (u9 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 3)
    (u11 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 1) (u12 := envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 0)
    (u13 := .int .w64 (ab 0 + BitVec.ofNat 64 (11984 + 512 * i))) hUsize
    (symBufsMatch_cons hC0Init (symBufsMatch_cons hC1Init symBufsMatch_nil))
    (fun m26 sb0C h1 h2 h3 hM => BufReaches.done _ _ _ _ ⟨rfl, sb0C, h1, h2, h3, hM⟩)
  have hEnv18Match : (.v128 v12' :: .v128 v11' :: .v128 v10' :: .v128 v9' :: .int .w64 (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) :: se12Pre.map (SymVal.eval (fun _ => 0#64))) =
      ([ .v128 v12', .v128 v11', .v128 v10', .v128 v9', .int .w64 (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)),
         envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 0, envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 1,
         .int .w64 (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)),
         envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 3, envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 4,
         envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 5, envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 6,
         envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 7, envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 8,
         envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 9, envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 10,
         envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 11, envGet (se12Pre.map (SymVal.eval (fun _ => 0#64))) 12 ] ++
       [ .int .w64 (BitVec.ofNat 64 (i + 1)), .v128 v12, .v128 v11, .v128 v10, .v128 v9, .int .w64 (ab 0 + 5808#64),
         .int .w64 (ab 0 + BitVec.ofNat 64 (3482 + 320 * i)), .int .w64 20159#64, .int .w64 (ab 0 + 25856#64),
         .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + BitVec.ofNat 64 (11984 + 512 * i) + 16#64),
         .int .w64 zetasPtr, .int .w64 62209#64, .int .w64 (BitVec.ofNat 64 i) ]) := by
    have hP12000 : ab 0 + BitVec.ofNat 64 (12000 + 512 * i) = ab 0 + BitVec.ofNat 64 (11984 + 512 * i) + 16#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
    dsimp only [se12Pre, senv12Init, b12EntryArgs, envGet, List.reverse, List.reverseAux,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.cons_append, List.nil_append, SymVal.eval]
    have hPolyInt : ab 0 + BitVec.ofInt 64 8192 + 3792#64 + BitVec.ofNat 64 i <<< ((9#64).toNat % W.w64.bits) = ab 0 + BitVec.ofNat 64 (11984 + 512 * i) := hPolyBaseEq
    simp only [ProofLib.V4.evalBinOp, hP12000, hPolyInt]
  set FrameMid := ptsTo (ab 0 + 2384#64) .full midBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 (12496 + 512 * i)) .full tailBs ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ hSplitStack1) ?_
  refine AtomSep.Entails.trans (by dsimp only [FrameMid]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full loBs, .init (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) .full polyBs] ∗ FrameMid) ?_
  rw [hEnv18Match]
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hBuf12To26 fun out m1 hOut => ?_
  cases out with
  | ret vals nrs => rcases hOut with ⟨hEq, _⟩; cases hEq
  | jump nb nvs nrs =>
    dsimp only
    refine arm64WpPromotedBlock_of_bufReaches decaps768V5_keptPlan_valid (bufReaches_keptAllocaPlan hOut)
      (fun nb26 nvs26 nrs26 m26 hStop26 => ?_) (fun _ _ _ hStop26 => by rcases hStop26 with ⟨hEq, _⟩; cases hEq)
    rcases hStop26 with ⟨hJ26, sb0C, hSb0Keep, hSb0Lt, hSb0K, hM26⟩; cases hJ26
    rcases symBufsMatch_cons_elim hM26 with ⟨c0_26, m26_1, rfl, hC0_26, hM26_1⟩
    rcases symBufsMatch_cons_elim hM26_1 with ⟨c1_26, m26_2, rfl, hC1_26, hM26_2⟩
    have hNil26 := symBufsMatch_nil_elim hM26_2; subst hNil26
    have hNo2288 : lookupNat sb0C 2288 = none := by
      rcases hSb0K 143 (by omega) with hN | ⟨v, hMem⟩
      · exact hN
      · exfalso; simp only [stage2ConstCache16, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (have h1 := congrArg Prod.fst h; simp at h1)
    have hLo143 : (AsmCore.leBytes128 (loChunk 143)).take 8 = AsmCore.leBytes64 0x0000000400060008#64 := by
      dsimp only [loChunk]; rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_take, Nat.min_eq_left (by omega),
        hLoEqStack, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hInv.const2288
    rcases symBuf_attach_cache8_2288 hC0_26 hNo2288 hLo143 with ⟨bs0', rfl, hLen0', hBound0', _, hC16_0', hC8_0', hChunk0'⟩
    dsimp only at hLen0' hBound0' hC16_0' hC8_0' hChunk0'
    have hC0_26_re : SymBuf.Matches { base := ab 0, len := 2384, dq := .full, constBytes := none, chunk16 := some loChunk, cache16 := sb0C, cache8 := [(2288, 0x0000000400060008#64)] } (.init (ab 0) .full bs0') :=
      ⟨bs0', rfl, hLen0', hBound0', (fun _ h => by cases h), hC16_0', hC8_0', hChunk0'⟩
    have hBs0_2288 : (bs0'.drop 2288).take 8 = AsmCore.leBytes64 0x0000000400060008#64 := (hC8_0' 2288 0x0000000400060008#64 rfl).2.2
    set FrameRest := ptsTo (ab 0 + 2384#64) .full midBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 (12496 + 512 * i)) .full tailBs ∗ F
    refine AtomSep.Entails.trans (by
      have hCons : ∀ (c : BufCell) (m : BufMem), interpBufMem arm64V4Arch.logic (c :: m) = (interpBufCell arm64V4Arch.logic c ∗ interpBufMem arm64V4Arch.logic m) := fun _ _ => rfl
      have hInit : ∀ a dq bs, interpBufCell arm64V4Arch.logic (.init a dq bs) = ptsTo a dq bs := fun _ _ _ => rfl
      dsimp only [FrameMid, FrameRest]; simp only [hCons, interpBufMem_arm64_nil, hInit]; sep_perm :
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs0', c1_26] ∗ FrameMid) ⊢
      interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs0', c1_26, .init zetasPtr dqZ zetasAtom.bytes] ∗ FrameRest) ?_
    let Stop31 : StepOutcome → BufMem → Prop := fun out m32 =>
      ∃ c1', m32 = [.init (ab 0) .full bs0', c1', .init zetasPtr dqZ zetasAtom.bytes] ∧
        SymBuf.Matches { base := ab 0 + BitVec.ofNat 64 (11984 + 512 * i), len := 512, dq := .full, constBytes := none, chunk16 := some (polyVec128Fn (s7.map CryptoGames.MLKEM.neonBarrettReduce16)), cache16 := [], cache8 := [] } c1' ∧
        out = if i + 1 < 3 then .jump 9 (b9EntryArgs (ab 0) zetasPtr (i + 1) v9' v10' v11' v12' ((0x0000000400060008#64).zeroExtend 128)) []
              else .jump 32 [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []
    have h576 : lookupNat sb0C 576 = some (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) := by
      simpa only [show AsmCore.word64OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 8 ++ AsmCore.word64OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 =
        AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 from rfl] using hSb0Keep (576, _) (by simp [stage2ConstCache16])
    have hBuf26To31 : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop31 26
        (b26EntryArgs (ab 0) zetasPtr (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) i 0 v9' v10' v11' v12') []
        [.init (ab 0) .full bs0', c1_26, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
      refine b26_loop_buf hs5Sz rfl hC1_26 fun c1_27 hC1_27 => ?_
      refine b27_b28_loop_buf hs6Sz rfl hC0_26_re h576 hC1_27 fun c1_29 hC1_29 => ?_
      refine b29_to_b31_buf hi hs7Sz hLen0' hBs0_2288 hC1_29 fun c1' hC1' => ?_
      by_cases hLt : i + 1 < 3 <;> simp only [hLt, ↓reduceIte] <;> exact BufReaches.done _ _ _ _ ⟨c1', rfl, hC1', by simp [hLt]⟩
    refine arm64WpPromotedBlock_of_bufReaches decaps768V5_keptPlan_valid (bufReaches_keptAllocaPlan hBuf26To31)
      (fun nb32 nvs32 nrs32 m32 hStop31 => ?_)
      (fun _ _ _ hStop31 => by rcases hStop31 with ⟨_, _, _, hOut⟩; by_cases hLt : i + 1 < 3 <;> simp [hLt] at hOut)
    rcases hStop31 with ⟨c1', rfl, hC1', hOutEq⟩
    rcases hC1' with ⟨bs1', rfl, hLen1', _, _, _, _, hChunk1'⟩; dsimp only at hLen1' hChunk1'
    have hBs0Take2352 : bs0'.take 2352 = stack.take 2352 := by
      have hChunkEq : ∀ k < 147, (bs0'.drop (16 * k)).take 16 = (loBs.drop (16 * k)).take 16 := fun k hk => by
        rcases hSb0K k hk with hNone | ⟨v, hMem⟩
        · rw [hChunk0' loChunk k rfl hNone (by omega)]; exact AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
        · rcases hC16_0' (16 * k) v (hSb0Keep (16 * k, v) hMem) with ⟨_, _, hSl⟩
          rw [hSl, hLoEqStack, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact (hInv.consts16 (16 * k, v) hMem).symm
      rw [show bs0'.take 2352 = loBs.take 2352 by simpa using slice_eq_of_chunk16_eq (bs := loBs) (bs' := bs0') 0 147 (fun k hk => by simpa using hChunkEq k hk),
        hLoEqStack, List.take_take, Nat.min_eq_left (by omega)]
    set stack' := bs0' ++ (midBs ++ (bs1' ++ tailBs))
    have hStack'Len : stack'.length = 25792 := by simp [stack', hLen0', hMidLen, hLen1', hTailLen, midLen]; omega
    have hMergeStack' : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs0', .init (ab 0 + BitVec.ofNat 64 (11984 + 512 * i)) .full bs1',
        .init zetasPtr dqZ zetasAtom.bytes] ∗ FrameRest) ⊢ (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) := by
      rw [show ptsTo (ab 0) .full stack' = _ from ptsTo_stack4_eq hLen0' hMidLen hLen1' hTailLen hi]
      dsimp only [FrameRest]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
    have hLoPres : ∀ off n, off + n ≤ 2352 → (stack'.drop off).take n = (stack.drop off).take n := fun off n hn => by
      rw [append_drop_take_lo bs0' _ hLen0' (by omega), show (bs0'.drop off).take n = ((bs0'.take 2352).drop off).take n by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)], hBs0Take2352, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hMidPres : ∀ off n, 2384 ≤ off → off + n ≤ 11984 + 512 * i → (stack'.drop off).take n = (stack.drop off).take n := fun off n hLo hHi => by
      rw [append_drop_take_hi bs0' _ hLen0' hLo, append_drop_take_lo midBs _ hMidLen (by omega)]
      dsimp only [midBs, rest1]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop, show 2384 + (off - 2384) = off by omega]
      exact writeSlice_slice_disjoint_left (by omega) (by omega)
    have hTailPres : ∀ off n, 12496 + 512 * i ≤ off → (stack'.drop off).take n = (stack.drop off).take n := fun off n hLo => by
      rw [append_drop_take_hi bs0' _ hLen0' (by omega), append_drop_take_hi midBs _ hMidLen (by omega), append_drop_take_hi bs1' _ hLen1' (by omega)]
      dsimp only [tailBs, rest2, rest1]; rw [List.drop_drop, List.drop_drop, List.drop_drop, show 2384 + (midLen + (512 + (off - 2384 - midLen - 512))) = off by omega]
      exact writeSlice_slice_disjoint_right (by simp [List.length_take, List.length_drop, hLen]; omega) (by simp [List.length_take, List.length_drop, hLen]; omega)
    have hOutPolyEq : s7.map CryptoGames.MLKEM.neonBarrettReduce16 = neonPolyNtt16 (uPoly16 ct1Bs i) :=
      neonPolyNtt16_of_stages rfl rfl rfl rfl rfl rfl rfl rfl
    have hInv' : Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' (i + 1) :=
      ⟨⟨⟨hStack'Len, by rw [hLoPres 136 8 (by omega)]; exact hInv.b1.b0.sret_eq,
         by rw [hLoPres 248 8 (by omega)]; exact hInv.b1.b0.ptr248_eq, by rw [hLoPres 2032 8 (by omega)]; exact hInv.b1.b0.hpkPtr_eq,
         by rw [hLoPres 2048 8 (by omega)]; exact hInv.b1.b0.zPtr_eq, by rw [hMidPres 2384 1088 (by omega) (by omega)]; exact hInv.b1.b0.ct2384_eq,
         by rw [hMidPres 3472 1088 (by omega) (by omega)]; exact hInv.b1.b0.ct3472_eq⟩,
        by rw [hLoPres 2080 8 (by omega)]; exact hInv.b1.slot2080⟩,
       by rw [hLoPres 2064 8 (by omega)]; exact hInv.slot2064, by rw [hLoPres 2096 16 (by omega)]; exact hInv.slot2096,
       fun k => by rw [hTailPres (22528 + 16 * k.val) 16 (by omega)]; exact hInv.sHat0 k,
       fun k => by rw [hTailPres (23040 + 16 * k.val) 16 (by omega)]; exact hInv.sHat1 k,
       fun k => by rw [hTailPres (23552 + 16 * k.val) 16 (by omega)]; exact hInv.sHat2 k,
       fun p hp => by
         have hP : p.1 + 16 ≤ 2352 := by
           simp only [stage2ConstCache16, List.mem_cons, List.not_mem_nil, or_false] at hp
           rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
         rw [hLoPres p.1 16 hP]; exact hInv.consts16 p hp,
       by rw [hLoPres 2288 8 (by omega)]; exact hInv.const2288,
       fun j hj _ => by
         by_cases hji : j = i
         · subst hji; intro k
           rw [append_drop_take_hi bs0' _ hLen0' (by omega), append_drop_take_hi midBs _ hMidLen (by omega),
             append_drop_take_lo bs1' _ hLen1' (by omega), show 11984 + 512 * j + 16 * k.val - 2384 - midLen = 16 * k.val by omega]
           have hK := hChunk1' (polyVec128Fn (s7.map CryptoGames.MLKEM.neonBarrettReduce16)) k.val rfl rfl (by omega)
           rw [hOutPolyEq] at hK; simpa [polyVec128Fn, k.isLt, Val.encodeLE, uPoly16] using hK
         · intro k; rw [hMidPres (11984 + 512 * j + 16 * k.val) 16 (by omega) (by omega)]; exact hInv.uHatDone j (by omega) (by omega) k⟩
    have hCont := hNext stack' v9' v10' v11' v12' hv9' hv10' hv11' hv12' hInv'
    refine AtomSep.Entails.trans hMergeStack' ?_
    by_cases hLt : i + 1 < 3 <;> (simp only [hLt, ↓reduceIte] at hOutEq hCont; cases hOutEq; exact hCont)

/-- Complete Stage 2 (`b7..b31 -> b32`): `deser10(ct1) + FwdNTT(u)` for all 3 vector coordinates `i = 0, 1, 2`. -/
private theorem stage2_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
     ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr : BitVec 64}
    {dqCt1 dqZ : Dfrac} {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1)
    (hSyms : Decaps768CpaDecSymsOk envCtx ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
      ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr)
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64) (hCt1Len : ct1Bs.length = 960)
    (hS1 : Stage1OutStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hNext : ∀ stack', Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' 3 →
      (ptsTo (ab 0) .full stack' ∗ Decaps768CpaDecRoMem ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
         ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr dqZ ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 32
          [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []) :
    (ptsTo (ab 0) .full stack ∗ Decaps768CpaDecRoMem ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
       ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr dqZ ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 7 (b7EntryArgs (ab 0)) [] := by
  set RoRest := ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
    ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗
    ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗ ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ F
  set RoNoZ := ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗
    ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗ ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗
    ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗ ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
    ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
    ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
    ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ F
  refine AtomSep.Entails.trans (by dsimp only [Decaps768CpaDecRoMem, RoRest]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stack ∗ ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗ ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗
      ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗ ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗
      ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗ ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ RoRest) ?_
  refine b7_b8_ok hCalls hSyms.sym3 hSyms.sym4 hSyms.sym5 hSyms.sym6 hSyms.sym7 hSyms.sym8 hSyms.sym9
    hab hS1 fun stack0 v9_0 v10_0 v11_0 v12_0 v21_0 hInv0 hSimd0 => ?_
  have hStepCoord : ∀ (i : Nat) (hi : i < 3) (stk : List (BitVec 8)) (v9 v10 v11 v12 v21 : BitVec 128),
      Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk i → Deser10SimdInvV5 v9 v10 v11 v12 v21 →
      (∀ stk' v9' v10' v11' v12', Deser10SimdInvV5 v9' v10' v11' v12' ((0x0000000400060008#64).zeroExtend 128) →
        Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk' (i + 1) →
        if i + 1 < 3 then (ptsTo (ab 0) .full stk' ∗ (ptsTo zetasPtr dqZ zetasAtom.bytes ∗ RoNoZ)) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 9
            (b9EntryArgs (ab 0) zetasPtr (i + 1) v9' v10' v11' v12' ((0x0000000400060008#64).zeroExtend 128)) []
        else (ptsTo (ab 0) .full stk' ∗ (ptsTo zetasPtr dqZ zetasAtom.bytes ∗ RoNoZ)) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 32
            [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []) →
      (ptsTo (ab 0) .full stk ∗ (ptsTo zetasPtr dqZ zetasAtom.bytes ∗ RoNoZ)) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 9
          (b9EntryArgs (ab 0) zetasPtr i v9 v10 v11 v12 v21) [] := by
    intro i hi stk v9 v10 v11 v12 v21 hInv hSimd hK
    refine b9_ok hInv fun stka hInva => ?_
    refine b10_b11_loop_ok hi hCt1Len hSimd (fun stkb hInvb hU => ?_) 16 0 (by decide) rfl stka hInva (fun _ hk => by omega)
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full stkb ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ RoNoZ) ?_
    refine fwdNtt_b12_to_b31_ok hCalls hab hi hInvb hU fun stk' v9' v10' v11' v12' h9 h10 h11 h12 hInv' => ?_
    have hSimd' : Deser10SimdInvV5 v9' v10' v11' v12' ((0x0000000400060008#64).zeroExtend 128) :=
      ⟨h9.trans hSimd.hv9, h10.trans hSimd.hv10, h11.trans hSimd.hv11, h12.trans hSimd.hv12, by decide⟩
    have hC := hK stk' v9' v10' v11' v12' hSimd' hInv'
    by_cases hLt : i + 1 < 3 <;> (simp only [hLt, ↓reduceIte] at hC ⊢; exact AtomSep.Entails.trans (by sep_perm) hC)
  refine AtomSep.Entails.trans (by dsimp only [RoRest, RoNoZ]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stack0 ∗ (ptsTo zetasPtr dqZ zetasAtom.bytes ∗ RoNoZ)) ?_
  refine hStepCoord 0 (by decide) _ _ _ _ _ _ hInv0 hSimd0 fun stk1 _ _ _ _ hSimd1 hInv1 => ?_
  simp only [show (0 : Nat) + 1 < 3 by decide, ↓reduceIte]
  refine hStepCoord 1 (by decide) _ _ _ _ _ _ hInv1 hSimd1 fun stk2 _ _ _ _ hSimd2 hInv2 => ?_
  simp only [show (1 : Nat) + 1 < 3 by decide, ↓reduceIte]
  refine hStepCoord 2 (by decide) _ _ _ _ _ _ hInv2 hSimd2 fun stk3 _ _ _ _ _ hInv3 => ?_
  simp only [show ¬ ((2 : Nat) + 1 < 3) by decide, ↓reduceIte]
  exact AtomSep.Entails.trans (by dsimp only [Decaps768CpaDecRoMem, RoNoZ]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stk3 ∗ Decaps768CpaDecRoMem ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
      ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr dqZ ∗ F) (hNext stk3 hInv3)

/-! ## Section 5: Stage 3 (`b32..b75 -> b76`: `deser4(ct2)`, Dot `s_hat · u_hat`, InvNTT, `v - su`, `compress1`) -/

/-! ### Section 5A: `Stage3BaseInv` + `b32` + `b33` (`deser4(ct2)` -> `v` at `19296..19808`) -/

private def uHatPoly (ct1Bs : List (BitVec 8)) (j : Nat) : Poly16 := neonPolyNtt16 (uPoly16 ct1Bs j)

private def vPoly16 (ct2Bs : List (BitVec 8)) : Poly16 :=
  (CryptoGames.MLKEM.decodeAndDecompress 4 ct2Bs).map fun c => BitVec.ofNat 16 c

private structure Stage3BaseInv (ab0 sretPtr dkPtr : BitVec 64)
    (dkBs ct1Bs ct2Bs stack : List (BitVec 8)) : Prop where
  len : stack.length = 25792
  sret_eq : (stack.drop 136).take 8 = AsmCore.leBytes64 sretPtr
  ptr248_eq : (stack.drop 248).take 8 = AsmCore.leBytes64 (ab0 + 22792#64)
  ro3e0_eq : (stack.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes
  ro3d0_eq : (stack.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes
  hpkPtr_eq : (stack.drop 2032).take 8 = AsmCore.leBytes64 (dkPtr + 2336#64)
  zPtr_eq : (stack.drop 2048).take 8 = AsmCore.leBytes64 (dkPtr + 2368#64)
  slot2064 : (stack.drop 2064).take 8 = AsmCore.leBytes64 (dkPtr + 384#64)
  dkPtr_eq : (stack.drop 2080).take 8 = AsmCore.leBytes64 dkPtr
  ro3c0_eq : (stack.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes
  ct2384_eq : (stack.drop 2384).take 1088 = ct1Bs ++ ct2Bs
  ct3472_eq : (stack.drop 3472).take 1088 = ct1Bs ++ ct2Bs
  sHat0 : PolyOnStack stack 22528 (sHatPoly (dkBs.take 384))
  sHat1 : PolyOnStack stack 23040 (sHatPoly ((dkBs.drop 384).take 384))
  sHat2 : PolyOnStack stack 23552 (sHatPoly ((dkBs.drop 768).take 384))

private theorem stage3BaseInv_of_stage2 {ab0 sretPtr dkPtr : BitVec 64}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {n : Nat}
    (h : Stage2StackInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack n) :
    Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack := by
  refine ⟨h.b1.b0.len, h.b1.b0.sret_eq, h.b1.b0.ptr248_eq, ?_, ?_,
    h.b1.b0.hpkPtr_eq, h.b1.b0.zPtr_eq, h.slot2064, h.b1.slot2080, h.slot2096.trans (by decide),
    h.b1.b0.ct2384_eq, h.b1.b0.ct3472_eq, h.sHat0, h.sHat1, h.sHat2⟩
  · exact (h.consts16 (576, AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) (by simp [stage2ConstCache16])).trans (by decide)
  · exact (h.consts16 (592, AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0) (by simp [stage2ConstCache16])).trans (by decide)

private theorem stage3BaseInv_of_pres {ab0 sretPtr dkPtr : BitVec 64}
    {dkBs ct1Bs ct2Bs stack stack' : List (BitVec 8)}
    (h : Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack) (hLen' : stack'.length = 25792)
    (hP : ∀ o n, ((n = 8 ∧ o % 8 = 0) ∨ (n = 16 ∧ o % 16 = 0) ∨ (n = 1088 ∧ o % 16 = 0)) →
        ((o = 136 ∧ n = 8) ∨ (248 ≤ o ∧ o + n ≤ 2112) ∨ (2384 ≤ o ∧ o + n ≤ 4560) ∨ (22528 ≤ o ∧ o + n ≤ 24064)) →
      (stack'.drop o).take n = (stack.drop o).take n) :
    Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack' :=
  ⟨hLen',
   (hP 136 8 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).trans h.sret_eq,
   (hP 248 8 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans h.ptr248_eq,
   (hP 576 16 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans h.ro3e0_eq,
   (hP 592 16 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans h.ro3d0_eq,
   (hP 2032 8 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans h.hpkPtr_eq,
   (hP 2048 8 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans h.zPtr_eq,
   (hP 2064 8 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans h.slot2064,
   (hP 2080 8 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans h.dkPtr_eq,
   (hP 2096 16 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans h.ro3c0_eq,
   (hP 2384 1088 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))).trans h.ct2384_eq,
   (hP 3472 1088 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))).trans h.ct3472_eq,
   fun k => (hP (22528 + 16 * k.val) 16 (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans (h.sHat0 k),
   fun k => (hP (23040 + 16 * k.val) 16 (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans (h.sHat1 k),
   fun k => (hP (23552 + 16 * k.val) 16 (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans (h.sHat2 k)⟩

private theorem stage3BaseInv_of_writeSlice {ab0 sretPtr dkPtr : BitVec 64}
    {dkBs ct1Bs ct2Bs stack val : List (BitVec 8)} {wOff : Nat}
    (h : Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack) (hEnd : wOff + val.length ≤ 25792)
    (hDisj : (144 ≤ wOff ∧ wOff + val.length ≤ 248) ∨ (2112 ≤ wOff ∧ wOff + val.length ≤ 2384) ∨ (4560 ≤ wOff ∧ wOff + val.length ≤ 22528)) :
    Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs (writeSlice stack wOff val) :=
  stage3BaseInv_of_pres h (by rw [writeSlice_length (by have := h.len; omega), h.len]) fun o n _ hO => by
    have hLen := h.len
    by_cases hL : o + n ≤ wOff
    · exact writeSlice_slice_disjoint_left hL (by omega)
    · exact writeSlice_slice_disjoint_right (by omega) (by omega)

private theorem stage3BaseInv_of_symBuf_writes {ab0 sretPtr dkPtr : BitVec 64}
    {dkBs ct1Bs ct2Bs stack stack' : List (BitVec 8)} {sb : SymBuf}
    (h : Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack) (hM : sb.Matches (.init ab0 .full stack'))
    (hSbLen : sb.len = 25792) (hCh : sb.chunk16 = some (vec128At stack))
    (hDisj : ∀ p ∈ sb.cache16, (144 ≤ p.1 ∧ p.1 < 240) ∨ (2112 ≤ p.1 ∧ p.1 < 2384) ∨ (4560 ≤ p.1 ∧ p.1 < 22528)) :
    Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack' := by
  have hLen := h.len
  have hLen' : stack'.length = 25792 := by rcases hM with ⟨bs, hEq, hL, _⟩; injection hEq with _ _ hBs; subst hBs; omega
  refine stage3BaseInv_of_pres h hLen' fun o n hn hO => ?_
  have hNoHit : ∀ p ∈ sb.cache16, ¬(o ≤ p.1 ∧ p.1 < o + n) := fun p hp => by
    have hd := hDisj p hp; omega
  rcases hn with ⟨rfl, hMod8⟩ | ⟨rfl, hMod16⟩ | ⟨rfl, hMod16⟩
  · exact chunk8_preserved_of_symBuf_matches hM hLen hSbLen hCh hMod8 (by omega)
      (lookupNat_none_of_forall_ne fun p hp hEq => by have hd := hDisj p hp; omega)
  · simpa only [Nat.mul_one] using slice_preserved_of_symBuf_matches (m := 1) hM hLen hSbLen hCh hMod16 (by omega)
      (fun p hp => by have := hNoHit p hp; omega)
  · simpa only [show 16 * 68 = 1088 from rfl] using slice_preserved_of_symBuf_matches (m := 68) hM hLen hSbLen hCh hMod16 (by omega)
      (fun p hp => by have := hNoHit p hp; omega)

private theorem allDisjoint_of_forall {clob : List (Nat × Nat)} {qOff qLen : Nat}
    (h : ∀ p ∈ clob, p.1 + p.2 ≤ qOff ∨ qOff + qLen ≤ p.1) : MlKemV5SymEngine.allDisjoint clob qOff qLen = true := by
  unfold MlKemV5SymEngine.allDisjoint; rw [List.all_eq_true]; intro p hp
  exact (MlKemV5SymEngine.disjointRange_iff qOff qLen p.1 p.2).mpr (by have := h p hp; omega)

private theorem stage3BaseInv_of_extBuf_writes {ab0 sretPtr dkPtr : BitVec 64}
    {dkBs ct1Bs ct2Bs stack stack' : List (BitVec 8)} {bases : Nat → BitVec 64} {eb : ExtBuf}
    (h : Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack) (hM : eb.Matches bases (.init ab0 .full stack'))
    (hCb : eb.constBytes = some stack) (hLen : eb.len = 25792)
    (hLo : ∀ p ∈ eb.clobbered, (144 ≤ p.1 ∧ p.1 + p.2 ≤ 248) ∨ (2112 ≤ p.1 ∧ p.1 + p.2 ≤ 2384) ∨ (4560 ≤ p.1 ∧ p.1 + p.2 ≤ 22528)) :
    Stage3BaseInv ab0 sretPtr dkPtr dkBs ct1Bs ct2Bs stack' :=
  stage3BaseInv_of_pres h (by obtain ⟨_, hEq, hL, _⟩ := extBuf_matches_init_elim hM; injection hEq with _ _ hBs; subst hBs; omega) fun o n _ hO =>
    hM.get_untouched hCb (allDisjoint_of_forall fun p hp => by have := hLo p hp; omega)

private theorem polyOnStack_of_extBuf_preserved {ab0 : BitVec 64}
    {stack stack' : List (BitVec 8)} {bases : Nat → BitVec 64} {eb : ExtBuf} {off : Nat} {p : Poly16}
    (hM : eb.Matches bases (.init ab0 .full stack')) (hCb : eb.constBytes = some stack)
    (hD : ∀ q ∈ eb.clobbered, q.1 + q.2 ≤ off ∨ off + 512 ≤ q.1) (hP : PolyOnStack stack off p) : PolyOnStack stack' off p := fun k =>
  (hM.get_untouched hCb (allDisjoint_of_forall fun q hq => by have := hD q hq; omega)).trans (hP k)

private def b33IterArgs (ab0 zetasPtr : BitVec 64) (c : Nat) : List Val :=
  [ .int .w64 (ab0 + BitVec.ofNat 64 (19312 + 32 * c)), .int .w64 zetasPtr, .int .w64 3329#64,
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .int .w64 (BitVec.ofNat 64 (960 + 8 * c)), .int .w64 (ab0 + 3472#64) ]

private theorem arm64WpBlock_br_rw
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' sargsClean : List SymVal} {sbufs sbufs' sbufsClean : List SymBuf} {m : BufMem} {F : SepProp}
    (hBlk : mlkemV5Decaps768_l1.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m) (hArgsEq : nextArgs.map (symEnvGet senv') = sargsClean)
    (hBufsM : ∀ m', SymBufsMatch sbufs' m' → SymBufsMatch sbufsClean m')
    (hCont : ∀ m', SymBufsMatch sbufsClean m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost nextBlk (sargsClean.map (SymVal.eval bases)) []) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost b (sargs.map (SymVal.eval bases)) [] := by
  refine stepBlk_decaps768 b hBlk ?_
  rw [← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map .orig ++ [] from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepMlKemOpsFast hBases hSym hAlloca hStep hMatch fun m' hM' => ?_
  rw [hTerm]; refine arm64WpFuncM_term_br ?_ (hCont m' (hBufsM m' hM'))
  rw [envGetList_map_symVal, hArgsEq]

private theorem arm64WpBlock_br_map_dedup
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId} {mask : List Bool}
    {sargs sargsRaw sargsClean : List SymVal} {sbufs sbufsDedup sbufsClean : List SymBuf} {m : BufMem} {F : SepProp}
    (hBlk : mlkemV5Decaps768_l1.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hMap : stepBrMapDedup symMap allocaMap blk.ops sargs.reverse sbufs nextArgs mask = some (sargsRaw, sbufsDedup))
    (hMatch : SymBufsMatch sbufs m) (hArgsEq : sargsRaw = sargsClean) (hBufsEq : sbufsDedup = sbufsClean)
    (hCont : ∀ m', SymBufsMatch sbufsClean m' →
      (∀ i sb, sbufsClean[i]? = some sb → sb.base = bases i) →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost nextBlk (sargsClean.map (SymVal.eval bases)) []) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost b (sargs.map (SymVal.eval bases)) [] := by
  unfold stepBrMapDedup at hMap
  cases hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | none => rw [hStep] at hMap; cases hMap
  | some p =>
      rw [hStep] at hMap
      have hPair := Option.some.inj hMap
      have hA : nextArgs.map (symEnvGet p.1) = sargsClean := (congrArg Prod.fst hPair).trans hArgsEq
      have hB : dedupSymBufs mask p.2 = sbufsClean := (congrArg Prod.snd hPair).trans hBufsEq
      have hBasesOut := symBufs_dedup_preserves_bases hB (stepMlKemOpsFast_preserves_bases hStep hBases)
      exact arm64WpBlock_br_rw hBlk hTerm hBases hSym hAlloca hStep hMatch hA
        (fun m' hM' => symBufsMatch_dedup hB hM') (fun m' hM' => hCont m' hM' hBasesOut)

local macro "step_wp_br_clean " blkNum:num idxs:term ";"
    symM:ident allM:ident bases:ident hSym:ident hAll:ident
    saIn:ident sbufsIn:ident hBasesIn:ident hMIn:ident
    saOut:ident sbufsOut:ident hBasesOut:ident mOut:ident hMOut:ident
    ";" "[" rws:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    eval_step_map_dedup hMap_ rawA_ sbDed_ : $symM , $allM , (decapsBlk $blkNum).ops , ($saIn).reverse , $sbufsIn , $idxs
    simp_bind hClA_ $saOut : rawA_ using [$rws,*]
    simp_bind hClB_ $sbufsOut : sbDed_ using [$rws,*]
    refine arm64WpBlock_br_map_dedup (bases := $bases) (decaps768_blk_eq $blkNum rfl) rfl $hBasesIn $hSym $hAll hMap_ $hMIn hClA_ hClB_
      fun $mOut $hMOut $hBasesOut => ?_
    clear hMap_ hClA_ hClB_ $hBasesIn $hMIn $saIn $sbufsIn))

private theorem bufCell_read_polyVec128 {base addr : BitVec 64} {stk : List (BitVec 8)} {off : Nat}
    {p : Poly16} (k : Fin 32) (hLen : stk.length = 25792) (hEnd : off + 512 ≤ 25792)
    (hAddr : addr = base + BitVec.ofNat 64 (off + 16 * k.val))
    (hP : (stk.drop (off + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p k))) :
    (BufCell.init base .full stk).read addr .w128 = some (.v128 (PolyVec128 p k)) := by
  rw [bufCell_read_of_addr_eq hAddr (BufCell.read_init_at base .full stk (off + 16 * k.val) .w128 (by omega) (by dsimp [MemW.bytes]; omega))]
  dsimp [MemW.bytes]; rw [hP]; exact congrArg some (val_decodeLE_leBytes128 _)

private theorem polyHybrid_step2 {stk : List (BitVec 8)} {off c : Nat} {pOld pNew : Poly16} {v0 v1 : BitVec 128}
    (hLen : stk.length = 25792) (hEnd : off + 512 ≤ 25792) (hc : c < 16)
    (hv0 : v0 = PolyVec128 pNew ⟨2 * c, by omega⟩) (hv1 : v1 = PolyVec128 pNew ⟨2 * c + 1, by omega⟩)
    (hPrev : ∀ k : Fin 32, (stk.drop (off + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (if k.val < 2 * c then PolyVec128 pNew k else PolyVec128 pOld k))) :
    let stk1 := writeSlice stk (off + 32 * c) (Val.encodeLE .w128 (.v128 v0))
    let stk2 := writeSlice stk1 (off + 32 * c + 16) (Val.encodeLE .w128 (.v128 v1))
    ∀ k : Fin 32, (stk2.drop (off + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (if k.val < 2 * (c + 1) then PolyVec128 pNew k else PolyVec128 pOld k)) := by
  intro stk1 stk2 k
  have hL0 : (Val.encodeLE .w128 (.v128 v0)).length = 16 := leBytes128_len_eq v0
  have hL1 : (Val.encodeLE .w128 (.v128 v1)).length = 16 := leBytes128_len_eq v1
  have hLen1 : stk1.length = 25792 := by rw [writeSlice_length (by omega), hLen]
  by_cases h0 : k.val = 2 * c
  · have hEq : k = ⟨2 * c, by omega⟩ := Fin.ext h0; rw [hEq]; simp only [show 2 * c < 2 * (c + 1) by omega, ↓reduceIte, ← hv0]
    rw [show stk2 = writeSlice stk1 _ _ from rfl, writeSlice_slice_disjoint_left (by omega) (by omega), show off + 16 * (2 * c) = off + 32 * c by omega]
    simpa only [hL0] using writeSlice_slice_eq (bs := stk) (off := off + 32 * c) (val := Val.encodeLE .w128 (.v128 v0)) (by omega)
  · by_cases h1 : k.val = 2 * c + 1
    · have hEq : k = ⟨2 * c + 1, by omega⟩ := Fin.ext h1; rw [hEq]; simp only [show 2 * c + 1 < 2 * (c + 1) by omega, ↓reduceIte, ← hv1]
      rw [show stk2 = writeSlice stk1 _ _ from rfl, show off + 16 * (2 * c + 1) = off + 32 * c + 16 by omega]
      simpa only [hL1] using writeSlice_slice_eq (bs := stk1) (off := off + 32 * c + 16) (val := Val.encodeLE .w128 (.v128 v1)) (by omega)
    · by_cases hlt : k.val < 2 * c
      · simp only [show k.val < 2 * (c + 1) by omega, ↓reduceIte]
        rw [show stk2 = writeSlice stk1 _ _ from rfl, writeSlice_slice_disjoint_left (by omega) (by omega), show stk1 = writeSlice stk _ _ from rfl, writeSlice_slice_disjoint_left (by omega) (by omega)]
        simpa only [hlt, ↓reduceIte] using hPrev k
      · simp only [show ¬(k.val < 2 * (c + 1)) by omega, ↓reduceIte]
        rw [show stk2 = writeSlice stk1 _ _ from rfl, writeSlice_slice_disjoint_right (by omega) (by omega), show stk1 = writeSlice stk _ _ from rfl, writeSlice_slice_disjoint_right (by omega) (by omega)]
        simpa only [hlt, ↓reduceIte] using hPrev k

private theorem polyPrefix_step2 {stk : List (BitVec 8)} {off c : Nat} {p : Poly16} {v0 v1 : BitVec 128}
    (hLen : stk.length = 25792) (hEnd : off + 512 ≤ 25792) (hc : c < 16)
    (hv0 : v0 = PolyVec128 p ⟨2 * c, by omega⟩) (hv1 : v1 = PolyVec128 p ⟨2 * c + 1, by omega⟩)
    (hPrev : ∀ (k : Nat) (hk : k < 2 * c), (stk.drop (off + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨k, by omega⟩))) :
    let stk1 := writeSlice stk (off + 32 * c) (Val.encodeLE .w128 (.v128 v0))
    let stk2 := writeSlice stk1 (off + 32 * c + 16) (Val.encodeLE .w128 (.v128 v1))
    ∀ (k : Nat) (hk : k < 2 * (c + 1)), (stk2.drop (off + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨k, by omega⟩)) := by
  intro stk1 stk2 k hk
  have hL0 : (Val.encodeLE .w128 (.v128 v0)).length = 16 := leBytes128_len_eq v0
  have hL1 : (Val.encodeLE .w128 (.v128 v1)).length = 16 := leBytes128_len_eq v1
  have hLen1 : stk1.length = 25792 := by rw [writeSlice_length (by omega), hLen]
  by_cases h0 : k = 2 * c
  · subst h0; rw [show stk2 = writeSlice stk1 _ _ from rfl, writeSlice_slice_disjoint_left (by omega) (by omega), show off + 16 * (2 * c) = off + 32 * c by omega, ← hv0]
    simpa only [hL0] using writeSlice_slice_eq (bs := stk) (off := off + 32 * c) (val := Val.encodeLE .w128 (.v128 v0)) (by omega)
  · by_cases h1 : k = 2 * c + 1
    · subst h1; rw [show stk2 = writeSlice stk1 _ _ from rfl, show off + 16 * (2 * c + 1) = off + 32 * c + 16 by omega, ← hv1]
      simpa only [hL1] using writeSlice_slice_eq (bs := stk1) (off := off + 32 * c + 16) (val := Val.encodeLE .w128 (.v128 v1)) (by omega)
    · rw [show stk2 = writeSlice stk1 _ _ from rfl, writeSlice_slice_disjoint_left (by omega) (by omega), show stk1 = writeSlice stk _ _ from rfl, writeSlice_slice_disjoint_left (by omega) (by omega)]
      exact hPrev k (by omega)

private theorem wpBlock_of_bufReaches_jump
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {b nb : BlockId} {vs nvs : List Val} {m0 : BufMem} {Q F : SepProp} {P : BufMem → Prop}
    (hPre : Q ⊢ interpBufMem arm64V4Arch.logic m0 ∗ F)
    (hBuf : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => out = .jump nb nvs [] ∧ P m') b vs [] m0 arm64BufRawSem)
    (hNext : ∀ m', P m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost nb nvs []) :
    Q ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost b vs [] :=
  AtomSep.Entails.trans hPre (arm64WpPromotedBlock_of_bufReaches decaps768V5_keptPlan_valid (bufReaches_keptAllocaPlan hBuf)
    (fun nb' nvs' nrs' m' ⟨hEq, hI⟩ => by cases hEq; exact hNext m' hI) (fun _ _ _ ⟨hEq, _⟩ => by cases hEq))

/-- Block `b32 -> b33`: `memcpy` `u_hat[0..2]` (`11984 -> 5808`, 1536 B) and zero `19296..19808`. -/
private theorem b32_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dqCt1 : Dfrac} {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hS2 : Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack 3)
    (hNext : ∀ stack', Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack' 6320 (uHatPoly ct1Bs 1) → PolyOnStack stack' 6832 (uHatPoly ct1Bs 2) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 33 (b33IterArgs (ab 0) zetasPtr 0) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 32
      [.int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)] [] := by
  have hBase0 := stage3BaseInv_of_stage2 hS2
  refine stepBlk_decaps768 32 (decaps768_blk_eq 32 rfl) ?_
  rw [show (decapsBlk 32).ops.map PromotedOp.orig = ((decapsBlk 32).ops.take 8).map .orig ++ (.orig (.call 0 1 [2, 0, 4]) :: (((decapsBlk 32).ops.drop 9).map .orig ++ [])) from rfl]
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  let senv0 : List ExtVal := [.ptr 0 25856, .ptr 0 20832, .ptr 0 21096, .val (.int .w64 zetasPtr)]
  eval_ext_chunked hPre sePre ebPre : ecfgPlain , (fun _ _ => none) , alloca0Ext , ((decapsBlk 32).ops.take 8) , senv0 , []
  have hCallArgs : envGetList (sePre.map (ExtVal.eval bases0)) [2, 0, 4] = [.int .w64 (ab 0 + 5808#64), .int .w64 (ab 0 + 11984#64), .int .w64 1536#64] := by
    dsimp only [envGetList, envGet, sePre, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, Val.asInt, ProofLib.V4.argAt]
    rfl
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv0.map (ExtVal.eval bases0)) _ _)
  refine arm64WpFuncM_step_pure_ext (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl rfl hPre ?_
  refine arm64WpFuncM_call_memcpy_stack_rl hCalls.memcpy_full_ok hab hBase0.len (dstOff := 5808) (srcOff := 11984) (n := 1536) (by decide) (by decide) hCallArgs ?_
  set stack1 := writeSlice stack 5808 ((stack.drop 11984).take 1536)
  have hVL1536 : ((stack.drop 11984).take 1536).length = 1536 := by simp [hBase0.len]
  have hBase1 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack1 := stage3BaseInv_of_writeSlice hBase0 (by rw [hVL1536]; decide) (Or.inr (Or.inr ⟨by decide, by rw [hVL1536]; decide⟩))
  have hUHat1 : ∀ j < 3, PolyOnStack stack1 (5808 + 512 * j) (uHatPoly ct1Bs j) := fun j hj k => by
    have hSl : (stack1.drop 5808).take 1536 = (stack.drop 11984).take 1536 := by simpa only [hVL1536] using writeSlice_slice_eq (bs := stack) (off := 5808) (val := (stack.drop 11984).take 1536) (by rw [hVL1536, hBase0.len]; decide)
    rw [show 5808 + 512 * j + 16 * k.val = 5808 + (512 * j + 16 * k.val) by omega,
        ← MlKemV5SymEngine.slice_of_slice (bs := stack1) (o1 := 5808) (l1 := 1536) (by omega), hSl,
        MlKemV5SymEngine.slice_of_slice (bs := stack) (o1 := 11984) (l1 := 1536) (by omega), show 11984 + (512 * j + 16 * k.val) = 11984 + 512 * j + 16 * k.val by omega]
    exact hS2.uHatDone j hj hj k
  let ebSt1 : ExtBuf := { base := ab 0, len := 25792, constBytes := some stack1, readConst := false }
  let senvPost0 : List ExtVal := .ptr 0 5808 :: sePre
  eval_ext_chunked hPost sePost ebPost : ecfgPlain , (fun _ _ => none) , alloca0Ext , ((decapsBlk 32).ops.drop 9) , senvPost0 , [ebSt1]
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senvPost0.map (ExtVal.eval bases0)) _ _)
  refine arm64WpFuncM_step_single_ext (bases := bases0) rfl rfl rfl hPost rfl
    (by simpa [ebSt1, hBase1.len] using ExtBuf.Matches.init_constBytes (bases := bases0) (base := ab 0) (dq := .full) (bs := stack1) (by rw [hBase1.len]; decide) false) fun stack' _ hCE' => ?_
  have hClob : ∀ p ∈ (ebPost.headD ebSt1).clobbered, 19296 ≤ p.1 ∧ p.1 + p.2 ≤ 19808 := fun p hp => by
    dsimp only [ebPost, List.headD] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPresU : ∀ off, off + 512 ≤ 19296 → ∀ p, PolyOnStack stack1 off p → PolyOnStack stack' off p := fun _ _ _ hP =>
    polyOnStack_of_extBuf_preserved hCE' rfl (fun q hq => Or.inr (by have := hClob q hq; omega)) hP
  refine arm64WpFuncM_term_br (vs := b33IterArgs (ab 0) zetasPtr 0) (by
    dsimp only [envGetList, envGet, sePost, b33IterArgs, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ExtVal.eval, bases0, Nat.mul_zero, Nat.add_zero]
    simp only [evalCorePureOp, Val.asInt, ProofLib.V4.argAt]; rfl)
    (hNext stack' (stage3BaseInv_of_extBuf_writes hBase1 hCE' rfl rfl (fun p hp => Or.inr (Or.inr (by have := hClob p hp; omega))))
      (hPresU 5808 (by decide) _ (hUHat1 0 (by decide))) (hPresU 6320 (by decide) _ (hUHat1 1 (by decide))) (hPresU 6832 (by decide) _ (hUHat1 2 (by decide))))

/-- Pure algebra bridge for `b33` NEON `decompress_4`: matches `KyberDecapsDecrypt0a.hwDecompVec 4`. -/
private theorem b33_hw_decomp4_eq (raw : BitVec 128) (hLt : ∀ i : Fin 8, (lane16 raw i).toNat < 16) :
    simdTrn1_8h (simdUshr4s (simdUmlal4s 633825300261688653372387753992#128 (simdXtn4h raw) (dup4hLow 3329#16)) 4)
      (simdUshr4s (simdUmlal4s 633825300261688653372387753992#128 (simdShrn4h16 raw) (dup4hLow 3329#16)) 4) =
      pack8x16 (fun i => BitVec.ofNat 16 (CryptoGames.MLKEM.decompressCoeff 4 (lane16 raw i).toNat)) := by
  have hUshr : ∀ v, simdUshr4s v 4 = LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdUshr4s v 4 := fun v =>
    ext_lane32 fun i => by simp [lane32_simdUshr4s, LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.lane32_simdUshr4s]
  have hUmlal : ∀ vd vn vm, simdUmlal4s vd vn vm = LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdUmlal4s false vd vn vm := fun vd vn vm =>
    ext_lane32 fun i => by simp [lane32_simdUmlal4s, LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.lane32_simdUmlal4s]
  rw [hUshr, hUshr, hUmlal, hUmlal, show (633825300261688653372387753992#128 : BitVec 128) = LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.dup4x32 8#32 from rfl]
  have hDecomp := LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a.hwDecompVec_eq 4 8#32 raw (dup4hLow 3329#16) rfl (by decide)
  dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a.hwDecompVec] at hDecomp; rw [hDecomp]
  exact ext_lane16 fun i => by simp only [lane16_pack8x16]; exact (neonDecompressLane16_spec (d := 4) (Or.inl rfl) (hLt i)).1

private theorem b33_chunk_decomp4_eq (ct2Bs : List (BitVec 8)) (hLen : ct2Bs.length = 128) (c : Nat) (hc : c < 16) :
    let chunk := (ct2Bs.drop (8 * c)).take 8
    let vRaw0 := pack8x16 (fun i => decodeCoeff16 4 chunk i.val)
    let vRaw1 := pack8x16 (fun i => decodeCoeff16 4 chunk (8 + i.val))
    deserializeChunk16Bytes 4 chunk = AsmCore.leBytes128 vRaw0 ++ AsmCore.leBytes128 vRaw1 ∧
    simdTrn1_8h (simdUshr4s (simdUmlal4s 633825300261688653372387753992#128 (simdXtn4h vRaw0) (dup4hLow 3329#16)) 4)
      (simdUshr4s (simdUmlal4s 633825300261688653372387753992#128 (simdShrn4h16 vRaw0) (dup4hLow 3329#16)) 4) = PolyVec128 (vPoly16 ct2Bs) ⟨2 * c, by omega⟩ ∧
    simdTrn1_8h (simdUshr4s (simdUmlal4s 633825300261688653372387753992#128 (simdXtn4h vRaw1) (dup4hLow 3329#16)) 4)
      (simdUshr4s (simdUmlal4s 633825300261688653372387753992#128 (simdShrn4h16 vRaw1) (dup4hLow 3329#16)) 4) = PolyVec128 (vPoly16 ct2Bs) ⟨2 * c + 1, by omega⟩ := by
  intro chunk vRaw0 vRaw1
  have hChunkLen : chunk.length = 8 := by simp [chunk, hLen]; omega
  have hCoeffToNat : ∀ j < 16, (decodeCoeff16 4 chunk j).toNat = (CryptoGames.MLKEM.byteDecodeRaw 4 ct2Bs).getD (16 * c + j) 0 := fun j hj =>
    decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 4 ct2Bs c j (by decide) hj (by omega) (by omega)
  have hCoeffLt : ∀ j < 16, (decodeCoeff16 4 chunk j).toNat < 16 := fun j hj => by
    have hEqBv : decodeCoeff16 4 chunk j = (decodeCoeff16 4 chunk j &&& 15#16) := BitVec.eq_of_getLsbD_eq fun r hr => by
      rw [BitVec.getLsbD_and]; by_cases hr4 : r < 4
      · have h15 : (15#16 : BitVec 16).getLsbD r = true := by interval_cases r <;> decide
        simp [h15]
      · rw [getLsbD_decodeCoeff16 4 chunk j r (by decide) (by omega)]; simp [show ¬(r < 4) by omega]
    have hT := congrArg BitVec.toNat hEqBv; rw [BitVec.toNat_and, show (15#16 : BitVec 16).toNat = 15 by decide] at hT
    have := Nat.and_le_right (n := (decodeCoeff16 4 chunk j).toNat) (m := 15); omega
  have hHalf : ∀ (off : Nat) (hOff : off = 0 ∨ off = 8),
      let vRaw := pack8x16 (fun i => decodeCoeff16 4 chunk (off + i.val))
      simdTrn1_8h (simdUshr4s (simdUmlal4s 633825300261688653372387753992#128 (simdXtn4h vRaw) (dup4hLow 3329#16)) 4)
        (simdUshr4s (simdUmlal4s 633825300261688653372387753992#128 (simdShrn4h16 vRaw) (dup4hLow 3329#16)) 4) = PolyVec128 (vPoly16 ct2Bs) ⟨2 * c + off / 8, by omega⟩ := fun off hOff => by
    dsimp only; rw [b33_hw_decomp4_eq _ (fun i => by simp only [lane16_pack8x16]; exact hCoeffLt _ (by omega))]
    exact ext_lane16 fun i => by
      have hRawSz : (CryptoGames.MLKEM.byteDecodeRaw 4 ct2Bs).size = 256 := byteDecodeRaw_size 4 ct2Bs
      simp only [lane16_pack8x16, lane16_polyVec128, vPoly16, CryptoGames.MLKEM.decodeAndDecompress, hCoeffToNat (off + i.val) (by omega),
        Array.getD_eq_getD_getElem?, Array.getElem?_map, show 8 * (2 * c + off / 8) + i.val = 16 * c + (off + i.val) by omega,
        Array.getElem?_eq_getElem (by omega : 16 * c + (off + i.val) < (CryptoGames.MLKEM.byteDecodeRaw 4 ct2Bs).size), Option.map_some, Option.getD_some]
  exact ⟨LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a.deserializeChunk16Bytes_eq_leBytes128_pair 4 chunk, by simpa using hHalf 0 (Or.inl rfl), hHalf 8 (Or.inr rfl)⟩

/-- Single iteration of `b33` (`c < 16`): `deserialize_4` + NEON decompress4 into `19296 + 32*c`. -/
private theorem b33_iter_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dqCt1 : Dfrac} {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp} {c : Nat}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hCt1Len : ct1Bs.length = 960) (hCt2Len : ct2Bs.length = 128) (hc : c < 16)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hU0 : PolyOnStack stack 5808 (uHatPoly ct1Bs 0)) (hU1 : PolyOnStack stack 6320 (uHatPoly ct1Bs 1)) (hU2 : PolyOnStack stack 6832 (uHatPoly ct1Bs 2))
    (hVDone : ∀ (k : Nat) (hk : k < 2 * c), (stack.drop (19296 + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (vPoly16 ct2Bs) ⟨k, by omega⟩)))
    (hNext : ∀ stack', Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack' 6320 (uHatPoly ct1Bs 1) → PolyOnStack stack' 6832 (uHatPoly ct1Bs 2) →
      (∀ (k : Nat) (hk : k < 2 * (c + 1)), (stack'.drop (19296 + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (vPoly16 ct2Bs) ⟨k, by omega⟩))) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        if c + 1 < 16 then arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 33 (b33IterArgs (ab 0) zetasPtr (c + 1)) []
        else arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 34 [.int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 33 (b33IterArgs (ab 0) zetasPtr c) [] := by
  have hLen0 := hBase.len
  refine stepBlk_decaps768 33 (decaps768_blk_eq 33 rfl) ?_
  rw [show (decapsBlk 33).ops.map PromotedOp.orig = ((decapsBlk 33).ops.take 6).map .orig ++
    (.orig (.call 10 2 [4, 2, 0]) :: .orig (.pure (.allocaAddr 0 11984) []) :: .orig (.load .w128 0) ::
     .orig (.pure (.allocaAddr 0 12000) []) :: .orig (.load .w128 0) :: (((decapsBlk 33).ops.drop 11).take 30).map .orig ++
     (.orig (.store .w128 0 3) :: (((decapsBlk 33).ops.drop 42).take 2).map .orig ++ (.orig (.store .w128 0 4) :: (((decapsBlk 33).ops.drop 45).map .orig ++ [])))) from rfl]
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  let senv0 : List ExtVal := (b33IterArgs (ab 0) zetasPtr c).reverse.map ExtVal.val
  rw [show (b33IterArgs (ab 0) zetasPtr c).reverse = senv0.map (ExtVal.eval bases0) by simp [senv0, List.map_map, Function.comp_def, ExtVal.eval]]
  eval_ext_chunked hP0 se0 eb0 : ecfgPlain , (fun _ _ => none) , alloca0Ext , ((decapsBlk 33).ops.take 6) , senv0 , []
  refine arm64WpFuncM_step_pure_ext (fun _ _ _ h => by cases h) (alloca0Ext_sound rfl) rfl rfl hP0 ?_
  have hCallArgs : envGetList (se0.map (ExtVal.eval bases0)) [4, 2, 0] = [.int .w64 (ab 0 + BitVec.ofNat 64 (4432 + 8 * c)), .int .w64 8#64, .int .w64 (ab 0 + 11984#64)] := by
    rw [envGetList_map_extVal rfl]; dsimp only [se0, List.map, extEnvGet, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
    refine congrArg₂ List.cons (congrArg (Val.int .w64) ?_) (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl rfl))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
  refine arm64WpFuncM_call_deser4_stack hCalls.deserialize4_ok hab hLen0 (srcOff := 4432 + 8 * c) (dstOff := 11984) (by omega) (by decide) hCallArgs ?_
  have hChunkEq : (stack.drop (4432 + 8 * c)).take 8 = (ct2Bs.drop (8 * c)).take 8 := by
    rw [show 4432 + 8 * c = 3472 + (960 + 8 * c) by omega, ← MlKemV5SymEngine.slice_of_slice (bs := stack) (o1 := 3472) (l1 := 1088) (by omega),
        hBase.ct3472_eq, append_drop_take_hi ct1Bs ct2Bs hCt1Len (by omega), show 960 + 8 * c - 960 = 8 * c by omega]
  set chunk := (ct2Bs.drop (8 * c)).take 8
  set stack1 := writeSlice stack 11984 (deserializeChunk16Bytes 4 ((stack.drop (4432 + 8 * c)).take 8))
  have hDLen : (deserializeChunk16Bytes 4 ((stack.drop (4432 + 8 * c)).take 8)).length = 32 := deserializeChunk16Bytes_length 4 _
  have hLen1 : stack1.length = 25792 := by rw [writeSlice_length (by omega), hLen0]
  have hChunkDeser := b33_chunk_decomp4_eq ct2Bs hCt2Len c hc
  set vRaw0 := pack8x16 (fun i => decodeCoeff16 4 chunk i.val); set vRaw1 := pack8x16 (fun i => decodeCoeff16 4 chunk (8 + i.val))
  have hDeser32 : (stack1.drop 11984).take 32 = AsmCore.leBytes128 vRaw0 ++ AsmCore.leBytes128 vRaw1 := by
    have h1 : (stack1.drop 11984).take 32 = deserializeChunk16Bytes 4 ((stack.drop (4432 + 8 * c)).take 8) := by
      simpa only [hDLen] using writeSlice_slice_eq (bs := stack) (off := 11984) (val := deserializeChunk16Bytes 4 ((stack.drop (4432 + 8 * c)).take 8)) (by omega)
    exact h1.trans (by rw [hChunkEq]; exact hChunkDeser.1)
  have hLoad0Eq : Val.decodeLE .w128 ((stack1.drop 11984).take 16) = .v128 vRaw0 := by
    have hT := congrArg (List.take 16) hDeser32
    rw [List.take_take, Nat.min_eq_left (by decide), List.take_append_of_le_length (by rw [leBytes128_len_eq]), List.take_of_length_le (l := AsmCore.leBytes128 vRaw0) (by rw [leBytes128_len_eq])] at hT
    rw [hT]; exact val_decodeLE_leBytes128 vRaw0
  have hLoad1Eq : Val.decodeLE .w128 ((stack1.drop 12000).take 16) = .v128 vRaw1 := by
    have hD := congrArg (List.drop 16) hDeser32
    rw [List.drop_take, List.drop_drop, List.drop_append_of_le_length (by rw [leBytes128_len_eq]), List.drop_of_length_le (l := AsmCore.leBytes128 vRaw0) (by rw [leBytes128_len_eq]), List.nil_append] at hD
    rw [hD]; exact val_decodeLE_leBytes128 vRaw1
  refine arm64WpFuncM_pure ?_; dsimp only [evalCorePureOp, envGetList]
  refine arm64WpFuncM_load_buf (off := 11984) (by omega) (by dsimp [MemW.bytes]; omega) rfl ?_
  dsimp only [MemW.bytes]; rw [hLoad0Eq]
  refine arm64WpFuncM_pure ?_; dsimp only [evalCorePureOp, envGetList]
  refine arm64WpFuncM_load_buf (off := 12000) (by omega) (by dsimp [MemW.bytes]; omega) rfl ?_
  dsimp only [MemW.bytes]; rw [hLoad1Eq]
  have hHw0 := hChunkDeser.2.1; have hHw1 := hChunkDeser.2.2
  generalize hv0 : vRaw0 = vr0; generalize hv1 : vRaw1 = vr1
  rw [show pack8x16 (fun i => decodeCoeff16 4 ((ct2Bs.drop (8 * c)).take 8) i.val) = vr0 from hv0] at hHw0
  rw [show pack8x16 (fun i => decodeCoeff16 4 ((ct2Bs.drop (8 * c)).take 8) (8 + i.val)) = vr1 from hv1] at hHw1
  generalize ho0 : PolyVec128 (vPoly16 ct2Bs) ⟨2 * c, by omega⟩ = out0 at hHw0
  generalize ho1 : PolyVec128 (vPoly16 ct2Bs) ⟨2 * c + 1, by omega⟩ = out1 at hHw1
  let senv11 : List ExtVal := .val (.v128 vr1) :: .ptr 0 12000 :: .val (.v128 vr0) :: .ptr 0 11984 :: se0
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv11.map (ExtVal.eval bases0)) _ _)
  eval_ext_chunked hP1 se1 eb1 : ecfgPlain , (fun _ _ => none) , (fun _ _ => none) , (((decapsBlk 33).ops.drop 11).take 30) , senv11 , []
  refine arm64WpFuncM_step_pure_ext (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl rfl hP1 ?_
  refine arm64WpFuncM_store_stack (off := 19296 + 32 * c) (v := .v128 out0) hLen1 (by dsimp [MemW.bytes]; omega)
    (by rw [envGet_map_extVal rfl]; dsimp only [se1, extEnvGet, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, val_as64_w64, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
        rw [BitVec.add_assoc, show 19312 + 32 * c = (19296 + 32 * c) + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc, show (BitVec.ofNat 64 16 + 18446744073709551600#64) = 0#64 by decide, BitVec.add_zero])
    (by rw [envGet_map_extVal rfl]; dsimp only [se1, extEnvGet, ExtVal.eval, bases0, evalCorePureOp, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]; exact congrArg Val.v128 hHw0) ?_
  set stack2 := writeSlice stack1 (19296 + 32 * c) (Val.encodeLE .w128 (.v128 out0))
  have hLen2 : stack2.length = 25792 := by rw [writeSlice_length (by rw [Val.encodeLE_length]; dsimp [MemW.bytes]; omega), hLen1]
  eval_ext_chunked hP2 se2 eb2 : ecfgPlain , (fun _ _ => none) , (fun _ _ => none) , (((decapsBlk 33).ops.drop 42).take 2) , se1 , []
  refine arm64WpFuncM_step_pure_ext (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl rfl hP2 ?_
  refine arm64WpFuncM_store_stack (off := 19312 + 32 * c) (v := .v128 out1) hLen2 (by dsimp [MemW.bytes]; omega)
    (by rw [envGet_map_extVal rfl]; dsimp only [se2, extEnvGet, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, val_as64_w64, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
        rw [BitVec.add_assoc, BitVec.add_assoc, show (18446744073709551600#64 + 16#64 : BitVec 64) = 0#64 by decide, BitVec.add_zero])
    (by rw [envGet_map_extVal rfl]; dsimp only [se2, extEnvGet, ExtVal.eval, bases0, evalCorePureOp, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]; exact congrArg Val.v128 hHw1) ?_
  set stack3 := writeSlice stack2 (19312 + 32 * c) (Val.encodeLE .w128 (.v128 out1))
  eval_ext_chunked hP3 se3 eb3 : ecfgPlain , (fun _ _ => none) , (fun _ _ => none) , ((decapsBlk 33).ops.drop 45) , se2 , []
  refine arm64WpFuncM_step_pure_ext (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl rfl hP3 ?_
  have hE16 : ∀ v : BitVec 128, (Val.encodeLE .w128 (.v128 v)).length = 16 := fun _ => Val.encodeLE_length _ _
  have hBase3 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack3 :=
    stage3BaseInv_of_writeSlice (stage3BaseInv_of_writeSlice (stage3BaseInv_of_writeSlice hBase (by omega) (Or.inr (Or.inr ⟨by decide, by omega⟩)))
      (by rw [hE16]; omega) (Or.inr (Or.inr ⟨by omega, by rw [hE16]; omega⟩)))
      (by rw [hE16]; omega) (Or.inr (Or.inr ⟨by omega, by rw [hE16]; omega⟩))
  have hPresU : ∀ off p, off + 512 ≤ 11984 → PolyOnStack stack off p → PolyOnStack stack3 off p := fun _ _ hLt hP =>
    polyOnStack_writeSlice_disjoint_left (polyOnStack_writeSlice_disjoint_left (polyOnStack_writeSlice_disjoint_left hP hLt (by omega)) (by omega) (by omega)) (by omega) (by omega)
  have hVDone' := polyPrefix_step2 (off := 19296) hLen1 (by decide) hc ho0.symm ho1.symm fun k hk => (writeSlice_slice_disjoint_right (by omega) (by omega)).trans (hVDone k hk)
  rw [show 19296 + 32 * c + 16 = 19312 + 32 * c by omega] at hVDone'
  have hNextOff : BitVec.ofNat 64 (960 + 8 * c) + 8#64 = BitVec.ofNat 64 (960 + 8 * (c + 1)) := by rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hCond33 : envGet (se3.map (ExtVal.eval bases0)) 0 = .bool (decide (c + 1 < 16)) := by
    rw [envGet_map_extVal rfl]; dsimp only [se3, extEnvGet, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, evalCmpPred, val_asInt_w64, val_asInt_w32, val_asBool_bool, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
    congr 1; rw [hNextOff, show BitVec.ofNat 64 (960 + 8 * (c + 1)) - 1088#64 = BitVec.ofNat 64 (8 * (c + 1)) - BitVec.ofNat 64 (8 * 16) by
      rw [show (1088#64 : BitVec 64) = 960#64 + BitVec.ofNat 64 (8 * 16) by decide, BitVec.ofNat_add]; bv_omega]
    exact cond_mul_succ_lt16 8 (by decide) (by decide) hc
  rw [show (decapsBlk 33).term = .condBr 0 33 [1, 51, 50, 49, 48, 47, 27, 45] 34 [51, 49, 48, 47] from rfl]
  refine arm64WpFuncM_term_condBr hCond33 ?_
  have hCont := hNext stack3 hBase3 (hPresU 5808 _ (by decide) hU0) (hPresU 6320 _ (by decide) hU1) (hPresU 6832 _ (by decide) hU2) hVDone'
  by_cases hLt : c + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte] at hCont ⊢
    have hNextPtr : ab 0 + BitVec.ofNat 64 (19312 + 32 * c) + 32#64 = ab 0 + BitVec.ofNat 64 (19312 + 32 * (c + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
    rw [show envGetList (se3.map (ExtVal.eval bases0)) [1, 51, 50, 49, 48, 47, 27, 45] = b33IterArgs (ab 0) zetasPtr (c + 1) by
      rw [envGetList_map_extVal rfl]; dsimp only [se3, b33IterArgs, List.map, extEnvGet, ExtVal.eval, bases0, evalCorePureOp, evalBinOp, val_asInt_w64, val_asInt_w32, ProofLib.V4.argAt_zero, ProofLib.V4.argAt_succ]
      simp only [hNextPtr, hNextOff]]
    exact hCont
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢; exact hCont

/-- Full Stage 3A (`b32 -> b33 (16 iters) -> b34`): copies `u_hat[0..2]` to `5808..7344` and decodes `v` into `19296..19808`. -/
private theorem b32_b33_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dqCt1 : Dfrac} {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hCt1Len : ct1Bs.length = 960) (hCt2Len : ct2Bs.length = 128)
    (hS2 : Stage2StackInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack 3)
    (hNext : ∀ stack', Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack' 6320 (uHatPoly ct1Bs 1) →
      PolyOnStack stack' 6832 (uHatPoly ct1Bs 2) → PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 34 [.int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 32 [.int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)] [] := by
  refine b32_ok hCalls hab hS2 fun stack0 hBase0 hU0 hU1 hU2 => ?_
  suffices hLoop : ∀ rem c stk, (hSum : c + rem = 16) → (hPos : 0 < rem) → Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk →
      PolyOnStack stk 5808 (uHatPoly ct1Bs 0) → PolyOnStack stk 6320 (uHatPoly ct1Bs 1) → PolyOnStack stk 6832 (uHatPoly ct1Bs 2) →
      (∀ (k : Nat) (hk : k < 2 * c), (stk.drop (19296 + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (vPoly16 ct2Bs) ⟨k, by omega⟩))) →
      (ptsTo (ab 0) .full stk ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 33 (b33IterArgs (ab 0) zetasPtr c) [] from
    hLoop 16 0 stack0 rfl (by decide) hBase0 hU0 hU1 hU2 (fun _ hk => by omega)
  intro rem; induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ r ih =>
    intro c stk hSum _ hB h0 h1 h2 hVD
    refine b33_iter_ok hCalls hab hCt1Len hCt2Len (by omega) hB h0 h1 h2 hVD fun stk' hB' h0' h1' h2' hVD' => ?_
    by_cases hLt : c + 1 < 16
    · simp only [hLt, ↓reduceIte]; exact ih (c + 1) stk' (by omega) (by omega) hB' h0' h1' h2' hVD'
    · simp only [hLt, ↓reduceIte]; exact hNext stk' hB' h0' h1' h2' (fun k => hVD' k.val (by omega))

/-! ### Section 5B: Rank-3 NTT Dot Product (`b34..b43 -> b44`: `s_hat · u_hat` at `20832..21344`) -/

private def zetaWord16Walk : Nat → List (BitVec 8) → Bool
  | _, [] => true
  | k, b0 :: b1 :: rest =>
      let w := AsmCore.word16OfBytesLE [b0, b1] 0
      (w == montZetaAt k) &&
      !(((w.zeroExtend 64).truncate 32) - 32768#32 == 0#32) &&
      zetaWord16Walk (k + 1) rest
  | _, [_] => false

private theorem zetaWord16Walk_spec : ∀ (k : Nat) (bs : List (BitVec 8)),
    zetaWord16Walk k bs = true →
    ∀ (j : Nat), 2 * j + 1 < bs.length →
      let w := AsmCore.word16OfBytesLE bs (2 * j)
      w = montZetaAt (k + j) ∧
      ((((w.zeroExtend 64).truncate 32) - 32768#32) == 0#32) = false
  | _, [], _, _, hj => by simp at hj
  | _, [_], h, _, _ => by simp [zetaWord16Walk] at h
  | k, b0 :: b1 :: rest, h, 0, _ => by
      simp only [zetaWord16Walk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      have hW : AsmCore.word16OfBytesLE (b0 :: b1 :: rest) 0 = AsmCore.word16OfBytesLE [b0, b1] 0 := rfl
      rw [Nat.mul_zero, hW, Nat.add_zero]
      exact ⟨h.1.1, h.1.2⟩
  | k, b0 :: b1 :: rest, h, j + 1, hj => by
      simp only [zetaWord16Walk, Bool.and_eq_true] at h
      have hRec := zetaWord16Walk_spec (k + 1) rest h.2 j (by simp at hj; omega)
      have hW : AsmCore.word16OfBytesLE (b0 :: b1 :: rest) (2 * (j + 1)) = AsmCore.word16OfBytesLE rest (2 * j) := by
        simp only [AsmCore.word16OfBytesLE, show 2 * (j + 1) = (2 * j) + 2 by omega,
          show 2 * j + 2 + 1 = (2 * j + 1) + 2 by omega, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [hW, show k + (j + 1) = k + 1 + j by omega]
      exact hRec

set_option maxRecDepth 2048 in
private theorem zetaWord16Walk_ok : zetaWord16Walk 0 zetasAtom.bytes = true := rfl

private theorem zeta16_read_ne {zetasPtr addr : BitVec 64} {dqZ : Dfrac} {idx : Nat}
    (hIdx : idx < 128) (hAddr : addr = zetasPtr + BitVec.ofNat 64 (2 * idx)) :
    (BufCell.init zetasPtr dqZ zetasAtom.bytes).read addr .w16 =
      some (.int .w16 (zetaTableAt idx)) ∧
    ((((zetaTableAt idx).zeroExtend 64).truncate 32) - 32768#32 == 0#32) = false := by
  have hZLen : zetasAtom.bytes.length = 256 := zetasAtom_bytes_len
  have h := zetaWord16Walk_spec 0 zetasAtom.bytes zetaWord16Walk_ok idx (by omega)
  rw [Nat.zero_add] at h
  have hW : AsmCore.word16OfBytesLE zetasAtom.bytes (2 * idx) = zetaTableAt idx := by
    rw [h.1, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt_eq_zetasTimesMontgomeryR hIdx,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetasTimesMontgomeryR_getD hIdx]
  refine ⟨?_, by rw [← hW]; exact h.2⟩
  rw [← hW]
  exact bufCell_read_of_addr_eq hAddr (BufCell.read_init_w16 zetasPtr dqZ zetasAtom.bytes _ (by omega) (by omega))

private def sHatAt (dkBs : List (BitVec 8)) : Nat → Poly16
  | 0 => sHatPoly (dkBs.take 384)
  | 1 => sHatPoly ((dkBs.drop 384).take 384)
  | _ => sHatPoly ((dkBs.drop 768).take 384)

private def dotPoly16 (dkBs ct1Bs : List (BitVec 8)) : Poly16 :=
  polyAdd16
    (polyAdd16 (neonPolyNttMul16 (sHatPoly (dkBs.take 384)) (uHatPoly ct1Bs 0))
      (neonPolyNttMul16 (sHatPoly ((dkBs.drop 384).take 384)) (uHatPoly ct1Bs 1)))
    (neonPolyNttMul16 (sHatPoly ((dkBs.drop 768).take 384)) (uHatPoly ct1Bs 2))

private def DotAccSpills (stack : List (BitVec 8)) (acc : Poly16) : Prop :=
  ∀ k : Fin 13, (stack.drop (2368 - 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 acc ⟨k.val, by omega⟩))

private theorem polyOnStack_of_lookup_list {sb : SymBuf} {ab0 : BitVec 64} {stack' : List (BitVec 8)}
    {off : Nat} {p : Poly16}
    (hM : sb.Matches (.init ab0 .full stack'))
    (hLk : List.ofFn (fun k : Fin 32 => lookupNat sb.cache16 (off + 16 * k.val)) =
           List.ofFn (fun k : Fin 32 => some (PolyVec128 p k))) :
    PolyOnStack stack' off p := fun k => by
  have hEq := congrArg (fun l => l[k.val]?) hLk
  simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] at hEq
  exact (hM.get_cache16 hEq).2.2

private theorem dotAccSpills_of_lookup_list {sb : SymBuf} {ab0 : BitVec 64} {stack' : List (BitVec 8)}
    {acc : Poly16}
    (hM : sb.Matches (.init ab0 .full stack'))
    (hLk : List.ofFn (fun k : Fin 13 => lookupNat sb.cache16 (2368 - 16 * k.val)) =
           List.ofFn (fun k : Fin 13 => some (PolyVec128 acc ⟨k.val, by omega⟩))) :
    DotAccSpills stack' acc := fun k => by
  have hEq := congrArg (fun l => l[k.val]?) hLk
  simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] at hEq
  exact (hM.get_cache16 hEq).2.2

private theorem dotAccSpills_zero_of_lookup_list {sb : SymBuf} {ab0 : BitVec 64} {stack' : List (BitVec 8)}
    (hM : sb.Matches (.init ab0 .full stack'))
    (hLk : List.ofFn (fun k : Fin 13 => lookupNat sb.cache16 (2368 - 16 * k.val)) =
           List.replicate 13 (some 0#128)) :
    DotAccSpills stack' zeroPoly16 := fun k => by
  rw [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.polyVec128_zeroPoly16]
  have hEq := congrArg (fun l => l[k.val]?) hLk
  simp only [List.getElem?_ofFn, List.getElem?_replicate, k.isLt, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hEq
  exact (hM.get_cache16 hEq).2.2

private def dotBaseTail (ab0 zetasPtr : BitVec 64) (i : Nat) (acc : Poly16) : List Val :=
  [ .int .w64 (ab0 + BitVec.ofNat 64 (22528 + 512 * i)), .int .w64 zetasPtr,
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .v128 0#128, .v128 (PolyVec128 acc ⟨31, by decide⟩), .int .w64 (zetasPtr + 134#64),
    .v128 (PolyVec128 acc ⟨24, by decide⟩), .v128 (PolyVec128 acc ⟨25, by decide⟩),
    .v128 (PolyVec128 acc ⟨26, by decide⟩), .v128 (PolyVec128 acc ⟨27, by decide⟩),
    .int .w64 (ab0 + BitVec.ofNat 64 (5808 + 512 * i)),
    .v128 (PolyVec128 acc ⟨23, by decide⟩), .v128 (PolyVec128 acc ⟨28, by decide⟩),
    .v128 (PolyVec128 acc ⟨29, by decide⟩), .v128 (PolyVec128 acc ⟨13, by decide⟩),
    .v128 (PolyVec128 acc ⟨14, by decide⟩), .v128 (PolyVec128 acc ⟨17, by decide⟩),
    .v128 (PolyVec128 acc ⟨18, by decide⟩), .v128 (PolyVec128 acc ⟨19, by decide⟩),
    .v128 (PolyVec128 acc ⟨20, by decide⟩), .v128 (PolyVec128 acc ⟨15, by decide⟩),
    .v128 (PolyVec128 acc ⟨16, by decide⟩), .v128 (PolyVec128 acc ⟨21, by decide⟩),
    .v128 (PolyVec128 acc ⟨22, by decide⟩), .v128 (PolyVec128 acc ⟨30, by decide⟩),
    .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab0 + 11984#64) ]

private def b36EntryArgs (ab0 zetasPtr : BitVec 64) (i : Nat) (acc : Poly16) : List Val :=
  .int .w64 (BitVec.ofNat 64 i) :: dotBaseTail ab0 zetasPtr i acc

private def b42EntryArgs (ab0 zetasPtr : BitVec 64) (i : Nat) (acc : Poly16) : List Val :=
  .int .w64 (BitVec.ofNat 64 (i + 1)) :: dotBaseTail ab0 zetasPtr i acc

private def b37EntryArgs (ab0 zetasPtr : BitVec 64) (i c : Nat) (acc : Poly16) : List Val :=
  b42EntryArgs ab0 zetasPtr i acc ++
    [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)) ]

private def stackZetasBases (ab0 zetasPtr : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k = 0 then ab0 else zetasPtr

private def allocaMap0 : AllocaId → Option SymVal :=
  fun s => if s = 0 then some (.ptr 0 0) else none

private theorem allocaMap0_ok (ab : AllocaId → BitVec 64) (zetasPtr : BitVec 64) :
    ∀ slot sv, allocaMap0 slot = some sv → sv.eval (stackZetasBases (ab 0) zetasPtr) = .int .w64 (ab slot) := by
  intro slot sv h; dsimp only [allocaMap0] at h
  split_ifs at h with hs; cases h; rw [hs]; rfl

private theorem symBuf_zetas_init (zetasPtr : BitVec 64) (dqZ : Dfrac) :
    SymBuf.Matches
      { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] }
      (.init zetasPtr dqZ zetasAtom.bytes) :=
  ⟨zetasAtom.bytes, rfl, zetasAtom_bytes_len, by dsimp only; decide,
    (fun _ h => by cases h; rfl), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h)⟩

private theorem stackZetas_bases_ok (ab0 zetasPtr : BitVec 64) (dqZ : Dfrac) (ch : Option (Nat → BitVec 128)) :
    ∀ idx sb,
      ([{ base := ab0, len := 25792, dq := .full, constBytes := none, chunk16 := ch, cache16 := [], cache8 := [] },
        { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] }] : List SymBuf)[idx]? = some sb →
      sb.base = stackZetasBases ab0 zetasPtr idx := by
  intro idx sb h
  rcases idx with _ | _ | idx
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
  · simp at h

private theorem symBufsMatch_stackZetas_elim {sb0 sb1 : SymBuf} {m : BufMem} {ab0 zetasPtr : BitVec 64} {dqZ : Dfrac}
    (hB0 : sb0.base = ab0) (hD0 : sb0.dq = .full)
    (hB1 : sb1.base = zetasPtr) (hD1 : sb1.dq = dqZ) (hC1 : sb1.constBytes = some zetasAtom.bytes)
    (hM : SymBufsMatch [sb0, sb1] m) :
    ∃ stack', m = [.init ab0 .full stack', .init zetasPtr dqZ zetasAtom.bytes] ∧ sb0.Matches (.init ab0 .full stack') := by
  rcases symBufsMatch_cons_elim hM with ⟨c0, m1, rfl, hC0, hM1⟩
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, m2, rfl, hC1', hM2⟩
  have hNil := symBufsMatch_nil_elim hM2; subst hNil
  have hC0S := hC0
  rcases hC0 with ⟨stack', rfl, _, _, _, _, _, _⟩
  rcases hC1' with ⟨zBs', rfl, _, _, hZCb, _, _, _⟩
  have hZEq : zBs' = zetasAtom.bytes := hZCb zetasAtom.bytes hC1
  subst hZEq; rw [hB0, hD0] at hC0S ⊢; rw [hB1, hD1]
  exact ⟨stack', rfl, hC0S⟩

private def listHeadSymBuf : List SymBuf → SymBuf
  | sb :: _ => sb
  | [] => { base := 0#64, len := 0 }

private theorem mem_cache16_of_keys_all {cache : List (Nat × BitVec 128)} {pred : Nat → Bool}
    (hAll : (cache.map Prod.fst).all pred = true) :
    ∀ p ∈ cache, pred p.1 = true :=
  fun p hp => List.all_eq_true.mp hAll p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)

local macro "step_zeta16_guard " blk:num "," aIdx:num "," hR:term "," zV:term "," hNe:term "," errBlk:num "," nxtBlk:num "," idxs:term "," sIn:term "," aOut:ident : tactic =>
  `(tactic| (
    refine BufReaches.step_blk_eq (decaps768_blk_eq $blk (by decide)) rfl ?_
    rw [← List.map_reverse]
    buf_pure_load $blk, 0, 2, .w16, $aIdx, 1, $hR, $sIn, seA_
    buf_pure_tail $blk, 3, (SymVal.val (.int .w16 $zV) :: seA_), seB_
    extract_senv_let hC_ c_ : seB_ , [2]
    extract_senv_let hA_ $aOut : seB_ , $idxs
    dsimp only [evalPromotedOps]
    rw [show (decapsBlk $blk).term = .condBr 2 $errBlk [] $nxtBlk $idxs from rfl]
    dsimp only [evalPromotedTerm]
    rw [show (envGet (seB_.map (SymVal.eval (fun _ => 0#64))) 2).asBool = false by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hC_)]
      dsimp only [SymVal.eval, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, Val.asBool]; exact $hNe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine BufFuncMReaches.ret ?_; dsimp only
    rw [envGetList_map_symVal, hA_]))

set_option maxRecDepth 2048 in
private theorem b34_b35_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr : BitVec 64} {dqZ : Dfrac}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hSym11 : symAddr 11 = zetasPtr + 134#64)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hU0 : PolyOnStack stack 5808 (uHatPoly ct1Bs 0))
    (hU1 : PolyOnStack stack 6320 (uHatPoly ct1Bs 1))
    (hU2 : PolyOnStack stack 6832 (uHatPoly ct1Bs 2))
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs))
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack' 6320 (uHatPoly ct1Bs 1) →
      PolyOnStack stack' 6832 (uHatPoly ct1Bs 2) → PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      DotAccSpills stack' zeroPoly16 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 36
        (b36EntryArgs (ab 0) zetasPtr 0 zeroPoly16) []
        [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 34
      [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []
      [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let symMap11 : SymId → Option SymVal := fun s => if s = 11 then some (.val (.int .w64 (zetasPtr + 134#64))) else none
  let bases := stackZetasBases (ab 0) zetasPtr
  have hSymOk : ∀ s sv, symMap11 s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv h; dsimp only [symMap11] at h; split_ifs at h with hs; cases h; rw [hs, hSym11]; rfl
  let sbufs0 : List SymBuf :=
    [ { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (vec128At stack), cache16 := [], cache8 := [] },
      { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ]
  have hBases0 := stackZetas_bases_ok (ab 0) zetasPtr dqZ (some (vec128At stack))
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] :=
    symBufsMatch_cons (symBuf_stack_init (ab 0) stack hBase.len) (symBufsMatch_cons (symBuf_zetas_init zetasPtr dqZ) symBufsMatch_nil)
  let sargs34 : List SymVal := [.val (.int .w64 zetasPtr), .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]
  rw [show [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] =
    sargs34.map (SymVal.eval bases) from rfl]
  eval_step_map_dedup hMap34 rawA35 sb34 : symMap11 , allocaMap0 , (decapsBlk 34).ops , sargs34.reverse , sbufs0 ,
    [82, 80, 92, 91, 90, 89, 88, 19, 79, 13, 17, 77, 10, 1, 4, 7, 75, 73, 71]
  refine bufReaches_br_map_dedup (decaps768_blk_eq 34 rfl) rfl hBases0 hSymOk (allocaMap0_ok ab zetasPtr) hMap34 hMatch0 rfl rfl fun m35 hM35 hBases35 => ?_
  eval_step_map_dedup hMap35 rawA36 sb35 : symMap11 , allocaMap0 , (decapsBlk 35).ops , rawA35.reverse , sb34 ,
    [56, 55, 54, 53, 52, 51, 50, 0, 48, 15, 47, 12, 46, 45, 44, 6, 9, 33, 30, 43, 24, 42, 21, 36, 27, 41, 18, 2, 40, 39, 38]
  refine bufReaches_br_map_dedup (decaps768_blk_eq 35 rfl) rfl hBases35 hSymOk (allocaMap0_ok ab zetasPtr) hMap35 hM35 rfl rfl fun m36 hM36 _ => ?_
  rcases symBufsMatch_stackZetas_elim rfl rfl rfl rfl rfl hM36 with ⟨stack', rfl, hC0⟩
  have hKeys35 := mem_cache16_of_keys_all (cache := (listHeadSymBuf sb35).cache16)
    (pred := fun a => (2176 ≤ a && a < 2384) || (20832 ≤ a && a < 21344)) rfl
  have hDisj : ∀ p ∈ (listHeadSymBuf sb35).cache16,
      (144 ≤ p.1 ∧ p.1 < 240) ∨ (2112 ≤ p.1 ∧ p.1 < 2384) ∨ (4560 ≤ p.1 ∧ p.1 < 22528) := by
    intro p hp; have h := hKeys35 p hp; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  have hPres : ∀ off p, off % 16 = 0 → off + 512 ≤ 20832 → 2384 ≤ off → PolyOnStack stack off p → PolyOnStack stack' off p := fun off p hM hHi hLo hP =>
    polyOnStack_of_symBuf_preserved hC0 hBase.len rfl rfl hM (by omega)
      (fun q hq => by have h := hKeys35 q hq; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega) hP
  have hSpills' : DotAccSpills stack' zeroPoly16 := dotAccSpills_zero_of_lookup_list hC0 rfl
  have hArgs36 : rawA36.map (SymVal.eval bases) = b36EntryArgs (ab 0) zetasPtr 0 zeroPoly16 := by
    dsimp only [rawA36, b36EntryArgs, dotBaseTail, List.map, SymVal.eval, bases, stackZetasBases, ProofLib.V4.evalBinOp]
    simp only [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.polyVec128_zeroPoly16,
      Nat.mul_zero, Nat.add_zero, BitVec.zero_or, ↓reduceIte,
      show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero,
      show BitVec.zeroExtend W.w64.bits 62209#32 = 62209#64 by decide,
      show BitVec.zeroExtend W.w64.bits 3329#32 = 3329#64 by decide]
  rw [hArgs36]
  exact hNext stack' (stage3BaseInv_of_symBuf_writes hBase hC0 rfl rfl hDisj)
    (hPres 5808 _ (by decide) (by decide) (by decide) hU0) (hPres 6320 _ (by decide) (by decide) (by decide) hU1)
    (hPres 6832 _ (by decide) (by decide) (by decide) hU2) (hPres 19296 _ (by decide) (by decide) (by decide) hV) hSpills'

set_option maxRecDepth 1024 in
private theorem b36_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr : BitVec 64} {dqZ : Dfrac} {i : Nat} {acc : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hU0 : PolyOnStack stack 5808 (uHatPoly ct1Bs 0))
    (hU1 : PolyOnStack stack 6320 (uHatPoly ct1Bs 1))
    (hU2 : PolyOnStack stack 6832 (uHatPoly ct1Bs 2))
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs))
    (hSpills : DotAccSpills stack acc)
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack' 6320 (uHatPoly ct1Bs 1) →
      PolyOnStack stack' 6832 (uHatPoly ct1Bs 2) → PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      DotAccSpills stack' acc →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 37
        (b37EntryArgs (ab 0) zetasPtr i 0 acc) []
        [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 36
      (b36EntryArgs (ab 0) zetasPtr i acc) []
      [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let bases := stackZetasBases (ab 0) zetasPtr
  let sbufs0 : List SymBuf :=
    [ { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (vec128At stack), cache16 := [], cache8 := [] },
      { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ]
  have hBases0 := stackZetas_bases_ok (ab 0) zetasPtr dqZ (some (vec128At stack))
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] :=
    symBufsMatch_cons (symBuf_stack_init (ab 0) stack hBase.len) (symBufsMatch_cons (symBuf_zetas_init zetasPtr dqZ) symBufsMatch_nil)
  let sargs36 : List SymVal := (b36EntryArgs (ab 0) zetasPtr i acc).map SymVal.val
  rw [show b36EntryArgs (ab 0) zetasPtr i acc = sargs36.map (SymVal.eval bases) by
    simp [sargs36, List.map_map, Function.comp_def, SymVal.eval]]
  eval_step_chunked hStep36 se36 sb36 : (fun _ => none) , allocaMap0 , (decapsBlk 36).ops , sargs36.reverse , sbufs0
  extract_senv_let hRaw37 rawA37 : se36 ,
    [34, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36, 32]
  refine bufReaches_br_rw (decaps768_blk_eq 36 rfl) rfl hBases0 (fun _ _ h => by cases h)
    (allocaMap0_ok ab zetasPtr) hStep36 hMatch0 hRaw37 rfl fun m37 hM37 => ?_
  rcases symBufsMatch_stackZetas_elim rfl rfl rfl rfl rfl hM37 with ⟨stack', rfl, hC0⟩
  have hCacheRange : ∀ p ∈ (listHeadSymBuf sb36).cache16, 11984 ≤ p.1 ∧ p.1 < 12496 := fun p hp => by
    have h := mem_cache16_of_keys_all (cache := (listHeadSymBuf sb36).cache16) (pred := fun a => 11984 ≤ a && a < 12496) rfl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  have hBase' := stage3BaseInv_of_symBuf_writes hBase hC0 rfl rfl
    (fun p hp => Or.inr (Or.inr ⟨by have := (hCacheRange p hp).1; omega, by have := (hCacheRange p hp).2; omega⟩))
  have hPresLeft : ∀ off p, off % 16 = 0 → off + 512 ≤ 11984 → PolyOnStack stack off p → PolyOnStack stack' off p := fun off p hM hHi hP =>
    polyOnStack_of_symBuf_preserved hC0 hBase.len rfl rfl hM (by omega)
      (fun q hq => Or.inr (by have := (hCacheRange q hq).1; omega)) hP
  have hV' := polyOnStack_of_symBuf_preserved hC0 hBase.len rfl rfl (by decide) (by decide)
    (fun q hq => Or.inl (by have := (hCacheRange q hq).2; omega)) hV
  have hSpills' : DotAccSpills stack' acc := fun k => by
    simpa only [Nat.mul_one] using (slice_preserved_of_symBuf_matches hC0 hBase.len rfl rfl (off := 2368 - 16 * k.val)
      (m := 1) (by omega) (by omega) (fun q hq => Or.inr (by have := (hCacheRange q hq).1; omega))).trans (hSpills k)
  have hIncI : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [← BitVec.ofNat_add]
  have hArgs37 : rawA37.map (SymVal.eval bases) = b37EntryArgs (ab 0) zetasPtr i 0 acc := by
    dsimp only [rawA37, b37EntryArgs, b42EntryArgs, dotBaseTail, List.append, List.map, SymVal.eval, bases, ProofLib.V4.evalBinOp]
    simp only [hIncI, BitVec.zero_or, Nat.mul_zero, Nat.add_zero]; rfl
  rw [hArgs37]
  exact hNext stack' hBase' (hPresLeft 5808 _ (by decide) (by decide) hU0) (hPresLeft 6320 _ (by decide) (by decide) hU1)
    (hPresLeft 6832 _ (by decide) (by decide) hU2) hV' hSpills'

private def b42ArgsCore (sBase uBase dstBase : BitVec 64)
    (v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Val) : List Val :=
  [ v0, .int .w64 sBase, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12,
    .int .w64 uBase, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27,
    .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstBase ]

private def b37ArgsCore (sBase uBase dstBase cOff zPtr : BitVec 64)
    (v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Val) : List Val :=
  b42ArgsCore sBase uBase dstBase v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 ++
    [ .int .w64 cOff, .int .w64 zPtr ]

private theorem b37_to_b41_iter_core
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr sBase uBase dstBase : BitVec 64} {dqZ : Dfrac} {c : Nat}
    {v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Val}
    {z0 z1 z2 z3 : BitVec 16} {s0 s1 u0 u1 out0 out1 : BitVec 128}
    {stack : List (BitVec 8)}
    (hc : c < 16) (hLen : stack.length = 25792)
    (hReadZ0 : (BufCell.init zetasPtr dqZ zetasAtom.bytes).read (zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 18446744073709551610#64) .w16 = some (.int .w16 z0))
    (hNe0 : ((((z0.zeroExtend 64).truncate 32) - 32768#32) == 0#32) = false)
    (hReadZ2 : (BufCell.init zetasPtr dqZ zetasAtom.bytes).read (zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 18446744073709551614#64) .w16 = some (.int .w16 z2))
    (hNe2 : ((((z2.zeroExtend 64).truncate 32) - 32768#32) == 0#32) = false)
    (hReadZ1 : (BufCell.init zetasPtr dqZ zetasAtom.bytes).read (zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 18446744073709551612#64) .w16 = some (.int .w16 z1))
    (hNe1 : ((((z1.zeroExtend 64).truncate 32) - 32768#32) == 0#32) = false)
    (hReadZ3 : (BufCell.init zetasPtr dqZ zetasAtom.bytes).read (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)) .w16 = some (.int .w16 z3))
    (hNe3 : ((((z3.zeroExtend 64).truncate 32) - 32768#32) == 0#32) = false)
    (hReadS0 : (BufCell.init (ab 0) .full stack).read (sBase + BitVec.ofNat 64 (32 * c)) .w128 = some (.v128 s0))
    (hReadS1 : (BufCell.init (ab 0) .full stack).read (sBase + BitVec.ofNat 64 (32 * c) + 16#64) .w128 = some (.v128 s1))
    (hReadU0 : (BufCell.init (ab 0) .full stack).read (uBase + BitVec.ofNat 64 (32 * c)) .w128 = some (.v128 u0))
    (hReadU1 : (BufCell.init (ab 0) .full stack).read (uBase + BitVec.ofNat 64 (32 * c) + 16#64) .w128 = some (.v128 u1))
    (hDAddr0 : dstBase + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (11984 + 32 * c))
    (hDAddr1 : dstBase + BitVec.ofNat 64 (32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c + 16))
    (hMul0 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttMulOut0 s0 s1 u0 u1
      (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttZetaVec z0 z2)
      (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttZetaVec z1 z3) = out0)
    (hMul1 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttMulOut1 s0 s1 u0 u1
      (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttZetaVec z0 z2)
      (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttZetaVec z1 z3) = out1)
    (hNext :
      let stack1 := writeSlice stack (11984 + 32 * c) (Val.encodeLE .w128 (.v128 out0))
      let stack2 := writeSlice stack1 (11984 + 32 * c + 16) (Val.encodeLE .w128 (.v128 out1))
      if c + 1 < 16 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 37
          (b37ArgsCore sBase uBase dstBase (BitVec.ofNat 64 (32 * (c + 1))) (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)))
            v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27) []
          [.init (ab 0) .full stack2, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 42
          (b42ArgsCore sBase uBase dstBase
            v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27) []
          [.init (ab 0) .full stack2, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 37
      (b37ArgsCore sBase uBase dstBase (BitVec.ofNat 64 (32 * c)) (zetasPtr + BitVec.ofNat 64 (134 + 8 * c))
        v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27) []
      [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  set args0 := b37ArgsCore sBase uBase dstBase (BitVec.ofNat 64 (32 * c)) (zetasPtr + BitVec.ofNat 64 (134 + 8 * c))
    v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
  rw [show args0 = (args0.map SymVal.val).map (SymVal.eval (fun _ => 0#64)) by
    simp [args0, List.map_map, Function.comp_def, SymVal.eval]]
  step_zeta16_guard 37, 0, hReadZ0, z0, hNe0, 364, 38,
    [44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8],
    (args0.map SymVal.val).reverse, a38
  step_zeta16_guard 38, 0, hReadZ2, z2, hNe2, 365, 39,
    [45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8],
    a38.reverse, a39
  step_zeta16_guard 39, 0, hReadZ1, z1, hNe1, 366, 40,
    [8, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12],
    a39.reverse, a40
  step_zeta16_guard 40, 4, hReadZ3, z3, hNe3, 367, 41,
    [8, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 10, 13, 12],
    a40.reverse, a41
  refine BufReaches.step_blk_eq (decaps768_blk_eq 41 rfl) rfl ?_
  rw [← List.map_reverse]
  buf_pure_load 41, 0, 3, .w128, 2, 0, hReadS0, a41.reverse, se41_0
  buf_pure_load 41, 4, 2, .w128, 0, 0, hReadS1, (SymVal.val (.v128 s0) :: se41_0), se41_1
  buf_pure_load 41, 7, 1, .w128, 6, 0, hReadU0, (SymVal.val (.v128 s1) :: se41_1), se41_2
  buf_pure_load 41, 9, 2, .w128, 0, 0, hReadU1, (SymVal.val (.v128 u0) :: se41_2), se41_3
  buf_pure_step 41, 12, 74, (SymVal.val (.v128 u1) :: se41_3), se41_4
  extract_senv_let hSt0A st0A : se41_4 , [39]
  extract_senv_let hSt0V st0V : se41_4 , [1]
  have hTrunc16Zext64 : ∀ z : BitVec 16, (z.zeroExtend 64).truncate 16 = z := fun z =>
    BitVec.eq_of_getLsbD_eq fun b hb => by simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hb]
  have hNegEval : ∀ z : BitVec 16,
      (((Val.asInt .w32
        (ProofLib.V4.evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .sub .w32)
          [.int .w32 0#32, ProofLib.V4.evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.trunc .w64 .w32)
            [.int .w64 (z.zeroExtend 64)]])).zeroExtend 64).truncate 16) = -z :=
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.neg32_zext64_trunc16
  have hOut0Eq : envGet (se41_4.map (SymVal.eval (fun _ => 0#64))) 1 = .v128 out0 := by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt0V)]
    dsimp only [st0V, SymVal.eval, ProofLib.V4.evalBinOp, W.bits]
    simp only [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.zext128_trunc32_zext64_16, hNegEval, hTrunc16Zext64]
    rw [← hMul0]
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttMulOut0,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttMulCore,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwMontRed8h,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttZetaVec]
  have hAddr0Eq : (envGet (se41_4.map (SymVal.eval (fun _ => 0#64))) 39).as64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c) := by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt0A)]
    dsimp only [st0A, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]; exact hDAddr0
  buf_do_store 41, 86, .w128, 39, 1, 0, hAddr0Eq, hOut0Eq,
    (BufCell.write_init_at (ab 0) stack (11984 + 32 * c) .w128 (.v128 out0) (by omega) (by dsimp [MemW.bytes]; omega))
  set stack1 := writeSlice stack (11984 + 32 * c) (Val.encodeLE .w128 (.v128 out0))
  have hE0 : (Val.encodeLE .w128 (.v128 out0)).length = 16 := leBytes128_len_eq out0
  have hLen1 : stack1.length = 25792 := by rw [writeSlice_length (by omega), hLen]
  buf_pure_step 41, 87, 2, se41_4, se41_5
  extract_senv_let hSt1A st1A : se41_5 , [0]
  extract_senv_let hSt1V st1V : se41_5 , [2]
  have hOut1Eq : envGet (se41_5.map (SymVal.eval (fun _ => 0#64))) 2 = .v128 out1 := by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt1V)]
    dsimp only [st1V, SymVal.eval, ProofLib.V4.evalBinOp, W.bits]
    simp only [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.zext128_trunc32_zext64_16, hNegEval, hTrunc16Zext64]
    rw [← hMul1]
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttMulOut1,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttMulCore,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwMontRed8h,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttZetaVec]
  have hAddr1Eq : (envGet (se41_5.map (SymVal.eval (fun _ => 0#64))) 0).as64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c + 16) := by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt1A)]
    dsimp only [st1A, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]; exact hDAddr1
  buf_do_store 41, 89, .w128, 0, 2, 0, hAddr1Eq, hOut1Eq,
    (BufCell.write_init_at (ab 0) stack1 (11984 + 32 * c + 16) .w128 (.v128 out1) (by omega) (by dsimp [MemW.bytes]; omega))
  buf_pure_tail 41, 90, se41_5, se41_6
  extract_senv_let hC41 c41 : se41_6 , [0]
  extract_senv_let hT41A t41A : se41_6 , [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 40, 91]
  extract_senv_let hE41A e41A : se41_6 , [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93]
  dsimp only [evalPromotedOps]
  rw [show (decapsBlk 41).term =
      .condBr 0 37 [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 40, 91]
               42 [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93] from rfl]
  dsimp only [evalPromotedTerm]
  have hNextOff : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
    rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hNextZ : zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 8#64 = zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (zetasPtr + BitVec.ofNat 64 ·) (by omega)
  rw [show (envGet (se41_6.map (SymVal.eval (fun _ => 0#64))) 0).asBool = decide (c + 1 < 16) by
    rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hC41)]
    dsimp only [c41, SymVal.eval, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, Val.asBool]
    rw [hNextOff]; exact cond_mul_succ_lt16 32 (by decide) (by decide) hc]
  by_cases hLt : c + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte] at hNext ⊢
    refine BufFuncMReaches.ret ?_; dsimp only
    rw [envGetList_map_symVal, hT41A]
    have hEqA : t41A.map (SymVal.eval (fun _ => 0#64)) =
        b37ArgsCore sBase uBase dstBase (BitVec.ofNat 64 (32 * (c + 1))) (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)))
          v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 := by
      simp only [t41A, b37ArgsCore, b42ArgsCore, List.cons_append, List.nil_append, List.map, SymVal.eval, ProofLib.V4.evalBinOp, hNextOff, hNextZ]
    rw [hEqA]; exact hNext
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte] at hNext ⊢
    refine BufFuncMReaches.ret ?_; dsimp only
    rw [envGetList_map_symVal, hE41A]
    have hEqE : e41A.map (SymVal.eval (fun _ => 0#64)) =
        b42ArgsCore sBase uBase dstBase
          v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 := rfl
    rw [hEqE]; exact hNext

private theorem b37_to_b41_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr : BitVec 64} {dqZ : Dfrac} {i c : Nat} {acc : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hi : i < 3) (hc : c < 16)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hU0 : PolyOnStack stack 5808 (uHatPoly ct1Bs 0))
    (hU1 : PolyOnStack stack 6320 (uHatPoly ct1Bs 1))
    (hU2 : PolyOnStack stack 6832 (uHatPoly ct1Bs 2))
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs))
    (hSpills : DotAccSpills stack acc)
    (hMulDone : ∀ (k : Nat) (hk : k < 2 * c),
      (stack.drop (11984 + 16 * k)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (neonPolyNttMul16 (sHatAt dkBs i) (uHatPoly ct1Bs i)) ⟨k, by omega⟩)))
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack' 6320 (uHatPoly ct1Bs 1) →
      PolyOnStack stack' 6832 (uHatPoly ct1Bs 2) → PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      DotAccSpills stack' acc →
      (∀ (k : Nat) (hk : k < 2 * (c + 1)),
        (stack'.drop (11984 + 16 * k)).take 16 =
          Val.encodeLE .w128 (.v128 (PolyVec128 (neonPolyNttMul16 (sHatAt dkBs i) (uHatPoly ct1Bs i)) ⟨k, by omega⟩))) →
      if c + 1 < 16 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 37
          (b37EntryArgs (ab 0) zetasPtr i (c + 1) acc) []
          [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 42
          (b42EntryArgs (ab 0) zetasPtr i acc) []
          [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 37
      (b37EntryArgs (ab 0) zetasPtr i c acc) []
      [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  have hLen := hBase.len
  have hZAddr : ∀ (d : Nat) (neg : BitVec 64) (idx : Nat),
      134 + 8 * c = 2 * idx + d → BitVec.ofNat 64 d + neg = 0#64 →
      (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)) + neg = zetasPtr + BitVec.ofNat 64 (2 * idx) := fun d neg idx h1 h2 => by
    rw [BitVec.add_assoc, h1, BitVec.ofNat_add, BitVec.add_assoc, h2, BitVec.add_zero]
  obtain ⟨hReadZ0, hNe0⟩ := zeta16_read_ne (dqZ := dqZ) (idx := 64 + 4 * c) (by omega) (hZAddr 6 18446744073709551610#64 _ (by omega) (by decide))
  obtain ⟨hReadZ2, hNe2⟩ := zeta16_read_ne (dqZ := dqZ) (idx := 64 + 4 * c + 2) (by omega) (hZAddr 2 18446744073709551614#64 _ (by omega) (by decide))
  obtain ⟨hReadZ1, hNe1⟩ := zeta16_read_ne (dqZ := dqZ) (idx := 64 + 4 * c + 1) (by omega) (hZAddr 4 18446744073709551612#64 _ (by omega) (by decide))
  obtain ⟨hReadZ3, hNe3⟩ := zeta16_read_ne (dqZ := dqZ) (idx := 64 + 4 * c + 3) (by omega) (show zetasPtr + BitVec.ofNat 64 (134 + 8 * c) = zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 3)) by exact congrArg (zetasPtr + BitVec.ofNat 64 ·) (by omega))
  have hSAt : PolyOnStack stack (22528 + 512 * i) (sHatAt dkBs i) := by interval_cases i; exact hBase.sHat0; exact hBase.sHat1; exact hBase.sHat2
  have hUAt : PolyOnStack stack (5808 + 512 * i) (uHatPoly ct1Bs i) := by interval_cases i; exact hU0; exact hU1; exact hU2
  have hAddOff : ∀ (base : Nat), ab 0 + BitVec.ofNat 64 base + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (base + 16 * (2 * c)) :=
    fun base => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
  have hAddOff1 : ∀ (base : Nat), ab 0 + BitVec.ofNat 64 base + BitVec.ofNat 64 (32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (base + 16 * (2 * c + 1)) :=
    fun base => by rw [hAddOff base, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
  have hDAddr0 : ab 0 + 11984#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (11984 + 32 * c) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hDAddr1 : ab 0 + 11984#64 + BitVec.ofNat 64 (32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c + 16) := by rw [hDAddr0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hReadS0 := bufCell_read_polyVec128 ⟨2 * c, by omega⟩ hLen (by omega) (hAddOff (22528 + 512 * i)) (hSAt _)
  have hReadS1 := bufCell_read_polyVec128 ⟨2 * c + 1, by omega⟩ hLen (by omega) (hAddOff1 (22528 + 512 * i)) (hSAt _)
  have hReadU0 := bufCell_read_polyVec128 ⟨2 * c, by omega⟩ hLen (by omega) (hAddOff (5808 + 512 * i)) (hUAt _)
  have hReadU1 := bufCell_read_polyVec128 ⟨2 * c + 1, by omega⟩ hLen (by omega) (hAddOff1 (5808 + 512 * i)) (hUAt _)
  set mulPoly := neonPolyNttMul16 (sHatAt dkBs i) (uHatPoly ct1Bs i)
  have hMul0 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttMulOut0_eq_polyVec128 (sHatAt dkBs i) (uHatPoly ct1Bs i) hc
  have hMul1 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNttMulOut1_eq_polyVec128 (sHatAt dkBs i) (uHatPoly ct1Bs i) hc
  refine b37_to_b41_iter_core hc hLen hReadZ0 hNe0 hReadZ2 hNe2 hReadZ1 hNe1 hReadZ3 hNe3
    hReadS0 hReadS1 hReadU0 hReadU1 hDAddr0 hDAddr1 hMul0 hMul1 ?_
  dsimp only
  set out0 := PolyVec128 mulPoly ⟨2 * c, by omega⟩
  set out1 := PolyVec128 mulPoly ⟨2 * c + 1, by omega⟩
  set stack1 := writeSlice stack (11984 + 32 * c) (Val.encodeLE .w128 (.v128 out0))
  set stack2 := writeSlice stack1 (11984 + 32 * c + 16) (Val.encodeLE .w128 (.v128 out1))
  have hE0 : (Val.encodeLE .w128 (.v128 out0)).length = 16 := leBytes128_len_eq out0
  have hE1 : (Val.encodeLE .w128 (.v128 out1)).length = 16 := leBytes128_len_eq out1
  have hLen1 : stack1.length = 25792 := by rw [writeSlice_length (by omega), hLen]
  have hBase1 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack1 :=
    stage3BaseInv_of_writeSlice hBase (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hBase2 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack2 :=
    stage3BaseInv_of_writeSlice hBase1 (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hPresLeft : ∀ off p, off + 512 ≤ 11984 → PolyOnStack stack off p → PolyOnStack stack2 off p := fun off p hLt hP =>
    polyOnStack_writeSlice_disjoint_left (polyOnStack_writeSlice_disjoint_left hP (by omega) (by omega)) (by omega) (by omega)
  have hV' : PolyOnStack stack2 19296 (vPoly16 ct2Bs) :=
    polyOnStack_writeSlice_disjoint_right (polyOnStack_writeSlice_disjoint_right hV (by omega) (by omega)) (by omega) (by omega)
  have hSpills' : DotAccSpills stack2 acc := fun k => by
    rw [writeSlice_slice_disjoint_left (by omega) (by omega), writeSlice_slice_disjoint_left (by omega) (by omega)]; exact hSpills k
  have hMulDone' := polyPrefix_step2 hLen (off := 11984) (by decide) hc rfl rfl hMulDone
  exact hNext stack2 hBase2 (hPresLeft 5808 _ (by decide) hU0) (hPresLeft 6320 _ (by decide) hU1)
    (hPresLeft 6832 _ (by decide) hU2) hV' hSpills' hMulDone'

private def dotChunk16 (stack : List (BitVec 8)) (acc mul : Poly16) (k : Nat) : BitVec 128 :=
  if h1 : 749 ≤ k ∧ k < 781 then PolyVec128 mul ⟨k - 749, by omega⟩
  else if h2 : 136 ≤ k ∧ k ≤ 148 then PolyVec128 acc ⟨148 - k, by omega⟩
  else vec128At stack k

private theorem dotChunk16_mul (stack : List (BitVec 8)) (acc mul : Poly16) (k : Nat)
    (hk : decide (749 ≤ k ∧ k < 781) = true) :
    dotChunk16 stack acc mul k = PolyVec128 mul ⟨k - 749, by have := of_decide_eq_true hk; omega⟩ := by
  simp [dotChunk16, of_decide_eq_true hk]

private theorem dotChunk16_acc (stack : List (BitVec 8)) (acc mul : Poly16) (k : Nat)
    (hk : decide (136 ≤ k ∧ k ≤ 148) = true) :
    dotChunk16 stack acc mul k = PolyVec128 acc ⟨148 - k, by have := of_decide_eq_true hk; omega⟩ := by
  have h := of_decide_eq_true hk
  have hnot : ¬ (749 ≤ k ∧ k < 781) := by omega
  simp [dotChunk16, hnot, h]

private theorem dotChunk16_eq_vec128At {stack : List (BitVec 8)} {acc mul : Poly16} {k : Nat}
    (hLen : stack.length = 25792) (hSpills : DotAccSpills stack acc) (hMul : PolyOnStack stack 11984 mul) :
    dotChunk16 stack acc mul k = vec128At stack k := by
  have hDec : ∀ {off : Nat} {v : BitVec 128}, (stack.drop off).take 16 = Val.encodeLE .w128 (.v128 v) →
      off = 16 * k → off + 16 ≤ stack.length → v = vec128At stack k := fun hS hEq hB => by
    rw [hEq, ← encodeLE_vec128At (by omega)] at hS
    have hD := congrArg (Val.decodeLE .w128) hS
    dsimp only [Val.encodeLE] at hD
    rw [val_decodeLE_leBytes128, val_decodeLE_leBytes128] at hD
    exact (Val.v128.inj hD).symm
  unfold dotChunk16
  split_ifs with h1 h2
  · exact hDec (hMul ⟨k - 749, by omega⟩) (by dsimp only; omega) (by omega)
  · exact hDec (hSpills ⟨148 - k, by omega⟩) (by dsimp only; omega) (by omega)
  · rfl

private theorem cond_sub_lt3_eq {i : Nat} (hi : i < 3) :
    (!ProofLib.V4.evalCmpPred .eq .w64 (ProofLib.V4.evalBinOp .sub .w64 (BitVec.ofNat 64 (i + 1)) 3#64) 0#64) = decide (i + 1 < 3) := by
  interval_cases i <;> decide

set_option maxRecDepth 2048 in
private theorem b42_b43_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr : BitVec 64} {dqZ : Dfrac} {i : Nat} {acc mul : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hi : i < 3)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hU0 : PolyOnStack stack 5808 (uHatPoly ct1Bs 0))
    (hU1 : PolyOnStack stack 6320 (uHatPoly ct1Bs 1))
    (hU2 : PolyOnStack stack 6832 (uHatPoly ct1Bs 2))
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs))
    (hSpills : DotAccSpills stack acc)
    (hMul : PolyOnStack stack 11984 mul)
    (hNext : ∀ stack',
      let acc' := polyAdd16 acc mul
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack' 6320 (uHatPoly ct1Bs 1) →
      PolyOnStack stack' 6832 (uHatPoly ct1Bs 2) → PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      DotAccSpills stack' acc' → PolyOnStack stack' 20832 acc' →
      if i + 1 < 3 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 36
          (b36EntryArgs (ab 0) zetasPtr (i + 1) acc') []
          [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 44
          [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []
          [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 42
      (b42EntryArgs (ab 0) zetasPtr i acc) []
      [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let bases := stackZetasBases (ab 0) zetasPtr
  let sbufs0 : List SymBuf :=
    [ { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (dotChunk16 stack acc mul), cache16 := [], cache8 := [] },
      { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ]
  have hBases0 := stackZetas_bases_ok (ab 0) zetasPtr dqZ (some (dotChunk16 stack acc mul))
  have hDotMatch : SymBuf.Matches { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (dotChunk16 stack acc mul), cache16 := [], cache8 := [] } (.init (ab 0) .full stack) :=
    ⟨stack, rfl, hBase.len, by dsimp only; decide, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ k hf _ hk => by cases hf; dsimp only at hk; rw [dotChunk16_eq_vec128At hBase.len hSpills hMul]; exact (encodeLE_vec128At (by have := hBase.len; omega)).symm)⟩
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] :=
    symBufsMatch_cons hDotMatch (symBufsMatch_cons (symBuf_zetas_init zetasPtr dqZ) symBufsMatch_nil)
  let sargs42 : List SymVal := (b42EntryArgs (ab 0) zetasPtr i acc).map SymVal.val
  rw [show b42EntryArgs (ab 0) zetasPtr i acc = sargs42.map (SymVal.eval bases) by
    simp [sargs42, List.map_map, Function.comp_def, SymVal.eval]]
  eval_step_map_dedup hMap42 rawA43 sb42 : (fun _ => none) , allocaMap0 , (decapsBlk 42).ops , sargs42.reverse , sbufs0 ,
    [130, 83, 128, 127, 126, 125, 124, 123, 1, 122, 121, 120, 119, 118, 68, 12, 91, 14, 10, 116, 115, 114, 3, 112, 111, 110, 109, 108, 5, 107, 106, 105, 104, 103, 102, 101, 100]
  simp_bind hClA43 sa43 : rawA43 using [dotChunk16_mul, dotChunk16_acc, Nat.reduceSub,
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.simdAdd8h_comm_polyVec128]
  simp_bind hClB43 sbufs43 : sb42 using [dotChunk16_mul, dotChunk16_acc, Nat.reduceSub,
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.simdAdd8h_comm_polyVec128]
  refine bufReaches_br_map_dedup (decaps768_blk_eq 42 rfl) rfl hBases0 (fun _ _ h => by cases h)
    (allocaMap0_ok ab zetasPtr) hMap42 hMatch0 hClA43 hClB43 fun m43 hM43 hBases43 => ?_
  eval_condBr_map_dedup hMap43 c43Sv t43Raw e43Raw sb43 : (fun _ => none) , allocaMap0 , (decapsBlk 43).ops , sa43.reverse , sbufs43 ,
    0 , [115, 114, 113, 112, 111, 110, 109, 10, 106, 30, 34, 22, 26, 101, 42, 14, 18, 93, 70, 66, 54, 58, 46, 74, 62, 50, 38, 8, 81, 80, 79] , [113, 112, 111, 110]
  simp_bind hClT43 st43 : t43Raw using [dotChunk16_mul, dotChunk16_acc, Nat.reduceSub,
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.simdAdd8h_comm_polyVec128]
  simp_bind hClB44 sbufs44 : sb43 using [dotChunk16_mul, dotChunk16_acc, Nat.reduceSub,
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.simdAdd8h_comm_polyVec128]
  have hCond43 : c43Sv.eval bases = .bool (decide (i + 1 < 3)) := by
    dsimp only [c43Sv, SymVal.eval]; exact congrArg Val.bool (cond_sub_lt3_eq hi)
  have hT43 : (decapsBlk 43).term =
      .condBr 0 36 [115, 114, 113, 112, 111, 110, 109, 10, 106, 30, 34, 22, 26, 101, 42, 14, 18, 93, 70, 66, 54, 58, 46, 74, 62, 50, 38, 8, 81, 80, 79]
               44 [113, 112, 111, 110] := rfl
  refine bufReaches_condBr_map_dedup (decaps768_blk_eq 43 rfl) hT43
    hBases43 (fun _ _ h => by cases h) (allocaMap0_ok ab zetasPtr) hMap43 hCond43 hM43 hClT43 hClB44 fun m44 hM44 => ?_
  rcases symBufsMatch_stackZetas_elim rfl rfl rfl rfl rfl hM44 with ⟨stack', rfl, hC0⟩
  have hC0Vec : ({ listHeadSymBuf sbufs44 with chunk16 := some (vec128At stack) } : SymBuf).Matches (.init (ab 0) .full stack') := by
    rcases hC0 with ⟨_, hEq, hLen', hBnd', hCb', hLk16', hLk8', hCh'⟩
    cases hEq
    refine ⟨stack', rfl, hLen', hBnd', hCb', hLk16', hLk8', fun f k hf hMiss hk => ?_⟩
    cases hf; rw [← dotChunk16_eq_vec128At hBase.len hSpills hMul]; exact hCh' _ k rfl hMiss hk
  have hKeys44 := mem_cache16_of_keys_all (cache := (listHeadSymBuf sbufs44).cache16)
    (pred := fun a => (2176 ≤ a && a < 2384) || (20832 ≤ a && a < 21344)) rfl
  have hDisj : ∀ p ∈ (listHeadSymBuf sbufs44).cache16,
      (144 ≤ p.1 ∧ p.1 < 240) ∨ (2112 ≤ p.1 ∧ p.1 < 2384) ∨ (4560 ≤ p.1 ∧ p.1 < 22528) := by
    intro p hp; have h := hKeys44 p hp; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  have hPres : ∀ off p, off % 16 = 0 → off + 512 ≤ 20832 → 2384 ≤ off → PolyOnStack stack off p → PolyOnStack stack' off p := fun off p hM hHi hLo hP =>
    polyOnStack_of_symBuf_preserved hC0Vec hBase.len rfl rfl hM (by omega)
      (fun q hq => by have h := hKeys44 q hq; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega) hP
  set acc' := polyAdd16 acc mul
  have hSpills' : DotAccSpills stack' acc' := dotAccSpills_of_lookup_list hC0 rfl
  have hAccOnStack : PolyOnStack stack' 20832 acc' := polyOnStack_of_lookup_list hC0 rfl
  have hCont := hNext stack' (stage3BaseInv_of_symBuf_writes hBase hC0Vec rfl rfl hDisj)
    (hPres 5808 _ (by decide) (by decide) (by decide) hU0) (hPres 6320 _ (by decide) (by decide) (by decide) hU1)
    (hPres 6832 _ (by decide) (by decide) (by decide) hU2) (hPres 19296 _ (by decide) (by decide) (by decide) hV) hSpills' hAccOnStack
  by_cases hLt : i + 1 < 3
  · simp only [hLt, decide_true, ↓reduceIte] at hCont ⊢
    have hNextS : ab 0 + BitVec.ofNat 64 (22528 + 512 * i) + 512#64 = ab 0 + BitVec.ofNat 64 (22528 + 512 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
    have hNextU : ab 0 + BitVec.ofNat 64 (5808 + 512 * i) + 512#64 = ab 0 + BitVec.ofNat 64 (5808 + 512 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
    have hEqT : st43.map (SymVal.eval bases) = b36EntryArgs (ab 0) zetasPtr (i + 1) acc' := by
      dsimp only [st43, b36EntryArgs, dotBaseTail, List.map, SymVal.eval, ProofLib.V4.evalBinOp]; simp only [hNextS, hNextU]; rfl
    rw [hEqT]; exact hCont
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
    exact hCont

private theorem dot_coord_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr : BitVec 64} {dqZ : Dfrac} {i : Nat} {acc : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hi : i < 3)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hU0 : PolyOnStack stack 5808 (uHatPoly ct1Bs 0))
    (hU1 : PolyOnStack stack 6320 (uHatPoly ct1Bs 1))
    (hU2 : PolyOnStack stack 6832 (uHatPoly ct1Bs 2))
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs))
    (hSpills : DotAccSpills stack acc)
    (hNext : ∀ stack',
      let acc' := polyAdd16 acc (neonPolyNttMul16 (sHatAt dkBs i) (uHatPoly ct1Bs i))
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack' 6320 (uHatPoly ct1Bs 1) →
      PolyOnStack stack' 6832 (uHatPoly ct1Bs 2) → PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      DotAccSpills stack' acc' → PolyOnStack stack' 20832 acc' →
      if i + 1 < 3 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 36
          (b36EntryArgs (ab 0) zetasPtr (i + 1) acc') []
          [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 44
          [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []
          [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 36
      (b36EntryArgs (ab 0) zetasPtr i acc) []
      [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  refine b36_buf hBase hU0 hU1 hU2 hV hSpills fun stack0 hB0 hU0_0 hU1_0 hU2_0 hV_0 hSp0 => ?_
  suffices hLoop : ∀ rem c stack_, (hSum : c + rem = 16) → (hPos : 0 < rem) →
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack_ →
      PolyOnStack stack_ 5808 (uHatPoly ct1Bs 0) → PolyOnStack stack_ 6320 (uHatPoly ct1Bs 1) →
      PolyOnStack stack_ 6832 (uHatPoly ct1Bs 2) → PolyOnStack stack_ 19296 (vPoly16 ct2Bs) →
      DotAccSpills stack_ acc →
      (∀ (k : Nat) (hk : k < 2 * c),
        (stack_.drop (11984 + 16 * k)).take 16 =
          Val.encodeLE .w128 (.v128 (PolyVec128 (neonPolyNttMul16 (sHatAt dkBs i) (uHatPoly ct1Bs i)) ⟨k, by omega⟩))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 37
        (b37EntryArgs (ab 0) zetasPtr i c acc) []
        [.init (ab 0) .full stack_, .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem from
    hLoop 16 0 stack0 rfl (by decide) hB0 hU0_0 hU1_0 hU2_0 hV_0 hSp0 (fun _ hk => by omega)
  intro rem; induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ r ih =>
    intro c stack_ hSum _ hB h0 h1 h2 hVv hSp hMD
    refine b37_to_b41_iter_buf hi (by omega) hB h0 h1 h2 hVv hSp hMD fun stack1 hB1 h01 h11 h21 hVv1 hSp1 hMD1 => ?_
    by_cases hLt : c + 1 < 16
    · simp only [hLt, ↓reduceIte]; exact ih (c + 1) stack1 (by omega) (by omega) hB1 h01 h11 h21 hVv1 hSp1 hMD1
    · simp only [hLt, ↓reduceIte]; exact b42_b43_buf hi hB1 h01 h11 h21 hVv1 hSp1 (fun k => hMD1 k.val (by omega)) hNext

/-- Full Stage 3B (`b34..b43 -> b44`): rank-3 NTT dot product `s_hat · u_hat` at `20832..21344`. -/
private theorem dot_b34_to_b44_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dqZ : Dfrac}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hSym11 : envCtx.symAddr 11 = zetasPtr + 134#64)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hU0 : PolyOnStack stack 5808 (uHatPoly ct1Bs 0))
    (hU1 : PolyOnStack stack 6320 (uHatPoly ct1Bs 1))
    (hU2 : PolyOnStack stack 6832 (uHatPoly ct1Bs 2))
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs))
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 19296 (vPoly16 ct2Bs) → PolyOnStack stack' 20832 (dotPoly16 dkBs ct1Bs) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 44
          [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 34
        [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] [] := by
  refine wpBlock_of_bufReaches_jump
    (nb := 44) (nvs := [.int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)])
    (m0 := [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes])
    (P := fun m44 => ∃ stack', m44 = [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes] ∧
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' ∧
      PolyOnStack stack' 19296 (vPoly16 ct2Bs) ∧ PolyOnStack stack' 20832 (dotPoly16 dkBs ct1Bs))
    (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm) ?_ ?_
  · refine b34_b35_buf hSym11 hBase hU0 hU1 hU2 hV fun stack0 hB0 hU0_0 hU1_0 hU2_0 hV_0 hSp0 => ?_
    refine dot_coord_buf (i := 0) (by decide) hB0 hU0_0 hU1_0 hU2_0 hV_0 hSp0 fun stack1 hB1 hU0_1 hU1_1 hU2_1 hV_1 hSp1 _ => ?_
    simp only [Nat.zero_add, show (1 : Nat) < 3 by decide, ↓reduceIte]
    rw [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.polyAdd16_zeroPoly16_left
      (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.neonPolyNttMul16_size _ _)] at hSp1 ⊢
    refine dot_coord_buf (i := 1) (by decide) hB1 hU0_1 hU1_1 hU2_1 hV_1 hSp1 fun stack2 hB2 hU0_2 hU1_2 hU2_2 hV_2 hSp2 _ => ?_
    simp only [show (1 : Nat) + 1 = 2 from rfl, show (2 : Nat) < 3 by decide, ↓reduceIte]
    refine dot_coord_buf (i := 2) (by decide) hB2 hU0_2 hU1_2 hU2_2 hV_2 hSp2 fun stack3 hB3 _ _ _ hV_3 _ hDot3 => ?_
    simp only [show ¬ ((2 : Nat) + 1 < 3) by decide, ↓reduceIte]
    have hS0 : sHatAt dkBs 0 = sHatPoly (dkBs.take 384) := rfl
    have hS1 : sHatAt dkBs 1 = sHatPoly ((dkBs.drop 384).take 384) := rfl
    have hS2 : sHatAt dkBs 2 = sHatPoly ((dkBs.drop 768).take 384) := rfl
    have hDotEq :
        polyAdd16
          (polyAdd16 (neonPolyNttMul16 (sHatAt dkBs 0) (uHatPoly ct1Bs 0))
            (neonPolyNttMul16 (sHatAt dkBs 1) (uHatPoly ct1Bs 1)))
          (neonPolyNttMul16 (sHatAt dkBs 2) (uHatPoly ct1Bs 2)) =
        dotPoly16 dkBs ct1Bs := by
      unfold dotPoly16; rw [hS0, hS1, hS2]
    rw [hDotEq] at hDot3
    exact BufReaches.done _ _ _ _ ⟨rfl, stack3, rfl, hB3, hV_3, hDot3⟩
  · rintro m44 ⟨stack', rfl, hB', hV', hDot'⟩
    exact AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (hNext stack' hB' hV' hDot')

/-! ### Section 5C: 7-Layer NEON `InvNTT` (`b44..b72 -> b73`) -/

private def b45EntryArgs (ab0 zetasPtr : BitVec 64) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)),
    .int .w64 zetasPtr, .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .v128 0x04000400040004000400040004000400#128, .v128 0xf2fff2fff2fff2fff2fff2fff2fff2ff#128,
    .int .w64 (ab0 + 20832#64), .int .w64 20159#64,
    .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0),
    .int .w64 62209#64, .int .w64 3329#64 ]

private def b47EntryArgs (ab0 dkPtr zetasPtr : BitVec 64) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)),
    .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64),
    .int .w64 (ab0 + 25856#64), .v128 (dup8x16 62209#16), .v128 (dup8x16 3329#16),
    .int .w64 (ab0 + 20832#64), .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ]

private def b73EntryArgs (ab0 dkPtr zetasPtr : BitVec 64) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 1441#64, .int .w64 (ab0 + 11984#64),
    .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64),
    .int .w64 (ab0 + 25856#64), .int .w64 55457#64, .int .w64 (ab0 + 19296#64),
    .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
    .v128 0x04000400040004000400040004000400#128, .v128 0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 ]

private theorem bvInsertBits_64_or_self_eq_simdZip1_2d (a b : BitVec 128) :
    ProofLib.V4.bvInsertBits 64 64 (a ||| a) b = simdZip1_2d a b := by
  rw [BitVec.or_self]
  have hMask : (BitVec.ofNat 128 (2 ^ 64 - 1) : BitVec 128) = (BitVec.allOnes 64).setWidth 128 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ProofLib.V4.bvInsertBits, hMask, simdZip1_2d,
    pack2x64,
    lane64,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi]
  by_cases h64 : i < 64
  · simp [h64]
  · simp [h64, show i - 64 < 64 by omega, show i - 64 < 128 by omega]

private theorem ro3f0_encodeLE_word128 :
    Val.encodeLE .w128 (.v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0)) =
      libcrux_ml_kem_cst16_off3f0Atom.bytes := by decide

private theorem ro400_encodeLE_word128 :
    Val.encodeLE .w128 (.v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0)) =
      libcrux_ml_kem_cst16_off400Atom.bytes := by decide

private def stackZetasRoBases (ab0 zetasPtr roPtr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0 | 1 => zetasPtr | _ => roPtr

private theorem stackZetasRo_alloca_ok (ab : AllocaId → BitVec 64) (zetasPtr roPtr : BitVec 64) :
    ∀ slot sv, allocaMap0 slot = some sv → sv.eval (stackZetasRoBases (ab 0) zetasPtr roPtr) = .int .w64 (ab slot) := by
  intro slot sv h; dsimp only [allocaMap0] at h
  split_ifs at h with hs; cases h; rw [hs]; rfl

private theorem stackZetasRo_bases_ok (ab0 zetasPtr roPtr : BitVec 64) (dqZ : Dfrac)
    (c8 : List (Nat × BitVec 64)) (roBs : List (BitVec 8)) (ch : Option (Nat → BitVec 128)) :
    ∀ idx sb,
      ([{ base := ab0, len := 25792, dq := .full, constBytes := none, chunk16 := ch, cache16 := [], cache8 := c8 },
        { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] },
        { base := roPtr, len := 16, dq := .discarded, constBytes := some roBs, chunk16 := none, cache16 := [], cache8 := [] }] : List SymBuf)[idx]? = some sb →
      sb.base = stackZetasRoBases ab0 zetasPtr roPtr idx := by
  intro idx sb h
  rcases idx with _ | _ | _ | idx
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
  · simp at h

private theorem symBufsMatch_stackZetasRo_elim {sb0 sb1 sb2 : SymBuf} {m : BufMem}
    {ab0 zetasPtr roPtr : BitVec 64} {dqZ : Dfrac} {roBs : List (BitVec 8)}
    (hB0 : sb0.base = ab0) (hD0 : sb0.dq = .full)
    (hB1 : sb1.base = zetasPtr) (hD1 : sb1.dq = dqZ) (hC1 : sb1.constBytes = some zetasAtom.bytes)
    (hB2 : sb2.base = roPtr) (hD2 : sb2.dq = .discarded) (hC2 : sb2.constBytes = some roBs)
    (hM : SymBufsMatch [sb0, sb1, sb2] m) :
    ∃ stack', m = [.init ab0 .full stack', .init zetasPtr dqZ zetasAtom.bytes, .init roPtr .discarded roBs] ∧
      sb0.Matches (.init ab0 .full stack') := by
  rcases symBufsMatch_cons_elim hM with ⟨c0, m1, rfl, hC0, hM1⟩
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, m2, rfl, hC1', hM2⟩
  rcases symBufsMatch_cons_elim hM2 with ⟨c2, m3, rfl, hC2', hM3⟩
  have hNil := symBufsMatch_nil_elim hM3; subst hNil
  have hC0S := hC0
  rcases hC0 with ⟨stack', rfl, _, _, _, _, _, _⟩
  rcases hC1' with ⟨z', rfl, _, _, hZCb, _, _, _⟩
  have hzEq : z' = zetasAtom.bytes := hZCb _ hC1; subst hzEq
  rcases hC2' with ⟨r', rfl, _, _, hRCb, _, _, _⟩
  have hrEq : r' = roBs := hRCb _ hC2; subst hrEq
  rw [hB0, hD0] at hC0S ⊢; rw [hB1, hD1, hB2, hD2]
  exact ⟨stack', rfl, hC0S⟩

private theorem b44_b45_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr ro3f0Ptr : BitVec 64} {dqZ : Dfrac} {p0 : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hSym12 : symAddr 12 = ro3f0Ptr) (hSym13 : symAddr 13 = zetasPtr + 248#64) (hp0Sz : p0.size = 256)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs)) (hP0 : PolyOnStack stack 20832 p0)
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      PolyOnStack stack' 20832 (neonInvNttStage16 2 127 true p0).1 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 46
        [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
          .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0) ] []
        [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes,
         .init ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 44
      [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] []
      [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes,
       .init ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes] arm64BufRawSem := by
  let symMap44 : SymId → Option SymVal := fun s =>
    if s = 12 then some (.ptr 2 0) else if s = 13 then some (.val (.int .w64 (zetasPtr + 248#64))) else none
  let bases := stackZetasRoBases (ab 0) zetasPtr ro3f0Ptr
  have hSymOk : ∀ s sv, symMap44 s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv h; dsimp only [symMap44] at h
    split_ifs at h with h12 h13
    · cases h; rw [h12, hSym12]; rfl
    · cases h; rw [h13, hSym13]; rfl
  let sbufs44 : List SymBuf :=
    [ { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (vec128At stack), cache16 := [], cache8 := [] },
      { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] },
      { base := ro3f0Ptr, len := 16, dq := .discarded, constBytes := some libcrux_ml_kem_cst16_off3f0Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ]
  have hMatch44 : SymBufsMatch sbufs44 [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes, .init ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes] :=
    symBufsMatch_cons (symBuf_stack_init (ab 0) stack hBase.len)
      (symBufsMatch_cons (symBuf_zetas_init zetasPtr dqZ) (symBufsMatch_cons (SymBuf.Matches.init_constBytes (by decide)) symBufsMatch_nil))
  let sargs44 : List SymVal := [.val (.int .w64 zetasPtr), .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]
  rw [show [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] = sargs44.map (SymVal.eval bases) from rfl]
  eval_step_chunked hStep44 se44 sb44 : symMap44 , allocaMap0 , (decapsBlk 44).ops , sargs44.reverse , sbufs44
  extract_senv_let hRaw45 rawA45 : se44 , [16, 10, 26, 25, 24, 23, 9, 8, 6, 4, 11, 2, 0]
  refine bufReaches_br_rw (decaps768_blk_eq 44 rfl) rfl
    (stackZetasRo_bases_ok (ab 0) zetasPtr ro3f0Ptr dqZ [] libcrux_ml_kem_cst16_off3f0Atom.bytes (some (vec128At stack)))
    hSymOk (stackZetasRo_alloca_ok ab zetasPtr ro3f0Ptr) hStep44 hMatch44 hRaw45 rfl fun m45 hM45 => ?_
  rcases symBufsMatch_stackZetasRo_elim rfl rfl rfl rfl rfl rfl rfl rfl hM45 with ⟨stk0, rfl, hC0⟩
  have hStk0Eq : stk0 = stack := by
    rcases hC0 with ⟨_, hEq, hLs', _, _, _, _, hCh'⟩; cases hEq
    have hAll := slice_eq_of_chunk16_eq (bs := stack) (bs' := stk0) 0 1612 fun j hj => by
      simpa [Nat.zero_add] using (hCh' (vec128At stack) j rfl rfl (by dsimp only; omega)).trans (encodeLE_vec128At (by have := hBase.len; omega))
    rw [List.drop_zero, List.drop_zero, List.take_of_length_le (by dsimp only at hLs'; omega),
      List.take_of_length_le (by have := hBase.len; omega)] at hAll
    exact hAll
  subst stk0
  have hArgs45 : rawA45.map (SymVal.eval bases) = b45EntryArgs (ab 0) zetasPtr 0 := by
    dsimp only [rawA45, b45EntryArgs, List.map, SymVal.eval, bases, stackZetasRoBases, ProofLib.V4.evalBinOp]
    simp only [Nat.mul_zero, Nat.sub_zero, BitVec.zero_or, show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero,
      show BitVec.zeroExtend W.w64.bits 20159#32 = 20159#64 by decide,
      show BitVec.zeroExtend W.w64.bits 62209#32 = 62209#64 by decide,
      show BitVec.zeroExtend W.w64.bits 3329#32 = 3329#64 by decide]; rfl
  rw [hArgs45]
  clear hStep44 se44 sb44 hRaw45 rawA45 hM45 hC0 hArgs45 hMatch44 sbufs44 sargs44 symMap44 hSymOk bases
  set s1 := (neonInvNttStage16 2 127 true p0).1
  suffices hLoop : ∀ rem c stk, c + rem = 16 → 0 < rem →
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk → PolyOnStack stk 19296 (vPoly16 ct2Bs) →
      (∀ k : Fin 32, (stk.drop (20832 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (if k.val < 2 * c then PolyVec128 s1 k else PolyVec128 p0 k))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45 (b45EntryArgs (ab 0) zetasPtr c) []
        [.init (ab 0) .full stk, .init zetasPtr dqZ zetasAtom.bytes, .init ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes] arm64BufRawSem from
    hLoop 16 0 stack rfl (by decide) hBase hV (fun k => by simp [hP0 k])
  intro rem; induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ r ih =>
    intro c stk hSum _ hB hVv hPoly
    have hc : c < 16 := by omega
    have hLen := hB.len
    have hZLen : zetasAtom.bytes.length = 256 := zetasAtom_bytes_len
    have hA0 : ab 0 + 20832#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (20832 + 32 * c) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hA1 : ab 0 + 20832#64 + BitVec.ofNat 64 (32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (20832 + 32 * c + 16) := by rw [hA0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hReadZ := BufCell.read_init_w64 zetasPtr dqZ zetasAtom.bytes (248 - 8 * c) (by omega) (by omega)
    have hRead0 := bufCell_read_polyVec128 (off := 20832) ⟨2 * c, by omega⟩ hLen (by decide) (hA0.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega)))
      (by simpa only [show ¬ (2 * c < 2 * c) by omega, ↓reduceIte] using hPoly ⟨2 * c, by omega⟩)
    have hRead1 := bufCell_read_polyVec128 (off := 20832) ⟨2 * c + 1, by omega⟩ hLen (by decide) (hA1.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega)))
      (by simpa only [show ¬ (2 * c + 1 < 2 * c) by omega, ↓reduceIte] using hPoly ⟨2 * c + 1, by omega⟩)
    generalize hvLo : PolyVec128 p0 ⟨2 * c, by omega⟩ = vLo at hRead0
    generalize hvHi : PolyVec128 p0 ⟨2 * c + 1, by omega⟩ = vHi at hRead1
    generalize hz64 : AsmCore.word64OfBytesLE zetasAtom.bytes (248 - 8 * c) = z64 at hReadZ
    have hHwPair : hwInvNttLayer2Pair vLo vHi
        (simdTbl16b (z64.zeroExtend 128) (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0)) =
        (PolyVec128 s1 ⟨2 * c, by omega⟩, PolyVec128 s1 ⟨2 * c + 1, by omega⟩) := by
      rw [← hvLo, ← hvHi, ← hz64, ← word64OfBytesLE_readSlice zetasAtom.bytes (248 - 8 * c)]
      exact (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.polyVec128_invNttStage2 hp0Sz hc).symm
    generalize hc3f0 : AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0 = c3f0 at hHwPair
    generalize ho0 : PolyVec128 s1 ⟨2 * c, by omega⟩ = out0 at hHwPair
    generalize ho1 : PolyVec128 s1 ⟨2 * c + 1, by omega⟩ = out1 at hHwPair
    refine BufReaches.step_blk_eq (decaps768_blk_eq 45 rfl) rfl ?_
    dsimp only [b45EntryArgs, List.reverse, List.reverseAux]; rw [hc3f0]
    let init45 : List Val :=
      [ .int .w64 3329#64, .int .w64 62209#64, .v128 c3f0, .int .w64 20159#64, .int .w64 (ab 0 + 20832#64),
        .v128 0xf2fff2fff2fff2fff2fff2fff2fff2ff#128, .v128 0x04000400040004000400040004000400#128,
        .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 21096#64),
        .int .w64 zetasPtr, .int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)), .int .w64 (BitVec.ofNat 64 (32 * c)) ]
    buf_pure_load_init 45, 3, .w64, 14, 1, hReadZ, se0, init45
    buf_pure_load 45, 4, 1, .w128, 4, 0, hRead0, (SymVal.val (.int .w64 z64) :: se0), se1
    buf_pure_load 45, 6, 2, .w128, 0, 0, hRead1, (SymVal.val (.v128 vLo) :: se1), se2
    buf_pure_step 45, 9, 30, (SymVal.val (.v128 vHi) :: se2), se3
    extract_senv_let hSt0A st0A : se3 , [38]
    extract_senv_let hSt0V st0V : se3 , [1]
    have hOut0 : envGet (se3.map (SymVal.eval (fun _ => 0#64))) 1 = .v128 out0 := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt0V)]
      dsimp only [st0V, SymVal.eval]; simp only [const128_eq_dup_0400, const128_eq_dup_f2ff]
      exact congrArg Val.v128 (congrArg Prod.fst hHwPair)
    have hAddr0 : (envGet (se3.map (SymVal.eval (fun _ => 0#64))) 38).as64 = ab 0 + BitVec.ofNat 64 (20832 + 32 * c) := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt0A)]; dsimp only [st0A, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]; exact hA0
    buf_do_store 45, 39, .w128, 38, 1, 0, hAddr0, hOut0,
      (BufCell.write_init_at (ab 0) stk (20832 + 32 * c) .w128 (.v128 out0) (by omega) (by dsimp [MemW.bytes]; omega))
    set stk1 := writeSlice stk (20832 + 32 * c) (Val.encodeLE .w128 (.v128 out0))
    have hE0 : (Val.encodeLE .w128 (.v128 out0)).length = 16 := leBytes128_len_eq out0
    have hE1 : (Val.encodeLE .w128 (.v128 out1)).length = 16 := leBytes128_len_eq out1
    have hLen1 : stk1.length = 25792 := by rw [writeSlice_length (by omega), hLen]
    buf_pure_step 45, 40, 2, se3, se4
    extract_senv_let hSt1A st1A : se4 , [0]
    extract_senv_let hSt1V st1V : se4 , [2]
    have hOut1 : envGet (se4.map (SymVal.eval (fun _ => 0#64))) 2 = .v128 out1 := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt1V)]
      dsimp only [st1V, SymVal.eval]; simp only [const128_eq_dup_0400, const128_eq_dup_f2ff]
      exact congrArg Val.v128 (congrArg Prod.snd hHwPair)
    have hAddr1 : (envGet (se4.map (SymVal.eval (fun _ => 0#64))) 0).as64 = ab 0 + BitVec.ofNat 64 (20832 + 32 * c + 16) := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt1A)]; dsimp only [st1A, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]; exact hA1
    buf_do_store 45, 42, .w128, 0, 2, 0, hAddr1, hOut1,
      (BufCell.write_init_at (ab 0) stk1 (20832 + 32 * c + 16) .w128 (.v128 out1) (by omega) (by dsimp [MemW.bytes]; omega))
    set stk2 := writeSlice stk1 (20832 + 32 * c + 16) (Val.encodeLE .w128 (.v128 out1))
    buf_pure_tail 45, 43, se4, se5
    extract_senv_let hC45 c45 : se5 , [0]
    extract_senv_let hT45A t45A : se5 , [29, 39, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42]
    extract_senv_let hE45A e45A : se5 , [52, 51, 50, 49, 44]
    dsimp only [evalPromotedOps]
    rw [show (decapsBlk 45).term = .condBr 0 45 [29, 39, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42] 46 [52, 51, 50, 49, 44] from rfl]
    dsimp only [evalPromotedTerm]
    have hNextOff : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
      rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [show (envGet (se5.map (SymVal.eval (fun _ => 0#64))) 0).asBool = decide (c + 1 < 16) by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hC45)]
      dsimp only [c45, SymVal.eval, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, Val.asBool]
      rw [hNextOff]; exact cond_mul_succ_lt16 32 (by decide) (by decide) hc]
    have hB1 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk1 :=
      stage3BaseInv_of_writeSlice hB (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hB2 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk2 :=
      stage3BaseInv_of_writeSlice hB1 (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hVv2 : PolyOnStack stk2 19296 (vPoly16 ct2Bs) :=
      polyOnStack_writeSlice_disjoint_left (polyOnStack_writeSlice_disjoint_left hVv (by omega) (by omega)) (by omega) (by omega)
    have hPoly2 := polyHybrid_step2 hLen (off := 20832) (by decide) hc ho0.symm ho1.symm hPoly
    by_cases hLt : c + 1 < 16
    · simp only [hLt, decide_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hT45A]
      have hNextZ : zetasPtr + BitVec.ofNat 64 (248 - 8 * c) + 18446744073709551608#64 = zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
        rw [BitVec.add_assoc, show 248 - 8 * c = (248 - 8 * (c + 1)) + 8 by omega, BitVec.ofNat_add,
          BitVec.add_assoc, show (BitVec.ofNat 64 8 + 18446744073709551608#64) = 0#64 by decide, BitVec.add_zero]
      have hEqA : t45A.map (SymVal.eval (fun _ => 0#64)) = b45EntryArgs (ab 0) zetasPtr (c + 1) := by
        dsimp only [t45A, b45EntryArgs, List.map, SymVal.eval, ProofLib.V4.evalBinOp]; simp only [hNextOff, hNextZ, hc3f0]
      rw [hEqA]; exact ih (c + 1) stk2 (by omega) (by omega) hB2 hVv2 hPoly2
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hE45A]
      have hEqE : e45A.map (SymVal.eval (fun _ => 0#64)) =
          [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
            .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0) ] := by
        dsimp only [e45A, List.map, SymVal.eval]; rw [hc3f0]
      rw [hEqE]; exact hNext stk2 hB2 hVv2 (fun k => by simpa only [show k.val < 2 * (c + 1) by omega, ↓reduceIte] using hPoly2 k)

private theorem b46_b47_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr ro400Ptr : BitVec 64} {dqZ : Dfrac} {s1 : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hSym14 : symAddr 14 = ro400Ptr) (hSym15 : symAddr 15 = zetasPtr + 124#64) (hs1Sz : s1.size = 256)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs)) (hS1 : PolyOnStack stack 20832 s1)
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      PolyOnStack stack' 20832 (neonInvNttStage16 4 63 false s1).1 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 48
        [ .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
          .int .w64 (ab 0 + 25856#64), .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] []
        [.init (ab 0) .full stack', .init zetasPtr dqZ zetasAtom.bytes,
         .init ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 46
      [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
        .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0) ] []
      [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes,
       .init ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes] arm64BufRawSem := by
  let symMap46 : SymId → Option SymVal := fun s =>
    if s = 14 then some (.ptr 2 0) else if s = 15 then some (.val (.int .w64 (zetasPtr + 124#64))) else none
  let bases := stackZetasRoBases (ab 0) zetasPtr ro400Ptr
  have hSymOk : ∀ s sv, symMap46 s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv h; dsimp only [symMap46] at h
    split_ifs at h with h14 h15
    · cases h; rw [h14, hSym14]; rfl
    · cases h; rw [h15, hSym15]; rfl
  let sbufs46 : List SymBuf :=
    [ { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (vec128At stack), cache16 := [], cache8 := [(2064, dkPtr + 384#64)] },
      { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes, chunk16 := none, cache16 := [], cache8 := [] },
      { base := ro400Ptr, len := 16, dq := .discarded, constBytes := some libcrux_ml_kem_cst16_off400Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ]
  have hMatch46 : SymBufsMatch sbufs46 [.init (ab 0) .full stack, .init zetasPtr dqZ zetasAtom.bytes, .init ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes] :=
    symBufsMatch_cons (symBuf_stack_init_cache8 (ab 0) stack hBase.len 2064 (dkPtr + 384#64) (by decide) (by decide) hBase.slot2064)
      (symBufsMatch_cons (symBuf_zetas_init zetasPtr dqZ) (symBufsMatch_cons (SymBuf.Matches.init_constBytes (by decide)) symBufsMatch_nil))
  let sargs46 : List SymVal :=
    [.val (.int .w64 zetasPtr), .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
     .val (.v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0))]
  rw [show [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
    .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0) ] = sargs46.map (SymVal.eval bases) from rfl]
  eval_step_chunked hStep46 se46 sb46 : symMap46 , allocaMap0 , (decapsBlk 46).ops , sargs46.reverse , sbufs46
  extract_senv_let hRaw47 rawA47 : se46 , [4, 3, 28, 7, 27, 26, 25, 16, 15, 1, 10]
  refine bufReaches_br_rw (decaps768_blk_eq 46 rfl) rfl
    (stackZetasRo_bases_ok (ab 0) zetasPtr ro400Ptr dqZ [(2064, dkPtr + 384#64)] libcrux_ml_kem_cst16_off400Atom.bytes (some (vec128At stack)))
    hSymOk (stackZetasRo_alloca_ok ab zetasPtr ro400Ptr) hStep46 hMatch46 hRaw47 rfl fun m47 hM47 => ?_
  rcases symBufsMatch_stackZetasRo_elim rfl rfl rfl rfl rfl rfl rfl rfl hM47 with ⟨stk0, rfl, hC0⟩
  have hKeys46 := mem_cache16_of_keys_all (cache := (listHeadSymBuf sb46).cache16) (pred := fun a => a == 160) rfl
  have hBase0 := stage3BaseInv_of_symBuf_writes hBase hC0 rfl rfl (fun p hp => by have h := hKeys46 p hp; simp only [beq_iff_eq] at h; omega)
  have hRo3f0_0 : (stk0.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := (hC0.get_cache16 rfl).2.2.trans ro3f0_encodeLE_word128
  have hV0 := polyOnStack_of_symBuf_preserved hC0 hBase.len rfl rfl (by decide) (by decide) (fun p hp => by have h := hKeys46 p hp; simp only [beq_iff_eq] at h; omega) hV
  have hS1_0 := polyOnStack_of_symBuf_preserved hC0 hBase.len rfl rfl (by decide) (by decide) (fun p hp => by have h := hKeys46 p hp; simp only [beq_iff_eq] at h; omega) hS1
  have hArgs47 : rawA47.map (SymVal.eval bases) = b47EntryArgs (ab 0) dkPtr zetasPtr 0 := by
    dsimp only [rawA47, b47EntryArgs, List.map, SymVal.eval, bases, stackZetasRoBases, ProofLib.V4.evalBinOp]
    simp only [Nat.mul_zero, Nat.sub_zero, BitVec.zero_or, show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero]; rfl
  rw [hArgs47]
  clear hStep46 se46 sb46 hRaw47 rawA47 hM47 hC0 hKeys46 hArgs47 hMatch46 sbufs46 sargs46 symMap46 hSymOk bases
  set s2 := (neonInvNttStage16 4 63 false s1).1
  suffices hLoop : ∀ rem c stk, c + rem = 16 → 0 < rem →
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk →
      (stk.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes → PolyOnStack stk 19296 (vPoly16 ct2Bs) →
      (∀ k : Fin 32, (stk.drop (20832 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (if k.val < 2 * c then PolyVec128 s2 k else PolyVec128 s1 k))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 47 (b47EntryArgs (ab 0) dkPtr zetasPtr c) []
        [.init (ab 0) .full stk, .init zetasPtr dqZ zetasAtom.bytes, .init ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes] arm64BufRawSem from
    hLoop 16 0 stk0 rfl (by decide) hBase0 hRo3f0_0 hV0 (fun k => by simp [hS1_0 k])
  intro rem; induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ r ih =>
    intro c stk hSum _ hB hR3f hVv hPoly
    have hc : c < 16 := by omega
    have hLen := hB.len
    have hZLen : zetasAtom.bytes.length = 256 := zetasAtom_bytes_len
    have hA0 : ab 0 + 20832#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (20832 + 32 * c) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hA1 : ab 0 + 20832#64 + BitVec.ofNat 64 (32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (20832 + 32 * c + 16) := by rw [hA0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hReadZ := BufCell.read_init_w32 zetasPtr dqZ zetasAtom.bytes (124 - 4 * c) (by omega) (by omega)
    have hRead0 := bufCell_read_polyVec128 (off := 20832) ⟨2 * c, by omega⟩ hLen (by decide) (hA0.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega)))
      (by simpa only [show ¬ (2 * c < 2 * c) by omega, ↓reduceIte] using hPoly ⟨2 * c, by omega⟩)
    have hRead1 := bufCell_read_polyVec128 (off := 20832) ⟨2 * c + 1, by omega⟩ hLen (by decide) (hA1.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega)))
      (by simpa only [show ¬ (2 * c + 1 < 2 * c) by omega, ↓reduceIte] using hPoly ⟨2 * c + 1, by omega⟩)
    generalize hvLo : PolyVec128 s1 ⟨2 * c, by omega⟩ = vLo at hRead0
    generalize hvHi : PolyVec128 s1 ⟨2 * c + 1, by omega⟩ = vHi at hRead1
    generalize hz32 : AsmCore.word32OfBytesLE zetasAtom.bytes (124 - 4 * c) = z32 at hReadZ
    have hHwPair : hwInvNttLayer4Pair vLo vHi
        (simdTbl16b (z32.zeroExtend 128) (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0)) =
        (PolyVec128 s2 ⟨2 * c, by omega⟩, PolyVec128 s2 ⟨2 * c + 1, by omega⟩) := by
      rw [← hvLo, ← hvHi, ← hz32, ← word32OfBytesLE_readSlice zetasAtom.bytes (124 - 4 * c)]
      exact (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.polyVec128_invNttStage4 hs1Sz hc).symm
    generalize hc400 : AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0 = c400 at hHwPair
    generalize ho0 : PolyVec128 s2 ⟨2 * c, by omega⟩ = out0 at hHwPair
    generalize ho1 : PolyVec128 s2 ⟨2 * c + 1, by omega⟩ = out1 at hHwPair
    refine BufReaches.step_blk_eq (decaps768_blk_eq 47 rfl) rfl ?_
    dsimp only [b47EntryArgs, List.reverse, List.reverseAux]; rw [hc400]
    let init47 : List Val :=
      [ .v128 c400, .int .w64 (ab 0 + 20832#64), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .int .w64 (ab 0 + 25856#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 21096#64),
        .int .w64 (dkPtr + 384#64), .int .w64 zetasPtr,
        .int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)), .int .w64 (BitVec.ofNat 64 (32 * c)) ]
    buf_pure_load_init 47, 3, .w32, 12, 1, hReadZ, se0, init47
    buf_pure_load 47, 4, 1, .w128, 4, 0, hRead0, (SymVal.val (.int .w32 z32) :: se0), se1
    buf_pure_load 47, 6, 2, .w128, 0, 0, hRead1, (SymVal.val (.v128 vLo) :: se1), se2
    buf_pure_step 47, 9, 24, (SymVal.val (.v128 vHi) :: se2), se3
    extract_senv_let hSt0A st0A : se3 , [32]
    extract_senv_let hSt0V st0V : se3 , [1]
    have hOut0 : envGet (se3.map (SymVal.eval (fun _ => 0#64))) 1 = .v128 out0 := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt0V)]
      dsimp only [st0V, SymVal.eval, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, Val.as128]
      rw [bvInsertBits_64_or_self_eq_simdZip1_2d]; exact congrArg Val.v128 (congrArg Prod.fst hHwPair)
    have hAddr0 : (envGet (se3.map (SymVal.eval (fun _ => 0#64))) 32).as64 = ab 0 + BitVec.ofNat 64 (20832 + 32 * c) := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt0A)]; dsimp only [st0A, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]; exact hA0
    buf_do_store 47, 33, .w128, 32, 1, 0, hAddr0, hOut0,
      (BufCell.write_init_at (ab 0) stk (20832 + 32 * c) .w128 (.v128 out0) (by omega) (by dsimp [MemW.bytes]; omega))
    set stk1 := writeSlice stk (20832 + 32 * c) (Val.encodeLE .w128 (.v128 out0))
    have hE0 : (Val.encodeLE .w128 (.v128 out0)).length = 16 := leBytes128_len_eq out0
    have hE1 : (Val.encodeLE .w128 (.v128 out1)).length = 16 := leBytes128_len_eq out1
    have hLen1 : stk1.length = 25792 := by rw [writeSlice_length (by omega), hLen]
    buf_pure_step 47, 34, 2, se3, se4
    extract_senv_let hSt1A st1A : se4 , [0]
    extract_senv_let hSt1V st1V : se4 , [2]
    have hOut1 : envGet (se4.map (SymVal.eval (fun _ => 0#64))) 2 = .v128 out1 := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt1V)]
      dsimp only [st1V, SymVal.eval]; exact congrArg Val.v128 (congrArg Prod.snd hHwPair)
    have hAddr1 : (envGet (se4.map (SymVal.eval (fun _ => 0#64))) 0).as64 = ab 0 + BitVec.ofNat 64 (20832 + 32 * c + 16) := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt1A)]; dsimp only [st1A, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]; exact hA1
    buf_do_store 47, 36, .w128, 0, 2, 0, hAddr1, hOut1,
      (BufCell.write_init_at (ab 0) stk1 (20832 + 32 * c + 16) .w128 (.v128 out1) (by omega) (by dsimp [MemW.bytes]; omega))
    set stk2 := writeSlice stk1 (20832 + 32 * c + 16) (Val.encodeLE .w128 (.v128 out1))
    buf_pure_tail 47, 37, se4, se5
    extract_senv_let hC47 c47 : se5 , [0]
    extract_senv_let hT47A t47A : se5 , [25, 33, 44, 43, 42, 41, 40, 39, 38, 37, 36]
    extract_senv_let hE47A e47A : se5 , [44, 43, 42, 41, 40, 36]
    dsimp only [evalPromotedOps]
    rw [show (decapsBlk 47).term = .condBr 0 47 [25, 33, 44, 43, 42, 41, 40, 39, 38, 37, 36] 48 [44, 43, 42, 41, 40, 36] from rfl]
    dsimp only [evalPromotedTerm]
    have hNextOff : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
      rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [show (envGet (se5.map (SymVal.eval (fun _ => 0#64))) 0).asBool = decide (c + 1 < 16) by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hC47)]
      dsimp only [c47, SymVal.eval, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, Val.asBool]
      rw [hNextOff]; exact cond_mul_succ_lt16 32 (by decide) (by decide) hc]
    have hB1 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk1 :=
      stage3BaseInv_of_writeSlice hB (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hB2 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk2 :=
      stage3BaseInv_of_writeSlice hB1 (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hR3f2 : (stk2.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := by
      rw [writeSlice_slice_disjoint_left (by omega) (by omega), writeSlice_slice_disjoint_left (by omega) (by omega)]; exact hR3f
    have hVv2 : PolyOnStack stk2 19296 (vPoly16 ct2Bs) :=
      polyOnStack_writeSlice_disjoint_left (polyOnStack_writeSlice_disjoint_left hVv (by omega) (by omega)) (by omega) (by omega)
    have hPoly2 := polyHybrid_step2 hLen (off := 20832) (by decide) hc ho0.symm ho1.symm hPoly
    by_cases hLt : c + 1 < 16
    · simp only [hLt, decide_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hT47A]
      have hNextZ : zetasPtr + BitVec.ofNat 64 (124 - 4 * c) + 18446744073709551612#64 = zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
        rw [BitVec.add_assoc, show 124 - 4 * c = (124 - 4 * (c + 1)) + 4 by omega, BitVec.ofNat_add,
          BitVec.add_assoc, show (BitVec.ofNat 64 4 + 18446744073709551612#64) = 0#64 by decide, BitVec.add_zero]
      have hEqA : t47A.map (SymVal.eval (fun _ => 0#64)) = b47EntryArgs (ab 0) dkPtr zetasPtr (c + 1) := by
        dsimp only [t47A, b47EntryArgs, List.map, SymVal.eval, ProofLib.V4.evalBinOp]; simp only [hNextOff, hNextZ, hc400]
      rw [hEqA]; exact ih (c + 1) stk2 (by omega) (by omega) hB2 hR3f2 hVv2 hPoly2
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hE47A]
      have hEqE : e47A.map (SymVal.eval (fun _ => 0#64)) =
          [ .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
            .int .w64 (ab 0 + 25856#64), .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] := by
        dsimp only [e47A, List.map, SymVal.eval]; rw [hc400]
      rw [hEqE]; exact hNext stk2 hB2 hR3f2 hVv2 (fun k => by simpa only [show k.val < 2 * (c + 1) by omega, ↓reduceIte] using hPoly2 k)

/-! #### InvNTT Stages 3..7 + Final Barrett (`b48..b72 -> b73`) -/

private theorem simdMul8h_dup_sub (c : BitVec 16) (a b : BitVec 128) :
    simdMul8h (dup8x16 c) (simdSub8h a b) = simdMul8h (simdSub8h a b) (dup8x16 c) :=
  ext_lane16 fun i => by simp only [lane16_simdMul8h, BitVec.mul_comm]

private theorem simdSqdmulh8h_dup_sub (c : BitVec 16) (a b : BitVec 128) :
    simdSqdmulh8h (dup8x16 c) (simdSub8h a b) = simdSqdmulh8h (simdSub8h a b) (dup8x16 c) := simdSqdmulh8h_comm _ _

private theorem simdSqdmulh8h_dup_20159 (x : BitVec 128) :
    simdSqdmulh8h (dup8x16 20159#16) x = simdSqdmulh8h x (dup8x16 20159#16) := simdSqdmulh8h_comm _ _

private theorem simdAdd8h_dup_0400 (x y : BitVec 128) :
    simdAdd8h (dup8x16 0x0400#16) (simdSqdmulh8h x y) = simdAdd8h (simdSqdmulh8h x y) (dup8x16 0x0400#16) := simdAdd8h_comm _ _

private theorem simdMla8h_dup_f2ff (v x : BitVec 128) :
    simdMla8h v (dup8x16 0xf2ff#16) (simdSshr8h x 11) = simdMla8h v (simdSshr8h x 11) (dup8x16 0xf2ff#16) :=
  ext_lane16 fun i => by simp only [lane16_simdMla8h, BitVec.mul_comm]

private theorem hwBarrett8h_fold (v : BitVec 128) :
    simdMla8h v (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 20159#16)) (dup8x16 0x0400#16)) 11) (dup8x16 0xf2ff#16) =
      hwBarrett8h v := rfl

private theorem inv_stage_pair {len dVec kInit : Nat} {bf : Bool} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (neonInvNttStage16 len kInit bf p).1)
    (hstage : (len = 8 ∧ dVec = 1) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 128 ∧ dVec = 16))
    (hkInit : kInit < 128) (lo hi : Fin 32) (k : Nat)
    (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec) && decide (k = kInit - lo.val / (2 * dVec))) = true) :
    (if bf then hwBarrett8h (simdAdd8h (PolyVec128 p lo) (PolyVec128 p hi)) else simdAdd8h (PolyVec128 p lo) (PolyVec128 p hi)) = PolyVec128 s' lo ∧
    (if bf then hwBarrett8h (simdAdd8h (PolyVec128 p hi) (PolyVec128 p lo)) else simdAdd8h (PolyVec128 p hi) (PolyVec128 p lo)) = PolyVec128 s' lo ∧
    simdMontMul8h (simdSub8h (PolyVec128 p hi) (PolyVec128 p lo)) (dup8x16 (zetaTableAt k)) = PolyVec128 s' hi := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
  rcases hCond with ⟨⟨hMod, hHi⟩, hK⟩
  have hpos : 0 < len := by rcases hstage with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hdiv : 2 * len ∣ 256 := by rcases hstage with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hk_lt : k < 128 := Nat.lt_of_le_of_lt (by rw [hK]; exact Nat.sub_le _ _) hkInit
  have hS1 : (if bf then hwBarrett8h (simdAdd8h (PolyVec128 p lo) (PolyVec128 p hi)) else simdAdd8h (PolyVec128 p lo) (PolyVec128 p hi)) = PolyVec128 s' lo := by
    apply ext_lane16; intro lane
    rw [hs, lane16_polyVec128, LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_eq_butterfly]
    dsimp only; rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.butterflyStage_getD _ 0#16 hp hpos hdiv (by omega)]
    have hmod256 : (8 * lo.val + lane.val) % (2 * len) < len := by rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hhi256 : 8 * lo.val + lane.val + len = 8 * hi.val + lane.val := by rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    simp only [hmod256, ↓reduceIte, hhi256]
    cases bf
    · simp only [Bool.false_eq_true, ↓reduceIte, lane16_simdAdd8h, lane16_polyVec128]
    · simp only [↓reduceIte, LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwBarrett8h_eq,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt.lane16_simdBarrett8h, lane16_simdAdd8h, lane16_polyVec128]
  refine ⟨hS1, by rw [simdAdd8h_comm]; exact hS1, ?_⟩
  apply ext_lane16; intro lane
  rw [hs, lane16_polyVec128, LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_eq_butterfly]
  dsimp only; rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.butterflyStage_getD _ 0#16 hp hpos hdiv (by omega)]
  have hmod256 : ¬ ((8 * hi.val + lane.val) % (2 * len) < len) := by rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hlo256 : 8 * hi.val + lane.val - len = 8 * lo.val + lane.val := by rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hblk256 : (8 * hi.val + lane.val) / (2 * len) = lo.val / (2 * dVec) := by rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  simp only [hmod256, ↓reduceIte, hlo256, hblk256, ← hK,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.lane16_simdMontMul8h, lane16_simdSub8h,
    lane16_polyVec128, lane16_dup8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt_eq_zetasTimesMontgomeryR hk_lt]

private theorem inv_stage_add {len dVec kInit : Nat} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (neonInvNttStage16 len kInit false p).1)
    (hstage : (len = 8 ∧ dVec = 1) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 128 ∧ dVec = 16))
    (hkInit : kInit < 128) (lo hi : Fin 32) (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec)) = true) :
    simdAdd8h (PolyVec128 p lo) (PolyVec128 p hi) = PolyVec128 s' lo := by
  simpa using (inv_stage_pair (bf := false) hp hs hstage hkInit lo hi (kInit - lo.val / (2 * dVec)) (by simp [hCond])).1

private theorem inv_stage_add_comm {len dVec kInit : Nat} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (neonInvNttStage16 len kInit false p).1)
    (hstage : (len = 8 ∧ dVec = 1) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 128 ∧ dVec = 16))
    (hkInit : kInit < 128) (lo hi : Fin 32) (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec)) = true) :
    simdAdd8h (PolyVec128 p hi) (PolyVec128 p lo) = PolyVec128 s' lo := by
  simpa using (inv_stage_pair (bf := false) hp hs hstage hkInit lo hi (kInit - lo.val / (2 * dVec)) (by simp [hCond])).2.1

private theorem inv_stage_add_barrett {len dVec kInit : Nat} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (neonInvNttStage16 len kInit true p).1)
    (hstage : (len = 8 ∧ dVec = 1) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 128 ∧ dVec = 16))
    (hkInit : kInit < 128) (lo hi : Fin 32) (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec)) = true) :
    hwBarrett8h (simdAdd8h (PolyVec128 p lo) (PolyVec128 p hi)) = PolyVec128 s' lo := by
  simpa using (inv_stage_pair (bf := true) hp hs hstage hkInit lo hi (kInit - lo.val / (2 * dVec)) (by simp [hCond])).1

private theorem inv_stage_add_barrett_comm {len dVec kInit : Nat} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (neonInvNttStage16 len kInit true p).1)
    (hstage : (len = 8 ∧ dVec = 1) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 128 ∧ dVec = 16))
    (hkInit : kInit < 128) (lo hi : Fin 32) (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec)) = true) :
    hwBarrett8h (simdAdd8h (PolyVec128 p hi) (PolyVec128 p lo)) = PolyVec128 s' lo := by
  simpa using (inv_stage_pair (bf := true) hp hs hstage hkInit lo hi (kInit - lo.val / (2 * dVec)) (by simp [hCond])).2.1

private theorem inv_stage_sub {len dVec kInit : Nat} {bf : Bool} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (neonInvNttStage16 len kInit bf p).1)
    (hstage : (len = 8 ∧ dVec = 1) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 128 ∧ dVec = 16))
    (hkInit : kInit < 128) (lo hi : Fin 32) (k : Nat)
    (hCond : (decide (lo.val % (2 * dVec) < dVec) && decide (hi.val = lo.val + dVec) && decide (k = kInit - lo.val / (2 * dVec))) = true) :
    simdMontMul8h (simdSub8h (PolyVec128 p hi) (PolyVec128 p lo)) (dup8x16 (zetaTableAt k)) = PolyVec128 s' hi :=
  (inv_stage_pair hp hs hstage hkInit lo hi k hCond).2.2

private theorem inv_barrett_final {p : Poly16} (hp : p.size = 256) (idx : Fin 32) :
    hwBarrett8h (PolyVec128 p idx) = PolyVec128 (p.map CryptoGames.MLKEM.neonBarrettReduce16) idx := by
  rw [← hwBarrett8h_fold]; exact barrett_vec_rw hp idx

private theorem neonInvNttMontgomery16_eq_stages (p0 : Poly16) :
    let s1 := (neonInvNttStage16 2 127 true p0).1
    let s2 := (neonInvNttStage16 4 63 false s1).1
    let s3 := (neonInvNttStage16 8 31 false s2).1
    let s4 := (neonInvNttStage16 16 15 true s3).1
    let s5 := (neonInvNttStage16 32 7 true s4).1
    let s6 := (neonInvNttStage16 64 3 true s5).1
    let s7 := (neonInvNttStage16 128 1 true s6).1
    s7.map CryptoGames.MLKEM.neonBarrettReduce16 = neonInvNttMontgomery16 p0 := by
  dsimp only; unfold neonInvNttMontgomery16
  have hk : ∀ len kInit bf p, (neonInvNttStage16 len kInit bf p).2 = kInit - 256 / (2 * len) := fun _ _ _ _ => by
    rw [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_eq_butterfly]
  rcases e1 : neonInvNttStage16 2 127 true p0 with ⟨p1, k1⟩
  have h1 : k1 = 63 := by have := hk 2 127 true p0; rw [e1] at this; exact this
  subst h1
  rcases e2 : neonInvNttStage16 4 63 false p1 with ⟨p2, k2⟩
  have h2 : k2 = 31 := by have := hk 4 63 false p1; rw [e2] at this; exact this
  subst h2
  rcases e3 : neonInvNttStage16 8 31 false p2 with ⟨p3, k3⟩
  have h3 : k3 = 15 := by have := hk 8 31 false p2; rw [e3] at this; exact this
  subst h3
  rcases e4 : neonInvNttStage16 16 15 true p3 with ⟨p4, k4⟩
  have h4 : k4 = 7 := by have := hk 16 15 true p3; rw [e4] at this; exact this
  subst h4
  rcases e5 : neonInvNttStage16 32 7 true p4 with ⟨p5, k5⟩
  have h5 : k5 = 3 := by have := hk 32 7 true p4; rw [e5] at this; exact this
  subst h5
  rcases e6 : neonInvNttStage16 64 3 true p5 with ⟨p6, k6⟩
  have h6 : k6 = 1 := by have := hk 64 3 true p5; rw [e6] at this; exact this
  subst h6
  rcases e7 : neonInvNttStage16 128 1 true p6 with ⟨p7, k7⟩
  dsimp only; simp only [e2, e3, e4, e5, e6, e7]

private def invChunk16 (stack : List (BitVec 8)) (s2 : Poly16) (k : Nat) : BitVec 128 :=
  if h : 1302 ≤ k ∧ k < 1334 then PolyVec128 s2 ⟨k - 1302, by omega⟩ else vec128At stack k

private theorem invChunk16_poly (stack : List (BitVec 8)) (s2 : Poly16) (k : Nat)
    (hk : decide (1302 ≤ k ∧ k < 1334) = true) :
    invChunk16 stack s2 k = PolyVec128 s2 ⟨k - 1302, by have := of_decide_eq_true hk; omega⟩ := by
  simp [invChunk16, of_decide_eq_true hk]

private theorem invChunk16_eq_vec128At {stack : List (BitVec 8)} {s2 : Poly16} {k : Nat}
    (hLen : stack.length = 25792) (hS2 : PolyOnStack stack 20832 s2) :
    invChunk16 stack s2 k = vec128At stack k := by
  unfold invChunk16; split_ifs with h1
  · have hS := hS2 ⟨k - 1302, by omega⟩
    rw [show 20832 + 16 * (k - 1302) = 16 * k by omega, ← encodeLE_vec128At (by omega)] at hS
    have hD := congrArg (Val.decodeLE .w128) hS; dsimp only [Val.encodeLE] at hD
    rw [val_decodeLE_leBytes128, val_decodeLE_leBytes128] at hD; exact (Val.v128.inj hD).symm
  · rfl

set_option maxRecDepth 2048 in
private theorem b48_to_b72_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {dqCt1 : Dfrac} {s2 : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hs2Sz : s2.size = 256)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hRo3f0 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs)) (hS2 : PolyOnStack stack 20832 s2)
    (hNext : ∀ stack',
      let s3 := (neonInvNttStage16 8 31 false s2).1
      let s4 := (neonInvNttStage16 16 15 true s3).1
      let s5 := (neonInvNttStage16 32 7 true s4).1
      let s6 := (neonInvNttStage16 64 3 true s5).1
      let s7 := (neonInvNttStage16 128 1 true s6).1
      let s8 := s7.map CryptoGames.MLKEM.neonBarrettReduce16
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      PolyOnStack stack' 19296 (vPoly16 ct2Bs) → PolyOnStack stack' 11984 s8 →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 73 (b73EntryArgs (ab 0) dkPtr zetasPtr 0) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 48
        [ .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
          .int .w64 (ab 0 + 25856#64), .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] [] := by
  set s3 := (neonInvNttStage16 8 31 false s2).1
  set s4 := (neonInvNttStage16 16 15 true s3).1
  set s5 := (neonInvNttStage16 32 7 true s4).1
  set s6 := (neonInvNttStage16 64 3 true s5).1
  set s7 := (neonInvNttStage16 128 1 true s6).1
  set s8 := s7.map CryptoGames.MLKEM.neonBarrettReduce16
  have hs3Sz : s3.size = 256 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_size hs2Sz (by decide) (by decide)
  have hs4Sz : s4.size = 256 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_size hs3Sz (by decide) (by decide)
  have hs5Sz : s5.size = 256 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_size hs4Sz (by decide) (by decide)
  have hs6Sz : s6.size = 256 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_size hs5Sz (by decide) (by decide)
  have hs7Sz : s7.size = 256 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_size hs6Sz (by decide) (by decide)
  have h3A := inv_stage_add (len := 8) (dVec := 1) (kInit := 31) (s' := s3) hs2Sz rfl (Or.inl ⟨rfl, rfl⟩) (by decide)
  have h3AC := inv_stage_add_comm (len := 8) (dVec := 1) (kInit := 31) (s' := s3) hs2Sz rfl (Or.inl ⟨rfl, rfl⟩) (by decide)
  have h3S := inv_stage_sub (len := 8) (dVec := 1) (kInit := 31) (bf := false) (s' := s3) hs2Sz rfl (Or.inl ⟨rfl, rfl⟩) (by decide)
  have h4AB := inv_stage_add_barrett (len := 16) (dVec := 2) (kInit := 15) (s' := s4) hs3Sz rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide)
  have h4ABC := inv_stage_add_barrett_comm (len := 16) (dVec := 2) (kInit := 15) (s' := s4) hs3Sz rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide)
  have h4S := inv_stage_sub (len := 16) (dVec := 2) (kInit := 15) (bf := true) (s' := s4) hs3Sz rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide)
  have h5AB := inv_stage_add_barrett (len := 32) (dVec := 4) (kInit := 7) (s' := s5) hs4Sz rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)
  have h5ABC := inv_stage_add_barrett_comm (len := 32) (dVec := 4) (kInit := 7) (s' := s5) hs4Sz rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)
  have h5S := inv_stage_sub (len := 32) (dVec := 4) (kInit := 7) (bf := true) (s' := s5) hs4Sz rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)
  have h6AB := inv_stage_add_barrett (len := 64) (dVec := 8) (kInit := 3) (s' := s6) hs5Sz rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)
  have h6ABC := inv_stage_add_barrett_comm (len := 64) (dVec := 8) (kInit := 3) (s' := s6) hs5Sz rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)
  have h6S := inv_stage_sub (len := 64) (dVec := 8) (kInit := 3) (bf := true) (s' := s6) hs5Sz rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)
  have h7AB := inv_stage_add_barrett (len := 128) (dVec := 16) (kInit := 1) (s' := s7) hs6Sz rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by decide)
  have h7ABC := inv_stage_add_barrett_comm (len := 128) (dVec := 16) (kInit := 1) (s' := s7) hs6Sz rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by decide)
  have h7S := inv_stage_sub (len := 128) (dVec := 16) (kInit := 1) (bf := true) (s' := s7) hs6Sz rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by decide)
  have h8B := inv_barrett_final hs7Sz
  let symMapNone : SymId → Option SymVal := fun _ => none
  let bases : Nat → BitVec 64 := fun _ => ab 0
  have hSymOk : ∀ s sv, symMapNone s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => by cases h
  have hAllocaOk : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun slot sv h => by
    dsimp only [allocaMap0] at h; split_ifs at h with hs; cases h; rw [hs]; rfl
  let sbufs48 : List SymBuf := [{ base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (invChunk16 stack s2), cache16 := [], cache8 := [] }]
  have hBases48 : ∀ idx sb, sbufs48[idx]? = some sb → sb.base = bases idx := fun idx sb h => by
    rcases idx with _ | idx
    · simp only [sbufs48, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]
    · simp [sbufs48] at h
  have hInvMatch : SymBuf.Matches { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (invChunk16 stack s2), cache16 := [], cache8 := [] } (.init (ab 0) .full stack) :=
    ⟨stack, rfl, hBase.len, by dsimp only; decide, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ k hf _ hk => by cases hf; dsimp only at hk; rw [invChunk16_eq_vec128At hBase.len hS2]; exact (encodeLE_vec128At (by have := hBase.len; omega)).symm)⟩
  have hM48 : SymBufsMatch sbufs48 [.init (ab 0) .full stack] := symBufsMatch_cons hInvMatch symBufsMatch_nil
  let sa48 : List SymVal :=
    [ .val (.int .w64 zetasPtr), .val (.int .w64 (dkPtr + 384#64)), .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
      .val (.v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0)) ]
  rw [show [ .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
    .int .w64 (ab 0 + 25856#64), .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0) ] = sa48.map (SymVal.eval bases) from rfl]
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) ?_
  -- Step `b48..b71` straight in `arm64WpPromotedBlock`
  step_wp_br_clean 48 [92, 91, 90, 89, 88, 36, 47, 45, 5, 0, 50, 7, 13, 31, 33, 29, 12, 14, 1, 21, 20, 18, 3, 16, 6, 4, 2] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa48 sbufs48 hBases48 hM48 sa49 sbufs49 hBases49 m49 hM49 ; [invChunk16_poly, Nat.reduceSub, BitVec.or_self, const128_eq_dup_ff33, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, fm31, h3A, h3AC, h3S]
  step_wp_br_clean 49 [24, 106, 105, 104, 103, 102, 45, 58, 61, 97, 9, 71, 3, 23, 19, 92, 30, 65, 10, 13, 6, 7, 0, 1, 41, 14, 12, 50, 28, 48] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa49 sbufs49 hBases49 hM49 sa50 sbufs50 hBases50 m50 hM50 ; [invChunk16_poly, Nat.reduceSub, BitVec.or_self, const128_eq_dup_ff7e, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, fm30, fm29, fm28, fm27, fm26, fm25, h3A, h3AC, h3S]
  step_wp_br_clean 50 [4, 111, 110, 109, 108, 107, 106, 81, 105, 104, 35, 32, 26, 7, 6, 43, 68, 62, 99, 98, 13, 3, 96, 49, 11, 24, 54, 10, 16, 0, 87, 86, 51, 30, 2, 15] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa50 sbufs50 hBases50 hM50 sa51 sbufs51 hBases51 m51 hM51 ; [invChunk16_poly, Nat.reduceSub, BitVec.or_self, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, fm24, fm23, fm22, fm21, h3A, h3AC, h3S]
  step_wp_br_clean 51 [5, 110, 109, 108, 107, 106, 14, 12, 21, 8, 10, 3, 63, 97, 96, 95, 7, 29, 90, 89, 88, 87, 69, 31, 1, 0, 24, 2, 70, 79, 67, 59, 17] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa51 sbufs51 hBases51 hM51 sa52 sbufs52 hBases52 m52 hM52 ; [invChunk16_poly, Nat.reduceSub, BitVec.or_self, const128_eq_dup_0400, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, fm20, fm19, fm18, fm17, h3A, h3AC, h3S]
  step_wp_br_clean 52 [109, 108, 107, 106, 105, 41, 39, 102, 18, 16, 5, 26, 95, 94, 40, 20, 19, 63, 92, 2, 13, 3, 0, 87, 86, 73, 8, 34, 83, 9, 33, 7, 78] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa52 sbufs52 hBases52 hM52 sa53 sbufs53 hBases53 m53 hM53 ; [BitVec.or_self, const128_eq_dup_f2ff, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm16, fm15, h3A, h3AC, h3S, h4AB, h4ABC, h4S]
  step_wp_br_clean 53 [104, 103, 102, 101, 100, 69, 3, 0, 9, 20, 19, 57, 39, 87, 41, 85, 83, 38, 22, 12, 31, 11, 1, 8, 18, 17, 5, 40, 72] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa53 sbufs53 hBases53 hM53 sa54 sbufs54 hBases54 m54 hM54 ; [BitVec.or_self, const128_eq_dup_0400, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm14, h4AB, h4ABC, h4S]
  step_wp_br_clean 54 [104, 103, 102, 101, 100, 11, 55, 1, 37, 36, 0, 39, 5, 50, 23, 34, 9, 17, 53, 15, 21, 30, 20, 26, 19, 7, 18, 8, 4, 3, 2, 77, 76] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa54 sbufs54 hBases54 hM54 sa55 sbufs55 hBases55 m55 hM55 ; [BitVec.or_self, const128_eq_dup_0400, const128_eq_dup_00b6, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm13, fm12, h4AB, h4ABC, h4S]
  step_wp_br_clean 55 [108, 107, 106, 105, 104, 52, 42, 101, 33, 22, 19, 17, 23, 30, 92, 31, 13, 20, 2, 3, 11, 0, 10, 8, 32, 21, 14, 5, 4, 76] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa55 sbufs55 hBases55 hM55 sa56 sbufs56 hBases56 m56 hM56 ; [BitVec.or_self, const128_eq_dup_f2ff, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm11, fm10, h4AB, h4ABC, h4S]
  step_wp_br_clean 56 [32, 28, 24, 61, 17, 104, 103, 102, 101, 100, 42, 69, 97, 1, 4, 40, 3, 66, 13, 30, 92, 91, 36, 19, 89, 6, 7, 15, 85, 31, 12, 8, 80, 63, 11, 10, 0, 2, 14] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa56 sbufs56 hBases56 hM56 sa57 sbufs57 hBases57 m57 hM57 ; [BitVec.or_self, const128_eq_dup_f2ff, const128_eq_dup_00ca, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm10, fm9, fm7, h4AB, h4ABC, h4S, h5AB, h5ABC, h5S]
  step_wp_br_clean 57 [112, 111, 110, 11, 108, 107, 106, 105, 104, 103, 102, 47, 27, 4, 49, 6, 22, 93, 92, 91, 1, 9, 14, 88, 87, 86, 2, 44, 3, 31, 13, 23, 80, 79, 45, 51, 5, 19] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa57 sbufs57 hBases57 hM57 sa58 sbufs58 hBases58 m58 hM58 ; [BitVec.or_self, const128_eq_dup_0400, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm7, h5AB, h5ABC, h5S]
  step_wp_br_clean 58 [108, 107, 106, 11, 104, 103, 102, 101, 100, 99, 17, 1, 4, 0, 7, 6, 9, 59, 64, 92, 91, 90, 89, 3, 15, 5, 10, 84, 83, 36, 35, 46, 19, 24, 32, 13, 75, 8, 30, 20, 2, 71] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa58 sbufs58 hBases58 hM58 sa59 sbufs59 hBases59 m59 hM59 ; [BitVec.or_self, const128_eq_dup_f2ff, const128_eq_dup_ff55, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm6, h4AB, h4ABC, h5AB, h5ABC, h5S]
  step_wp_br_clean 59 [109, 108, 107, 6, 105, 104, 103, 102, 101, 100, 20, 4, 11, 41, 14, 0, 5, 89, 8, 17, 38, 82, 81, 10, 2, 13, 1, 9, 18, 68] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa59 sbufs59 hBases59 hM59 sa60 sbufs60 hBases60 m60 hM60 ; [BitVec.or_self, const128_eq_dup_f2ff, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm8, fm6, fm5, h4AB, h4ABC, h4S, h5AB, h5ABC, h5S]
  step_wp_br_clean 60 [100, 99, 98, 63, 96, 95, 94, 93, 92, 91, 66, 3, 2, 87, 9, 48, 5, 6, 8, 16, 0, 35, 18, 22, 11, 47, 1, 29, 24, 53, 32, 71] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa60 sbufs60 hBases60 hM60 sa61 sbufs61 hBases61 m61 hM61 ; [BitVec.or_self, const128_eq_dup_0400, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm5, fm4, h5AB, h5ABC, h5S]
  step_wp_br_clean 61 [104, 103, 102, 48, 100, 99, 98, 97, 96, 95, 51, 66, 2, 3, 7, 4, 39, 45, 20, 10, 9, 6, 0, 16, 12, 26, 14, 43, 17, 74, 73] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa61 sbufs61 hBases61 hM61 sa62 sbufs62 hBases62 m62 hM62 ; [BitVec.or_self, const128_eq_dup_0400, const128_eq_dup_f2ff, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm4, fm3, h5AB, h5ABC, h5S, h6AB, h6ABC, h6S]
  step_wp_br_clean 62 [102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 0, 6, 10, 5, 8, 11, 12, 2, 45, 39, 13, 9, 3, 1, 19, 77, 22, 31, 62, 73, 72] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa62 sbufs62 hBases62 hM62 sa63 sbufs63 hBases63 m63 hM63 ; [BitVec.or_self, const128_eq_dup_f2ff, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm3, h6AB, h6ABC, h6S]
  step_wp_br_clean 63 [103, 102, 101, 47, 99, 98, 97, 96, 95, 94, 49, 63, 17, 4, 0, 19, 16, 9, 5, 8, 14, 10, 11, 6, 79, 78, 13, 2, 75, 74, 73] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa63 sbufs63 hBases63 hM63 sa64 sbufs64 hBases64 m64 hM64 ; [BitVec.or_self, const128_eq_dup_0400, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm3, fm2, h6AB, h6ABC, h6S]
  step_wp_br_clean 64 [102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 1, 15, 19, 34, 0, 7, 3, 20, 8, 13, 16, 4, 77, 28, 10, 11, 74, 73, 72] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa64 sbufs64 hBases64 hM64 sa65 sbufs65 hBases65 m65 hM65 ; [BitVec.or_self, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm2, h6AB, h6ABC, h6S]
  step_wp_br_clean 65 [103, 102, 101, 99, 98, 97, 96, 95, 94, 31, 44, 15, 0, 17, 28, 4, 14, 9, 3, 2, 1, 16, 5, 10, 79, 36, 12, 7, 75, 74, 73] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa65 sbufs65 hBases65 hM65 sa66 sbufs66 hBases66 m66 hM66 ; [BitVec.or_self, const128_eq_dup_0400, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm2, h6AB, h6ABC, h6S, h7AB, h7ABC]
  step_wp_br_clean 66 [102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 8, 1, 18, 29, 7, 10, 15, 9, 20, 6, 0, 17, 2, 11, 78, 27, 13, 4, 74, 73, 72] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa66 sbufs66 hBases66 hM66 sa67 sbufs67 hBases67 m67 hM67 ; [BitVec.or_self, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm1, h7AB, h7ABC, h7S]
  step_wp_br_clean 67 [101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 25, 0, 26, 9, 13, 7, 6, 5, 15, 76, 8, 4, 10, 2, 72, 71, 70] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa67 sbufs67 hBases67 hM67 sa68 sbufs68 hBases68 m68 hM68 ; [BitVec.or_self, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm1, h7AB, h7ABC, h7S]
  step_wp_br_clean 68 [97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 8, 5, 18, 0, 1, 6, 24, 23, 10, 4, 7, 3, 77, 9, 2, 72, 71, 70] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa68 sbufs68 hBases68 hM68 sa69 sbufs69 hBases69 m69 hM69 ; [BitVec.or_self, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm1, h7AB, h7ABC, h7S]
  step_wp_br_clean 69 [102, 101, 100, 99, 98, 97, 96, 95, 94, 2, 57, 7, 5, 10, 40, 11, 14, 29, 22, 9, 1, 17, 80, 50, 8, 6, 77, 76] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa69 sbufs69 hBases69 hM69 sa70 sbufs70 hBases70 m70 hM70 ; [BitVec.or_self, const128_eq_dup_0400, simdMul8h_dup_sub, simdSqdmulh8h_dup_sub, simdSqdmulh8h_q_mul, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, fm1, h7AB, h7ABC, h7S, h8B]
  step_wp_br_clean 70 [102, 101, 100, 99, 98, 97, 96, 95, 94, 53, 4, 1, 10, 45, 25, 14, 42, 8, 19, 0, 60, 34, 5, 2, 80, 37, 3, 16, 7, 76, 75] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa70 sbufs70 hBases70 hM70 sa71 sbufs71 hBases71 m71 hM71 ; [BitVec.or_self, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, h8B]
  step_wp_br_clean 71 [104, 103, 102, 101, 100, 99, 98, 97, 96, 6, 2, 35, 30, 1, 45, 4, 3, 5, 0, 18, 11, 9, 80, 23, 43, 12, 60, 75] ; symMapNone allocaMap0 bases hSymOk hAllocaOk sa71 sbufs71 hBases71 hM71 sa72 sbufs72 hBases72 m72 hM72 ; [BitVec.or_self, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, h8B]
  -- Step `b72`: ops `0..34`, `memcpy(11984, 20832, 512)`, ops `36..51` -> `b73`
  refine stepBlk_decaps768 72 (decaps768_blk_eq 72 rfl) ?_
  rw [show (decapsBlk 72).ops.map PromotedOp.orig = ((decapsBlk 72).ops.take 35).map PromotedOp.orig ++ ((decapsBlk 72).ops.drop 35).map PromotedOp.orig from rfl, ← List.map_reverse]
  eval_step_chunked hStep72a se72a sb72a : symMapNone , allocaMap0 , ((decapsBlk 72).ops.take 35) , sa72.reverse , sbufs72
  simp_bind hClB72a sbufs72a : sb72a using [BitVec.or_self, const128_eq_dup_0400, const128_eq_dup_f2ff, simdSqdmulh8h_dup_20159, simdAdd8h_dup_0400, simdMla8h_dup_f2ff, hwBarrett8h_fold, h8B]
  refine arm64WpFuncM_of_stepMlKemOpsFast hBases72 hSymOk hAllocaOk hStep72a hM72 fun m72a hM72a => ?_
  rw [hClB72a] at hM72a
  rcases symBufsMatch_cons_elim hM72a with ⟨c0, m72a_1, rfl, hC0, hM72a_1⟩
  have hNil := symBufsMatch_nil_elim hM72a_1; subst hNil
  have hC0Save := hC0
  rcases hC0 with ⟨stk1, rfl, hLen1, hBnd1, hCb1, hLk16_1, hLk8_1, hCh1⟩
  have hC0Vec : ({ listHeadSymBuf sbufs72a with chunk16 := some (vec128At stack) } : SymBuf).Matches (.init (ab 0) .full stk1) :=
    ⟨stk1, rfl, hLen1, hBnd1, hCb1, hLk16_1, hLk8_1, fun _ k hf hMiss hk => by
      cases hf; rw [← invChunk16_eq_vec128At hBase.len hS2]; exact hCh1 _ k rfl hMiss hk⟩
  have hKeys72 := mem_cache16_of_keys_all (cache := (listHeadSymBuf sbufs72a).cache16)
    (pred := fun a => (a == 144) || (2272 ≤ a && a < 2384) || (20832 ≤ a && a < 21344)) rfl
  have hBase1 := stage3BaseInv_of_symBuf_writes hBase hC0Vec rfl rfl (fun p hp => by
    have h := hKeys72 p hp; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega)
  have hRo400_1 : (stk1.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := (hC0Save.get_cache16 rfl).2.2.trans ro400_encodeLE_word128
  have hRo3f0_1 : (stk1.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := by
    simpa only [Nat.mul_one] using (slice_preserved_of_symBuf_matches hC0Vec hBase.len rfl rfl (off := 160) (m := 1) (by decide) (by decide)
      (fun p hp => by have h := hKeys72 p hp; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega)).trans hRo3f0
  have hV1 := polyOnStack_of_symBuf_preserved hC0Vec hBase.len rfl rfl (by decide) (by decide)
    (fun p hp => by have h := hKeys72 p hp; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega) hV
  have hS8_1 : PolyOnStack stk1 20832 s8 := polyOnStack_of_lookup_list hC0Save rfl
  have hSp2272 : (stk1.drop 2272).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 20159#16)) := (hC0Save.get_cache16 rfl).2.2
  have hSp2352 : (stk1.drop 2352).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)) := (hC0Save.get_cache16 rfl).2.2
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk1] ∗ F) ⊢ ptsTo (ab 0) .full stk1 ∗ F) ?_
  rw [show ((decapsBlk 72).ops.drop 35).map PromotedOp.orig = .orig (.call 0 1 [52, 51, 50]) :: ((decapsBlk 72).ops.drop 36).map PromotedOp.orig from rfl]
  extract_senv_let hCallArgs callArgs : se72a , [52, 51, 50]
  have hCallArgsEq : envGetList (se72a.map (SymVal.eval bases)) [52, 51, 50] =
      [.int .w64 (ab 0 + 11984#64), .int .w64 (ab 0 + 20832#64), .int .w64 512#64] := by
    rw [envGetList_map_symVal, hCallArgs]; dsimp only [callArgs, List.map, SymVal.eval, bases]
    simp only [show BitVec.zeroExtend W.w64.bits 512#32 = 512#64 by decide]
  refine arm64WpFuncM_call_memcpy_stack_rl hCalls.memcpy_full_ok hab hLen1 (dstOff := 11984) (srcOff := 20832) (n := 512) (by decide) (by decide) hCallArgsEq ?_
  set stk2 := writeSlice stk1 11984 ((stk1.drop 20832).take 512)
  have hLen1' : stk1.length = 25792 := hLen1
  have hLen2 : stk2.length = 25792 := by rw [writeSlice_length (by simp [hLen1']), hLen1']
  have hBase2 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk2 := stage3BaseInv_of_writeSlice (wOff := 11984) (val := (stk1.drop 20832).take 512) hBase1 (by simp [hLen1']) (Or.inr (Or.inr ⟨by decide, by simp [hLen1']⟩))
  have hRo400_2 : (stk2.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := (writeSlice_slice_disjoint_left (by decide) (by omega)).trans hRo400_1
  have hRo3f0_2 : (stk2.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := (writeSlice_slice_disjoint_left (by decide) (by omega)).trans hRo3f0_1
  have h512Len : ((stk1.drop 20832).take 512).length = 512 := by simp [hLen1']
  have hV2 : PolyOnStack stk2 19296 (vPoly16 ct2Bs) := polyOnStack_writeSlice_disjoint_right hV1 (by rw [h512Len]; decide) (by rw [h512Len, hLen1']; decide)
  have hS8_2 : PolyOnStack stk2 11984 s8 := polyOnStack_of_memcpy hLen1' (by decide) (by decide) hS8_1
  have hSp2272_2 : (stk2.drop 2272).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 20159#16)) := (writeSlice_slice_disjoint_left (by decide) (by omega)).trans hSp2272
  have hSp2352_2 : (stk2.drop 2352).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)) := (writeSlice_slice_disjoint_left (by decide) (by omega)).trans hSp2352
  let sb72Tail : List SymBuf :=
    [{ base := ab 0, len := 25792, dq := .full, constBytes := some stk2, chunk16 := none, cache16 := [(2272, dup8x16 20159#16), (2352, dup8x16 3329#16)], cache8 := [] }]
  have hBasesTail : ∀ idx sb, sb72Tail[idx]? = some sb → sb.base = bases idx := fun idx sb h => by
    rcases idx with _ | idx
    · simp only [sb72Tail, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]
    · simp [sb72Tail] at h
  have hMatchTail : SymBufsMatch sb72Tail [.init (ab 0) .full stk2] := by
    refine symBufsMatch_cons ⟨stk2, rfl, hLen2, by dsimp only; decide, (fun _ h => by cases h; rfl),
      fun off v hLk => ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩ symBufsMatch_nil
    dsimp only [sb72Tail, lookupNat] at hLk
    split_ifs at hLk with h1 h2
    · cases hLk; rw [show off = 2272 from (Nat.eq_of_beq_eq_true h1).symm]; exact ⟨by decide, by dsimp only; decide, hSp2272_2⟩
    · cases hLk; rw [show off = 2352 from (Nat.eq_of_beq_eq_true h2).symm]; exact ⟨by decide, by dsimp only; decide, hSp2352_2⟩
  rw [show ((decapsBlk 72).ops.drop 36).map PromotedOp.orig = ((decapsBlk 72).ops.drop 36).map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  eval_step_chunked hStep72b se72b sb72b : symMapNone , allocaMap0 , ((decapsBlk 72).ops.drop 36) , (.ptr 0 11984 :: se72a) , sb72Tail
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    (ptsTo (ab 0) .full stk2 ∗ F) ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk2] ∗ F) ?_
  rw [show (.int .w64 (ab 0 + 11984#64) :: se72a.map (SymVal.eval bases)) = (.ptr 0 11984 :: se72a).map (SymVal.eval bases) from rfl]
  refine arm64WpFuncM_of_stepMlKemOpsFast hBasesTail hSymOk hAllocaOk hStep72b hMatchTail fun m73 hM73 => ?_
  rcases symBufsMatch_cons_elim hM73 with ⟨c0', m73_1, rfl, hC0', hM73_1⟩
  have hNil' := symBufsMatch_nil_elim hM73_1; subst hNil'
  rcases hC0' with ⟨bs', rfl, _, _, hCb, _, _, _⟩
  rw [hCb stk2 rfl]
  dsimp only [evalPromotedOps]
  rw [show (decapsBlk 72).term = .br 73 [6, 4, 66, 65, 64, 63, 62, 61, 2, 0, 10, 12, 15, 14] from rfl]
  dsimp only [evalPromotedTerm]
  extract_senv_let hA73 a73 : se72b , [6, 4, 66, 65, 64, 63, 62, 61, 2, 0, 10, 12, 15, 14]
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk2] ∗ F) ⊢ ptsTo (ab 0) .full stk2 ∗ F) ?_
  refine arm64WpFuncM_term_br (vs := b73EntryArgs (ab 0) dkPtr zetasPtr 0) ?_ (hNext stk2 hBase2 hRo400_2 hRo3f0_2 hV2 hS8_2)
  rw [envGetList_map_symVal, hA73]
  dsimp only [a73, b73EntryArgs, List.map, SymVal.eval, bases, ProofLib.V4.evalBinOp]
  simp only [show (0#64 ||| 0#64) = BitVec.ofNat 64 (32 * 0) by decide,
    show BitVec.zeroExtend W.w64.bits 1441#32 = 1441#64 by decide,
    show BitVec.zeroExtend W.w64.bits 55457#32 = 55457#64 by decide]

/-- Full Stage 3C (`b44..b72 -> b73`): 7-layer NEON InvNTT producing
    `neonInvNttMontgomery16 (dotPoly16 dkBs ct1Bs)` at `11984..12496` (and saving `ro400`/`ro3f0`). -/
private theorem invNtt_b44_to_b73_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr ro3f0Ptr ro400Ptr : BitVec 64} {dqCt1 dqZ : Dfrac}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1) (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hSym12 : envCtx.symAddr 12 = ro3f0Ptr) (hSym13 : envCtx.symAddr 13 = zetasPtr + 248#64)
    (hSym14 : envCtx.symAddr 14 = ro400Ptr) (hSym15 : envCtx.symAddr 15 = zetasPtr + 124#64)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs)) (hDot : PolyOnStack stack 20832 (dotPoly16 dkBs ct1Bs))
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      PolyOnStack stack' 19296 (vPoly16 ct2Bs) →
      PolyOnStack stack' 11984 (neonInvNttMontgomery16 (dotPoly16 dkBs ct1Bs)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
       ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
       ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 73 (b73EntryArgs (ab 0) dkPtr zetasPtr 0) []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
     ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
     ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost 44
        [ .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64) ] [] := by
  set p0 := dotPoly16 dkBs ct1Bs
  have hp0Sz : p0.size = 256 := by
    dsimp only [p0, dotPoly16]
    exact LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.polyAdd16_size _ _
  set s1 := (neonInvNttStage16 2 127 true p0).1
  set s2 := (neonInvNttStage16 4 63 false s1).1
  have hs1Sz : s1.size = 256 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_size hp0Sz (by decide) (by decide)
  have hs2Sz : s2.size = 256 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.neonInvNttStage16_size hs1Sz (by decide) (by decide)
  refine wpBlock_of_bufReaches_jump (F := ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ F)
    (P := fun m46 => ∃ stack1, m46 = [.init (ab 0) .full stack1, .init zetasPtr dqZ zetasAtom.bytes,
      .init ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes] ∧
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack1 ∧ PolyOnStack stack1 19296 (vPoly16 ct2Bs) ∧ PolyOnStack stack1 20832 s1)
    (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (b44_b45_buf hSym12 hSym13 hp0Sz hBase hV hDot fun stack1 hB1 hV1 hS1 => BufReaches.done _ _ _ _ ⟨rfl, stack1, rfl, hB1, hV1, hS1⟩) ?_
  rintro m46 ⟨stack1, rfl, hB1, hV1, hS1⟩
  refine wpBlock_of_bufReaches_jump (F := ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ F)
    (P := fun m48 => ∃ stack2, m48 = [.init (ab 0) .full stack2, .init zetasPtr dqZ zetasAtom.bytes,
      .init ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes] ∧
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack2 ∧
      (stack2.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes ∧ PolyOnStack stack2 19296 (vPoly16 ct2Bs) ∧ PolyOnStack stack2 20832 s2)
    (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (b46_b47_buf hSym14 hSym15 hs1Sz hB1 hV1 hS1 fun stack2 hB2 hRo3f0 hV2 hS2 => BufReaches.done _ _ _ _ ⟨rfl, stack2, rfl, hB2, hRo3f0, hV2, hS2⟩) ?_
  rintro m48 ⟨stack2, rfl, hB2, hRo3f0, hV2, hS2⟩
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2, .init zetasPtr dqZ zetasAtom.bytes,
      .init ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes] ∗ (ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ F)) ⊢
    ptsTo (ab 0) .full stack2 ∗ (ptsTo zetasPtr dqZ zetasAtom.bytes ∗ ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
      ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ F)) ?_
  refine b48_to_b72_ok hCalls hab hs2Sz hB2 hRo3f0 hV2 hS2 fun stack3 hB3 hRo400_3 hRo3f0_3 hV3 hS8_3 => ?_
  rw [neonInvNttMontgomery16_eq_stages p0] at hS8_3
  exact hNext stack3 hB3 hRo400_3 hRo3f0_3 hV3 hS8_3

/-! ### Section 5D: Post-InvNTT `v - su` & Barrett (`b73 -> b74`) -/

private theorem b73_loop_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr : BitVec 64} {invW : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hRo400 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hRo3f0 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs)) (hInv : PolyOnStack stack 11984 invW)
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      PolyOnStack stack' 11984 (cpaDecDiff16 (vPoly16 ct2Bs) invW) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 74
        (decaps768B76Args (ab 0) dkPtr zetasPtr) [] [.init (ab 0) .full stack'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 73
      (b73EntryArgs (ab 0) dkPtr zetasPtr 0) [] [.init (ab 0) .full stack] arm64BufRawSem := by
  set diff := cpaDecDiff16 (vPoly16 ct2Bs) invW
  suffices hLoop : ∀ rem c stk, c + rem = 16 → 0 < rem →
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk →
      (stk.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stk.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      PolyOnStack stk 19296 (vPoly16 ct2Bs) →
      (∀ k : Fin 32, (stk.drop (11984 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (if k.val < 2 * c then PolyVec128 diff k else PolyVec128 invW k))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 73
        (b73EntryArgs (ab 0) dkPtr zetasPtr c) [] [.init (ab 0) .full stk] arm64BufRawSem from
    hLoop 16 0 stack rfl (by decide) hBase hRo400 hRo3f0 hV (fun k => by simp [hInv k])
  intro rem; induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ r ih =>
    intro c stk hSum _ hB hR40 hR3f hVv hPoly
    have hc : c < 16 := by omega
    have hLen := hB.len
    have hW0 : ab 0 + 11984#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (11984 + 32 * c) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hW1 : ab 0 + 11984#64 + BitVec.ofNat 64 (32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c + 16) := by rw [hW0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hV0A : ab 0 + 19296#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (19296 + 32 * c) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hV1A : ab 0 + 19296#64 + BitVec.ofNat 64 (32 * c) + 16#64 = ab 0 + BitVec.ofNat 64 (19296 + 32 * c + 16) := by rw [hV0A, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hReadW0 := bufCell_read_polyVec128 (off := 11984) ⟨2 * c, by omega⟩ hLen (by decide) (hW0.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega)))
      (by simpa only [show ¬ (2 * c < 2 * c) by omega, ↓reduceIte] using hPoly ⟨2 * c, by omega⟩)
    have hReadW1 := bufCell_read_polyVec128 (off := 11984) ⟨2 * c + 1, by omega⟩ hLen (by decide) (hW1.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega)))
      (by simpa only [show ¬ (2 * c + 1 < 2 * c) by omega, ↓reduceIte] using hPoly ⟨2 * c + 1, by omega⟩)
    have hReadV0 := bufCell_read_polyVec128 (off := 19296) ⟨2 * c, by omega⟩ hLen (by decide) (hV0A.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega))) (hVv _)
    have hReadV1 := bufCell_read_polyVec128 (off := 19296) ⟨2 * c + 1, by omega⟩ hLen (by decide) (hV1A.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega))) (hVv _)
    generalize hw0 : PolyVec128 invW ⟨2 * c, by omega⟩ = w0 at hReadW0
    generalize hw1 : PolyVec128 invW ⟨2 * c + 1, by omega⟩ = w1 at hReadW1
    generalize hv0 : PolyVec128 (vPoly16 ct2Bs) ⟨2 * c, by omega⟩ = v0 at hReadV0
    generalize hv1 : PolyVec128 (vPoly16 ct2Bs) ⟨2 * c + 1, by omega⟩ = v1 at hReadV1
    have hDiff0 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwBarrettMla8h
        (simdAdd8h v0 (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNegMont1441_8h w0)) =
        PolyVec128 diff ⟨2 * c, by omega⟩ := by
      rw [← hw0, ← hv0]; exact LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwCpaSubVecL_eq _ _ hc
    have hDiff1 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwBarrettMla8h
        (simdAdd8h (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwNegMont1441_8h w1) v1) =
        PolyVec128 diff ⟨2 * c + 1, by omega⟩ := by
      rw [← hw1, ← hv1]; exact LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.hwCpaSubVecR_eq _ _ hc
    generalize ho0 : PolyVec128 diff ⟨2 * c, by omega⟩ = out0 at hDiff0
    generalize ho1 : PolyVec128 diff ⟨2 * c + 1, by omega⟩ = out1 at hDiff1
    refine BufReaches.step_blk_eq (decaps768_blk_eq 73 rfl) rfl ?_
    buf_pure_load_init 73, 3, .w128, 2, 0, hReadW0, se0, (b73EntryArgs (ab 0) dkPtr zetasPtr c).reverse
    buf_pure_load 73, 4, 2, .w128, 0, 0, hReadW1, (SymVal.val (.v128 w0) :: se0), se1
    buf_pure_load 73, 7, 22, .w128, 21, 0, hReadV0, (SymVal.val (.v128 w1) :: se1), se2
    buf_pure_load 73, 30, 2, .w128, 0, 0, hReadV1, (SymVal.val (.v128 v0) :: se2), se3
    buf_pure_step 73, 33, 10, (SymVal.val (.v128 v1) :: se3), se4
    extract_senv_let hSt0A st0A : se4 , [42]
    extract_senv_let hSt0V st0V : se4 , [1]
    have hF2ffDup : (0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 : BitVec 128) = dup8x16 62207#16 := by decide
    have hOut0 : envGet (se4.map (SymVal.eval (fun _ => 0#64))) 1 = .v128 out0 := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt0V)]
      dsimp only [st0V, SymVal.eval]; rw [const128_eq_dup_0400, hF2ffDup]; exact congrArg Val.v128 hDiff0
    have hAddr0 : (envGet (se4.map (SymVal.eval (fun _ => 0#64))) 42).as64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c) := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt0A)]; dsimp only [st0A, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]; exact hW0
    buf_do_store 73, 43, .w128, 42, 1, 0, hAddr0, hOut0,
      (BufCell.write_init_at (ab 0) stk (11984 + 32 * c) .w128 (.v128 out0) (by omega) (by dsimp [MemW.bytes]; omega))
    set stk1 := writeSlice stk (11984 + 32 * c) (Val.encodeLE .w128 (.v128 out0))
    have hE0 : (Val.encodeLE .w128 (.v128 out0)).length = 16 := leBytes128_len_eq out0
    have hE1 : (Val.encodeLE .w128 (.v128 out1)).length = 16 := leBytes128_len_eq out1
    have hLen1 : stk1.length = 25792 := by rw [writeSlice_length (by omega), hLen]
    buf_pure_step 73, 44, 2, se4, se5
    extract_senv_let hSt1A st1A : se5 , [0]
    extract_senv_let hSt1V st1V : se5 , [2]
    have hOut1 : envGet (se5.map (SymVal.eval (fun _ => 0#64))) 2 = .v128 out1 := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt1V)]
      dsimp only [st1V, SymVal.eval]; rw [const128_eq_dup_0400, hF2ffDup]; exact congrArg Val.v128 hDiff1
    have hAddr1 : (envGet (se5.map (SymVal.eval (fun _ => 0#64))) 0).as64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c + 16) := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hSt1A)]; dsimp only [st1A, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]; exact hW1
    buf_do_store 73, 46, .w128, 0, 2, 0, hAddr1, hOut1,
      (BufCell.write_init_at (ab 0) stk1 (11984 + 32 * c + 16) .w128 (.v128 out1) (by omega) (by dsimp [MemW.bytes]; omega))
    set stk2 := writeSlice stk1 (11984 + 32 * c + 16) (Val.encodeLE .w128 (.v128 out1))
    buf_pure_tail 73, 47, se5, se6
    extract_senv_let hC73 c73 : se6 , [0]
    extract_senv_let hT73A t73A : se6 , [36, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46]
    extract_senv_let hE73A e73A : se6 , [56, 55, 54, 53, 52]
    dsimp only [evalPromotedOps]
    rw [show (decapsBlk 73).term = .condBr 0 73 [36, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46] 74 [56, 55, 54, 53, 52] from rfl]
    dsimp only [evalPromotedTerm]
    have hNextOff : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
      rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [show (envGet (se6.map (SymVal.eval (fun _ => 0#64))) 0).asBool = decide (c + 1 < 16) by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hC73)]
      dsimp only [c73, SymVal.eval, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, Val.asBool]
      rw [hNextOff]; exact cond_mul_succ_lt16 32 (by decide) (by decide) hc]
    have hB1 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk1 :=
      stage3BaseInv_of_writeSlice hB (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hB2 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk2 :=
      stage3BaseInv_of_writeSlice hB1 (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hR40_2 : (stk2.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := by
      rw [writeSlice_slice_disjoint_left (by omega) (by omega), writeSlice_slice_disjoint_left (by omega) (by omega)]; exact hR40
    have hR3f_2 : (stk2.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := by
      rw [writeSlice_slice_disjoint_left (by omega) (by omega), writeSlice_slice_disjoint_left (by omega) (by omega)]; exact hR3f
    have hVv2 : PolyOnStack stk2 19296 (vPoly16 ct2Bs) :=
      polyOnStack_writeSlice_disjoint_right (polyOnStack_writeSlice_disjoint_right hVv (by omega) (by omega)) (by omega) (by omega)
    have hPoly2 := polyHybrid_step2 hLen (off := 11984) (by decide) hc ho0.symm ho1.symm hPoly
    by_cases hLt : c + 1 < 16
    · simp only [hLt, decide_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hT73A]
      have hEqA : t73A.map (SymVal.eval (fun _ => 0#64)) = b73EntryArgs (ab 0) dkPtr zetasPtr (c + 1) := by
        dsimp only [t73A, b73EntryArgs, List.map, SymVal.eval, ProofLib.V4.evalBinOp]; simp only [hNextOff]
      rw [hEqA]; exact ih (c + 1) stk2 (by omega) (by omega) hB2 hR40_2 hR3f_2 hVv2 hPoly2
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hE73A]
      have hEqE : e73A.map (SymVal.eval (fun _ => 0#64)) = decaps768B76Args (ab 0) dkPtr zetasPtr := rfl
      rw [hEqE]; exact hNext stk2 hB2 hR40_2 hR3f_2 (fun k => by simpa only [show k.val < 2 * (c + 1) by omega, ↓reduceIte] using hPoly2 k)

private theorem b73_loop_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {invW : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hRo400 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hRo3f0 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hV : PolyOnStack stack 19296 (vPoly16 ct2Bs)) (hInv : PolyOnStack stack 11984 invW)
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      PolyOnStack stack' 11984 (cpaDecDiff16 (vPoly16 ct2Bs) invW) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 74 (decaps768B76Args (ab 0) dkPtr zetasPtr) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 73 (b73EntryArgs (ab 0) dkPtr zetasPtr 0) [] := by
  refine wpBlock_of_bufReaches_jump
    (P := fun m74 => ∃ stack', m74 = [.init (ab 0) .full stack'] ∧
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' ∧
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes ∧
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes ∧
      PolyOnStack stack' 11984 (cpaDecDiff16 (vPoly16 ct2Bs) invW))
    (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (b73_loop_buf hBase hRo400 hRo3f0 hV hInv fun stack' hB' h40' h3f' hD' => BufReaches.done _ _ _ _ ⟨rfl, stack', rfl, hB', h40', h3f', hD'⟩) ?_
  rintro m74 ⟨stack', rfl, hB', h40', h3f', hD'⟩
  exact AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm) (hNext stack' hB' h40' h3f' hD')

/-! ### Section 5E: Compress1 + Serialize1 (`b74..b75 -> b76`: `m'` at `20832..20864`) -/

private theorem ro410_word128_eq :
    AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off410Atom.bytes 0 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 := by decide

private theorem ro420_word128_eq :
    AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off420Atom.bytes 0 = 0x00800040002000100008000400020001#128 := by decide

private theorem bfi_insertBits_strh_eq (h0 h1 : BitVec 16) :
    let w11 : BitVec 64 := (((h0.zeroExtend 128).truncate 32).zeroExtend 64)
    let w12 : BitVec 64 := (((h1.zeroExtend 128).truncate 32).zeroExtend 64)
    let bfi32 : BitVec 32 := ProofLib.V4.bvInsertBits 8 24 (w11.truncate 32) (w12.truncate 32)
    AsmCore.leBytes16 ((bfi32.zeroExtend 64).truncate 16) = [h0.truncate 8, h1.truncate 8] := by
  dsimp only [ProofLib.V4.bvInsertBits, AsmCore.leBytes16]
  rw [show ~~~(BitVec.ofNat 32 (2 ^ 24 - 1) <<< 8) = 0x000000ff#32 by decide,
      show BitVec.ofNat 32 (2 ^ 24 - 1) = 0x00ffffff#32 by decide]
  simp only [List.cons.injEq, and_true]
  constructor <;> {
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  }

private theorem slice32_eq_flatten_chunks2 {bs : List (BitVec 8)} {off : Nat} {f : Nat → List (BitVec 8)} :
    ∀ n, off + 2 * n ≤ bs.length → (∀ j < n, (bs.drop (off + 2 * j)).take 2 = f j) →
      (bs.drop off).take (2 * n) = ((List.range n).map f).flatten := by
  intro n; induction n with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hlen hchunks
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
      ← ih (by omega) (fun j hj => hchunks j (by omega)), show 2 * (k + 1) = 2 * k + 2 by omega,
      List.take_add, List.drop_drop, hchunks k (by omega)]

private def b75EntryArgs (ab0 dkPtr zetasPtr : BitVec 64) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 c), .int .w64 (ab0 + BitVec.ofNat 64 (12000 + 32 * c)),
    .int .w64 (ab0 + 20832#64), .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64),
    .int .w64 (ab0 + 21096#64), .int .w64 (ab0 + 20832#64), .int .w64 (ab0 + 25856#64),
    .v128 (dup8x16 1664#16), .v128 (dup8x16 64704#16),
    .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off420Atom.bytes 0),
    .v128 (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off410Atom.bytes 0) ]

private theorem b74_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr ro410Ptr ro420Ptr : BitVec 64} {dqCt1 : Dfrac} {diff : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1)
    (hSym16 : envCtx.symAddr 16 = ro410Ptr) (hSym17 : envCtx.symAddr 17 = ro420Ptr)
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hRo400 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hRo3f0 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hDiff : PolyOnStack stack 11984 diff)
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      PolyOnStack stack' 11984 diff →
      (ptsTo (ab 0) .full stack' ∗ ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
       ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 75 (b75EntryArgs (ab 0) dkPtr zetasPtr 0) []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
     ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 74 (decaps768B76Args (ab 0) dkPtr zetasPtr) [] := by
  let symMap74 : SymId → Option SymVal := fun s => if s = 16 then some (.ptr 1 0) else if s = 17 then some (.ptr 2 0) else none
  let bases := stackZetasRoBases (ab 0) ro410Ptr ro420Ptr
  have hSymOk : ∀ s sv, symMap74 s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro s sv h; dsimp only [symMap74] at h
    split_ifs at h with h16 h17
    · cases h; rw [h16, hSym16]; rfl
    · cases h; rw [h17, hSym17]; rfl
  have hAllocaOk := stackZetasRo_alloca_ok ab ro410Ptr ro420Ptr
  have stepPureNil : ∀ {P : SepProp} {Q : StepOutcome → SepProp} {Qt : List Val → SepProp} {ops1 : List Op} {ops2 : List PromotedOp}
      {senv senv' : List SymVal} {cont : List Val → RegEnv → FuncM StepOutcome},
      stepMlKemOpsFast symMap74 allocaMap0 ops1 senv [] = some (senv', []) →
      (P ⊢ arm64WpFuncM envCtx cfg onExit Q Qt (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ops2 (senv'.map (SymVal.eval bases)) [] cont)) →
      P ⊢ arm64WpFuncM envCtx cfg onExit Q Qt (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops1.map .orig ++ ops2) (senv.map (SymVal.eval bases)) [] cont) := by
    intro P Q Qt ops1 ops2 senv senv' cont hSt hK
    refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_nil]; sep_perm : P ⊢ interpBufMem arm64V4Arch.logic [] ∗ P) ?_
    refine arm64WpFuncM_of_stepMlKemOpsFast (fun _ _ h => by simp at h) hSymOk hAllocaOk hSt symBufsMatch_nil fun m hM => ?_
    have hNil := symBufsMatch_nil_elim hM; subst hNil
    exact AtomSep.Entails.trans (by simp only [interpBufMem_arm64_nil]; sep_perm) hK
  refine stepBlk_decaps768 74 (decaps768_blk_eq 74 rfl) ?_
  rw [show (decapsBlk 74).ops.map PromotedOp.orig = ((decapsBlk 74).ops.take 14).map PromotedOp.orig ++ ((decapsBlk 74).ops.drop 14).map PromotedOp.orig from rfl]
  let sa74 : List SymVal := [.val (.int .w64 zetasPtr), .val (.int .w64 (dkPtr + 384#64)), .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]
  rw [show (decaps768B76Args (ab 0) dkPtr zetasPtr).reverse = sa74.reverse.map (SymVal.eval bases) from rfl]
  eval_step_chunked hStep74a se74a sb74a : symMap74 , allocaMap0 , ((decapsBlk 74).ops.take 14) , sa74.reverse , []
  refine stepPureNil hStep74a ?_
  rw [show ((decapsBlk 74).ops.drop 14).map PromotedOp.orig = .orig (.call 0 1 [8, 6, 10]) :: ((decapsBlk 74).ops.drop 15).map PromotedOp.orig from rfl]
  extract_senv_let hC1A c1A : se74a , [8, 6, 10]
  have hC1Eq : envGetList (se74a.map (SymVal.eval bases)) [8, 6, 10] = [.int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 11984#64), .int .w64 512#64] := by
    rw [envGetList_map_symVal, hC1A]; dsimp only [c1A, List.map, SymVal.eval, bases]
    simp only [show BitVec.zeroExtend W.w64.bits 512#32 = 512#64 by decide]; rfl
  refine arm64WpFuncM_call_memcpy_stack_lr hCalls.memcpy_full_ok hab hBase.len (srcOff := 11984) (dstOff := 20832) (n := 512) (by decide) (by decide) hC1Eq ?_
  set stk1 := writeSlice stack 20832 ((stack.drop 11984).take 512)
  have hLen1 : stk1.length = 25792 := by rw [writeSlice_length (by simp [hBase.len]), hBase.len]
  have hBase1 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk1 := stage3BaseInv_of_writeSlice (wOff := 20832) (val := (stack.drop 11984).take 512) hBase (by simp [hBase.len]) (Or.inr (Or.inr ⟨by decide, by simp [hBase.len]⟩))
  have hRo400_1 : (stk1.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := (writeSlice_slice_disjoint_left (by decide) (by have := hBase.len; omega)).trans hRo400
  have hRo3f0_1 : (stk1.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := (writeSlice_slice_disjoint_left (by decide) (by have := hBase.len; omega)).trans hRo3f0
  have hDiff1 : PolyOnStack stk1 20832 diff := polyOnStack_of_memcpy hBase.len (by decide) (by decide) hDiff
  rw [show ((decapsBlk 74).ops.drop 15).map PromotedOp.orig = (((decapsBlk 74).ops.drop 15).take 8).map PromotedOp.orig ++ ((decapsBlk 74).ops.drop 23).map PromotedOp.orig from rfl,
    show (.int .w64 (ab 0 + 20832#64) :: se74a.map (SymVal.eval bases)) = (.ptr 0 20832 :: se74a).map (SymVal.eval bases) from rfl]
  eval_step_chunked hStep74b se74b sb74b : symMap74 , allocaMap0 , (((decapsBlk 74).ops.drop 15).take 8) , (.ptr 0 20832 :: se74a) , []
  refine stepPureNil hStep74b ?_
  rw [show ((decapsBlk 74).ops.drop 23).map PromotedOp.orig = .orig (.call 0 1 [2, 0, 4]) :: ((decapsBlk 74).ops.drop 24).map PromotedOp.orig from rfl]
  extract_senv_let hC2A c2A : se74b , [2, 0, 4]
  have hC2Eq : envGetList (se74b.map (SymVal.eval bases)) [2, 0, 4] = [.int .w64 (ab 0 + 11984#64), .int .w64 (ab 0 + 20832#64), .int .w64 512#64] := by
    rw [envGetList_map_symVal, hC2A]; dsimp only [c2A, List.map, SymVal.eval, bases]
    simp only [show BitVec.zeroExtend W.w64.bits 512#32 = 512#64 by decide]; rfl
  refine arm64WpFuncM_call_memcpy_stack_rl hCalls.memcpy_full_ok hab hLen1 (dstOff := 11984) (srcOff := 20832) (n := 512) (by decide) (by decide) hC2Eq ?_
  set stk2 := writeSlice stk1 11984 ((stk1.drop 20832).take 512)
  have hLen2 : stk2.length = 25792 := by rw [writeSlice_length (by simp [hLen1]), hLen1]
  have hBase2 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk2 := stage3BaseInv_of_writeSlice (wOff := 11984) (val := (stk1.drop 20832).take 512) hBase1 (by simp [hLen1]) (Or.inr (Or.inr ⟨by decide, by simp [hLen1]⟩))
  have hRo400_2 : (stk2.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := (writeSlice_slice_disjoint_left (by decide) (by omega)).trans hRo400_1
  have hRo3f0_2 : (stk2.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := (writeSlice_slice_disjoint_left (by decide) (by omega)).trans hRo3f0_1
  have hDiff2 : PolyOnStack stk2 11984 diff := polyOnStack_of_memcpy hLen1 (by decide) (by decide) hDiff1
  let sbufs74 : List SymBuf :=
    [ { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (vec128At stk2), cache16 := [], cache8 := [] },
      { base := ro410Ptr, len := 16, dq := .discarded, constBytes := some libcrux_ml_kem_cst16_off410Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] },
      { base := ro420Ptr, len := 16, dq := .discarded, constBytes := some libcrux_ml_kem_cst16_off420Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ]
  have hBases74 : ∀ idx sb, sbufs74[idx]? = some sb → sb.base = bases idx := fun idx sb h => by
    rcases idx with _ | _ | _ | idx
    · simp only [sbufs74, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
    · simp only [sbufs74, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
    · simp only [sbufs74, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; rfl
    · simp [sbufs74] at h
  have hMatch74 : SymBufsMatch sbufs74 [.init (ab 0) .full stk2, .init ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes, .init ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes] :=
    symBufsMatch_cons (symBuf_stack_init (ab 0) stk2 hLen2)
      (symBufsMatch_cons (SymBuf.Matches.init_constBytes (by decide)) (symBufsMatch_cons (SymBuf.Matches.init_constBytes (by decide)) symBufsMatch_nil))
  rw [show ((decapsBlk 74).ops.drop 24).map PromotedOp.orig = ((decapsBlk 74).ops.drop 24).map PromotedOp.orig ++ [] from (List.append_nil _).symm,
    show (.int .w64 (ab 0 + 11984#64) :: se74b.map (SymVal.eval bases)) = (.ptr 0 11984 :: se74b).map (SymVal.eval bases) from rfl]
  eval_step_chunked hStep74c se74c sb74c : symMap74 , allocaMap0 , ((decapsBlk 74).ops.drop 24) , (.ptr 0 11984 :: se74b) , sbufs74
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    (ptsTo (ab 0) .full stk2 ∗ (ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
      ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ F)) ⊢
    interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk2, .init ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes,
      .init ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes] ∗ F) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast hBases74 hSymOk hAllocaOk hStep74c hMatch74 fun m75 hM75 => ?_
  rcases symBufsMatch_cons_elim hM75 with ⟨c0, m1, rfl, hC0, hM1⟩
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, m2, rfl, hC1, hM2⟩
  rcases symBufsMatch_cons_elim hM2 with ⟨c2, m3, rfl, hC2, hM3⟩
  have hNil3 := symBufsMatch_nil_elim hM3; subst hNil3
  have hC0Save := hC0
  rcases hC0 with ⟨stk3, rfl, _, _, _, _, _, _⟩
  rcases hC1 with ⟨r1', rfl, _, _, hR1Cb, _, _, _⟩; rw [hR1Cb _ rfl]
  rcases hC2 with ⟨r2', rfl, _, _, hR2Cb, _, _, _⟩; rw [hR2Cb _ rfl]
  have hKeys74 := mem_cache16_of_keys_all (cache := (listHeadSymBuf sb74c).cache16) (pred := fun a => (a == 20832) || (a == 20848)) rfl
  have hBase3 := stage3BaseInv_of_symBuf_writes hBase2 hC0Save rfl rfl (fun p hp => by have h := hKeys74 p hp; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega)
  have hRo400_3 : (stk3.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := by
    simpa only [Nat.mul_one] using (slice_preserved_of_symBuf_matches hC0Save hLen2 rfl rfl (off := 144) (m := 1) (by decide) (by decide)
      (fun p hp => by have h := hKeys74 p hp; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega)).trans hRo400_2
  have hRo3f0_3 : (stk3.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := by
    simpa only [Nat.mul_one] using (slice_preserved_of_symBuf_matches hC0Save hLen2 rfl rfl (off := 160) (m := 1) (by decide) (by decide)
      (fun p hp => by have h := hKeys74 p hp; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega)).trans hRo3f0_2
  have hDiff3 := polyOnStack_of_symBuf_preserved hC0Save hLen2 rfl rfl (by decide) (by decide)
    (fun p hp => by have h := hKeys74 p hp; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega) hDiff2
  rw [show (decapsBlk 74).term = .br 75 [4, 2, 42, 58, 57, 56, 55, 54, 18, 17, 7, 12] from rfl]
  extract_senv_let hA75 a75 : se74c , [4, 2, 42, 58, 57, 56, 55, 54, 18, 17, 7, 12]
  refine AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk3, .init ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes,
      .init ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes] ∗ F) ⊢
    ptsTo (ab 0) .full stk3 ∗ ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
      ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ F) ?_
  refine arm64WpFuncM_term_br (vs := b75EntryArgs (ab 0) dkPtr zetasPtr 0) ?_ (hNext stk3 hBase3 hRo400_3 hRo3f0_3 hDiff3)
  rw [envGetList_map_symVal, hA75]
  dsimp only [a75, b75EntryArgs, List.map, SymVal.eval, bases, stackZetasRoBases, ProofLib.V4.evalBinOp]
  simp only [Nat.mul_zero, Nat.add_zero, show (0#64 ||| 0#64) = BitVec.ofNat 64 0 by decide]; rfl

private theorem b75_loop_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sretPtr dkPtr zetasPtr : BitVec 64} {diff : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)}
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hRo400 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hRo3f0 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hDiff : PolyOnStack stack 11984 diff)
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      (stack'.drop 20832).take 32 = ((List.range 16).map (ser1ChunkAt diff)).flatten →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 76
        (decaps768B76Args (ab 0) dkPtr zetasPtr) [] [.init (ab 0) .full stack'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 75
      (b75EntryArgs (ab 0) dkPtr zetasPtr 0) [] [.init (ab 0) .full stack] arm64BufRawSem := by
  suffices hLoop : ∀ rem c stk, c + rem = 16 → 0 < rem →
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk →
      (stk.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stk.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      PolyOnStack stk 11984 diff → (∀ j < c, (stk.drop (20832 + 2 * j)).take 2 = ser1ChunkAt diff j) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 75
        (b75EntryArgs (ab 0) dkPtr zetasPtr c) [] [.init (ab 0) .full stk] arm64BufRawSem from
    hLoop 16 0 stack rfl (by decide) hBase hRo400 hRo3f0 hDiff (fun _ hj => by omega)
  intro rem; induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ r ih =>
    intro c stk hSum _ hB hR40 hR3f hDf hDone
    have hc : c < 16 := by omega
    have hLen := hB.len
    have hD0A : ab 0 + BitVec.ofNat 64 (12000 + 32 * c) + 18446744073709551600#64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c) := by
      rw [BitVec.add_assoc, show 12000 + 32 * c = (11984 + 32 * c) + 16 by omega, BitVec.ofNat_add,
        BitVec.add_assoc, show (BitVec.ofNat 64 16 + 18446744073709551600#64) = 0#64 by decide, BitVec.add_zero]
    have hD1A : ab 0 + BitVec.ofNat 64 (12000 + 32 * c) + 18446744073709551600#64 + 16#64 = ab 0 + BitVec.ofNat 64 (11984 + 32 * c + 16) := by
      rw [hD0A, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hReadD0 := bufCell_read_polyVec128 (off := 11984) ⟨2 * c, by omega⟩ hLen (by decide) (hD0A.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega))) (hDf _)
    have hReadD1 := bufCell_read_polyVec128 (off := 11984) ⟨2 * c + 1, by omega⟩ hLen (by decide) (hD1A.trans (congrArg (ab 0 + BitVec.ofNat 64 ·) (by dsimp only; omega))) (hDf _)
    generalize hd0 : PolyVec128 diff ⟨2 * c, by omega⟩ = d0 at hReadD0
    generalize hd1 : PolyVec128 diff ⟨2 * c + 1, by omega⟩ = d1 at hReadD1
    refine BufReaches.step_blk_eq (decaps768_blk_eq 75 rfl) rfl ?_
    buf_pure_load_init 75, 2, .w128, 0, 0, hReadD0, se0, (b75EntryArgs (ab 0) dkPtr zetasPtr c).reverse
    buf_pure_load 75, 3, 2, .w128, 0, 0, hReadD1, (SymVal.val (.v128 d0) :: se0), se1
    buf_pure_step 75, 6, 43, (SymVal.val (.v128 d1) :: se1), se2
    extract_senv_let hStA stA : se2 , [1]
    extract_senv_let hStV stV : se2 , [0]
    let h0 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift8h d0)
    let h1 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift8h d1)
    let w11 : BitVec 64 := ((h0.zeroExtend 128).truncate 32).zeroExtend 64
    let w12 : BitVec 64 := ((h1.zeroExtend 128).truncate 32).zeroExtend 64
    let bfi32 : BitVec 32 := ProofLib.V4.bvInsertBits 8 24 (w11.truncate 32) (w12.truncate 32)
    let outW16 : BitVec 16 := (bfi32.zeroExtend 64).truncate 16
    have hStVEq : envGet (se2.map (SymVal.eval (fun _ => 0#64))) 0 = .int .w16 outW16 := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hStV)]
      dsimp only [stV, SymVal.eval, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, W.bits, outW16, bfi32, w11, w12, h0, h1,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift8h,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf]
      have hAs32 : ∀ v : BitVec 32, Val.asInt .w32 (.int .w32 v) = v := fun _ => rfl
      have hAs64 : ∀ v : BitVec 64, Val.asInt .w64 (.int .w64 v) = v := fun _ => rfl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hAs32, hAs64, ro410_word128_eq, ro420_word128_eq]
    have hStAEq : (envGet (se2.map (SymVal.eval (fun _ => 0#64))) 1).as64 = ab 0 + BitVec.ofNat 64 (20832 + 2 * c) := by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hStA)]
      dsimp only [stA, SymVal.eval, ProofLib.V4.evalBinOp, Val.as64]
      rw [BitVec.zero_or, BitVec.add_assoc,
        show (BitVec.ofNat 64 c <<< ((1#64 : BitVec 64).toNat % 64)) = BitVec.ofNat 64 (2 * c) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega, ← BitVec.ofNat_add]
    have hEncOut : Val.encodeLE .w16 (.int .w16 outW16) = ser1ChunkAt diff c := by
      dsimp only [Val.encodeLE, ser1ChunkAt]; simp only [Nat.mod_eq_of_lt hc, hd0, hd1]; exact bfi_insertBits_strh_eq h0 h1
    buf_do_store 75, 49, .w16, 1, 0, 0, hStAEq, hStVEq,
      (BufCell.write_init_at (ab 0) stk (20832 + 2 * c) .w16 (.int .w16 outW16) (by omega) (by dsimp [MemW.bytes]; omega))
    set stk1 := writeSlice stk (20832 + 2 * c) (Val.encodeLE .w16 (.int .w16 outW16))
    have hELen : (Val.encodeLE .w16 (.int .w16 outW16)).length = 2 := by rw [hEncOut]; exact LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.ser1ChunkAt_length diff c
    have hLen1 : stk1.length = 25792 := by rw [writeSlice_length (by omega), hLen]
    buf_pure_tail 75, 50, se2, se3
    extract_senv_let hC75 c75 : se3 , [0]
    extract_senv_let hT75A t75A : se3 , [40, 38, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50]
    extract_senv_let hE75A e75A : se3 , [58, 57, 56, 55, 54]
    dsimp only [evalPromotedOps]
    rw [show (decapsBlk 75).term = .condBr 0 75 [40, 38, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50] 76 [58, 57, 56, 55, 54] from rfl]
    dsimp only [evalPromotedTerm]
    have hNextC : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by rw [← BitVec.ofNat_add]
    rw [show (envGet (se3.map (SymVal.eval (fun _ => 0#64))) 0).asBool = decide (c + 1 < 16) by
      rw [envGet_of_extract1 (bases := fun _ => 0#64) (by exact hC75)]
      dsimp only [c75, SymVal.eval, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, Val.asBool]
      rw [hNextC]; simpa only [Nat.one_mul] using cond_mul_succ_lt16 1 (by decide) (by decide) hc]
    have hB1 : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stk1 := stage3BaseInv_of_writeSlice (wOff := 20832 + 2 * c) (val := Val.encodeLE .w16 (.int .w16 outW16)) hB (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hR40_1 : (stk1.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := (writeSlice_slice_disjoint_left (by omega) (by omega)).trans hR40
    have hR3f_1 : (stk1.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := (writeSlice_slice_disjoint_left (by omega) (by omega)).trans hR3f
    have hDf1 : PolyOnStack stk1 11984 diff := polyOnStack_writeSlice_disjoint_left hDf (by omega) (by omega)
    have hDone1 : ∀ j < c + 1, (stk1.drop (20832 + 2 * j)).take 2 = ser1ChunkAt diff j := fun j hj => by
      by_cases hjc : j = c
      · subst hjc; simpa only [hELen] using (writeSlice_slice_eq (bs := stk) (off := 20832 + 2 * j) (by omega)).trans hEncOut
      · rw [writeSlice_slice_disjoint_left (by omega) (by omega)]; exact hDone j (by omega)
    by_cases hLt : c + 1 < 16
    · simp only [hLt, decide_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hT75A]
      have hNextPtr : ab 0 + BitVec.ofNat 64 (12000 + 32 * c) + 32#64 = ab 0 + BitVec.ofNat 64 (12000 + 32 * (c + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
      have hEqA : t75A.map (SymVal.eval (fun _ => 0#64)) = b75EntryArgs (ab 0) dkPtr zetasPtr (c + 1) := by
        dsimp only [t75A, b75EntryArgs, List.map, SymVal.eval, ProofLib.V4.evalBinOp]; simp only [hNextC, hNextPtr]
      rw [hEqA]; exact ih (c + 1) stk1 (by omega) (by omega) hB1 hR40_1 hR3f_1 hDf1 hDone1
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_; dsimp only; rw [envGetList_map_symVal, hE75A]
      have hEqE : e75A.map (SymVal.eval (fun _ => 0#64)) = decaps768B76Args (ab 0) dkPtr zetasPtr := rfl
      rw [hEqE]
      exact hNext stk1 hB1 hR40_1 hR3f_1 (slice32_eq_flatten_chunks2 (off := 20832) 16 (by omega) (fun j hj => hDone1 j (by omega)))

private theorem b75_loop_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr dkPtr zetasPtr : BitVec 64} {diff : Poly16}
    {dkBs ct1Bs ct2Bs stack : List (BitVec 8)} {F : SepProp}
    (hBase : Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack)
    (hRo400 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hRo3f0 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hDiff : PolyOnStack stack 11984 diff)
    (hNext : ∀ stack',
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' →
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes →
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes →
      (stack'.drop 20832).take 32 = ((List.range 16).map (ser1ChunkAt diff)).flatten →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 76 (decaps768B76Args (ab 0) dkPtr zetasPtr) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 75 (b75EntryArgs (ab 0) dkPtr zetasPtr 0) [] := by
  refine wpBlock_of_bufReaches_jump
    (P := fun m76 => ∃ stack', m76 = [.init (ab 0) .full stack'] ∧
      Stage3BaseInv (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs stack' ∧
      (stack'.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes ∧
      (stack'.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes ∧
      (stack'.drop 20832).take 32 = ((List.range 16).map (ser1ChunkAt diff)).flatten)
    (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (b75_loop_buf hBase hRo400 hRo3f0 hDiff fun stack' hB' h40' h3f' hM' => BufReaches.done _ _ _ _ ⟨rfl, stack', rfl, hB', h40', h3f', hM'⟩) ?_
  rintro m76 ⟨stack', rfl, hB', h40', h3f', hM'⟩
  exact AtomSep.Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm) (hNext stack' hB' h40' h3f' hM')

/-! ### Section 5F: Pure Algebraic Bridge & Public Assembly (`decaps768V5_cpaDec_ok`) -/

private theorem cpaDec_ser1_eq_msg (dkBs ct1Bs ct2Bs : List (BitVec 8)) :
    let diff := cpaDecDiff16 (vPoly16 ct2Bs) (neonInvNttMontgomery16 (dotPoly16 dkBs ct1Bs))
    ((List.range 16).map (ser1ChunkAt diff)).flatten = decaps768CpaDecMsg dkBs ct1Bs ct2Bs := by
  dsimp only [decaps768CpaDecMsg, dotPoly16]
  have hs0 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.byteDecodeRaw12_poly16_spec ((dkBs.drop 0).take 384)
  have hs1 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.byteDecodeRaw12_poly16_spec ((dkBs.drop 384).take 384)
  have hs2 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.byteDecodeRaw12_poly16_spec ((dkBs.drop 768).take 384)
  have hu0d := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.decodeAndDecompress10_poly16_spec ((ct1Bs.drop 0).take 320)
  have hu1d := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.decodeAndDecompress10_poly16_spec ((ct1Bs.drop 320).take 320)
  have hu2d := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.decodeAndDecompress10_poly16_spec ((ct1Bs.drop 640).take 320)
  have hu0n := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNtt16_spec hu0d.1 hu0d.2 (decodeAndDecompress_size 10 _)
  have hu1n := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNtt16_spec hu1d.1 hu1d.2 (decodeAndDecompress_size 10 _)
  have hu2n := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNtt16_spec hu2d.1 hu2d.2 (decodeAndDecompress_size 10 _)
  have hBndLift : ∀ {p : Poly16}, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 1664 p →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 p := fun hp =>
    ⟨hp.1, fun i hi => ⟨by have := (hp.2 i hi).1; omega, by have := (hp.2 i hi).2; omega⟩⟩
  have hDotSpec := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.vecDot3_polyAdd16_spec
    hs0.1 hs1.1 hs2.1 (hBndLift hu0n.2.1) (hBndLift hu1n.2.1) (hBndLift hu2n.2.1)
    hs0.2 hs1.2 hs2.2 hu0n.2.2 hu1n.2.2 hu2n.2.2
  have hv := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure.decodeAndDecompress4_poly16_spec ct2Bs
  have hDotCan := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt.vecDotNtt_canonical 3
    #[byteDecodeMod 12 ((dkBs.drop 0).take 384), byteDecodeMod 12 ((dkBs.drop 384).take 384), byteDecodeMod 12 ((dkBs.drop 768).take 384)]
    #[polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 0).take 320)), polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 320).take 320)), polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 640).take 320))]
  exact LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure.cpaDec_compress1_eq_polySub hv.1 hv.2 hDotSpec.1 hDotSpec.2 hDotCan

public section

/-- Full Phases 1+2+3 (`b0..b75 -> b76`) of `mlkem768::incremental::decapsulate_compressed_key`
    under `keptAllocaPlan 25792`: runs CPA-PKE decryption producing
    `m' = decaps768CpaDecMsg dkBs ct1Bs ct2Bs` at `[20832..20864)` and all
    `Decaps768CpaDecStack` slices, handing off to block `76` with
    `decaps768B76Args (ab 0) dkPtr zetasPtr`. -/
theorem decaps768V5_cpaDec_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {sretPtr dkPtr ct1Ptr ct2Ptr
     ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
     ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr : BitVec 64}
    {dqDk dqCt1 dqCt2 dqZ : Dfrac}
    {dkBs ct1Bs ct2Bs : List (BitVec 8)} {F : SepProp}
    (hCalls : Decaps768CpaDecCallsOk envCtx dqCt1)
    (hSyms : Decaps768CpaDecSymsOk envCtx ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
      ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr)
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hDkBnd : dkPtr.toNat + 2400 ≤ 2 ^ 64) (hDkLen : dkBs.length = 2400)
    (hCt1Bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64) (hCt1Len : ct1Bs.length = 960)
    (hCt2Len : ct2Bs.length = 128)
    (hNext : ∀ stack m',
      Decaps768CpaDecStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs m' stack →
      (ptsTo (ab 0) .full stack ∗
       ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
       Decaps768CpaDecRoMem ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
         ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr dqZ ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 76 (decaps768B76Args (ab 0) dkPtr zetasPtr) []) :
    (ptsToUninit (ab 0) 25792 ∗
     ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
     Decaps768CpaDecRoMem ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
       ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr dqZ ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 0
        [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr] [] := by
  let _ := hDkBnd
  set RoNo3c0 :=
    ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗ ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗
    ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗ ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗
    ptsTo zetasPtr dqZ zetasAtom.bytes ∗ ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
    ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
    ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
    ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ F
  set Inputs := ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs
  refine AtomSep.Entails.trans (by dsimp only [Decaps768CpaDecRoMem, RoNo3c0]; sep_perm :
    _ ⊢ ptsToUninit (ab 0) 25792 ∗ ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗
        ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ RoNo3c0) ?_
  refine stage1_ok hCalls hSyms.sym2 hab hCt1Bnd hDkLen hCt1Len hCt2Len fun stk1 hS1 => ?_
  refine AtomSep.Entails.trans (by dsimp only [Decaps768CpaDecRoMem, RoNo3c0, Inputs]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stk1 ∗ Decaps768CpaDecRoMem ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
        ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr dqZ ∗ (Inputs ∗ F)) ?_
  refine stage2_ok hCalls hSyms hab hCt1Len hS1 fun stk2 hS2 => ?_
  refine b32_b33_ok hCalls hab hCt1Len hCt2Len hS2 fun stk3 hB3 hU0 hU1 hU2 hV3 => ?_
  set RoRestZ :=
    ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗
    ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗ ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗
    ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗ ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
    ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
    ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
    ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ (Inputs ∗ F)
  refine AtomSep.Entails.trans (by dsimp only [Decaps768CpaDecRoMem, RoRestZ]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stk3 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ RoRestZ) ?_
  refine dot_b34_to_b44_ok hSyms.sym11 hB3 hU0 hU1 hU2 hV3 fun stk4 hB4 hV4 hDot4 => ?_
  set RoRestInv :=
    ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗
    ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗ ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗
    ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗ ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
    ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
    ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ (Inputs ∗ F)
  refine AtomSep.Entails.trans (by dsimp only [RoRestZ, RoRestInv]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stk4 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
        ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
        ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ RoRestInv) ?_
  refine invNtt_b44_to_b73_ok hCalls hab hSyms.sym12 hSyms.sym13 hSyms.sym14 hSyms.sym15 hB4 hV4 hDot4 fun stk5 hB5 h40_5 h3f_5 hV5 hInv5 => ?_
  refine b73_loop_ok hB5 h40_5 h3f_5 hV5 hInv5 fun stk6 hB6 h40_6 h3f_6 hDiff6 => ?_
  set RoRest74 :=
    ptsTo ro3c0Ptr .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ ptsTo cst18Ptr .discarded cst8_off18Atom.bytes ∗
    ptsTo cst20Ptr .discarded cst8_off20Atom.bytes ∗ ptsTo cst28Ptr .discarded cst8_off28Atom.bytes ∗
    ptsTo cst30Ptr .discarded cst8_off30Atom.bytes ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
    ptsTo ro3d0Ptr .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗ ptsTo ro3e0Ptr .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
    ptsTo ro3f0Ptr .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ ptsTo ro400Ptr .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ (Inputs ∗ F)
  refine AtomSep.Entails.trans (by dsimp only [RoRestInv, RoRest74]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stk6 ∗ ptsTo ro410Ptr .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
        ptsTo ro420Ptr .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ RoRest74) ?_
  refine b74_ok hCalls hSyms.sym16 hSyms.sym17 hab hB6 h40_6 h3f_6 hDiff6 fun stk7 hB7 h40_7 h3f_7 hDiff7 => ?_
  refine b75_loop_ok hB7 h40_7 h3f_7 hDiff7 fun stk8 hB8 h40_8 h3f_8 hMPrime8 => ?_
  rw [cpaDec_ser1_eq_msg dkBs ct1Bs ct2Bs] at hMPrime8
  have hStack : Decaps768CpaDecStack (ab 0) sretPtr dkPtr dkBs ct1Bs ct2Bs (decaps768CpaDecMsg dkBs ct1Bs ct2Bs) stk8 :=
    ⟨hB8.len, hB8.sret_eq, h40_8, h3f_8, hB8.ptr248_eq, hB8.ro3e0_eq, hB8.ro3d0_eq,
     hB8.hpkPtr_eq, hB8.zPtr_eq, hB8.dkPtr_eq, hB8.ro3c0_eq, hB8.ct2384_eq, hB8.ct3472_eq, hMPrime8, rfl⟩
  exact AtomSep.Entails.trans (by dsimp only [Decaps768CpaDecRoMem, RoRest74, Inputs]; sep_perm :
    _ ⊢ ptsTo (ab 0) .full stk8 ∗ ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
        Decaps768CpaDecRoMem ro3c0Ptr cst18Ptr cst20Ptr cst28Ptr cst30Ptr zetasPtr
          ro3d0Ptr ro3e0Ptr ro3f0Ptr ro400Ptr ro410Ptr ro420Ptr dqZ ∗ F)
    (hNext stk8 (decaps768CpaDecMsg dkBs ct1Bs ct2Bs) hStack)

end

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5CpaDec
