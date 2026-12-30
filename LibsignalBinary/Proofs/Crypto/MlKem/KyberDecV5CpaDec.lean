/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import GeneratedLean.VDec.MlKemV5KyberDecDecompShards.Meta
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import ProofLib.Arm64.V5
public import ProofLib.Core.V5

import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DecompSer1
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Verification of `kyber_decapsulate` Phases 1+2+3 (`b0..b76 → b77`)

Verifies CPA-PKE decryption (`b0..b76 → b77`) of `neon::kyber_decapsulate`
(`GeneratedLean.VDec.MlKemV5KyberDecDecomp.mlkemV5KyberDec_l1`) under `keptAllocaPlan 34800`:
1. Sub-stage 1 (`b0..b8 → b9`): stack probing, spills (`sretPtr`, `H(pk)` ptr, `z` ptr, `skPtr`,
   `skPtr+384`, `ab0+30840`, `cst16_off2110`), and 12-bit NEON deserialization of `s_hat[0..3]`
   from `sk[0..1536)` into `stack[30576..32624)`.
2. Sub-stage 2 (`b9..b32 → b33`): spills `ctPtr` and FwdNTT constants (`cst16_off2120/2130`),
   runs 4 iterations of `deserialize_11` (`sym 5`) + NEON decompress-11 + FwdNTT (`b11..b32`)
   for `u_hat[0..3]` into `stack[4288..6336)`.
3. Sub-stage 3 (`b33..b76 → b77`): `deserialize_5` (`sym 7`) + NEON decompress-5 for `v` into
   `stack[26448..26960)`, 4-way dot product `s_hat · u_hat` (`b35..b44`), InvNTT (`b45..b73`),
   `v - su` (`b74`), and compress-1 / serialize-1 (`b75..b76`) writing `m'` (32 B) at
   `stack[28496..28528)` and handing off to `b77` with `kyberDecB77Args` and `KyberDecCpaDecStack`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5CpaDec

open _root_.Arm64 _root_.Arm64.Process
open scoped AtomSep
open scoped LibsignalBinary.Proofs.Common.FastSep
open AtomSep (Dfrac Entails SepProp emp ptsTo ptsToUninit ptsToUninit_split ptsToUninit_zero ptsTo_append ptsTo_nil)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.MlKemV5KyberDecDecomp (mlkemV5KyberDec_l1)
open LibsignalBinary.Generated.Crypto
  (cst16_off2110Atom cst16_off2120Atom cst16_off2130Atom cst16_off2140Atom cst16_off2150Atom
   cst16_off2160Atom cst16_off2170Atom lanon_20fd3809e27370e8d94213001821c248_0Atom
   libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (SymBuf SymBufsMatch SymVal arm64WpFuncM_of_stepMlKemOpsFast bufFuncMReaches_of_stepMlKemOpsFast
   bufReaches_br_of_stepMlKemOpsFast bufReaches_keptAllocaPlan evalMlKemRaw evalMlKemRaw_sound
   evalPromotedOps_append_bind keptAllocaPlan lookupNat stepMlKemOpsFast
   stepMlKemOpsFast_preserves_bases strictHead symBases symBases_agree
   symBufsMatch_cons symBufsMatch_cons_elim symBufsMatch_nil symBufsMatch_nil_elim symEnvGet
   wpOps_cons_load_materialize_arm64 wpOps_cons_pure_arm64 wpOps_cons_store_uninit_arm64)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
  (ExtBuf ExtBufsMatch ExtCfg ExtVal StackSeg allocaMapOfBase allocaMapOfRegions
   allocaSliceLookup allocaSliceLookup_matches arm64WpFuncM_isaRaw_preserveLow64
   arm64WpFuncM_of_stepExtOpsFast arm64WpFuncM_of_stepExtOpsFast_rel
   arm64WpPromotedBlock_kept_elim arm64WpPromotedBlock_kept_enter arm64WpPromotedBlock_kept_intro
   arm64WpPromotedBlock_kept_of_bufReaches bufFuncMReaches_of_stepExtOpsFast
   bufFuncMReaches_of_stepExtOpsFast_rel bufReaches_br_of_stepExtOpsFast
   bufReaches_br_of_stepExtOpsFast_rel bufReaches_condBr_of_stepExtOpsFast
   bufReaches_condBr_of_stepExtOpsFast_rel bufReaches_runExtBrChain_rel bv64_add_ofNat_add
   bv64_add_toNat_le bv64_page_add_off extBases extBases_agree extBufsMatch_cons
   extBufsMatch_cons_elim extBufsMatch_nil extBufsMatch_nil_elim extEnvAllExact extEnvGet
   extEnvMatches_map_eval interpBufMem_pair_init interpBufMem_quad_init
   interpBufMem_singleton_init interpBufMem_triple_init interpStackSegs interpStackSegs_append
   lookupNat_mem lookupSlot materializeStackSegs partitionSegs partitionSegs_interp
   ptsTo_merge_slice ptsTo_split_slice runExtBrChain segsContig stackMatchesSegs
   stepExtBr stepExtCondBr stepExtOpsFast stepExtOpsFast_preserves_bases stepUninitOpsFast
   symMapOfBase symMapOfBase_sound allocaMapOfBase_sound updateBytes_length
   wpOps_cons_call_arm64 wpOps_of_stepExtOpsFast wpOps_of_stepExtOpsFast_rel
   wpOps_of_stepUninitOpsFast)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (deserializeChunk16Bytes)
open CryptoGames.MLKEM
  (Poly Poly16 byteDecodeRaw byteDecodeMod decodeAndDecompress polyNtt vecDotNtt polyInvNtt
   polySub compressAndEncode)

public section

/-- Pure ML-KEM-1024 CPA-PKE decrypted 32-byte message `m' = Compress1(v - InvNTT(s_hat · u_hat))`. -/
@[expose] def kyberDecCpaDecMsg (skBs ctBs : List (BitVec 8)) : List (BitVec 8) :=
  let s0 := byteDecodeMod 12 ((skBs.drop 0).take 384)
  let s1 := byteDecodeMod 12 ((skBs.drop 384).take 384)
  let s2 := byteDecodeMod 12 ((skBs.drop 768).take 384)
  let s3 := byteDecodeMod 12 ((skBs.drop 1152).take 384)
  let u0 := polyNtt (decodeAndDecompress 11 ((ctBs.drop 0).take 352))
  let u1 := polyNtt (decodeAndDecompress 11 ((ctBs.drop 352).take 352))
  let u2 := polyNtt (decodeAndDecompress 11 ((ctBs.drop 704).take 352))
  let u3 := polyNtt (decodeAndDecompress 11 ((ctBs.drop 1056).take 352))
  let v := decodeAndDecompress 5 ((ctBs.drop 1408).take 160)
  compressAndEncode 1 (polySub v (polyInvNtt (vecDotNtt 4 #[s0, s1, s2, s3] #[u0, u1, u2, u3])))

/-- V5 `memset` specification writing into `ptsToUninit dst n` (`sym 0`, `ccId 1`). -/
@[expose] def kyberDecMemsetUninitV4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let c := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝

/-- V5 `memset` specification overwriting initialized `dstBs` (`sym 0`, `ccId 1`). -/
@[expose] def kyberDecMemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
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

/-- V5 `deserialize_11` specification (`sym 5`, `ccId 2`, args `[x0=inPtr, x1=22, x8=outPtr] → []`),
    overwriting initialized 32-byte `oldOut`, matching `PortableDeserialize.deserialize11Spec`. -/
@[expose] def kyberDecDeserialize11V4Spec (ccId : CallConvId) (dq : Dfrac)
    (inBs oldOut : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let inPtr := (args.getD 0 (.int .w64 0#64)).as64
    let inLen := (args.getD 1 (.int .w64 0#64)).as64
    let outPtr := (args.getD 2 (.int .w64 0#64)).as64
    ⌜inLen = 22#64 ∧ inBs.length = 22 ∧ oldOut.length = 32 ∧
      inPtr.toNat + 22 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq inBs ∗ ptsTo outPtr .full oldOut
  post := fun args rets =>
    let inPtr := (args.getD 0 (.int .w64 0#64)).as64
    let outPtr := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo inPtr dq inBs ∗ ptsTo outPtr .full (deserializeChunk16Bytes 11 inBs) ∗ ⌜rets = []⌝

/-- V5 `deserialize_5` specification (`sym 7`, `ccId 2`, args `[x0=inPtr, x1=10, x8=outPtr] → []`),
    overwriting initialized 32-byte `oldOut`, matching `PortableDeserializeBase.deserialize5Spec`. -/
@[expose] def kyberDecDeserialize5V4Spec (ccId : CallConvId) (dq : Dfrac)
    (inBs oldOut : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let inPtr := (args.getD 0 (.int .w64 0#64)).as64
    let inLen := (args.getD 1 (.int .w64 0#64)).as64
    let outPtr := (args.getD 2 (.int .w64 0#64)).as64
    ⌜inLen = 10#64 ∧ inBs.length = 10 ∧ oldOut.length = 32 ∧
      inPtr.toNat + 10 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq inBs ∗ ptsTo outPtr .full oldOut
  post := fun args rets =>
    let inPtr := (args.getD 0 (.int .w64 0#64)).as64
    let outPtr := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo inPtr dq inBs ∗ ptsTo outPtr .full (deserializeChunk16Bytes 5 inBs) ∗ ⌜rets = []⌝

/-- Call environment assumptions needed by Phases 1+2+3 (`b0..b76`):
    `sym 0` = `memset` (`ccId 1`), `sym 2` = `memcpy` (`ccId 1`),
    `sym 5` = `deserialize_11` (`ccId 2`), `sym 7` = `deserialize_5` (`ccId 2`). -/
structure KyberDecCpaDecCallsOk (envCtx : Arm64EnvCtx) (dqCt : Dfrac) : Prop where
  memset_uninit_ok : envCtx.calls 0 1 (kyberDecMemsetUninitV4Spec 1)
  memset_full_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 0 1 (kyberDecMemsetFullV4Spec 1 dstBs)
  memcpy_full_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  deserialize11_ok : ∀ inBs oldOut : List (BitVec 8),
    envCtx.calls 5 2 (kyberDecDeserialize11V4Spec 2 dqCt inBs oldOut)
  deserialize5_ok : ∀ inBs oldOut : List (BitVec 8),
    envCtx.calls 7 2 (kyberDecDeserialize5V4Spec 2 dqCt inBs oldOut)

/-- Read-only symbol address bindings used in Phases 1+2+3 (`b0..b76`). -/
structure KyberDecCpaDecSymsOk (envCtx : Arm64EnvCtx)
    (ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr
     ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr : BitVec 64) : Prop where
  sym1 : envCtx.symAddr 1 = ro2110Ptr
  sym3 : envCtx.symAddr 3 = ro2120Ptr
  sym4 : envCtx.symAddr 4 = ro2130Ptr
  sym6 : envCtx.symAddr 6 = zetasPtr
  sym8 : envCtx.symAddr 8 = zetasPtr + 134#64
  sym9 : envCtx.symAddr 9 = ro2140Ptr
  sym10 : envCtx.symAddr 10 = zetasPtr + 248#64
  sym11 : envCtx.symAddr 11 = ro2150Ptr
  sym12 : envCtx.symAddr 12 = zetasPtr + 124#64
  sym13 : envCtx.symAddr 13 = ro2160Ptr
  sym14 : envCtx.symAddr 14 = ro2170Ptr

/-- Persistent read-only memory resources consumed in Phases 1+2+3 (`b0..b76`). -/
@[expose] def KyberDecCpaDecRoMem
    (ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr
     ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr : BitVec 64)
    (dqZ : Dfrac) : SepProp :=
  ptsTo ro2110Ptr .discarded cst16_off2110Atom.bytes ∗
  ptsTo ro2120Ptr .discarded cst16_off2120Atom.bytes ∗
  ptsTo ro2130Ptr .discarded cst16_off2130Atom.bytes ∗
  ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
  ptsTo ro2140Ptr .discarded cst16_off2140Atom.bytes ∗
  ptsTo ro2150Ptr .discarded cst16_off2150Atom.bytes ∗
  ptsTo ro2160Ptr .discarded cst16_off2160Atom.bytes ∗
  ptsTo ro2170Ptr .discarded cst16_off2170Atom.bytes

/-- Exact 5 entry arguments (`[x20, x23, x26, x29, x24]`) passed from `b76` into `b77`. -/
@[expose] def kyberDecB77Args (ab0 skPtr ctPtr : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 28760#64),
    .int .w64 ctPtr,
    .int .w64 (ab0 + 28496#64),
    .int .w64 (ab0 + 34864#64),
    .int .w64 (skPtr + 384#64) ]

/-- Stack-slice invariant on `alloca 0` (`34800` B at `ab 0`) upon entering block `77`. -/
structure KyberDecCpaDecStack
    (ab0 sretPtr skPtr ctPtr : BitVec 64)
    (skBs ctBs m' stack : List (BitVec 8)) : Prop where
  len : stack.length = 34800
  sretPtr_eq : (stack.drop 128).take 8 = AsmCore.leBytes64 sretPtr
  ctPtr_eq : (stack.drop 136).take 8 = AsmCore.leBytes64 ctPtr
  ro2150_eq : (stack.drop 144).take 16 = cst16_off2150Atom.bytes
  ro2140_eq : (stack.drop 160).take 16 = cst16_off2140Atom.bytes
  ptr264_eq : (stack.drop 264).take 8 = AsmCore.leBytes64 (ab0 + 30840#64)
  ro2130_eq : (stack.drop 384).take 16 = cst16_off2130Atom.bytes
  ro2120_eq : (stack.drop 400).take 16 = cst16_off2120Atom.bytes
  hpkPtr_eq : (stack.drop 2128).take 8 = AsmCore.leBytes64 (skPtr + 3104#64)
  zPtr_eq : (stack.drop 2160).take 8 = AsmCore.leBytes64 (skPtr + 3136#64)
  sk384Ptr_eq : (stack.drop 2176).take 8 = AsmCore.leBytes64 (skPtr + 384#64)
  skPtr_eq : (stack.drop 2192).take 8 = AsmCore.leBytes64 skPtr
  ro2110_eq : (stack.drop 2208).take 16 = cst16_off2110Atom.bytes
  mPrime_eq : (stack.drop 28496).take 32 = m'
  mPrime_def : m' = kyberDecCpaDecMsg skBs ctBs

/-- O(1) proof that `keptAllocaPlan 34800` is valid for `mlkemV5KyberDec_l1`. -/
theorem kyberDecV5_keptPlan_valid :
    checkMem2Reg mlkemV5KyberDec_l1 (keptAllocaPlan 34800) = true := by
  have hA : mlkemV5KyberDec_l1.allocas = [{ size := 34800, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

end

/-! ## Section 1: Private Core Helpers (`keptAllocaPlan`, Framing, `RO` Constants) -/

private abbrev kdecFn : V4Fn := mlkemV5KyberDec_l1
private abbrev kdecPlan : Mem2RegPlan := keptAllocaPlan 34800

private theorem kdec_allocas_eq : kdecFn.allocas = [{ size := 34800, align := 16 }] := rfl

private theorem kdec_use {P Q R : SepProp} (hNext : Q ⊢ R) (hPerm : P ⊢ Q := by sep_perm) : P ⊢ R :=
  Entails.trans hPerm hNext

private theorem arm64WpPromotedBlock_kdec_of_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hReach : BufReaches (promoteFn kdecFn Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase Stop b vs rs m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost nb nvs nrs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ post vals)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost b vs rs :=
  arm64WpPromotedBlock_kept_of_bufReaches kyberDecV5_keptPlan_valid hReach hJump hRet

private theorem arm64WpPromotedBlock_kdec_enter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {b : BlockId} {blk : V4Block} {vs : List Val} {rs : RegEnv} {P : SepProp}
    (hBlk : kdecFn.blocks[b]? = some blk)
    (hBody : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs =>
            arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost nb nvs nrs
        | .ret vals _ =>
            |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) vs.reverse rs
        (fun env' regs' => evalPromotedTerm blk.term env' regs'))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost b vs rs :=
  arm64WpPromotedBlock_kept_enter kyberDecV5_keptPlan_valid hBlk hBody

private theorem arm64WpPromotedBlock_kdec_wpOps_br_full
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {b nb : BlockId} {blk : V4Block} {nextVars : List VarId} {vs : List Val} {P : SepProp}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hBlk : kdecFn.blocks[b]? = some blk)
    (hTerm : blk.term = .br nb nextVars)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) blk.ops vs.reverse
      (fun env' => arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost
        nb (nextVars.map (envGet env')) [])) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost b vs [] := by
  refine arm64WpPromotedBlock_kept_intro kdec_allocas_eq (by omega) ?_
  refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg kdecFn ab _ _ _ b vs)
  simp only [wpBlockStep, hBlk, hTerm]
  change _ ⊢ emp ∗ _; rw [AtomSep.emp_sepConj]
  refine Entails.trans hBody
    (ProofLib.V4.wpOps_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) blk.ops vs.reverse fun env' => ?_)
  simp only [wpTerm]
  exact arm64WpPromotedBlock_kept_elim kdec_allocas_eq (by omega) hAb (Entails.refl _)

private def kdecBlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList kdecFn.blocks

private theorem kdecBlk_eq_tree (b : Nat) :
    kdecFn.blocks[b]? = kdecBlkTree.get? b := by
  simp only [kdecBlkTree, MlKemV5SymEngine.get?_idxTreeOfList]

private def kdecBlk (b : Nat) : V4Block :=
  (kdecBlkTree.get? b).getD ⟨[], [], .unreachable⟩

private theorem kdecBlk_lookup {b : Nat} (hSome : (kdecBlkTree.get? b).isSome = true := by rfl) :
    kdecFn.blocks[b]? = some (kdecBlk b) := by
  rw [kdecBlk_eq_tree, kdecBlk]
  cases h : kdecBlkTree.get? b with
  | none => rw [h] at hSome; cases hSome
  | some blk => rfl

private inductive KdecChunk (α : Type) where
  | mk (a0 a1 a2 a3 a4 a5 a6 a7 : α)

private def KdecChunk.getD {α : Type} (c : KdecChunk α) (idx : Nat) (d : α) : α :=
  match c with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    match idx with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | _ => d

private def KdecChunk.toList {α : Type} : KdecChunk α → List α
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => [a0, a1, a2, a3, a4, a5, a6, a7]

private theorem KdecChunk.getD_eq {α : Type} (c : KdecChunk α) (idx : Nat) (d : α) :
    c.getD idx d = c.toList.getD idx d := by
  cases c
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => rfl

private structure KdecChunkEnv (α : Type) where
  topLen : Nat
  top : List α
  chunks : List (KdecChunk α)

private def KdecChunkEnv.empty {α : Type} : KdecChunkEnv α := ⟨0, [], []⟩

private def KdecChunkEnv.push {α : Type} (e : KdecChunkEnv α) (v : α) : KdecChunkEnv α :=
  match e.topLen, e.top with
  | 7, [a6, a5, a4, a3, a2, a1, a0] => ⟨0, [], .mk v a6 a5 a4 a3 a2 a1 a0 :: e.chunks⟩
  | n, top => ⟨n + 1, v :: top, e.chunks⟩

private def KdecChunkEnv.pushList {α : Type} (e : KdecChunkEnv α) : List α → KdecChunkEnv α
  | [] => e
  | v :: vs => (e.push v).pushList vs

private def KdecChunkEnv.ofListRev {α : Type} (xs : List α) : KdecChunkEnv α :=
  KdecChunkEnv.empty.pushList xs.reverse

private def KdecChunkEnv.getChunks {α : Type} (chunks : List (KdecChunk α)) (cIdx r : Nat) (d : α) : α :=
  match chunks, cIdx with
  | [], _ => d
  | c :: _, 0 => c.getD r d
  | _ :: rest, k + 1 => getChunks rest k r d

private def KdecChunkEnv.getD {α : Type} (e : KdecChunkEnv α) (i : Nat) (d : α) : α :=
  if i < e.topLen then e.top.getD i d
  else
    let j := i - e.topLen
    getChunks e.chunks (j / 8) (j % 8) d

private def KdecChunkEnv.toList {α : Type} (e : KdecChunkEnv α) : List α :=
  e.top ++ (e.chunks.map KdecChunk.toList).flatten

private theorem KdecChunkEnv.toList_push {α : Type} (e : KdecChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by
  cases e with
  | mk tl top chs =>
    unfold push toList
    match tl, top with
    | 7, [a6, a5, a4, a3, a2, a1, a0] => rfl
    | 7, [] => rfl
    | 7, [_] => rfl
    | 7, [_, _] => rfl
    | 7, [_, _, _] => rfl
    | 7, [_, _, _, _] => rfl
    | 7, [_, _, _, _, _] => rfl
    | 7, [_, _, _, _, _, _] => rfl
    | 7, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | _ + 8, _ => rfl

private theorem KdecChunkEnv.toList_pushList {α : Type} (e : KdecChunkEnv α) (vs : List α) :
    (e.pushList vs).toList = vs.reverse ++ e.toList := by
  induction vs generalizing e with
  | nil => simp [pushList]
  | cons v vs ih => simp [pushList, ih, toList_push, List.reverse_cons, List.append_assoc]

private theorem KdecChunkEnv.toList_ofListRev {α : Type} (xs : List α) :
    (KdecChunkEnv.ofListRev xs).toList = xs := by
  rw [ofListRev, toList_pushList, List.reverse_reverse]; exact List.append_nil _

private theorem KdecChunkEnv.wf_push {α : Type} {e : KdecChunkEnv α} (h : e.top.length = e.topLen) (v : α) :
    (e.push v).top.length = (e.push v).topLen := by
  cases e with
  | mk tl top chs =>
    dsimp only at h
    unfold push
    match tl, top with
    | 7, [_, _, _, _, _, _, _] => rfl
    | 7, [] => simp at h
    | 7, [_] => simp at h
    | 7, [_, _] => simp at h
    | 7, [_, _, _] => simp at h
    | 7, [_, _, _, _] => simp at h
    | 7, [_, _, _, _, _] => simp at h
    | 7, [_, _, _, _, _, _] => simp at h
    | 7, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h
    | 0, _ => simp [h] | 1, _ => simp [h] | 2, _ => simp [h] | 3, _ => simp [h]
    | 4, _ => simp [h] | 5, _ => simp [h] | 6, _ => simp [h] | _ + 8, _ => simp [h]

private theorem KdecChunkEnv.wf_pushList {α : Type} {e : KdecChunkEnv α} (h : e.top.length = e.topLen) (vs : List α) :
    (e.pushList vs).top.length = (e.pushList vs).topLen := by
  induction vs generalizing e with
  | nil => exact h
  | cons v vs ih => exact ih (wf_push h v)

private theorem KdecChunkEnv.wf_ofListRev {α : Type} (xs : List α) :
    (KdecChunkEnv.ofListRev xs).top.length = (KdecChunkEnv.ofListRev xs).topLen :=
  wf_pushList rfl xs.reverse

private theorem KdecChunkEnv.getChunks_eq {α : Type} (chunks : List (KdecChunk α)) (j : Nat) (d : α) :
    getChunks chunks (j / 8) (j % 8) d = (chunks.map KdecChunk.toList).flatten.getD j d := by
  induction chunks generalizing j with
  | nil => simp [getChunks]
  | cons c rest ih =>
    have hLen : c.toList.length = 8 := by cases c; rfl
    by_cases hj : j < 8
    · have hDiv : j / 8 = 0 := Nat.div_eq_of_lt hj
      have hMod : j % 8 = j := Nat.mod_eq_of_lt hj
      have hLtC : j < c.toList.length := by omega
      rw [hDiv, hMod]; simp only [getChunks, KdecChunk.getD_eq, List.map_cons, List.flatten_cons,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hLtC]
    · have hGe : 8 ≤ j := Nat.le_of_not_lt hj
      have hGeC : c.toList.length ≤ j := by omega
      have hDiv : j / 8 = (j - 8) / 8 + 1 := by omega
      have hMod : j % 8 = (j - 8) % 8 := by omega
      rw [hDiv, hMod]; simp only [getChunks, List.map_cons, List.flatten_cons,
        List.getD_eq_getElem?_getD, List.getElem?_append_right hGeC, hLen]
      simpa [List.getD_eq_getElem?_getD] using ih (j - 8)

private theorem KdecChunkEnv.getD_eq {α : Type} {e : KdecChunkEnv α} (h : e.top.length = e.topLen) (i : Nat) (d : α) :
    e.getD i d = e.toList.getD i d := by
  unfold getD toList
  split
  · rename_i hLt
    have hLtT : i < e.top.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hLtT]
  · rename_i hGe
    have hGeT : e.top.length ≤ i := by omega
    rw [getChunks_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hGeT, h]

private def KdecChunkEnv.replaceHead {α : Type} (e : KdecChunkEnv α) (v : α) : KdecChunkEnv α :=
  match e with
  | ⟨tl, _ :: tp, chs⟩ => ⟨tl, v :: tp, chs⟩
  | ⟨0, [], .mk _ a1 a2 a3 a4 a5 a6 a7 :: chs⟩ => ⟨0, [], .mk v a1 a2 a3 a4 a5 a6 a7 :: chs⟩
  | e => e

private theorem KdecChunkEnv.replaceHead_spec {α : Type} (e : KdecChunkEnv α) (v d : α)
    (hWf : e.top.length = e.topLen) (hNe : e.top.isEmpty = false ∨ e.chunks.isEmpty = false) :
    (e.replaceHead v).top.length = (e.replaceHead v).topLen ∧
    e.toList = e.getD 0 d :: e.toList.tail ∧
    (e.replaceHead v).toList = v :: e.toList.tail := by
  cases e with
  | mk tl top chs =>
    dsimp only at hWf hNe
    cases top with
    | cons x tp =>
      have hPos : 0 < tl := by simp at hWf; omega
      refine ⟨hWf, ?_, rfl⟩
      simp [toList, getD, hPos]
    | nil =>
      have hTl0 : tl = 0 := by simpa using hWf.symm
      subst hTl0
      cases chs with
      | nil => simp at hNe
      | cons c rest =>
        cases c with
        | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
          refine ⟨rfl, ?_, rfl⟩
          simp [toList, getD, getChunks, KdecChunk.getD, KdecChunk.toList]

private theorem kdec_envGet_map_chunkEnv {α : Type} (ev : α → Val) (d : α) (hd : ev d = .int .w64 0#64)
    {e : KdecChunkEnv α} (hWf : e.top.length = e.topLen) (v : VarId) :
    envGet (e.toList.map ev) v = ev (e.getD v d) := by
  rw [KdecChunkEnv.getD_eq hWf v d]
  simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e.toList[v]? <;> simp [hd]

private theorem kdec_envGetList_map_chunkEnv {α : Type} (ev : α → Val) (d : α) (hd : ev d = .int .w64 0#64)
    {e : KdecChunkEnv α} (hWf : e.top.length = e.topLen) (vs : List VarId) :
    envGetList (e.toList.map ev) vs = vs.map (fun v => ev (e.getD v d)) := by
  simp only [envGetList]
  exact List.map_congr_left fun v _ => kdec_envGet_map_chunkEnv ev d hd hWf v

private structure KdecArr8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def KdecArr8.get {α : Type} (c : KdecArr8 α) (i : Nat) (d : α) : α :=
  match i with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | 7 => c.a7
  | _ => d

private def KdecArr8.set {α : Type} (c : KdecArr8 α) (i : Nat) (v : α) : KdecArr8 α :=
  match i with
  | 0 => { c with a0 := v } | 1 => { c with a1 := v } | 2 => { c with a2 := v } | 3 => { c with a3 := v }
  | 4 => { c with a4 := v } | 5 => { c with a5 := v } | 6 => { c with a6 := v } | 7 => { c with a7 := v }
  | _ => c

private theorem KdecArr8.get_set {α : Type} (c : KdecArr8 α) (i j : Nat) (v d : α) (hi : i < 8) :
    (c.set i v).get j d = if i = j then v else c.get j d := by
  by_cases hEq : i = j
  · subst hEq
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> rfl
  · simp only [hEq, ↓reduceIte]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega)
    all_goals rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact absurd rfl hEq

private structure KdecArr16 (α : Type) where
  c0 : KdecArr8 α
  c1 : KdecArr8 α

private def KdecArr16.get {α : Type} (a : KdecArr16 α) (i : Nat) (d : α) : α :=
  if i < 8 then a.c0.get i d else a.c1.get (i - 8) d

private def KdecArr16.set {α : Type} (a : KdecArr16 α) (i : Nat) (v : α) : KdecArr16 α :=
  if i < 8 then { a with c0 := a.c0.set i v } else { a with c1 := a.c1.set (i - 8) v }

private theorem KdecArr16.get_set {α : Type} (a : KdecArr16 α) (i j : Nat) (v d : α) (hi : i < 16) :
    (a.set i v).get j d = if i = j then v else a.get j d := by
  unfold set get
  by_cases hi8 : i < 8 <;> by_cases hj8 : j < 8
  · simp only [hi8, hj8, ↓reduceIte, KdecArr8.get_set _ _ _ _ _ hi8]
  · simp only [hi8, hj8, ↓reduceIte, show i ≠ j by omega]
  · simp only [hi8, hj8, ↓reduceIte, show i ≠ j by omega]
  · simp only [hi8, hj8, ↓reduceIte, KdecArr8.get_set _ _ _ _ _ (by omega : i - 8 < 8)]
    by_cases hEq : i = j
    · subst hEq; simp
    · simp [hEq, show i - 8 ≠ j - 8 by omega]

private structure KdecArr32 (α : Type) where
  c0 : KdecArr8 α
  c1 : KdecArr8 α
  c2 : KdecArr8 α
  c3 : KdecArr8 α

private def KdecArr32.get {α : Type} (a : KdecArr32 α) (i : Nat) (d : α) : α :=
  match i / 8 with
  | 0 => a.c0.get (i % 8) d
  | 1 => a.c1.get (i % 8) d
  | 2 => a.c2.get (i % 8) d
  | 3 => a.c3.get (i % 8) d
  | _ => d

private def KdecArr32.set {α : Type} (a : KdecArr32 α) (i : Nat) (v : α) : KdecArr32 α :=
  match i / 8 with
  | 0 => { a with c0 := a.c0.set (i % 8) v }
  | 1 => { a with c1 := a.c1.set (i % 8) v }
  | 2 => { a with c2 := a.c2.set (i % 8) v }
  | 3 => { a with c3 := a.c3.set (i % 8) v }
  | _ => a

private theorem KdecArr32.get_set {α : Type} (a : KdecArr32 α) (i j : Nat) (v d : α) (hi : i < 32) :
    (a.set i v).get j d = if i = j then v else a.get j d := by
  unfold set get
  have hModI : i % 8 < 8 := Nat.mod_lt i (by omega)
  have hDivI : i / 8 < 4 := by omega
  rcases hdi : i / 8 with _ | _ | _ | _ | k
  · rcases hdj : j / 8 with _ | _ | _ | _ | m <;> simp only [KdecArr8.get_set _ _ _ _ _ hModI]
    · by_cases hEq : i = j
      · subst hEq; simp
      · simp [hEq, show i % 8 ≠ j % 8 by omega]
    all_goals simp [show i ≠ j by omega]
  · rcases hdj : j / 8 with _ | _ | _ | _ | m <;> simp only [KdecArr8.get_set _ _ _ _ _ hModI]
    · simp [show i ≠ j by omega]
    · by_cases hEq : i = j
      · subst hEq; simp
      · simp [hEq, show i % 8 ≠ j % 8 by omega]
    all_goals simp [show i ≠ j by omega]
  · rcases hdj : j / 8 with _ | _ | _ | _ | m <;> simp only [KdecArr8.get_set _ _ _ _ _ hModI]
    · simp [show i ≠ j by omega]
    · simp [show i ≠ j by omega]
    · by_cases hEq : i = j
      · subst hEq; simp
      · simp [hEq, show i % 8 ≠ j % 8 by omega]
    all_goals simp [show i ≠ j by omega]
  · rcases hdj : j / 8 with _ | _ | _ | _ | m <;> simp only [KdecArr8.get_set _ _ _ _ _ hModI]
    · simp [show i ≠ j by omega]
    · simp [show i ≠ j by omega]
    · simp [show i ≠ j by omega]
    · by_cases hEq : i = j
      · subst hEq; simp
      · simp [hEq, show i % 8 ≠ j % 8 by omega]
    · simp [show i ≠ j by omega]
  · omega

private def kdecStepOpFE (op : Op) (senv : KdecChunkEnv SymVal) (sbufs : List SymBuf) :
    Option (KdecChunkEnv SymVal × List SymBuf) :=
  match op with
  | .pure p argVars =>
      (MlKemV5BufSim.stepMlKemPure (fun _ => none) (fun _ => none) p
        (argVars.map fun v => senv.getD v (.val (.int .w64 0#64)))).map fun sv => (senv.push sv, sbufs)
  | .assert condVar =>
      match senv.getD condVar (.val (.int .w64 0#64)) with | .val (.bool true) => some (senv, sbufs) | _ => none
  | .isaRaw id argVars =>
      (MlKemV5BufSim.extractVals (argVars.map fun v => senv.getD v (.val (.int .w64 0#64)))).bind fun vals =>
        (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (senv.pushList (outs.map .val), sbufs)
  | .load w aVar =>
      match senv.getD aVar (.val (.int .w64 0#64)) with
      | .ptr bi off =>
          (sbufs[bi]?).bind fun sb => (MlKemV5BufSim.symBufLoad sb w off).map fun v => (senv.push (.val v), sbufs)
      | _ => none
  | .store w aVar vVar =>
      match senv.getD aVar (.val (.int .w64 0#64)) with
      | .ptr bi off =>
          (sbufs[bi]?).bind fun sb =>
            (MlKemV5BufSim.symBufStore sb w off (senv.getD vVar (.val (.int .w64 0#64)))).map fun sb' => (senv, sbufs.set bi sb')
      | _ => none
  | _ => none

private def strictKdecEnv {β : Type} (e : KdecChunkEnv SymVal) (k : KdecChunkEnv SymVal → β) : β :=
  match e with
  | ⟨0, [], .mk a0 a1 a2 a3 a4 a5 a6 a7 :: chs⟩ =>
      match a0 with
      | .val v => k ⟨0, [], .mk (.val v) a1 a2 a3 a4 a5 a6 a7 :: chs⟩
      | .ptr i o => k ⟨0, [], .mk (.ptr i o) a1 a2 a3 a4 a5 a6 a7 :: chs⟩
      | .ptrPage i o => k ⟨0, [], .mk (.ptrPage i o) a1 a2 a3 a4 a5 a6 a7 :: chs⟩
      | .ptrPageOff i o => k ⟨0, [], .mk (.ptrPageOff i o) a1 a2 a3 a4 a5 a6 a7 :: chs⟩
  | ⟨0, [], []⟩ => k ⟨0, [], []⟩
  | ⟨n + 1, a :: r, chs⟩ =>
      match a with
      | .val v => k ⟨n + 1, .val v :: r, chs⟩
      | .ptr i o => k ⟨n + 1, .ptr i o :: r, chs⟩
      | .ptrPage i o => k ⟨n + 1, .ptrPage i o :: r, chs⟩
      | .ptrPageOff i o => k ⟨n + 1, .ptrPageOff i o :: r, chs⟩
  | ⟨tl, top, chs⟩ => k ⟨tl, top, chs⟩

private theorem strictKdecEnv_eq {β : Type} (e : KdecChunkEnv SymVal) (k : KdecChunkEnv SymVal → β) :
    strictKdecEnv e k = k e := by
  rcases e with ⟨tl, top, chs⟩
  cases tl with
  | zero =>
    cases top with
    | nil =>
      cases chs with
      | nil => rfl
      | cons c r => cases c with | mk a0 _ _ _ _ _ _ _ => cases a0 <;> rfl
    | cons _ _ => rfl
  | succ _ =>
    cases top with
    | nil => rfl
    | cons a _ => cases a <;> rfl

private theorem kdecStrictSymBufs_eq {β : Type} (l : List SymBuf) (k : List SymBuf → β) :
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

private def kdecStepOpsFE : List Op → KdecChunkEnv SymVal → List SymBuf →
    Option (KdecChunkEnv SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match kdecStepOpFE op senv sbufs with
      | none => none
      | some (senv', sbufs') =>
          match op with
          | .store _ _ _ => MlKemV5BufSim.strictSymBufs sbufs' fun sbufs'' =>
              kdecStepOpsFE rest senv' sbufs''
          | _ => strictKdecEnv senv' fun senv'' =>
              kdecStepOpsFE rest senv'' sbufs'

private theorem kdecStepOpFE_eq (op : Op) {senv : KdecChunkEnv SymVal} (hWf : senv.top.length = senv.topLen)
    (sbufs : List SymBuf) :
    MlKemV5BufSim.stepMlKemOp (fun _ => none) (fun _ => none) op senv.toList sbufs =
      (kdecStepOpFE op senv sbufs).map (fun p => (p.1.toList, p.2)) := by
  have hGet : ∀ v, symEnvGet senv.toList v = senv.getD v (.val (.int .w64 0#64)) :=
    fun v => (KdecChunkEnv.getD_eq hWf v _).symm
  have hMap : ∀ vs : List VarId, vs.map (symEnvGet senv.toList) =
      vs.map (fun v => senv.getD v (.val (.int .w64 0#64))) :=
    fun vs => List.map_congr_left fun v _ => hGet v
  cases op with
  | pure p argVars =>
    simp only [MlKemV5BufSim.stepMlKemOp, kdecStepOpFE, hMap]
    cases MlKemV5BufSim.stepMlKemPure (fun _ => none) (fun _ => none) p _ with
    | none => rfl
    | some sv => simp only [Option.map_some, KdecChunkEnv.toList_push]
  | assert condVar =>
    simp only [MlKemV5BufSim.stepMlKemOp, kdecStepOpFE, hGet]
    cases senv.getD condVar (.val (.int .w64 0#64)) with
    | val v => cases v with | bool b => cases b <;> rfl | _ => rfl
    | _ => rfl
  | isaRaw id argVars =>
    simp only [MlKemV5BufSim.stepMlKemOp, kdecStepOpFE, hMap]
    cases MlKemV5BufSim.extractVals _ with
    | none => rfl
    | some vals =>
      dsimp only [Option.bind]
      cases MlKemV5BufSim.evalMlKemRaw id vals with
      | none => rfl
      | some outs => simp only [Option.map_some, KdecChunkEnv.toList_pushList, List.map_reverse]
  | load w aVar =>
    simp only [MlKemV5BufSim.stepMlKemOp, kdecStepOpFE, hGet]
    cases senv.getD aVar (.val (.int .w64 0#64)) with
    | ptr bi off =>
      dsimp only
      cases sbufs[bi]? with
      | none => rfl
      | some sb =>
        dsimp only [Option.bind, Option.map]
        cases MlKemV5BufSim.symBufLoad sb w off with
        | none => rfl
        | some v => simp only [KdecChunkEnv.toList_push]
    | _ => rfl
  | store w aVar vVar =>
    simp only [MlKemV5BufSim.stepMlKemOp, kdecStepOpFE, hGet]
    cases senv.getD aVar (.val (.int .w64 0#64)) with
    | ptr bi off =>
      dsimp only
      cases sbufs[bi]? with
      | none => rfl
      | some sb =>
        dsimp only [Option.bind, Option.map]
        cases MlKemV5BufSim.symBufStore sb w off (senv.getD vVar (.val (.int .w64 0#64))) with
        | none => rfl
        | some sb' => rfl
    | _ => rfl
  | _ => rfl

private theorem kdecStepOpFE_wf {op : Op} {senv senv' : KdecChunkEnv SymVal} {sbufs sbufs' : List SymBuf}
    (hWf : senv.top.length = senv.topLen)
    (hStep : kdecStepOpFE op senv sbufs = some (senv', sbufs')) :
    senv'.top.length = senv'.topLen := by
  cases op with
  | pure p argVars =>
    simp only [kdecStepOpFE] at hStep
    cases hE : MlKemV5BufSim.stepMlKemPure (fun _ => none) (fun _ => none) p _ <;> rw [hE] at hStep <;> cases hStep
    exact KdecChunkEnv.wf_push hWf _
  | assert condVar =>
    simp only [kdecStepOpFE] at hStep
    cases hA : senv.getD condVar (.val (.int .w64 0#64)) <;> rw [hA] at hStep <;> try cases hStep
    rename_i v; cases v <;> try cases hStep
    rename_i b; cases b <;> cases hStep; exact hWf
  | isaRaw id argVars =>
    simp only [kdecStepOpFE] at hStep
    cases hE : MlKemV5BufSim.extractVals _ <;> rw [hE] at hStep <;> try cases hStep
    dsimp only [Option.bind] at hStep
    cases hR : MlKemV5BufSim.evalMlKemRaw id _ <;> rw [hR] at hStep <;> cases hStep
    exact KdecChunkEnv.wf_pushList hWf _
  | load w aVar =>
    simp only [kdecStepOpFE] at hStep
    cases hA : senv.getD aVar (.val (.int .w64 0#64)) <;> rw [hA] at hStep <;> try cases hStep
    rename_i bi off; dsimp only at hStep
    cases hB : sbufs[bi]? <;> rw [hB] at hStep <;> try cases hStep
    dsimp only [Option.bind] at hStep
    cases hL : MlKemV5BufSim.symBufLoad _ w off <;> rw [hL] at hStep <;> cases hStep
    exact KdecChunkEnv.wf_push hWf _
  | store w aVar vVar =>
    simp only [kdecStepOpFE] at hStep
    cases hA : senv.getD aVar (.val (.int .w64 0#64)) <;> rw [hA] at hStep <;> try cases hStep
    rename_i bi off; dsimp only at hStep
    cases hB : sbufs[bi]? <;> rw [hB] at hStep <;> try cases hStep
    dsimp only [Option.bind] at hStep
    cases hS : MlKemV5BufSim.symBufStore _ w off _ <;> rw [hS] at hStep <;> cases hStep
    exact hWf
  | _ => simp [kdecStepOpFE] at hStep

private theorem kdecStepOpsFE_eq (ops : List Op) {senv : KdecChunkEnv SymVal}
    (hWf : senv.top.length = senv.topLen) (sbufs : List SymBuf) :
    stepMlKemOpsFast (fun _ => none) (fun _ => none) ops senv.toList sbufs =
      (kdecStepOpsFE ops senv sbufs).map (fun p => (p.1.toList, p.2)) := by
  induction ops generalizing senv sbufs with
  | nil => rfl
  | cons op rest ih =>
    rw [MlKemV5BufSim.stepMlKemOpsFast_eq]
    dsimp only [MlKemV5BufSim.stepMlKemOps, kdecStepOpsFE]
    rw [kdecStepOpFE_eq op hWf sbufs]
    cases h1 : kdecStepOpFE op senv sbufs with
    | none => rfl
    | some p =>
      rcases p with ⟨senv1, sbufs1⟩
      dsimp only [Option.map, Option.bind]
      rw [← MlKemV5BufSim.stepMlKemOpsFast_eq]
      cases op with
      | store _ _ _ => dsimp only; rw [kdecStrictSymBufs_eq]; exact ih (kdecStepOpFE_wf hWf h1) sbufs1
      | _ => dsimp only; rw [strictKdecEnv_eq]; exact ih (kdecStepOpFE_wf hWf h1) sbufs1

private theorem kdecStepOpsFE_sound {ops : List Op} {senv senv' : KdecChunkEnv SymVal}
    {sbufs sbufs' : List SymBuf} (hWf : senv.top.length = senv.topLen)
    (hStep : kdecStepOpsFE ops senv sbufs = some (senv', sbufs')) :
    stepMlKemOpsFast (fun _ => none) (fun _ => none) ops senv.toList sbufs = some (senv'.toList, sbufs') := by
  rw [kdecStepOpsFE_eq ops hWf sbufs, hStep]; rfl

private theorem kdecStepOpsFE_ofListRev_sound {ops : List Op} {senv : List SymVal}
    {senv' : KdecChunkEnv SymVal} {sbufs sbufs' : List SymBuf}
    (hStep : kdecStepOpsFE ops (KdecChunkEnv.ofListRev senv) sbufs = some (senv', sbufs')) :
    stepMlKemOpsFast (fun _ => none) (fun _ => none) ops senv sbufs = some (senv'.toList, sbufs') := by
  have h := kdecStepOpsFE_sound (KdecChunkEnv.wf_ofListRev senv) hStep
  rwa [KdecChunkEnv.toList_ofListRev] at h

private theorem kdec_dup8x16_eq (c16 : BitVec 16) (c128 : BitVec 128)
    (h0 : c128.extractLsb' 0 16 = c16) (h1 : c128.extractLsb' 16 16 = c16)
    (h2 : c128.extractLsb' 32 16 = c16) (h3 : c128.extractLsb' 48 16 = c16)
    (h4 : c128.extractLsb' 64 16 = c16) (h5 : c128.extractLsb' 80 16 = c16)
    (h6 : c128.extractLsb' 96 16 = c16) (h7 : c128.extractLsb' 112 16 = c16) :
    HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 c16 = c128 := by
  refine HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16 fun i => ?_
  rw [HookDischarge.CryptoMlKem.Poly.Lane16.lane16_dup8x16]
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm
  · exact h5.symm
  · exact h6.symm
  · exact h7.symm

private theorem ptsTo_split3_slice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (off len : Nat) (hEnd : off + len ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) :=
  ptsTo_split_slice hEnd h264

private theorem symBuf_matches_elim {sb : SymBuf} {c : BufCell} (h : sb.Matches c) :
    ∃ bs : List (BitVec 8), c = .init sb.base sb.dq bs ∧ bs.length = sb.len ∧ sb.Matches (.init sb.base sb.dq bs) := by
  rcases h with ⟨bs, rfl, hLen, hRest⟩
  exact ⟨bs, rfl, hLen, ⟨bs, rfl, hLen, hRest⟩⟩

private theorem symBuf_matches_get8 {sb : SymBuf} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 64}
    (hM : sb.Matches (.init base dq bs)) (hLk : lookupNat sb.cache8 off = some v) :
    (bs.drop off).take 8 = AsmCore.leBytes64 v := by
  rcases hM with ⟨_, hEq, _, _, _, _, h8, _⟩; cases hEq; exact (h8 off v hLk).2.2

private theorem symBuf_matches_get16 {sb : SymBuf} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hM : sb.Matches (.init base dq bs)) (hLk : lookupNat sb.cache16 off = some v) :
    (bs.drop off).take 16 = Arm64.leBytes128 v := by
  rcases hM with ⟨_, hEq, _, _, _, h16, _, _⟩; cases hEq; exact (h16 off v hLk).2.2

private theorem symBuf_matches_ro16_eq {sb : SymBuf} {ptr : BitVec 64} {bs roBs : List (BitVec 8)}
    {v : BitVec 128}
    (hM : sb.Matches (.init ptr .discarded bs))
    (hLen : sb.len = 16) (hCh : sb.chunk16 = some (fun _ => v)) (hNo16 : lookupNat sb.cache16 0 = none)
    (hRo : roBs = Val.encodeLE .w128 (.v128 v)) :
    bs = roBs := by
  rcases hM with ⟨bs', hEq, hBLen, _, _, _, _, hC⟩
  simp only [BufCell.init.injEq] at hEq; rcases hEq with ⟨_, _, rfl⟩
  have h0 := hC (fun _ => v) 0 hCh hNo16 (by omega)
  rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (by omega), ← hRo] at h0; exact h0

private theorem symBuf_matches_ro16 (ptr : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 128)
    (hEq : bs = Val.encodeLE .w128 (.v128 v)) :
    SymBuf.Matches { base := ptr, len := 16, dq := .discarded, chunk16 := some (fun _ => v) }
      (.init ptr .discarded bs) := by
  have hLen : bs.length = 16 := by rw [hEq]; simp [Val.encodeLE]
  refine ⟨bs, rfl, hLen, by dsimp only; omega, fun _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun f k hF _ hLt => ?_⟩
  cases hF; dsimp only at hLt
  have hk0 : k = 0 := by omega
  subst hk0; rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hLen), hEq]

private theorem extBuf_matches_elim {bases : Nat → BitVec 64} {eb : ExtBuf} {c : BufCell}
    (h : eb.Matches bases c) :
    ∃ bs : List (BitVec 8), c = .init eb.base eb.dq bs ∧ bs.length = eb.len ∧ eb.Matches bases (.init eb.base eb.dq bs) := by
  rcases h with ⟨bs, rfl, hLen, hRest⟩
  exact ⟨bs, rfl, hLen, ⟨bs, rfl, hLen, hRest⟩⟩

private theorem extBuf_matches_ro16 (bases : Nat → BitVec 64) (ptr : BitVec 64) (bs : List (BitVec 8))
    (v : BitVec 128) (hEq : bs = Val.encodeLE .w128 (.v128 v)) :
    ExtBuf.Matches bases
      { base := ptr, len := 16, dq := .discarded, constBytes := some bs, readConst := false,
        chunk16 := some (fun _ => v) }
      (.init ptr .discarded bs) := by
  have hLen : bs.length = 16 := by rw [hEq]; simp [Val.encodeLE]
  have hM := ExtBuf.Matches.init_chunk16 (bases := bases) (base := ptr) (dq := .discarded) (bs := bs)
    (f := fun _ => v) (by omega) (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (by omega), hEq]) false
  simpa only [hLen] using hM

private theorem ro2110_bytes_eq :
    cst16_off2110Atom.bytes = Val.encodeLE .w128 (.v128 0x0b0a0a09080707060504040302010100#128) := by decide
private theorem ro2120_bytes_eq :
    cst16_off2120Atom.bytes = Val.encodeLE .w128 (.v128 0x03020302030203020100010001000100#128) := by decide
private theorem ro2130_bytes_eq :
    cst16_off2130Atom.bytes = Val.encodeLE .w128 (.v128 0x07060706030203020504050401000100#128) := by decide

/-! ## Section 2: Stage 1 (`b0..b8 → b9`: Prologue, Spills, & `deser12(s_hat[0..3])`) -/

private theorem segsContig_wf {lo hi : Nat} : ∀ {segs : List StackSeg}, segsContig lo segs hi → ∀ s ∈ segs, s.wf
  | [], _, _, h => nomatch h
  | .uninit _ _ :: _, hC, s, hs | .zero _ _ :: _, hC, s, hs =>
      (List.mem_cons.mp hs).elim (fun h => h ▸ hC.2.1) (segsContig_wf hC.2.2 s)
  | .init _ _ _ :: _, hC, s, hs =>
      (List.mem_cons.mp hs).elim (fun h => h ▸ ⟨hC.2.1, hC.2.2.1⟩) (segsContig_wf hC.2.2.2 s)

private def checkSegsContig (lo hi : Nat) : List StackSeg → Bool
  | [] => lo == hi
  | .uninit o l :: tl | .zero o l :: tl => o == lo && decide (l ≤ 2 ^ 64) && checkSegsContig (o + l) hi tl
  | .init o l bs :: tl => o == lo && bs.length == l && decide (l ≤ 2 ^ 64) && checkSegsContig (o + l) hi tl

private theorem checkSegsContig_sound : ∀ {lo hi : Nat} {segs : List StackSeg},
    checkSegsContig lo hi segs = true → segsContig lo segs hi
  | _, _, [], h => by simpa [checkSegsContig, segsContig] using h
  | _, _, .uninit _ _ :: _, h | _, _, .zero _ _ :: _, h => by
      simp only [checkSegsContig, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hLe⟩, hTl⟩; exact ⟨rfl, hLe, checkSegsContig_sound hTl⟩
  | _, _, .init _ _ _ :: _, h => by
      simp only [checkSegsContig, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, hL⟩, hLe⟩, hTl⟩; exact ⟨rfl, hL, hLe, checkSegsContig_sound hTl⟩

private theorem stackMatchesSegs_mem_init {bs : List (BitVec 8)} {off len : Nat} {val : List (BitVec 8)} :
    ∀ {segs : List StackSeg}, MlKemV5SymEngine.stackMatchesSegs 0 bs segs →
      StackSeg.init off len val ∈ segs → (bs.drop off).take len = val
  | [], _, h => nomatch h
  | .uninit _ _ :: _, hM, hMem => (List.mem_cons.mp hMem).elim (fun h => by cases h) (stackMatchesSegs_mem_init hM)
  | .zero _ _ :: _, hM, hMem => (List.mem_cons.mp hMem).elim (fun h => by cases h) (stackMatchesSegs_mem_init hM.2)
  | .init _ _ _ :: _, hM, hMem => (List.mem_cons.mp hMem).elim (fun h => by cases h; simpa only [Nat.sub_zero] using hM.1) (stackMatchesSegs_mem_init hM.2)

section
variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
  {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}

private theorem kdec_stepExtBr_bases {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {blk : V4Block} {sargs : List ExtVal} {ebufs : List ExtBuf}
    {nb : BlockId} {na : List ExtVal} {ebufs' : List ExtBuf} {bases : Nat → BitVec 64}
    (hStep : MlKemV5SymEngine.stepExtBr ecfg symMap allocaMap blk sargs ebufs = some (nb, na, ebufs'))
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i) :
    ∀ i eb, ebufs'[i]? = some eb → eb.base = bases i := by
  dsimp only [MlKemV5SymEngine.stepExtBr] at hStep
  cases hT : blk.term <;> rw [hT] at hStep <;> try cases hStep
  cases hOps : MlKemV5SymEngine.stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
  | none => rw [hOps] at hStep; cases hStep
  | some p =>
      rcases p with ⟨_, _⟩; rw [hOps] at hStep; dsimp only at hStep
      rw [MlKemV5SymEngine.strictExtValList_eq, MlKemV5SymEngine.strictExtBufs_eq] at hStep
      cases hStep; exact MlKemV5SymEngine.stepExtOpsFast_preserves_bases hOps hBases

private theorem kdec_stepExtCondBr_bases {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {blk : V4Block} {sargs : List ExtVal} {ebufs : List ExtBuf}
    {cv : ExtVal} {tb eb' : BlockId} {ta ea : List ExtVal} {ebufs' : List ExtBuf} {bases : Nat → BitVec 64}
    (hStep : MlKemV5SymEngine.stepExtCondBr ecfg symMap allocaMap blk sargs ebufs = some (cv, tb, ta, eb', ea, ebufs'))
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i) :
    ∀ i eb, ebufs'[i]? = some eb → eb.base = bases i := by
  dsimp only [MlKemV5SymEngine.stepExtCondBr] at hStep
  cases hT : blk.term <;> rw [hT] at hStep <;> try cases hStep
  cases hOps : MlKemV5SymEngine.stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
  | none => rw [hOps] at hStep; cases hStep
  | some p =>
      rcases p with ⟨_, _⟩; rw [hOps] at hStep; dsimp only at hStep
      rw [MlKemV5SymEngine.strictExtVal_eq, MlKemV5SymEngine.strictExtValList_eq, MlKemV5SymEngine.strictExtValList_eq, MlKemV5SymEngine.strictExtBufs_eq] at hStep
      cases hStep; exact MlKemV5SymEngine.stepExtOpsFast_preserves_bases hOps hBases

private theorem kdec_step_symOps_fe
    {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64}
    {ops : List Op} {rest : List PromotedOp} {senv : List SymVal} {senv' : KdecChunkEnv SymVal}
    {sbufs sbufs' : List SymBuf} {m : BufMem} {F : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hStep : kdecStepOpsFE ops (KdecChunkEnv.ofListRev senv) sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.toList.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) :=
  arm64WpFuncM_of_stepMlKemOpsFast hBases (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (kdecStepOpsFE_ofListRev_sound hStep) hMatch hCont

private theorem kdec_step_symOps
    {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {sbufs sbufs' : List SymBuf} {m : BufMem} {F : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hStep : stepMlKemOpsFast (fun _ => none) (fun _ => none) ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) :=
  arm64WpFuncM_of_stepMlKemOpsFast hBases (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep hMatch hCont

private theorem kdec_symBuf_elim1 {sb0 : SymBuf} {m : BufMem} (h : SymBufsMatch [sb0] m) :
    ∃ bs0, m = [.init sb0.base sb0.dq bs0] ∧ bs0.length = sb0.len ∧ sb0.Matches (.init sb0.base sb0.dq bs0) := by
  rcases symBufsMatch_cons_elim h with ⟨c0, r1, rfl, h0, hr1⟩; cases symBufsMatch_nil_elim hr1
  rcases symBuf_matches_elim h0 with ⟨bs0, rfl, hL0, hM0⟩; exact ⟨bs0, rfl, hL0, hM0⟩

private theorem kdec_symBuf_elim2 {sb0 sb1 : SymBuf} {m : BufMem} (h : SymBufsMatch [sb0, sb1] m) :
    ∃ bs0 bs1, m = [.init sb0.base sb0.dq bs0, .init sb1.base sb1.dq bs1] ∧
      bs0.length = sb0.len ∧ sb0.Matches (.init sb0.base sb0.dq bs0) ∧ bs1.length = sb1.len ∧ sb1.Matches (.init sb1.base sb1.dq bs1) := by
  rcases symBufsMatch_cons_elim h with ⟨c0, r1, rfl, h0, hr1⟩; rcases kdec_symBuf_elim1 hr1 with ⟨bs1, rfl, hL1, hM1⟩
  rcases symBuf_matches_elim h0 with ⟨bs0, rfl, hL0, hM0⟩; exact ⟨bs0, bs1, rfl, hL0, hM0, hL1, hM1⟩

private theorem kdec_symBuf_elim3 {sb0 sb1 sb2 : SymBuf} {m : BufMem} (h : SymBufsMatch [sb0, sb1, sb2] m) :
    ∃ bs0 bs1 bs2, m = [.init sb0.base sb0.dq bs0, .init sb1.base sb1.dq bs1, .init sb2.base sb2.dq bs2] ∧
      bs0.length = sb0.len ∧ sb0.Matches (.init sb0.base sb0.dq bs0) ∧
      bs1.length = sb1.len ∧ sb1.Matches (.init sb1.base sb1.dq bs1) ∧ bs2.length = sb2.len ∧ sb2.Matches (.init sb2.base sb2.dq bs2) := by
  rcases symBufsMatch_cons_elim h with ⟨c0, r1, rfl, h0, hr1⟩; rcases kdec_symBuf_elim2 hr1 with ⟨bs1, bs2, rfl, hL1, hM1, hL2, hM2⟩
  rcases symBuf_matches_elim h0 with ⟨bs0, rfl, hL0, hM0⟩; exact ⟨bs0, bs1, bs2, rfl, hL0, hM0, hL1, hM1, hL2, hM2⟩

private theorem kdec_extBuf_elim1 {bases : Nat → BitVec 64} {eb0 : ExtBuf} {m : BufMem} (h : ExtBufsMatch bases [eb0] m) :
    ∃ bs0, m = [.init eb0.base eb0.dq bs0] ∧ bs0.length = eb0.len ∧ eb0.Matches bases (.init eb0.base eb0.dq bs0) := by
  rcases extBufsMatch_cons_elim h with ⟨c0, r1, rfl, h0, hr1⟩; cases extBufsMatch_nil_elim hr1
  rcases extBuf_matches_elim h0 with ⟨bs0, rfl, hL0, hM0⟩; exact ⟨bs0, rfl, hL0, hM0⟩

private theorem kdec_extBuf_elim2 {bases : Nat → BitVec 64} {eb0 eb1 : ExtBuf} {m : BufMem} (h : ExtBufsMatch bases [eb0, eb1] m) :
    ∃ bs0 bs1, m = [.init eb0.base eb0.dq bs0, .init eb1.base eb1.dq bs1] ∧
      bs0.length = eb0.len ∧ eb0.Matches bases (.init eb0.base eb0.dq bs0) ∧ bs1.length = eb1.len ∧ eb1.Matches bases (.init eb1.base eb1.dq bs1) := by
  rcases extBufsMatch_cons_elim h with ⟨c0, r1, rfl, h0, hr1⟩; rcases kdec_extBuf_elim1 hr1 with ⟨bs1, rfl, hL1, hM1⟩
  rcases extBuf_matches_elim h0 with ⟨bs0, rfl, hL0, hM0⟩; exact ⟨bs0, bs1, rfl, hL0, hM0, hL1, hM1⟩

private theorem kdec_extBuf_elim3 {bases : Nat → BitVec 64} {eb0 eb1 eb2 : ExtBuf} {m : BufMem} (h : ExtBufsMatch bases [eb0, eb1, eb2] m) :
    ∃ bs0 bs1 bs2, m = [.init eb0.base eb0.dq bs0, .init eb1.base eb1.dq bs1, .init eb2.base eb2.dq bs2] ∧
      bs0.length = eb0.len ∧ eb0.Matches bases (.init eb0.base eb0.dq bs0) ∧
      bs1.length = eb1.len ∧ eb1.Matches bases (.init eb1.base eb1.dq bs1) ∧ bs2.length = eb2.len ∧ eb2.Matches bases (.init eb2.base eb2.dq bs2) := by
  rcases extBufsMatch_cons_elim h with ⟨c0, r1, rfl, h0, hr1⟩; rcases kdec_extBuf_elim2 hr1 with ⟨bs1, bs2, rfl, hL1, hM1, hL2, hM2⟩
  rcases extBuf_matches_elim h0 with ⟨bs0, rfl, hL0, hM0⟩; exact ⟨bs0, bs1, bs2, rfl, hL0, hM0, hL1, hM1, hL2, hM2⟩

private theorem kdec_extBuf_ro16_eq {bases : Nat → BitVec 64} {eb : ExtBuf} {bs cb : List (BitVec 8)}
    (hM : eb.Matches bases (.init eb.base eb.dq bs)) (hLen : bs.length = 16) (hCbLen : cb.length = 16)
    (hCb : eb.constBytes = some cb) (hU : MlKemV5SymEngine.allDisjoint eb.clobbered 0 16 = true) : bs = cb := by
  have h := hM.get_untouched (cb := cb) (qOff := 0) (qLen := 16) hCb hU
  simpa only [List.drop_zero, List.take_of_length_le (show bs.length ≤ 16 by omega), List.take_of_length_le (show cb.length ≤ 16 by omega)] using h

private theorem kdec_bv_step_mul (k c : Nat) :
    BitVec.ofNat 64 (k * c) + BitVec.ofNat 64 k = BitVec.ofNat 64 (k * (c + 1)) := by
  rw [← BitVec.ofNat_add, ← Nat.mul_succ]

private theorem kdec_bv_add_mul (base : BitVec 64) (k c : Nat) :
    base + BitVec.ofNat 64 (k * c) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k * (c + 1)) := by
  rw [BitVec.add_assoc, kdec_bv_step_mul]

private theorem kdec_bv_step_sub (base : BitVec 64) (a k c : Nat) (neg : BitVec 64)
    (h : k * (c + 1) ≤ a) (hNeg : BitVec.ofNat 64 k + neg = 0#64) :
    base + BitVec.ofNat 64 (a - k * c) + neg = base + BitVec.ofNat 64 (a - k * (c + 1)) := by
  rw [BitVec.add_assoc, show a - k * c = (a - k * (c + 1)) + k by rw [Nat.mul_succ] at h ⊢; omega,
    BitVec.ofNat_add, BitVec.add_assoc, hNeg, BitVec.add_zero]

private theorem kdec_opt_bind_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩

private theorem kdec_loop4_cond_eq (j : Nat) (hj : j < 4) :
    (!(BitVec.ofNat 64 (j + 1) - 4#64 == 0#64)) = decide (j + 1 < 4) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem kdec_step_b0_to_b2
    {sretPtr skPtr ctPtr ro2110Ptr : BitVec 64} {F : SepProp}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSym1 : envCtx.symAddr 1 = ro2110Ptr)
    (hMemset : envCtx.calls 0 1 (kyberDecMemsetUninitV4Spec 1))
    (hCont : ∀ stack : List (BitVec 8),
      stack.length = 34800 →
      (stack.drop 128).take 8 = AsmCore.leBytes64 sretPtr →
      (stack.drop 264).take 8 = AsmCore.leBytes64 (ab 0 + 30840#64) →
      (stack.drop 2128).take 8 = AsmCore.leBytes64 (skPtr + 3104#64) →
      (stack.drop 2160).take 8 = AsmCore.leBytes64 (skPtr + 3136#64) →
      (stack.drop 2192).take 8 = AsmCore.leBytes64 skPtr →
      (ptsTo (ab 0) .full stack ∗ ptsTo ro2110Ptr .discarded cst16_off2110Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 2
          [ .int .w64 0#64, .int .w64 (ab 0 + 14560#64), .int .w64 skPtr,
            .int .w64 (skPtr + 384#64), .int .w64 (ab 0 + 28760#64), .int .w64 (skPtr + 384#64),
            .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
            .v128 0xfffc0000fffc0000fffc0000fffc0000#128,
            .v128 0x0b0a0a09080707060504040302010100#128 ] []) :
    (ptsToUninit (ab 0) 34800 ∗ ptsTo ro2110Ptr .discarded cst16_off2110Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 0
        [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr] [] := by
  have hBlk0 : kdecFn.blocks[0]? = some (kdecBlk 0) := kdecBlk_lookup
  have hTerm0 : (kdecBlk 0).term = .br 1 [22, 20, 18, 51, 38, 53, 65, 58, 89, 31, 35, 26] := rfl
  refine arm64WpPromotedBlock_kdec_wpOps_br_full hAb hBlk0 hTerm0 ?_
  let bases01 : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else ro2110Ptr
  let symBase01 : SymId → Option ExtVal := fun s => if s == 1 then some (.ptr 1 0) else none
  let allocaBase01 : AllocaId → Option ExtVal := fun s => if s == 0 then some (.ptr 0 0) else none
  let symMap01 := symMapOfBase symBase01
  let allocaMap01 := allocaMapOfBase allocaBase01
  have hSym01 := symMapOfBase_sound (bases := bases01) (symAddr := envCtx.symAddr) (f := symBase01) fun s ev h => by
    dsimp only [symBase01] at h; split at h <;> cases h; rename_i hs; simp at hs; subst hs; simp [ExtVal.Matches, bases01, hSym1]
  have hAlloca01 := allocaMapOfBase_sound (bases := bases01) (ab := ab) (f := allocaBase01) fun s ev h => by
    dsimp only [allocaBase01] at h; split at h <;> cases h; rename_i hs; simp at hs; subst hs; simp [ExtVal.Matches, bases01]
  let ecfg0 : ExtCfg := { align0 := false, allowAny := false }
  let senv0 : List ExtVal := [.val (.int .w64 ctPtr), .val (.int .w64 skPtr), .val (.int .w64 sretPtr)]
  let segs0 : List StackSeg := [.uninit 0 34800]
  rw [show ptsToUninit (ab 0) 34800 = interpStackSegs (bases01 0) segs0 by
        simp [interpStackSegs, StackSeg.interp, bases01, segs0, AtomSep.sepConj_emp],
      show (kdecBlk 0).ops = (kdecBlk 0).ops.take 66 ++ (.call 0 1 [9, 5, 3] ::
        (((kdecBlk 0).ops.drop 67).take 9 ++ ((kdecBlk 0).ops.drop 76 ++ []))) from rfl]
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) _ (senv0.map (ExtVal.eval bases01)) _
  let eb0 : ExtBuf :=
    { base := ab 0, len := 34800, dq := .full, readConst := false,
      slots := [(128, .w64, .val (.int .w64 sretPtr)), (264, .w64, .val (.int .w64 (ab 0 + 30840#64))),
                (2128, .w64, .val (.int .w64 (skPtr + 3104#64))), (2160, .w64, .val (.int .w64 (skPtr + 3136#64)))] }
  let eb1 : ExtBuf :=
    { base := ro2110Ptr, len := 16, dq := .discarded, constBytes := some cst16_off2110Atom.bytes, readConst := false,
      chunk16 := some (fun _ => 0x0b0a0a09080707060504040302010100#128) }
  let a2Expected : List Val :=
    [ .int .w64 0#64, .int .w64 (ab 0 + 14560#64), .int .w64 skPtr,
      .int .w64 (skPtr + 384#64), .int .w64 (ab 0 + 28760#64), .int .w64 (skPtr + 384#64),
      .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
      .v128 0xfffc0000fffc0000fffc0000fffc0000#128, .v128 0x0b0a0a09080707060504040302010100#128 ]
  have hB0Pass :
      ((stepUninitOpsFast ecfg0 bases01 symMap01 allocaMap01 ((kdecBlk 0).ops.take 66) senv0 segs0).bind fun (e66, s66) =>
        let s67 : List StackSeg := s66.take 25 ++ [.uninit 30712 376, .zero 31088 1536, .uninit 32624 2176]
        (stepUninitOpsFast ecfg0 bases01 symMap01 allocaMap01 (((kdecBlk 0).ops.drop 67).take 9) (.ptr 0 31088 :: e66) s67).bind fun (e76, s76) =>
          (stepExtOpsFast ecfg0 symMap01 allocaMap01 ((kdecBlk 0).ops.drop 76) e76 [eb0, eb1]).bind fun (e121, b121) =>
            let a1 := [22, 20, 18, 51, 38, 53, 65, 58, 89, 31, 35, 26].map (fun i => e121.getD i (.val (.int .w64 0#64)))
            (stepExtBr ecfg0 symMap01 allocaMap01 (kdecBlk 1) a1 b121).bind fun (nb1, a2, b2) =>
              match nb1, b2 with
              | 2, [eb2_0, eb2_1] => some (
                  extEnvAllExact e66, extEnvAllExact e76, extEnvAllExact e121, extEnvAllExact a1, extEnvAllExact a2,
                  checkSegsContig 0 34800 s67, checkSegsContig 0 34800 s76, s66.drop 25,
                  e66.getD 9 (.val (.int .w64 0#64)), e66.getD 5 (.val (.int .w64 0#64)), e66.getD 3 (.val (.int .w64 0#64)),
                  s76[2]?, s76[4]?, s76[8]?, s76[10]?, a2.map (ExtVal.eval bases01), eb2_0.len, eb2_0.dq, eb2_1,
                  [128, 264, 2128, 2160, 2192].map (fun o => MlKemV5SymEngine.lookupSlot o .w64 eb2_0.slots))
              | _, _ => none) =
      some (true, true, true, true, true, true, true, [.uninit 30712 4088],
        .ptr 0 31088, .val (.int .w64 0#64), .val (.int .w64 1536#64),
        some (.init 128 8 (Val.encodeLE .w64 (.int .w64 sretPtr))),
        some (.init 264 8 (Val.encodeLE .w64 (.int .w64 (ab 0 + 30840#64)))),
        some (.init 2128 8 (Val.encodeLE .w64 (.int .w64 (skPtr + 3104#64)))),
        some (.init 2160 8 (Val.encodeLE .w64 (.int .w64 (skPtr + 3136#64)))),
        a2Expected, 34800, .full, eb1,
        [ some (.val (.int .w64 sretPtr)), some (.val (.int .w64 (ab 0 + 30840#64))),
          some (.val (.int .w64 (skPtr + 3104#64))), some (.val (.int .w64 (skPtr + 3136#64))),
          some (.val (.int .w64 skPtr)) ]) := rfl
  rcases kdec_opt_bind_some hB0Pass with ⟨⟨e66, s66⟩, h66, hB0P1⟩
  dsimp only at hB0P1
  rcases kdec_opt_bind_some hB0P1 with ⟨⟨e76, s76⟩, h76, hB0P2⟩
  dsimp only at hB0P2
  rcases kdec_opt_bind_some hB0P2 with ⟨⟨e121, b121⟩, h121, hB0P3⟩
  dsimp only at hB0P3
  rcases kdec_opt_bind_some hB0P3 with ⟨⟨nb1, a2, b2⟩, hB1, hB0P4⟩
  dsimp only at hB0P4
  split at hB0P4; swap; · cases hB0P4
  rename_i eb2_0 eb2_1
  simp only [Option.some.injEq, Prod.mk.injEq] at hB0P4
  rcases hB0P4 with ⟨hEx66, hEx76, hEx121, hExA1, hExA2, hC67b, hC76b, hS66Drop, hArg9, hArg5, hArg3,
    hS76_2, hS76_4, hS76_8, hS76_10, hA2Eq, hEb2Len, hEb2Dq, rfl, hSlots2⟩
  refine wpOps_of_stepUninitOpsFast (ecfg := ecfg0) (bases := bases01) (symMap := symMap01)
    (allocaMap := allocaMap01) (fun h => by cases h) hSym01 hAlloca01 rfl
    (segsContig_wf (⟨rfl, by omega, rfl⟩ : segsContig 0 segs0 34800)) h66 ?_
  have hTailSplit : ptsToUninit (ab 0 + BitVec.ofNat 64 30712) 4088 =
      (ptsToUninit (ab 0 + BitVec.ofNat 64 30712) 376 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 31088) 1536 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 32624) 2176) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 30712) 376 3712 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 31088) 1536 2176 (by omega)
    rw [bv64_add_ofNat_add] at h1 h2
    rw [show (4088 : Nat) = 376 + 3712 by omega, h1, show (30712 + 376 : Nat) = 31088 by omega,
        show (3712 : Nat) = 1536 + 2176 by omega, h2, show (31088 + 1536 : Nat) = 32624 by omega]
  dsimp only [bases01]; simp only [beq_self_eq_true, ite_true]
  rw [show s66 = s66.take 25 ++ [.uninit 30712 4088] by conv_lhs => rw [← List.take_append_drop 25 s66, hS66Drop],
    interpStackSegs_append, interpStackSegs, StackSeg.interp, interpStackSegs, AtomSep.sepConj_emp, hTailSplit]
  have hGetEv : ∀ (se : List ExtVal) (idx : Nat), envGet (se.map (ExtVal.eval bases01)) idx = (se.getD idx (.val (.int .w64 0#64))).eval bases01 :=
    fun se idx => by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_map]; cases se[idx]? <;> rfl
  have hCallArgs66 : envGetList (e66.map (ExtVal.eval bases01)) [9, 5, 3] = [.int .w64 (ab 0 + 31088#64), .int .w64 0#64, .int .w64 1536#64] := by
    simp only [envGetList, List.map_cons, List.map_nil, hGetEv, hArg9, hArg5, hArg3, ExtVal.eval, bases01]; rfl
  refine kdec_use (wpOps_cons_call_arm64 (kyberDecMemsetUninitV4Spec 1) hMemset
    (F := interpStackSegs (ab 0) (s66.take 25) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 30712) 376 ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 32624) 2176 ∗ ptsTo ro2110Ptr .discarded cst16_off2110Atom.bytes ∗ F)
    (by rw [hCallArgs66]; dsimp only [kyberDecMemsetUninitV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        rw [show (1536#64 : BitVec 64).toNat = 1536 from rfl]
        exact AtomSep.sepConj_mono (AtomSep.pure_sepConj_intro_left (bv64_add_toNat_le (off := 31088) (n := 1536) hAb (by omega)) (Entails.refl _)) (Entails.refl _))
    (fun rets => by
      rw [hCallArgs66]; dsimp only [kyberDecMemsetUninitV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      rw [show (1536#64 : BitVec 64).toNat = 1536 from rfl]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rets = [.int .w64 (ab 0 + 31088#64)]⌝ ∗
        (ptsTo (ab 0 + 31088#64) .full (List.replicate 1536 0#8) ∗ interpStackSegs (ab 0) (s66.take 25) ∗
         ptsToUninit (ab 0 + BitVec.ofNat 64 30712) 376 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 32624) 2176 ∗
         ptsTo ro2110Ptr .discarded cst16_off2110Atom.bytes ∗ F)) (AtomSep.pure_sepConj_elim_left fun hRets => ?_)
      subst hRets
      change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) _ ((.ptr 0 31088 :: e66).map (ExtVal.eval bases01)) _
      refine kdec_use (wpOps_of_stepUninitOpsFast (ecfg := ecfg0) (bases := bases01) (symMap := symMap01)
        (allocaMap := allocaMap01) (fun h => by cases h) hSym01 hAlloca01
        (by simp only [extEnvAllExact, MlKemV5SymEngine.extValIsExact, Bool.true_and]; exact hEx66)
        (segsContig_wf (checkSegsContig_sound hC67b)) h76 ?_)
        (by simp only [bases01, beq_self_eq_true, ↓reduceIte, interpStackSegs_append, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp]; sep_perm)
      refine materializeStackSegs (bases01 0) (checkSegsContig_sound hC76b) (by omega) fun stack0 hLen0 hMatchSegs => ?_
      simp only [bases01, beq_self_eq_true, ↓reduceIte, BitVec.add_zero, Nat.sub_zero] at hLen0 hMatchSegs ⊢
      have hEb0M : eb0.Matches bases01 (.init (ab 0) .full stack0) := by
        simpa only [eb0, hLen0, Bool.false_eq_true, ↓reduceIte] using
          ExtBuf.Matches.init_slots (bases := bases01) (base := ab 0) (dq := .full) (bs := stack0) (slots := eb0.slots) (by omega)
            (fun off w ev hm => by
              simp only [eb0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact ⟨by dsimp only [MemW.bytes]; omega, by simp [ExtVal.Matches, stackMatchesSegs_mem_init hMatchSegs (List.mem_of_getElem? hS76_2), Val.decodeLE_encodeLE]⟩
              · exact ⟨by dsimp only [MemW.bytes]; omega, by simp [ExtVal.Matches, stackMatchesSegs_mem_init hMatchSegs (List.mem_of_getElem? hS76_4), Val.decodeLE_encodeLE]⟩
              · exact ⟨by dsimp only [MemW.bytes]; omega, by simp [ExtVal.Matches, stackMatchesSegs_mem_init hMatchSegs (List.mem_of_getElem? hS76_8), Val.decodeLE_encodeLE]⟩
              · exact ⟨by dsimp only [MemW.bytes]; omega, by simp [ExtVal.Matches, stackMatchesSegs_mem_init hMatchSegs (List.mem_of_getElem? hS76_10), Val.decodeLE_encodeLE]⟩) false false
      have hMatch01 : ExtBufsMatch bases01 [eb0, eb1] [.init (ab 0) .full stack0, .init ro2110Ptr .discarded cst16_off2110Atom.bytes] :=
        extBufsMatch_cons hEb0M (extBufsMatch_cons (extBuf_matches_ro16 bases01 ro2110Ptr _ _ ro2110_bytes_eq) (extBufsMatch_nil bases01))
      have hBases01 : ∀ i eb, ([eb0, eb1] : List ExtBuf)[i]? = some eb → eb.base = bases01 i := fun i eb hi => by
        rcases i with _ | _ | i <;> simp [bases01, eb0, eb1] at hi ⊢ <;> (cases hi; rfl)
      have hBases121 := stepExtOpsFast_preserves_bases h121 hBases01
      have hBases2 := kdec_stepExtBr_bases hB1 hBases121
      rw [← AtomSep.sepConj_assoc, ← interpBufMem_pair_init]
      refine MlKemV5SymEngine.wpOps_of_stepExtOpsFast (ecfg := ecfg0) (bases := bases01) (symMap := symMap01)
        (allocaMap := allocaMap01) (fun h => by cases h) hBases01 hSym01 hAlloca01 hEx76 hEx121 h121 hMatch01 fun m1 hM1 => ?_
      simp only [wpOps]
      rw [show [22, 20, 18, 51, 38, 53, 65, 58, 89, 31, 35, 26].map (envGet (e121.map (ExtVal.eval bases01))) =
            ([22, 20, 18, 51, 38, 53, 65, 58, 89, 31, 35, 26].map (fun i => e121.getD i (.val (.int .w64 0#64)))).map (ExtVal.eval bases01) by
            simp only [List.map_map]; congr 1; funext idx; exact hGetEv e121 idx]
      have hB1Reach : BufReaches (promoteFn kdecFn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
          (fun out m' => out = .jump 2 a2Expected [] ∧ ExtBufsMatch bases01 [eb2_0, eb1] m')
          1 (([22, 20, 18, 51, 38, 53, 65, 58, 89, 31, 35, 26].map (fun i => e121.getD i (.val (.int .w64 0#64)))).map (ExtVal.eval bases01)) [] m1 arm64BufRawSem :=
        MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast (kdecBlk_lookup : kdecFn.blocks[1]? = some (kdecBlk 1))
          (fun h => by cases h) hBases121 hSym01 hAlloca01 hExA1 hExA2 hB1 hM1 fun m2 hM2 => by
            rw [hA2Eq]; exact BufReaches.done _ _ _ _ ⟨rfl, hM2⟩
      refine arm64WpPromotedBlock_kdec_of_bufReaches (F := F) hB1Reach
        (fun nb nvs nrs m2 ⟨hOut, hM2⟩ => by
          cases hOut
          rcases kdec_extBuf_elim2 hM2 with ⟨s2, ro1Bs, rfl, hLen2, hMs2, hRoLen, hMro1⟩
          have hRoEq := kdec_extBuf_ro16_eq hMro1 hRoLen (by decide) rfl rfl; subst hRoEq
          rw [hBases2 0 eb2_0 rfl, hEb2Dq, interpBufMem_pair_init, AtomSep.sepConj_assoc]
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSlots2
          exact hCont s2 (by omega) (hMs2.get_slot64 hSlots2.1).2 (hMs2.get_slot64 hSlots2.2.1).2
            (hMs2.get_slot64 hSlots2.2.2.1).2 (hMs2.get_slot64 hSlots2.2.2.2.1).2 (hMs2.get_slot64 hSlots2.2.2.2.2).2)
        (fun _ _ _ ⟨hOut, _⟩ => by cases hOut)))

/-! ### Stage-1b: Generic 128-bit Zero-Chain & `deser12` Loops (`b2..b8 → b9`) -/

private theorem bufCell_write_init_off (base : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (w : MemW) (v : Val)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + w.bytes ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) w v =
      some [.init base .full (updateBytes bs off (Val.encodeLE w v))] := by
  have hWpos : 1 ≤ w.bytes := by cases w <;> decide
  have hSub : (base + BitVec.ofNat 64 off - base).toNat = off := by
    have h1 : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_solve
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BufCell.write, hSub, hBound, hRange, and_self, ite_true]

private theorem updateBytes_len (bs newBs : List (BitVec 8)) (off : Nat)
    (hEnd : off + newBs.length ≤ bs.length) :
    (updateBytes bs off newBs).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateBytes_32_pair (old32 : List (BitVec 8)) (v0 v1 : BitVec 128)
    (hLen : old32.length = 32) :
    updateBytes (updateBytes old32 0 (Val.encodeLE .w128 (.v128 v0))) 16 (Val.encodeLE .w128 (.v128 v1)) =
      Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1 := by
  have hL0 : (Val.encodeLE .w128 (.v128 v0)).length = 16 := by simp [Val.encodeLE]
  have hL1 : (Val.encodeLE .w128 (.v128 v1)).length = 16 := by simp [Val.encodeLE]
  have h1 : updateBytes old32 0 (Val.encodeLE .w128 (.v128 v0)) =
      Val.encodeLE .w128 (.v128 v0) ++ old32.drop 16 := by
    simp [updateBytes, hL0]
  rw [h1]
  simp only [updateBytes, hL1]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_eq_nil_of_le (by simp [hL0, hLen]), List.append_nil]
  rfl

private def checkZero128Chain (baseOff len : Nat) : List Op → Nat → Bool
  | [], _ => true
  | .pure (.allocaAddr 0 (.ofNat off)) [] :: .store .w128 0 v :: rest, idx =>
      Nat.ble baseOff off && Nat.ble (off + 16) (baseOff + len) &&
      Nat.beq v (idx + 1) && checkZero128Chain baseOff len rest (idx + 1)
  | _, _ => false

private theorem bufFuncMReaches_zero128_chain
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {α : Type} {Q : α → BufMem → Prop} {k : List Val → RegEnv → FuncM α}
    (baseOff len : Nat) (h264 : len ≤ 2 ^ 64) :
    ∀ (ops : List Op) (idx : Nat) (env : List Val) (rs : RegEnv) (scr : List (BitVec 8)),
      checkZero128Chain baseOff len ops idx = true →
      scr.length = len →
      envGet env idx = .v128 0#128 →
      (∀ (env' : List Val) (scr' : List (BitVec 8)),
        scr'.length = len →
        env'.drop (ops.length / 2) = env →
        BufFuncMReaches [.init (ab 0 + BitVec.ofNat 64 baseOff) .full scr'] (k env' rs) Q arm64BufRawSem) →
      BufFuncMReaches [.init (ab 0 + BitVec.ofNat 64 baseOff) .full scr]
        (evalPromotedOps symAddr ab tls (ops.map .orig) env rs k) Q arm64BufRawSem
  | ops, idx, env, rs, scr, hChk, hLen, hZero, hCont => by
      unfold checkZero128Chain at hChk
      split at hChk
      · exact hCont env scr hLen rfl
      · rename_i off v rest
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hChk
        rcases hChk with ⟨⟨⟨hGe, hLe⟩, rfl⟩, hRest⟩
        simp only [List.map_cons, evalPromotedOps, evalCorePureOp]
        have hAddr : (envGet (Val.int .w64 (ab 0 + BitVec.ofInt 64 (Int.ofNat off)) :: env) 0).as64 =
            (ab 0 + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 (off - baseOff) := by
          change ab 0 + BitVec.ofInt 64 (off : Int) = (ab 0 + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 (off - baseOff)
          rw [BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        have hVal : envGet (Val.int .w64 (ab 0 + BitVec.ofInt 64 (Int.ofNat off)) :: env) (idx + 1) = .v128 0#128 := by
          simpa only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using hZero
        have hWr := bufCell_write_init_off (ab 0 + BitVec.ofNat 64 baseOff) scr
          (off - baseOff) .w128 (.v128 0#128) (by omega) (by rw [hLen]; simp [MemW.bytes]; omega)
        refine buf_step_store_at 0 hAddr hVal rfl hWr ?_
        simp only [BufMem.replaceAt, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.nil_append, List.singleton_append]
        refine bufFuncMReaches_zero128_chain baseOff len h264 rest (idx + 1)
          (Val.int .w64 (ab 0 + BitVec.ofInt 64 (Int.ofNat off)) :: env) rs _
          hRest ((updateBytes_len scr (Val.encodeLE .w128 (.v128 0#128)) (off - baseOff) (by
            rw [hLen, show (Val.encodeLE .w128 (.v128 0#128)).length = 16 from AtomSep.Pure.leBytes128_length _]; omega)).trans hLen) hVal
          fun env' scr' hL' hDr' => hCont env' scr' hL' ?_
        rw [show (Op.pure (.allocaAddr 0 (.ofNat off)) [] :: Op.store .w128 0 (idx + 1) :: rest).length / 2 =
          rest.length / 2 + 1 by simp only [List.length_cons]; omega, ← List.drop_drop, hDr']; rfl
      · cases hChk
termination_by ops => ops.length

private theorem arm64WpFuncM_zero128_chain
    {ops : List Op} {env : List Val} {rs : RegEnv} {scr : List (BitVec 8)}
    {k : List Val → RegEnv → FuncM StepOutcome} {F : SepProp}
    (baseOff len idx : Nat) (h264 : len ≤ 2 ^ 64)
    (hChk : checkZero128Chain baseOff len ops idx = true)
    (hLen : scr.length = len)
    (hZero : envGet env idx = .v128 0#128)
    (hCont : ∀ (env' : List Val) (scr' : List (BitVec 8)),
      scr'.length = len →
      env'.drop (ops.length / 2) = env →
      (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full scr' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k env' rs)) :
    (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full scr ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env rs k) := by
  have hBind :
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env rs k =
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env rs (fun e r => .ret (e, r))).bind
        (fun p => k p.1 p.2) := by
    have hA : ops.map PromotedOp.orig ++ [] = ops.map PromotedOp.orig := List.append_nil _
    have hB := evalPromotedOps_append_bind envCtx.symAddr ab cfg.tlsBase ops [] env rs k
    rw [hA] at hB
    simpa only [evalPromotedOps] using hB
  rw [hBind]
  unfold arm64WpFuncM
  rw [wpFuncM_bind arm64V4Arch envCtx cfg]
  have hBuf := bufFuncMReaches_zero128_chain (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
    (k := fun e r => .ret (e, r))
    (Q := fun p m' => p.2 = rs ∧ ∃ scr', m' = [.init (ab 0 + BitVec.ofNat 64 baseOff) .full scr'] ∧
      scr'.length = len ∧ p.1.drop (ops.length / 2) = env)
    baseOff len h264 ops idx env rs scr hChk hLen hZero
    (fun env' scr' hL' hDr' => .ret ⟨rfl, scr', rfl, hL', hDr'⟩)
  have hWp := wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) (F := F)
    (post := fun p => arm64WpFuncM envCtx cfg onExit Q Qtail (k p.1 p.2)) (tailPost := Qtail) hBuf
    (fun p m' ⟨hRs, scr', hm', hL', hDr'⟩ => by
      subst hm'; rw [hRs]
      rw [interpBufMem_singleton_init]
      exact hCont p.1 scr' hL' hDr')
  rw [interpBufMem_singleton_init] at hWp
  exact hWp

/-- Pure bridge: `evalMlKemRaw` sequence in `b2/b4/b6/b8` equals `Ntt1024Deser12Base.deser12RawVec`. -/
private theorem simdIns32_2_eq_setSimdLane (lo64 : BitVec 64) (hi32 : BitVec 32) :
    Ntt768SimdBase.simdIns32 (lo64.zeroExtend 128) 2 hi32 =
      setSimdLane (lo64.zeroExtend 128) 32 2 ((hi32.zeroExtend 64).zeroExtend 128) := by
  simp only [Ntt768SimdBase.simdIns32, HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32,
    HookDischarge.CryptoMlKem.Poly.Lane16.lane32, setSimdLane]
  bv_solve

private theorem deser12RawVec_of_slices (bs : List (BitVec 8)) (c : Nat)
    (_hLen : 24 * c + 24 ≤ bs.length) :
    let s24 := (bs.drop (24 * c)).take 24
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshl8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
          (Ntt768SimdBase.simdIns32
            ((AsmCore.word64OfBytesLE ((s24.drop 0).take 8) 0).zeroExtend 128) 2
            (AsmCore.word32OfBytesLE ((s24.drop 8).take 4) 0))
          0x0b0a0a09080707060504040302010100#128)
        0xfffc0000fffc0000fffc0000fffc0000#128 &&&
      HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0fff#16) = (Ntt1024Deser12Base.deser12RawPairAt bs c).1 ∧
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshl8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
          (Ntt768SimdBase.simdIns32
            ((AsmCore.word64OfBytesLE ((s24.drop 12).take 8) 0).zeroExtend 128) 2
            (AsmCore.word32OfBytesLE ((s24.drop 20).take 4) 0))
          0x0b0a0a09080707060504040302010100#128)
        0xfffc0000fffc0000fffc0000fffc0000#128 &&&
      HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0fff#16) = (Ntt1024Deser12Base.deser12RawPairAt bs c).2 := by
  dsimp only [Ntt1024Deser12Base.deser12RawPairAt, Ntt1024Deser12Base.deser12RawVec]
  have hDup : Ntt1024Base.dup4x32 0xfffc0000#32 =
      0xfffc0000fffc0000fffc0000fffc0000#128 := by decide
  have hSub : ∀ o w, o + w ≤ 24 →
      (((bs.drop (24 * c)).take 24).drop o).take w = AtomSep.Pure.readSlice bs (24 * c + o) w := by
    intro o w ho
    simp only [AtomSep.Pure.readSlice, List.drop_take, List.take_take, List.drop_drop,
      Nat.min_eq_left (by omega : w ≤ 24 - o)]
  rw [hDup, simdIns32_2_eq_setSimdLane, simdIns32_2_eq_setSimdLane,
      hSub 0 8 (by omega), hSub 8 4 (by omega), hSub 12 8 (by omega), hSub 20 4 (by omega)]
  exact ⟨rfl, rfl⟩

/-- Shared 5-op tail (`store32 + condBr`) used by `b2/b4/b6/b8` (`mPre = [skCell]`) and `b12` (`mPre = []`). -/
private theorem bufFuncMReaches_store32_condBr_tail
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {tb eb : BlockId} {tVars eVars : List VarId} {Q : StepOutcome → BufMem → Prop}
    {env : List Val} {rs : RegEnv} {mPre : BufMem} {old32 : List (BitVec 8)}
    {dstPtr : BitVec 64} {v0 v1 : BitVec 128} {cond : Bool} {addrIdx condIdx : Nat}
    (hOldLen : old32.length = 32)
    (hAddr0 : envGet env addrIdx = .int .w64 dstPtr)
    (hV0 : envGet env 1 = .v128 v0) (hV1 : envGet env 0 = .v128 v1)
    (hCond : envGet env condIdx = .bool cond)
    (hCont : ∀ env' : List Val,
      env' = .bool (!cond) :: .int .w64 (dstPtr + 16#64) :: .int .w64 16#64 :: env →
      Q (if !cond then .jump tb (tVars.map (envGet env')) rs else .jump eb (eVars.map (envGet env')) rs)
        (mPre ++ [.init dstPtr .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1)])) :
    BufFuncMReaches (mPre ++ [.init dstPtr .full old32])
      (evalPromotedOps symAddr ab tls
        ([.store .w128 addrIdx 1, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [addrIdx + 1, 0],
          .store .w128 0 2, .pure .boolNot [condIdx + 2]].map .orig)
        env rs (fun env' rs' => evalPromotedTerm (.condBr 0 tb tVars eb eVars) env' rs'))
      Q arm64BufRawSem := by
  have hGet : ∀ c : BufCell, (mPre ++ [c])[mPre.length]? = some c := fun c => by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hRepl : ∀ c1 c2 : BufCell, BufMem.replaceAt (mPre ++ [c1]) mPre.length [c2] = mPre ++ [c2] := fun c1 c2 => by
    simp only [BufMem.replaceAt, List.take_left, List.drop_append]; simp
  simp only [List.map_cons, List.map_nil]
  have hWr0 := bufCell_write_init_off dstPtr old32 0 .w128 (.v128 v0) (by omega) (by simp [MemW.bytes, hOldLen])
  refine buf_step_store_at mPre.length (by rw [hAddr0]; simp [Val.as64]) hV0 (hGet _) hWr0 ?_
  rw [hRepl, evalPromotedOps, evalPromotedOps]
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, envGet, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, evalBinOp]
  rw [show env[addrIdx]?.getD (.int .w64 0#64) = .int .w64 dstPtr from hAddr0]; simp only [dite_true]
  have hVal1 : envGet (.int .w64 (dstPtr + 16#64) :: .int .w64 16#64 :: env) 2 = .v128 v1 := by
    simpa only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using hV1
  have hLen1 : (updateBytes old32 0 (Val.encodeLE .w128 (.v128 v0))).length = 32 := by
    rw [updateBytes_len old32 _ 0 (by rw [hOldLen, show (Val.encodeLE .w128 (.v128 v0)).length = 16 from AtomSep.Pure.leBytes128_length _]; omega), hOldLen]
  have hWr1 := bufCell_write_init_off dstPtr (updateBytes old32 0 (Val.encodeLE .w128 (.v128 v0)))
    16 .w128 (.v128 v1) (by omega) (by rw [hLen1]; decide)
  refine buf_step_store_at mPre.length rfl hVal1 (hGet _) hWr1 ?_
  rw [hRepl, updateBytes_32_pair old32 v0 v1 hOldLen]
  simp only [evalPromotedOps, evalCorePureOp, envGetList, List.map_cons, List.map_nil, envGet,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, argAt]
  rw [show env[condIdx]?.getD (.int .w64 0#64) = .bool cond from hCond]
  simp only [Val.asBool, evalPromotedTerm, envGet, envGetList, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, Option.getD_some]
  cases cond <;> exact .ret (hCont _ rfl)

/-- Generic stateful 16-iteration 32-byte pair write loop over a 512-byte buffer. -/
private theorem kdec_pairs16_write_loop_st {σ : Type}
    {blkId exitBlk : BlockId} {polyPtr : BitVec 64}
    {oldBs : List (BitVec 8)} {pairs : Nat → BitVec 128 × BitVec 128} {G : σ → SepProp}
    {mkArgs : Nat → σ → List Val} {exitArgs : σ → List Val} {s0 : σ}
    (hOld : oldBs.length = 512)
    (hStep : ∀ (c : Nat) (_hc : c < 16) (s : σ) (F' : SepProp),
      (∀ s', c + 1 < 16 →
        (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (pairs c).1 ++ Arm64.leBytes128 (pairs c).2) ∗ G s' ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs (c + 1) s') []) →
      (∀ s', c + 1 = 16 →
        (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (pairs c).1 ++ Arm64.leBytes128 (pairs c).2) ∗ G s' ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk (exitArgs s') []) →
      (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full ((oldBs.drop (32 * c)).take 32) ∗ G s ∗ F') ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs c s) [])
    (hCont : ∀ sFin, (ptsTo polyPtr .full (Ntt1024Deser12Base.polyPairPrefixBytes pairs 16) ∗ G sFin) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk (exitArgs sFin) []) :
    (ptsTo polyPtr .full oldBs ∗ G s0) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs 0 s0) [] := by
  let Inv : Nat → List Val → RegEnv → SepProp := fun rem args regs =>
    AtomSep.sepExists fun s : σ =>
      ⌜1 ≤ rem ∧ rem ≤ 16 ∧ regs = [] ∧ args = mkArgs (16 - rem) s⌝ ∗
      ptsTo polyPtr .full (Ntt1024Deser12Base.polyPairPrefixBytes pairs (16 - rem)) ∗
      ptsTo (polyPtr + BitVec.ofNat 64 (32 * (16 - rem))) .full (oldBs.drop (32 * (16 - rem))) ∗ G s
  have hLoop := arm64WpPromotedBlock_loop_nat (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (fn := kdecFn) (plan := kdecPlan) (post := post) (tailPost := tailPost)
    blkId Inv fun rem args regs ih => by
      refine AtomSep.sepExists_elim fun s => AtomSep.pure_sepConj_elim_left fun ⟨hRem1, hRem, hRegs, hArgs⟩ => ?_
      subst hRegs; subst hArgs
      cases rem with
      | zero => exfalso; omega
      | succ rem' =>
        set c := 16 - (rem' + 1); have hc : c < 16 := by omega
        have hSplit : ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full (oldBs.drop (32 * c)) =
            (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full ((oldBs.drop (32 * c)).take 32) ∗
             ptsTo (polyPtr + BitVec.ofNat 64 (32 * (c + 1))) .full (oldBs.drop (32 * (c + 1)))) := by
          conv_lhs => rw [← List.take_append_drop 32 (oldBs.drop (32 * c))]
          rw [ptsTo_append (by simp [hOld]; omega), List.length_take, List.length_drop, hOld,
            Nat.min_eq_left (by omega), List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega]
        have hJoin : (ptsTo polyPtr .full (Ntt1024Deser12Base.polyPairPrefixBytes pairs c) ∗
            ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (pairs c).1 ++ Arm64.leBytes128 (pairs c).2)) =
            ptsTo polyPtr .full (Ntt1024Deser12Base.polyPairPrefixBytes pairs (c + 1)) := by
          rw [Ntt1024Deser12Base.polyPairPrefixBytes_succ, List.append_assoc,
            ptsTo_append (addr := polyPtr) (bs1 := Ntt1024Deser12Base.polyPairPrefixBytes pairs c)
              (by rw [Ntt1024Deser12Base.polyPairPrefixBytes_length, List.length_append, AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]; omega),
            Ntt1024Deser12Base.polyPairPrefixBytes_length]
        refine kdec_use (hStep c hc s (ptsTo polyPtr .full (Ntt1024Deser12Base.polyPairPrefixBytes pairs c) ∗
            ptsTo (polyPtr + BitVec.ofNat 64 (32 * (c + 1))) .full (oldBs.drop (32 * (c + 1)))) ?_ ?_) (by rw [hSplit]; sep_perm)
        · intro s' hLt
          have hCNext : 16 - rem' = c + 1 := by omega
          rw [← hCNext]
          refine Entails.trans ?_ (ih rem' (by omega) _ [])
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ s')
          exact AtomSep.pure_sepConj_intro_left ⟨by omega, by omega, rfl, rfl⟩ (by rw [hCNext, ← hJoin]; sep_perm)
        · intro s' hEq
          exact kdec_use (hCont s') (by rw [List.drop_eq_nil_of_le (by rw [hOld]; omega : oldBs.length ≤ 32 * (c + 1)), ptsTo_nil, ← hEq, ← hJoin]; sep_perm)
  refine Entails.trans ?_ (hLoop 16 _ [])
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ s0)
  refine AtomSep.pure_sepConj_intro_left ⟨by omega, by omega, rfl, by simp⟩ ?_
  simp only [Nat.sub_self, Nat.mul_zero, Ntt1024Deser12Base.polyPairPrefixBytes,
    Ntt1024Deser12Base.polyVecPrefixBytes, List.drop_zero, BitVec.add_zero, ptsTo_nil, AtomSep.emp_sepConj]
  exact Entails.refl _

private theorem kdec_deser12_loop_generic
    {srcPtr dstPtr : BitVec 64} {dqSk : Dfrac} {skSlice scr : List (BitVec 8)} {F : SepProp}
    {loopBlk exitBlk : BlockId} (mkArgs : BitVec 64 → BitVec 64 → List Val) (exitArgs : List Val)
    (hSkLen : skSlice.length = 384) (hScrLen : scr.length = 512)
    (hIter : ∀ (c : Nat) (_hc : c < 16) (old32 : List (BitVec 8)), old32.length = 32 →
      BufReaches (promoteFn kdecFn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => out = (if c + 1 < 16 then
              .jump loopBlk (mkArgs (BitVec.ofNat 64 (32 * (c + 1))) (srcPtr + BitVec.ofNat 64 (24 * (c + 1)))) []
            else .jump exitBlk exitArgs []) ∧
          m' = [.init (srcPtr + BitVec.ofNat 64 (24 * c)) dqSk ((skSlice.drop (24 * c)).take 24),
                .init (dstPtr + BitVec.ofNat 64 (32 * c)) .full
                  (Arm64.leBytes128 (Ntt1024Deser12Base.deser12RawPairAt skSlice c).1 ++
                   Arm64.leBytes128 (Ntt1024Deser12Base.deser12RawPairAt skSlice c).2)])
        loopBlk (mkArgs (BitVec.ofNat 64 (32 * c)) (srcPtr + BitVec.ofNat 64 (24 * c))) []
        [.init (srcPtr + BitVec.ofNat 64 (24 * c)) dqSk ((skSlice.drop (24 * c)).take 24),
         .init (dstPtr + BitVec.ofNat 64 (32 * c)) .full old32] arm64BufRawSem)
    (hExit : (ptsTo srcPtr dqSk skSlice ∗
        ptsTo dstPtr .full (Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt skSlice) 16) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk exitArgs []) :
    (ptsTo srcPtr dqSk skSlice ∗ ptsTo dstPtr .full scr ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost loopBlk (mkArgs 0#64 srcPtr) [] := by
  have h0 : mkArgs (BitVec.ofNat 64 (32 * 0)) (srcPtr + BitVec.ofNat 64 (24 * 0)) = mkArgs 0#64 srcPtr := by simp
  rw [← h0]
  refine kdec_use (kdec_pairs16_write_loop_st (σ := Unit) (polyPtr := dstPtr) (G := fun _ => ptsTo srcPtr dqSk skSlice ∗ F)
    (pairs := Ntt1024Deser12Base.deser12RawPairAt skSlice)
    (mkArgs := fun c _ => mkArgs (BitVec.ofNat 64 (32 * c)) (srcPtr + BitVec.ofNat 64 (24 * c)))
    (exitArgs := fun _ => exitArgs) (s0 := ()) hScrLen (fun c hc _ F' hNext hDone => ?_) (fun _ => kdec_use hExit))
  have hSkSp := ptsTo_split3_slice (base := srcPtr) (dq := dqSk) (bs := skSlice) (24 * c) 24 (by omega) (by omega)
  refine kdec_use (arm64WpPromotedBlock_kdec_of_bufReaches
    (F := ptsTo srcPtr dqSk (skSlice.take (24 * c)) ∗ ptsTo (srcPtr + BitVec.ofNat 64 (24 * c + 24)) dqSk (skSlice.drop (24 * c + 24)) ∗ F ∗ F')
    (hIter c hc ((scr.drop (32 * c)).take 32) (by simp [hScrLen]; omega))
    (fun nb nvs nrs m' ⟨hOut, hM'⟩ => by
      subst hM'; by_cases hLt : c + 1 < 16
      · simp only [hLt, ite_true] at hOut; cases hOut; exact kdec_use (hNext () hLt) (by rw [interpBufMem_pair_init, hSkSp]; sep_perm)
      · simp only [hLt, ite_false] at hOut; cases hOut; exact kdec_use (hDone () (by omega)) (by rw [interpBufMem_pair_init, hSkSp]; sep_perm))
    (fun _ _ _ ⟨hOut, _⟩ => by split at hOut <;> cases hOut)) (by rw [hSkSp, interpBufMem_pair_init]; sep_perm)

/-! ### Stage-1c: 15-Region Stack Split & Complete Stage 1 (`b0..b8 → b9`) -/

private theorem kdec_bufReaches_split_tail
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId}
    {opsPre opsTail : List Op} {term : Term}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {sargs senv1 : List SymVal} {sbufs sbufs1 : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : kdecFn.blocks[b]? = some (kdecBlk b))
    (hSplit : (kdecBlk b).ops = opsPre ++ opsTail)
    (hTerm : (kdecBlk b).term = term)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap opsPre sargs.reverse sbufs = some (senv1, sbufs1))
    (hMatch : SymBufsMatch sbufs m)
    (hTail : ∀ m₁, SymBufsMatch sbufs1 m₁ →
      BufFuncMReaches m₁
        (evalPromotedOps symAddr ab tls (opsTail.map .orig) (senv1.map (SymVal.eval bases)) rs
          (fun env' regs' => evalPromotedTerm term env' regs'))
        (fun out m₂ => Stop out m₂) arm64BufRawSem) :
    BufReaches (promoteFn kdecFn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq hBlk (ops := opsPre.map .orig ++ opsTail.map .orig)
    (by simp [promoteBlock, promoteOps_empty, hSplit, List.map_append]) ?_
  rw [← List.map_reverse, hTerm]
  refine bufFuncMReaches_of_stepMlKemOpsFast hBases hSym hAlloca hStep hMatch fun m₁ hM₁ => ?_
  exact BufFuncMReaches.mono (hTail m₁ hM₁) fun out m₂ hStop => by
    cases out with
    | jump nb nvs nrs => exact BufReaches.done _ _ _ _ hStop
    | ret vals nrs => exact hStop

private theorem kdec_eq512_bv (c : Nat) (hc : c < 16) :
    ((BitVec.ofNat 64 (32 * c) + 32#64) - 512#64 == 0#64) = decide (c + 1 = 16) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
    c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Inert untouched stack padding regions across `b1..b76`, permanently framed from Stage 1 to `b77`. -/
private def KdecPads (ab0 : BitVec 64) (p1 p2 p3 p4 p5 p6 : List (BitVec 8)) : SepProp :=
  ptsTo (ab0 + 2560#64) .full p1 ∗
  ptsTo (ab0 + 6336#64) .full p2 ∗
  ptsTo (ab0 + 16608#64) .full p3 ∗
  ptsTo (ab0 + 26960#64) .full p4 ∗
  ptsTo (ab0 + 29008#64) .full p5 ∗
  ptsTo (ab0 + 32624#64) .full p6

private theorem ptsTo_split_prefix (base : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hLen : bs.length ≤ 2 ^ 64) (hn : n ≤ bs.length) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp; omega]

private theorem kdec_stack_split15 (ab0 : BitVec 64) (stack : List (BitVec 8))
    (hLen : stack.length = 34800) :
    let hdr := stack.take 2560
    let p1 := (stack.drop 2560).take 1728
    let uBuf := (stack.drop 4288).take 2048
    let p2 := (stack.drop 6336).take 8224
    let scr := (stack.drop 14560).take 2048
    let p3 := (stack.drop 16608).take 9840
    let vBuf := (stack.drop 26448).take 512
    let p4 := (stack.drop 26960).take 1536
    let accBuf := (stack.drop 28496).take 512
    let p5 := (stack.drop 29008).take 1568
    let s0 := (stack.drop 30576).take 512
    let s1 := (stack.drop 31088).take 512
    let s2 := (stack.drop 31600).take 512
    let s3 := (stack.drop 32112).take 512
    let p6 := stack.drop 32624
    ptsTo ab0 .full stack =
      (ptsTo ab0 .full hdr ∗ ptsTo (ab0 + 4288#64) .full uBuf ∗
       ptsTo (ab0 + 14560#64) .full scr ∗ ptsTo (ab0 + 26448#64) .full vBuf ∗
       ptsTo (ab0 + 28496#64) .full accBuf ∗ ptsTo (ab0 + 30576#64) .full s0 ∗
       ptsTo (ab0 + 31088#64) .full s1 ∗ ptsTo (ab0 + 31600#64) .full s2 ∗
       ptsTo (ab0 + 32112#64) .full s3 ∗ KdecPads ab0 p1 p2 p3 p4 p5 p6) := by
  have hStep : ∀ (off len : Nat), off + len ≤ 34800 →
      ptsTo (ab0 + BitVec.ofNat 64 off) .full (stack.drop off) =
        (ptsTo (ab0 + BitVec.ofNat 64 off) .full ((stack.drop off).take len) ∗
         ptsTo (ab0 + BitVec.ofNat 64 (off + len)) .full (stack.drop (off + len))) := fun off len hle => by
    rw [ptsTo_split_prefix _ _ len (by simp [hLen]; omega) (by simp [hLen]; omega),
        List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
  dsimp only [KdecPads]
  rw [ptsTo_split_prefix ab0 stack 2560 (by omega) (by omega),
      hStep 2560 1728 (by omega), hStep 4288 2048 (by omega), hStep 6336 8224 (by omega),
      hStep 14560 2048 (by omega), hStep 16608 9840 (by omega), hStep 26448 512 (by omega),
      hStep 26960 1536 (by omega), hStep 28496 512 (by omega), hStep 29008 1568 (by omega),
      hStep 30576 512 (by omega), hStep 31088 512 (by omega), hStep 31600 512 (by omega),
      hStep 32112 512 (by omega)]
  sep_perm

private theorem kdec_stack_join15 (ab0 : BitVec 64)
    (hdr p1 uBuf p2 scr p3 vBuf p4 accBuf p5 s0 s1 s2 s3 p6 : List (BitVec 8))
    (hHdr : hdr.length = 2560) (hP1 : p1.length = 1728) (hU : uBuf.length = 2048)
    (hP2 : p2.length = 8224) (hScr : scr.length = 2048) (hP3 : p3.length = 9840)
    (hV : vBuf.length = 512) (hP4 : p4.length = 1536) (hAcc : accBuf.length = 512)
    (hP5 : p5.length = 1568) (hS0 : s0.length = 512) (hS1 : s1.length = 512)
    (hS2 : s2.length = 512) (hS3 : s3.length = 512) (hP6 : p6.length = 2176) :
    let stack := hdr ++ p1 ++ uBuf ++ p2 ++ scr ++ p3 ++ vBuf ++ p4 ++ accBuf ++ p5 ++ s0 ++ s1 ++ s2 ++ s3 ++ p6
    stack.length = 34800 ∧
    (∀ off w, off + w ≤ 2560 → (stack.drop off).take w = (hdr.drop off).take w) ∧
    (stack.drop 28496).take 32 = accBuf.take 32 ∧
    (ptsTo ab0 .full hdr ∗ ptsTo (ab0 + 4288#64) .full uBuf ∗
     ptsTo (ab0 + 14560#64) .full scr ∗ ptsTo (ab0 + 26448#64) .full vBuf ∗
     ptsTo (ab0 + 28496#64) .full accBuf ∗ ptsTo (ab0 + 30576#64) .full s0 ∗
     ptsTo (ab0 + 31088#64) .full s1 ∗ ptsTo (ab0 + 31600#64) .full s2 ∗
     ptsTo (ab0 + 32112#64) .full s3 ∗ KdecPads ab0 p1 p2 p3 p4 p5 p6) =
    ptsTo ab0 .full stack := by
  intro stack
  have hLen : stack.length = 34800 := by
    simp only [stack, List.length_append, hHdr, hP1, hU, hP2, hScr, hP3, hV, hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]
  refine ⟨hLen, ?_, ?_, ?_⟩
  · intro off w hw
    rw [show stack = hdr ++ (p1 ++ uBuf ++ p2 ++ scr ++ p3 ++ vBuf ++ p4 ++ accBuf ++ p5 ++ s0 ++ s1 ++ s2 ++ s3 ++ p6) by simp [stack, List.append_assoc],
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hHdr]; omega)]
  · have hPreLen : (hdr ++ p1 ++ uBuf ++ p2 ++ scr ++ p3 ++ vBuf ++ p4).length = 28496 := by
      simp [hHdr, hP1, hU, hP2, hScr, hP3, hV, hP4]
    rw [show stack = (hdr ++ p1 ++ uBuf ++ p2 ++ scr ++ p3 ++ vBuf ++ p4) ++ (accBuf ++ (p5 ++ s0 ++ s1 ++ s2 ++ s3 ++ p6)) by simp [stack, List.append_assoc],
      ← hPreLen, List.drop_left, List.take_append_of_le_length (by omega)]
  · symm
    have hApp : ∀ (off len : Nat) (a b : List (BitVec 8)), a.length = len → a.length + b.length ≤ 2 ^ 64 →
        ptsTo (ab0 + BitVec.ofNat 64 off) .full (a ++ b) =
          (ptsTo (ab0 + BitVec.ofNat 64 off) .full a ∗ ptsTo (ab0 + BitVec.ofNat 64 (off + len)) .full b) :=
      fun off len a b ha hle => by rw [ptsTo_append hle, ha, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show stack = hdr ++ (p1 ++ (uBuf ++ (p2 ++ (scr ++ (p3 ++ (vBuf ++ (p4 ++ (accBuf ++ (p5 ++ (s0 ++ (s1 ++ (s2 ++ (s3 ++ p6))))))))))))) by simp [stack, List.append_assoc],
      ptsTo_append (by simp [hHdr, hP1, hU, hP2, hScr, hP3, hV, hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]), hHdr,
      hApp 2560 1728 p1 _ hP1 (by simp [hP1, hU, hP2, hScr, hP3, hV, hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 4288 2048 uBuf _ hU (by simp [hU, hP2, hScr, hP3, hV, hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 6336 8224 p2 _ hP2 (by simp [hP2, hScr, hP3, hV, hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 14560 2048 scr _ hScr (by simp [hScr, hP3, hV, hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 16608 9840 p3 _ hP3 (by simp [hP3, hV, hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 26448 512 vBuf _ hV (by simp [hV, hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 26960 1536 p4 _ hP4 (by simp [hP4, hAcc, hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 28496 512 accBuf _ hAcc (by simp [hAcc, hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 29008 1568 p5 _ hP5 (by simp [hP5, hS0, hS1, hS2, hS3, hP6]),
      hApp 30576 512 s0 _ hS0 (by simp [hS0, hS1, hS2, hS3, hP6]),
      hApp 31088 512 s1 _ hS1 (by simp [hS1, hS2, hS3, hP6]),
      hApp 31600 512 s2 _ hS2 (by simp [hS2, hS3, hP6]),
      hApp 32112 512 s3 _ hS3 (by simp [hS3, hP6])]
    dsimp only [KdecPads]; sep_perm

private theorem symBuf_matches_constBytes {base : BitVec 64} {dq : Dfrac} {len : Nat}
    {bs : List (BitVec 8)} (hLen : bs.length = len) (hBound : len ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := len, dq := dq, constBytes := some bs } (.init base dq bs) :=
  ⟨bs, rfl, hLen, hBound, fun _ h => (by cases h; rfl), fun _ _ h => (by cases h),
   fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem symBuf_matches_scratch {base : BitVec 64} {len : Nat}
    {bs : List (BitVec 8)} (hLen : bs.length = len) (hBound : len ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := len, dq := .full } (.init base .full bs) :=
  ⟨bs, rfl, hLen, hBound, fun _ h => (by cases h), fun _ _ h => (by cases h),
   fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem symBuf_matches_constBytes_eq {sb : SymBuf} {bs cb : List (BitVec 8)}
    (hM : sb.Matches (.init sb.base sb.dq bs)) (hCb : sb.constBytes = some cb) : bs = cb := by
  rcases hM with ⟨_, hEq, _, _, hC, _, _, _⟩
  cases hEq; exact hC cb hCb

private theorem symBuf_matches_cache_mem {base : BitVec 64} {dq : Dfrac} {len : Nat}
    {bs : List (BitVec 8)} {cb : Option (List (BitVec 8))}
    {c16 : List (Nat × BitVec 128)} {c8 : List (Nat × BitVec 64)}
    (hLen : bs.length = len) (hBound : len ≤ 2 ^ 64)
    (hCb : ∀ bs', cb = some bs' → bs = bs')
    (h16 : ∀ k v, (k, v) ∈ c16 → k % 16 = 0 ∧ k + 16 ≤ len ∧ (bs.drop k).take 16 = Val.encodeLE .w128 (.v128 v))
    (h8 : ∀ k v, (k, v) ∈ c8 → k % 8 = 0 ∧ k + 8 ≤ len ∧ (bs.drop k).take 8 = Val.encodeLE .w64 (.int .w64 v)) :
    SymBuf.Matches { base := base, len := len, dq := dq, constBytes := cb, cache16 := c16, cache8 := c8 }
      (.init base dq bs) :=
  ⟨bs, rfl, hLen, hBound, hCb,
   (fun k v h => by have ⟨hM, hE, hB⟩ := h16 k v (lookupNat_mem h); exact ⟨hM, by omega, hB⟩),
   (fun k v h => by have ⟨hM, hE, hB⟩ := h8 k v (lookupNat_mem h); exact ⟨hM, by omega, hB⟩),
   (fun _ _ h => by cases h)⟩

private theorem kdec_step_memcpy_call
    {dqCt : Dfrac} {argVars : List VarId} {rest : List PromotedOp}
    {env : List Val} {rs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {dstPtr srcPtr : BitVec 64} {n : Nat} {dstBs srcBs : List (BitVec 8)} {F : SepProp}
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hArgs : envGetList env argVars = [.int .w64 dstPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 n)])
    (hN : n < 2 ^ 64)
    (hDstLen : dstBs.length = n) (hSrcLen : srcBs.length = n)
    (hDstBnd : dstPtr.toNat + n ≤ 2 ^ 64) (hSrcBnd : srcPtr.toNat + n ≤ 2 ^ 64)
    (hCont : (ptsTo dstPtr .full srcBs ∗ ptsTo srcPtr .full srcBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.int .w64 dstPtr :: env) rs k)) :
    (ptsTo dstPtr .full dstBs ∗ ptsTo srcPtr .full srcBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 2 1 argVars) :: rest) env rs k) := by
  refine funcm_step_call_val (A := arm64V4Arch) hArgs ?_
  refine arm64WpFuncM_call _ (hCalls.memcpy_full_ok dstBs srcBs) (F := F) (by
    simp only [memcpyFullV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hN]
    rw [show (ptsTo dstPtr .full dstBs ∗ ptsTo srcPtr .full srcBs ∗ F) =
        ((ptsTo dstPtr .full dstBs ∗ ptsTo srcPtr .full srcBs) ∗ F) by sep_perm]
    refine AtomSep.sepConj_mono ?_ (Entails.refl _)
    exact AtomSep.pure_sepConj_intro_left ⟨hDstLen, hSrcLen, hDstBnd, hSrcBnd⟩ (Entails.refl _))
    fun rets => ?_
  simp only [memcpyFullV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.as64]
  rw [show (F ∗ ptsTo dstPtr .full srcBs ∗ ptsTo srcPtr .full srcBs ∗ ⌜rets = [Val.int .w64 dstPtr]⌝) =
      (⌜rets = [Val.int .w64 dstPtr]⌝ ∗ (ptsTo dstPtr .full srcBs ∗ ptsTo srcPtr .full srcBs ∗ F)) by sep_perm]
  refine AtomSep.pure_sepConj_elim_left fun hRets => ?_
  subst hRets
  exact hCont

private theorem kdec_deser12_block
    {blkId exitId : BlockId} {tVars fVars : List VarId}
    {skBase : BitVec 64} {dqSk : Dfrac} {skChunk scr0 : List (BitVec 8)} {F : SepProp}
    (mkArgs : BitVec 64 → BitVec 64 → List Val)
    (mkSArgs : Nat → List SymVal)
    (exitArgs : List Val)
    (hSkLen : skChunk.length = 384) (hScr0 : scr0.length = 512)
    (hBlk : kdecFn.blocks[blkId]? = some (kdecBlk blkId))
    (hSplit : (kdecBlk blkId).ops = (kdecBlk blkId).ops.take 32 ++
      [.store .w128 15 1, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [16, 0],
       .store .w128 0 2, .pure .boolNot [10]])
    (hTerm : (kdecBlk blkId).term = .condBr 0 blkId tVars exitId fVars)
    (hSArgs : ∀ (c : Nat) (sbSk sbDst : SymBuf), sbSk.base = skBase + BitVec.ofNat 64 (24 * c) →
      (mkSArgs c).map (SymVal.eval (symBases [sbSk, sbDst])) =
        mkArgs (BitVec.ofNat 64 (32 * c)) (skBase + BitVec.ofNat 64 (24 * c)))
    (hStep : ∀ (c : Nat) (_hc : c < 16) (old32 : List (BitVec 8)) (_hOld : old32.length = 32),
      let s24 := (skChunk.drop (24 * c)).take 24
      let sbSk : SymBuf := { base := skBase + BitVec.ofNat 64 (24 * c), len := 24, dq := dqSk, constBytes := some s24 }
      let sbDst : SymBuf := { base := ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c), len := 32, dq := .full }
      ∃ senv1 sbufs1,
        stepMlKemOpsFast (fun _ => none) (fun _ => none) ((kdecBlk blkId).ops.take 32) (mkSArgs c).reverse [sbSk, sbDst] =
          some (senv1, sbufs1) ∧
        sbufs1 = [sbSk, sbDst] ∧
        let env1 := senv1.map (SymVal.eval (symBases [sbSk, sbDst]))
        envGet env1 15 = .int .w64 (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c)) ∧
        envGet env1 1 = .v128 (Ntt1024Deser12Base.deser12RawPairAt skChunk c).1 ∧
        envGet env1 0 = .v128 (Ntt1024Deser12Base.deser12RawPairAt skChunk c).2 ∧
        envGet env1 8 = .bool (decide (c + 1 = 16)) ∧
        let env' := .bool (!decide (c + 1 = 16)) ::
          .int .w64 (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c) + 16#64) ::
          .int .w64 16#64 :: env1
        envGetList env' tVars = mkArgs (BitVec.ofNat 64 (32 * (c + 1))) (skBase + BitVec.ofNat 64 (24 * (c + 1))) ∧
        envGetList env' fVars = exitArgs)
    (hCont : (ptsTo skBase dqSk skChunk ∗
        ptsTo (ab 0 + 14560#64) .full (Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt skChunk) 16) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitId exitArgs []) :
    (ptsTo skBase dqSk skChunk ∗ ptsTo (ab 0 + 14560#64) .full scr0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs 0#64 skBase) [] := by
  refine kdec_deser12_loop_generic mkArgs exitArgs hSkLen hScr0 (fun c hc old32 hOldLen => ?_) hCont
  let s24 := (skChunk.drop (24 * c)).take 24
  have hs24Len : s24.length = 24 := by simp [s24, hSkLen]; omega
  let sbSk : SymBuf := { base := skBase + BitVec.ofNat 64 (24 * c), len := 24, dq := dqSk, constBytes := some s24 }
  let sbDst : SymBuf := { base := ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c), len := 32, dq := .full }
  obtain ⟨senv1, sbufs1, hS, hBufsEq, hE15, hE1, hE2, hE10, hTV, hFV⟩ := hStep c hc old32 hOldLen
  have hMatch : SymBufsMatch [sbSk, sbDst]
      [.init (skBase + BitVec.ofNat 64 (24 * c)) dqSk s24,
       .init (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c)) .full old32] :=
    symBufsMatch_cons (symBuf_matches_constBytes hs24Len (by omega))
      (symBufsMatch_cons (symBuf_matches_scratch hOldLen (by omega)) symBufsMatch_nil)
  rw [← hSArgs c sbSk sbDst rfl]
  refine kdec_bufReaches_split_tail (bases := symBases [sbSk, sbDst])
    (symMap := fun _ => none) (allocaMap := fun _ => none)
    hBlk hSplit hTerm (symBases_agree [sbSk, sbDst]) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (sargs := mkSArgs c) (sbufs := [sbSk, sbDst]) hS hMatch fun m₁ hM₁ => ?_
  rw [hBufsEq] at hM₁
  rcases kdec_symBuf_elim2 hM₁ with ⟨s24', old32', rfl, _, hMs24', hOldLen', _⟩
  have hs24Eq : s24' = s24 := symBuf_matches_constBytes_eq hMs24' rfl; subst hs24Eq
  refine bufFuncMReaches_store32_condBr_tail (mPre := [.init (skBase + BitVec.ofNat 64 (24 * c)) dqSk s24])
    (addrIdx := 15) (condIdx := 8) hOldLen' hE15 hE1 hE2 hE10 fun env' hEnv' => ?_
  subst hEnv'
  have hCond : (!decide (c + 1 = 16)) = decide (c + 1 < 16) := by
    by_cases h16 : c + 1 = 16 <;> simp [h16]; omega
  rw [hCond] at hTV hFV ⊢
  by_cases hLt : c + 1 < 16
  · simp only [hLt, decide_true, ite_true] at hTV ⊢
    exact ⟨by simp only [envGetList] at hTV; rw [hTV], rfl⟩
  · simp only [hLt, decide_false, Bool.false_eq_true, ite_false] at hFV ⊢
    exact ⟨by simp only [envGetList] at hFV; rw [hFV], rfl⟩

/-- Header-buffer invariant (`hdr` `[0..2560)`): 5 prologue pointers plus Stage-1 spills (`2208`, `2176`). -/
private structure KdecHdrS1 (ab0 sretPtr skPtr : BitVec 64) (hasRo2110 hasSk384 : Bool)
    (hdr : List (BitVec 8)) : Prop where
  len : hdr.length = 2560
  sretPtr_eq : (hdr.drop 128).take 8 = AsmCore.leBytes64 sretPtr
  ptr264_eq : (hdr.drop 264).take 8 = AsmCore.leBytes64 (ab0 + 30840#64)
  hpkPtr_eq : (hdr.drop 2128).take 8 = AsmCore.leBytes64 (skPtr + 3104#64)
  zPtr_eq : (hdr.drop 2160).take 8 = AsmCore.leBytes64 (skPtr + 3136#64)
  skPtr_eq : (hdr.drop 2192).take 8 = AsmCore.leBytes64 skPtr
  ro2110_eq : hasRo2110 = true → (hdr.drop 2208).take 16 = cst16_off2110Atom.bytes
  sk384_eq : hasSk384 = true → (hdr.drop 2176).take 8 = AsmCore.leBytes64 (skPtr + 384#64)

private theorem envGetList_of_drop_eq {env1 env2 : List Val} {k : Nat} {vs : List VarId}
    (hDrop : env1.drop k = env2) (hGe : ∀ v ∈ vs, k ≤ v) :
    envGetList env1 vs = envGetList env2 (vs.map (· - k)) := by
  simp only [envGetList, List.map_map]; apply List.map_congr_left; intro v hv
  have hkv := hGe v hv
  simp only [envGet, List.getD_eq_getElem?_getD, Function.comp_apply]
  rw [← hDrop, List.getElem?_drop, show k + (v - k) = v by omega]

private abbrev kdecHdrS1Sb (ab0 sretPtr skPtr : BitVec 64) (hasRo2110 keepConst : Bool) (hdr : List (BitVec 8)) : SymBuf :=
  { base := ab0, len := 2560, dq := .full,
    constBytes := if keepConst then some hdr else none,
    cache16 := if hasRo2110 then [(2208, 0x0b0a0a09080707060504040302010100#128)] else [],
    cache8 := if keepConst then [] else
      [(128, sretPtr), (264, ab0 + 30840#64), (2128, skPtr + 3104#64), (2160, skPtr + 3136#64), (2192, skPtr)] }

private theorem kdec_hdrS1_sb_match {ab0 sretPtr skPtr : BitVec 64} {hasRo2110 keepConst hasSk384 : Bool}
    {hdr : List (BitVec 8)} (hHdr : KdecHdrS1 ab0 sretPtr skPtr hasRo2110 hasSk384 hdr) :
    SymBufsMatch [kdecHdrS1Sb ab0 sretPtr skPtr hasRo2110 keepConst hdr] [.init ab0 .full hdr] := by
  refine symBufsMatch_cons (symBuf_matches_cache_mem hHdr.len (by omega)
    (fun _ h => by cases keepConst <;> cases h; rfl)
    (fun k v h => by
      cases hasRo2110 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, List.mem_cons, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, by rw [hHdr.ro2110_eq rfl, ro2110_bytes_eq]⟩)
    (fun k v h => by
      cases keepConst <;> simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, List.mem_cons, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by omega, by omega, hHdr.sretPtr_eq⟩
      · exact ⟨by omega, by omega, hHdr.ptr264_eq⟩
      · exact ⟨by omega, by omega, hHdr.hpkPtr_eq⟩
      · exact ⟨by omega, by omega, hHdr.zPtr_eq⟩
      · exact ⟨by omega, by omega, hHdr.skPtr_eq⟩)) symBufsMatch_nil

private theorem kdec_step_b357_core
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {dqCt : Dfrac}
    {hdr scr0 dst : List (BitVec 8)} {F : SepProp}
    {bid nextBlk k2 zOff dstOff : Nat} {callArgs nextVars : List VarId} {sbHdr sb1 sb2 : SymBuf}
    {sargs senv1 senv2 : List SymVal}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64) (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hDstOff : dstOff + 512 ≤ 34800) (hScr0 : scr0.length = 512) (hDst : dst.length = 512)
    (hBlk : kdecFn.blocks[bid]? = some (kdecBlk bid))
    (hSplit : (kdecBlk bid).ops = (kdecBlk bid).ops.take 13 ++
      (.call 2 1 callArgs :: (((kdecBlk bid).ops.drop 14).take k2 ++ (kdecBlk bid).ops.drop (14 + k2))))
    (hTerm : (kdecBlk bid).term = .br nextBlk nextVars)
    (hSbM : SymBufsMatch [sbHdr] [.init (ab 0) .full hdr]) (hBase : sbHdr.base = ab 0)
    (hS1 : stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (SymVal.ptr 0 0) else none)
      ((kdecBlk bid).ops.take 13) sargs.reverse [sbHdr] = some (senv1, [sb1]))
    (hCallEq : envGetList (senv1.map (SymVal.eval (symBases [sbHdr]))) callArgs =
      [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + 14560#64), .int .w64 (BitVec.ofNat 64 512)])
    (hS2 : stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (SymVal.ptr 0 0) else none)
      (((kdecBlk bid).ops.drop 14).take k2)
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)) :: senv1) [sb1] = some (senv2, [sb2]))
    (hDq2 : sb2.dq = .full)
    (hZero : checkZero128Chain 14560 512 ((kdecBlk bid).ops.drop (14 + k2)) zOff = true)
    (hZeroVal : envGet (senv2.map (SymVal.eval (symBases [sbHdr]))) zOff = .v128 0#128)
    (hCont : ∀ hdr' scr0' env', sb2.Matches (.init (ab 0) .full hdr') → scr0'.length = 512 →
      env'.drop (((kdecBlk bid).ops.drop (14 + k2)).length / 2) = senv2.map (SymVal.eval (symBases [sbHdr])) →
      (ptsTo (ab 0) .full hdr' ∗ ptsTo (ab 0 + 14560#64) .full scr0' ∗
       ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full scr0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost nextBlk (envGetList env' nextVars) []) :
    (ptsTo (ab 0) .full hdr ∗ ptsTo (ab 0 + 14560#64) .full scr0 ∗
     ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full dst ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost bid
        (sargs.map (SymVal.eval (symBases [sbHdr]))) [] := by
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  rw [hSplit, hTerm, List.map_append, List.map_cons, List.map_append, ← List.map_reverse]
  have hAlloca : ∀ s sv, (if s == 0 then some (SymVal.ptr 0 0) else none) = some sv →
      SymVal.eval (symBases [sbHdr]) sv = .int .w64 (ab s) := fun s sv h => by
    split at h <;> cases h; rename_i hs; simp at hs; subst hs; simp [SymVal.eval, symBases, hBase]
  refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr])
    (symMap := fun _ => none) (allocaMap := fun s => if s == 0 then some (SymVal.ptr 0 0) else none)
    (symBases_agree [sbHdr]) (fun _ _ h => by cases h) hAlloca hS1 hSbM fun m1 hM1 => ?_)
    (by rw [interpBufMem_singleton_init]; sep_perm)
  refine kdec_use (kdec_step_memcpy_call hCalls (n := 512) hCallEq (by omega) hDst hScr0
    (bv64_add_toNat_le (off := dstOff) (n := 512) hAb hDstOff)
    (bv64_add_toNat_le (off := 14560) (n := 512) hAb (by omega)) ?_)
  have hB1 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hS1 (symBases_agree [sbHdr])
  refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr])
    (symMap := fun _ => none) (allocaMap := fun s => if s == 0 then some (SymVal.ptr 0 0) else none)
    hB1 (fun _ _ h => by cases h) hAlloca hS2 hM1 fun m2 hM2 => ?_)
  rcases kdec_symBuf_elim1 hM2 with ⟨hdr', rfl, _, hMhdr'⟩
  have hB2 : sb2.base = ab 0 := by simpa [symBases, hBase] using MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hS2 hB1 0 sb2 rfl
  rw [hB2, hDq2] at hMhdr' ⊢
  rw [interpBufMem_singleton_init]
  refine kdec_use (arm64WpFuncM_zero128_chain 14560 512 zOff (by omega) hZero hScr0 hZeroVal
    fun env' scr0' hScr0' hDrop => ?_)
  simp only [evalPromotedTerm, arm64WpFuncM, wpFuncM]
  exact kdec_use (hCont hdr' scr0' env' hMhdr' hScr0' hDrop)

/-- Complete Stage 1 (`b0..b8 → b9`): initializes the 34800 B stack, partitions it into the 15
    active + inert regions, and deserializes `s_hat[0..2]` into `30576, 31088, 31600` and
    `s_hat[3]` into `14560..15072`. -/
private theorem kdec_stage1_b0_to_b9
    {sretPtr skPtr ctPtr ro2110Ptr : BitVec 64} {dqSk dqCt : Dfrac}
    {skBs : List (BitVec 8)} {F : SepProp}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hSymRo2110 : envCtx.symAddr 1 = ro2110Ptr)
    (hSkLen : skBs.length = 3168)
    (hCont : ∀ (hdr uBuf scr13 vBuf accBuf s3 p1 p2 p3 p4 p5 p6 : List (BitVec 8)),
      KdecHdrS1 (ab 0) sretPtr skPtr true true hdr →
      uBuf.length = 2048 → scr13.length = 1536 → vBuf.length = 512 →
      accBuf.length = 512 → s3.length = 512 →
      p1.length = 1728 → p2.length = 8224 → p3.length = 9840 →
      p4.length = 1536 → p5.length = 1568 → p6.length = 2176 →
      (ptsTo (ab 0) .full hdr ∗
       ptsTo (ab 0 + 4288#64) .full uBuf ∗
       ptsTo (ab 0 + 14560#64) .full
         (Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt ((skBs.drop 1152).take 384)) 16) ∗
       ptsTo (ab 0 + 15072#64) .full scr13 ∗
       ptsTo (ab 0 + 26448#64) .full vBuf ∗
       ptsTo (ab 0 + 28496#64) .full accBuf ∗
       ptsTo (ab 0 + 30576#64) .full
         (Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt (skBs.take 384)) 16) ∗
       ptsTo (ab 0 + 31088#64) .full
         (Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt ((skBs.drop 384).take 384)) 16) ∗
       ptsTo (ab 0 + 31600#64) .full
         (Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt ((skBs.drop 768).take 384)) 16) ∗
       ptsTo (ab 0 + 32112#64) .full s3 ∗
       KdecPads (ab 0) p1 p2 p3 p4 p5 p6 ∗
       ptsTo skPtr dqSk skBs ∗
       ptsTo ro2110Ptr .discarded cst16_off2110Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 9
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] []) :
    (ptsToUninit (ab 0) 34800 ∗ ptsTo skPtr dqSk skBs ∗
     ptsTo ro2110Ptr .discarded cst16_off2110Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 0
        [ .int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr ] [] := by
  refine kdec_use (kdec_step_b0_to_b2 (F := ptsTo skPtr dqSk skBs ∗ F) hAb hSymRo2110 hCalls.memset_uninit_ok
    fun stack hStLen h128 h264 h2128 h2160 h2192 => ?_)
  rw [kdec_stack_split15 (ab 0) stack hStLen]
  have hTakeL : ∀ off len, off + len ≤ 34800 → ((stack.drop off).take len).length = len :=
    fun off len h => by simp [hStLen]; omega
  set hdr := stack.take 2560; set p1 := (stack.drop 2560).take 1728
  set uBuf := (stack.drop 4288).take 2048; set p2 := (stack.drop 6336).take 8224
  set scr := (stack.drop 14560).take 2048; set p3 := (stack.drop 16608).take 9840
  set vBuf := (stack.drop 26448).take 512; set p4 := (stack.drop 26960).take 1536
  set accBuf := (stack.drop 28496).take 512; set p5 := (stack.drop 29008).take 1568
  set s0 := (stack.drop 30576).take 512; set s1 := (stack.drop 31088).take 512
  set s2 := (stack.drop 31600).take 512; set s3 := (stack.drop 32112).take 512
  set p6 := stack.drop 32624
  have hHdr0 : KdecHdrS1 (ab 0) sretPtr skPtr false false hdr := by
    have hSl : ∀ off w, off + w ≤ 2560 → (hdr.drop off).take w = (stack.drop off).take w := fun off w hw => by
      simp only [hdr, List.drop_take, List.take_take, Nat.min_eq_left (by omega : w ≤ 2560 - off)]
    exact ⟨by simp [hdr, hStLen], by rw [hSl 128 8 (by omega)]; exact h128,
      by rw [hSl 264 8 (by omega)]; exact h264, by rw [hSl 2128 8 (by omega)]; exact h2128,
      by rw [hSl 2160 8 (by omega)]; exact h2160, by rw [hSl 2192 8 (by omega)]; exact h2192,
      (fun h => by cases h), (fun h => by cases h)⟩
  have hScrLen : scr.length = 2048 := hTakeL 14560 2048 (by omega)
  have hScrSplit : ptsTo (ab 0 + 14560#64) .full scr =
      (ptsTo (ab 0 + 14560#64) .full (scr.take 512) ∗ ptsTo (ab 0 + 15072#64) .full (scr.drop 512)) := by
    rw [ptsTo_split_prefix (ab 0 + 14560#64) scr 512 (by omega) (by omega), BitVec.add_assoc]; rfl
  have hSkSplit := MlKemV5SymEngine.ptsTo_split5 (base := skPtr) (dq := dqSk) (bs := skBs)
    (n1 := 384) (n2 := 384) (n3 := 384) (n4 := 384) (by omega) (by omega)
  simp only [show (384 : Nat) + 384 = 768 from rfl, show (768 : Nat) + 384 = 1152 from rfl,
    show (1152 : Nat) + 384 = 1536 from rfl] at hSkSplit
  rw [hScrSplit, hSkSplit]
  set sk0 := skBs.take 384; set sk1 := (skBs.drop 384).take 384
  set sk2 := (skBs.drop 768).take 384; set sk3 := (skBs.drop 1152).take 384
  set scr0 := scr.take 512; set scr13 := scr.drop 512
  have hSk0L : sk0.length = 384 := by simp [sk0, hSkLen]
  have hSk1L : sk1.length = 384 := by simp [sk1, hSkLen]
  have hSk2L : sk2.length = 384 := by simp [sk2, hSkLen]
  have hSk3L : sk3.length = 384 := by simp [sk3, hSkLen]
  have hB24 : ∀ (p : BitVec 64) c, p + BitVec.ofNat 64 (24 * c) + 24#64 = p + BitVec.ofNat 64 (24 * (c + 1)) := fun p c => kdec_bv_add_mul p 24 c
  have hB32 : ∀ c, BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := fun c => kdec_bv_step_mul 32 c
  have hHdrOfSb : ∀ {hasSk : Bool} {sb : SymBuf} {h : List (BitVec 8)},
      sb.Matches (.init (ab 0) .full h) → sb.len = 2560 →
      lookupNat sb.cache8 128 = some sretPtr → lookupNat sb.cache8 264 = some (ab 0 + 30840#64) →
      lookupNat sb.cache8 2128 = some (skPtr + 3104#64) → lookupNat sb.cache8 2160 = some (skPtr + 3136#64) →
      lookupNat sb.cache8 2192 = some skPtr →
      lookupNat sb.cache16 2208 = some 0x0b0a0a09080707060504040302010100#128 →
      (hasSk = true → lookupNat sb.cache8 2176 = some (skPtr + 384#64)) →
      KdecHdrS1 (ab 0) sretPtr skPtr true hasSk h := fun hM hL l1 l2 l3 l4 l5 l6 l7 => by
    rcases symBuf_matches_elim hM with ⟨bs', hEqH, hLen', _⟩; injection hEqH with _ _ hBsEq; subst hBsEq
    exact ⟨by rw [hLen', hL], symBuf_matches_get8 hM l1, symBuf_matches_get8 hM l2,
      symBuf_matches_get8 hM l3, symBuf_matches_get8 hM l4, symBuf_matches_get8 hM l5,
      fun _ => by rw [symBuf_matches_get16 hM l6]; exact ro2110_bytes_eq.symm, fun ht => symBuf_matches_get8 hM (l7 ht)⟩
  let cF : BitVec 128 := 0xfffc0000fffc0000fffc0000fffc0000#128
  let cS : BitVec 128 := 0x0b0a0a09080707060504040302010100#128
  let p145 := ab 0 + 14560#64; let p287 := ab 0 + 28760#64; let p284 := ab 0 + 28496#64; let p348 := ab 0 + 34864#64; let pSk1 := skPtr + 384#64
  let sargs357 : List SymVal := [.val (.int .w64 p287), .val (.int .w64 pSk1), .val (.int .w64 ctPtr), .val (.int .w64 p284), .val (.int .w64 p348)]
  have hScr0L : scr0.length = 512 := by dsimp only [scr0]; simp [hScrLen]
  refine kdec_use (kdec_deser12_block (blkId := 2) (exitId := 3) (dqSk := dqSk)
    (fun off p => [.int .w64 off, .int .w64 p145, .int .w64 p, .int .w64 pSk1, .int .w64 p287, .int .w64 pSk1, .int .w64 ctPtr, .int .w64 p284, .int .w64 p348, .v128 cF, .v128 cS])
    (fun c => [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .val (.int .w64 p145), .ptr 0 0, .val (.int .w64 pSk1), .val (.int .w64 p287), .val (.int .w64 pSk1), .val (.int .w64 ctPtr), .val (.int .w64 p284), .val (.int .w64 p348), .val (.v128 cF), .val (.v128 cS)])
    [.int .w64 pSk1, .int .w64 p287, .int .w64 pSk1, .int .w64 ctPtr, .int .w64 p284, .int .w64 p348, .v128 cS]
    hSk0L hScr0L rfl rfl rfl (fun _ _ _ hB => by simp [SymVal.eval, symBases, hB])
    (fun c hc _ _ => by
      have ⟨h1, h2⟩ := deser12RawVec_of_slices sk0 c (by omega)
      refine ⟨_, _, rfl, rfl, rfl, congrArg Val.v128 h1, congrArg Val.v128 h2, congrArg Val.bool (kdec_eq512_bv c hc), ?_, rfl⟩
      dsimp only [envGetList, List.map, List.append, List.reverse, List.reverseAux]
      simp only [show (0 : Nat) + (24#64).toNat = 24 from rfl, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, SymVal.eval, symBases, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true, hB32, hB24]) ?_)
  set s0Out := Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt sk0) 16
  refine kdec_use (kdec_step_b357_core (bid := 3) (nextBlk := 4) (k2 := 7) (zOff := 6) (dstOff := 30576)
    (callArgs := [6, 4, 8]) (nextVars := [32, 58, 57, 56, 55, 54, 53, 37, 35, 41])
    (sbHdr := kdecHdrS1Sb (ab 0) sretPtr skPtr false false hdr)
    (sargs := .val (.int .w64 pSk1) :: sargs357 ++ [.val (.v128 cS)])
    (scr0 := s0Out) (dst := s0) hAb hCalls (by omega) (Ntt1024Deser12Base.polyPairPrefixBytes_length _ 16) (hTakeL 30576 512 (by omega))
    rfl rfl rfl (kdec_hdrS1_sb_match hHdr0) rfl rfl rfl rfl rfl (by decide) rfl fun hdr1 scr0_1 env3 hMhdr1 hScr0_1 hDrop3 => ?_)
  have hHdr1 := hHdrOfSb (hasSk := false) hMhdr1 rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h)
  rw [show ((kdecBlk 3).ops.drop 21).length / 2 = 32 from rfl] at hDrop3; rw [envGetList_of_drop_eq hDrop3 (by decide)]
  dsimp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval, symBases, List.getElem?_nil]
  refine kdec_use (kdec_deser12_block (blkId := 4) (exitId := 5) (dqSk := dqSk)
    (fun off p => [.int .w64 off, .int .w64 p, .int .w64 p287, .int .w64 pSk1, .int .w64 ctPtr, .int .w64 p284, .int .w64 p348, .v128 cF, .v128 cS, .int .w64 p145])
    (fun c => [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 0 0, .val (.int .w64 p287), .val (.int .w64 pSk1), .val (.int .w64 ctPtr), .val (.int .w64 p284), .val (.int .w64 p348), .val (.v128 cF), .val (.v128 cS), .val (.int .w64 p145)])
    [.int .w64 p287, .int .w64 pSk1, .int .w64 ctPtr, .int .w64 p284, .int .w64 p348]
    hSk1L hScr0_1 rfl rfl rfl (fun _ _ _ hB => by simp [SymVal.eval, symBases, hB])
    (fun c hc _ _ => by
      have ⟨h1, h2⟩ := deser12RawVec_of_slices sk1 c (by omega)
      refine ⟨_, _, rfl, rfl, rfl, congrArg Val.v128 h1, congrArg Val.v128 h2, congrArg Val.bool (kdec_eq512_bv c hc), ?_, rfl⟩
      dsimp only [envGetList, List.map, List.append, List.reverse, List.reverseAux]
      simp only [show (0 : Nat) + (24#64).toNat = 24 from rfl, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, SymVal.eval, symBases, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true, hB32, hB24]) ?_)
  set s1Out := Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt sk1) 16
  refine kdec_use (kdec_step_b357_core (bid := 5) (nextBlk := 6) (k2 := 9) (zOff := 8) (dstOff := 31088)
    (callArgs := [2, 5, 9]) (nextVars := [34, 32, 42, 59, 58, 57, 56, 55, 39, 37])
    (sbHdr := kdecHdrS1Sb (ab 0) sretPtr skPtr true true hdr1) (sargs := sargs357)
    (scr0 := s1Out) (dst := s1) hAb hCalls (by omega) (Ntt1024Deser12Base.polyPairPrefixBytes_length _ 16) (hTakeL 31088 512 (by omega))
    rfl rfl rfl (kdec_hdrS1_sb_match hHdr1) rfl rfl rfl rfl rfl (by decide) rfl fun hdr1' scr0_2 env5 hMhdr1' hScr0_2 hDrop5 => ?_)
  have hHdr1Eq : hdr1' = hdr1 := symBuf_matches_constBytes_eq hMhdr1' rfl; subst hdr1'
  rw [show ((kdecBlk 5).ops.drop 23).length / 2 = 32 from rfl] at hDrop5; rw [envGetList_of_drop_eq hDrop5 (by decide)]
  simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, SymVal.eval, symBases, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true, pSk1,
    show skPtr + 384#64 + 384#64 = skPtr + 768#64 by bv_solve]
  refine kdec_use (kdec_deser12_block (blkId := 6) (exitId := 7) (dqSk := dqSk)
    (fun off p => [.int .w64 off, .int .w64 p, .int .w64 p145, .int .w64 p287, .int .w64 pSk1, .int .w64 ctPtr, .int .w64 p284, .int .w64 p348, .v128 cF, .v128 cS])
    (fun c => [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 0 0, .val (.int .w64 p145), .val (.int .w64 p287), .val (.int .w64 pSk1), .val (.int .w64 ctPtr), .val (.int .w64 p284), .val (.int .w64 p348), .val (.v128 cF), .val (.v128 cS)])
    [.int .w64 p287, .int .w64 pSk1, .int .w64 ctPtr, .int .w64 p284, .int .w64 p348]
    hSk2L hScr0_2 rfl rfl rfl (fun _ _ _ hB => by simp [SymVal.eval, symBases, hB])
    (fun c hc _ _ => by
      have ⟨h1, h2⟩ := deser12RawVec_of_slices sk2 c (by omega)
      refine ⟨_, _, rfl, rfl, rfl, congrArg Val.v128 h1, congrArg Val.v128 h2, congrArg Val.bool (kdec_eq512_bv c hc), ?_, rfl⟩
      dsimp only [envGetList, List.map, List.append, List.reverse, List.reverseAux]
      simp only [show (0 : Nat) + (24#64).toNat = 24 from rfl, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, SymVal.eval, symBases, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true, hB32, hB24]) ?_)
  set s2Out := Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt sk2) 16
  refine kdec_use (kdec_step_b357_core (bid := 7) (nextBlk := 8) (k2 := 11) (zOff := 9) (dstOff := 31600)
    (callArgs := [2, 5, 9]) (nextVars := [35, 33, 43, 60, 58, 57, 56, 40, 38])
    (sbHdr := kdecHdrS1Sb (ab 0) sretPtr skPtr true false hdr1) (sargs := sargs357)
    (scr0 := s2Out) (dst := s2) hAb hCalls (by omega) (Ntt1024Deser12Base.polyPairPrefixBytes_length _ 16) (hTakeL 31600 512 (by omega))
    rfl rfl rfl (kdec_hdrS1_sb_match hHdr1) rfl rfl rfl rfl rfl (by decide) rfl fun hdr2 scr0_3 env7 hMhdr2 hScr0_3 hDrop7 => ?_)
  have hHdr2 := hHdrOfSb (hasSk := true) hMhdr2 rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  rw [show ((kdecBlk 7).ops.drop 25).length / 2 = 32 from rfl] at hDrop7; rw [envGetList_of_drop_eq hDrop7 (by decide)]
  simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, SymVal.eval, symBases, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true, pSk1,
    show skPtr + 384#64 + 768#64 = skPtr + 1152#64 by bv_solve]
  refine kdec_use (kdec_deser12_block (blkId := 8) (exitId := 9) (dqSk := dqSk)
    (fun off p => [.int .w64 off, .int .w64 p, .int .w64 p145, .int .w64 p287, .int .w64 ctPtr, .int .w64 p284, .int .w64 p348, .v128 cF, .v128 cS])
    (fun c => [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 0 0, .val (.int .w64 p145), .val (.int .w64 p287), .val (.int .w64 ctPtr), .val (.int .w64 p284), .val (.int .w64 p348), .val (.v128 cF), .val (.v128 cS)])
    [.int .w64 p287, .int .w64 ctPtr, .int .w64 p284, .int .w64 p348]
    hSk3L hScr0_3 rfl rfl rfl (fun _ _ _ hB => by simp [SymVal.eval, symBases, hB])
    (fun c hc _ _ => by
      have ⟨h1, h2⟩ := deser12RawVec_of_slices sk3 c (by omega)
      refine ⟨_, _, rfl, rfl, rfl, congrArg Val.v128 h1, congrArg Val.v128 h2, congrArg Val.bool (kdec_eq512_bv c hc), ?_, rfl⟩
      dsimp only [envGetList, List.map, List.append, List.reverse, List.reverseAux]
      simp only [show (0 : Nat) + (24#64).toNat = 24 from rfl, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, SymVal.eval, symBases, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true, hB32, hB24]) ?_)
  exact kdec_use (hCont hdr2 uBuf scr13 vBuf accBuf s3 p1 p2 p3 p4 p5 p6 hHdr2
    (hTakeL 4288 2048 (by omega)) (by simp [scr13, hScrLen]) (hTakeL 26448 512 (by omega))
    (hTakeL 28496 512 (by omega)) (hTakeL 32112 512 (by omega)) (hTakeL 2560 1728 (by omega))
    (hTakeL 6336 8224 (by omega)) (hTakeL 16608 9840 (by omega)) (hTakeL 26960 1536 (by omega))
    (hTakeL 29008 1568 (by omega)) (by simp [p6, hStLen]))
    (by rw [hSkSplit]; sep_perm)

/-! ## Section 3: Stage 2 (`b9..b32 → b33`: `deser11(u)` + `FwdNTT(u)` into `scr`) -/

private theorem kdec_step_memset_full_call
    {dqCt : Dfrac} {argVars : List VarId} {rest : List PromotedOp}
    {env : List Val} {rs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {dstPtr : BitVec 64} {cVal : Val} {n : Nat} {dstBs : List (BitVec 8)} {F : SepProp}
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hArgs : envGetList env argVars = [.int .w64 dstPtr, cVal, .int .w64 (BitVec.ofNat 64 n)])
    (hN : n < 2 ^ 64)
    (hDstLen : dstBs.length = n) (hDstBnd : dstPtr.toNat + n ≤ 2 ^ 64)
    (hCont : (ptsTo dstPtr .full (List.replicate n (cVal.as64.truncate 8)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.int .w64 dstPtr :: env) rs k)) :
    (ptsTo dstPtr .full dstBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 0 1 argVars) :: rest) env rs k) := by
  refine funcm_step_call_val (A := arm64V4Arch) hArgs ?_
  refine arm64WpFuncM_call _ (hCalls.memset_full_ok dstBs) (F := F) (by
    simp only [kyberDecMemsetFullV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
    refine AtomSep.sepConj_mono ?_ (Entails.refl _)
    exact AtomSep.pure_sepConj_intro_left ⟨hDstLen, hDstBnd⟩ (Entails.refl _))
    fun rets => ?_
  simp only [kyberDecMemsetFullV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.as64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  rw [show (F ∗ ptsTo dstPtr .full (List.replicate n (cVal.as64.truncate 8)) ∗ ⌜rets = [Val.int .w64 dstPtr]⌝) =
      (⌜rets = [Val.int .w64 dstPtr]⌝ ∗ (ptsTo dstPtr .full (List.replicate n (cVal.as64.truncate 8)) ∗ F)) by sep_perm]
  refine AtomSep.pure_sepConj_elim_left fun hRets => ?_
  subst hRets
  exact hCont

private theorem kdec_step_deserialize_call
    {d symId : Nat} {dqCt : Dfrac} {argVars : List VarId} {rest : List PromotedOp}
    {env : List Val} {rs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {inPtr outPtr : BitVec 64} {inBs oldOut : List (BitVec 8)} {F : SepProp}
    (hSpec : envCtx.calls symId 2
      { cc := 2
        pre := fun args =>
          let iP := (args.getD 0 (.int .w64 0#64)).as64
          let inLen := (args.getD 1 (.int .w64 0#64)).as64
          let oP := (args.getD 2 (.int .w64 0#64)).as64
          ⌜inLen = BitVec.ofNat 64 (2 * d) ∧ inBs.length = 2 * d ∧ oldOut.length = 32 ∧
            iP.toNat + 2 * d ≤ 2 ^ 64 ∧ oP.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo iP dqCt inBs ∗ ptsTo oP .full oldOut
        post := fun args rets =>
          let iP := (args.getD 0 (.int .w64 0#64)).as64
          let oP := (args.getD 2 (.int .w64 0#64)).as64
          ptsTo iP dqCt inBs ∗ ptsTo oP .full (deserializeChunk16Bytes d inBs) ∗ ⌜rets = []⌝ })
    (hArgs : envGetList env argVars = [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 (2 * d)), .int .w64 outPtr])
    (hInLen : inBs.length = 2 * d) (hOutLen : oldOut.length = 32)
    (hInBnd : inPtr.toNat + 2 * d ≤ 2 ^ 64) (hOutBnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (hCont : (ptsTo inPtr dqCt inBs ∗ ptsTo outPtr .full (deserializeChunk16Bytes d inBs) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env rs k)) :
    (ptsTo inPtr dqCt inBs ∗ ptsTo outPtr .full oldOut ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call symId 2 argVars) :: rest) env rs k) := by
  refine funcm_step_call_val (A := arm64V4Arch) hArgs ?_
  refine arm64WpFuncM_call _ hSpec (F := F) (by
    dsimp only
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [show (ptsTo inPtr dqCt inBs ∗ ptsTo outPtr .full oldOut ∗ F) =
        ((ptsTo inPtr dqCt inBs ∗ ptsTo outPtr .full oldOut) ∗ F) by sep_perm]
    refine AtomSep.sepConj_mono ?_ (Entails.refl _)
    exact AtomSep.pure_sepConj_intro_left ⟨trivial, hInLen, hOutLen, hInBnd, hOutBnd⟩ (Entails.refl _)) fun rets => ?_
  dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
  rw [show (F ∗ ptsTo inPtr dqCt inBs ∗ ptsTo outPtr .full (deserializeChunk16Bytes d inBs) ∗ ⌜rets = []⌝) =
      (⌜rets = []⌝ ∗ (ptsTo inPtr dqCt inBs ∗ ptsTo outPtr .full (deserializeChunk16Bytes d inBs) ∗ F)) by sep_perm]
  exact AtomSep.pure_sepConj_elim_left fun hRets => by subst hRets; exact hCont

/-- Single `.load w addrVar` step for `arm64WpFuncM` from `ptsTo addr dq bs`. -/
private theorem kdec_step_load_one
    {w : MemW} {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {rest : List PromotedOp} {env : List Val}
    {k : List Val → RegEnv → FuncM StepOutcome} {F : SepProp}
    (hAddr : envGet env addrVar = .int .w64 addr)
    (hLen : bs.length = w.bytes)
    (hCont : (ptsTo addr dq bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (Val.decodeLE w bs :: env) [] k)) :
    (ptsTo addr dq bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.load w addrVar) :: rest) env [] k) := by
  have hBind : evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.load w addrVar) :: rest) env [] k =
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [.orig (.load w addrVar)] env [] (fun e r => .ret (e, r))).bind
        (fun p => evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k) :=
    evalPromotedOps_append_bind envCtx.symAddr ab cfg.tlsBase [.load w addrVar] rest env [] k
  rw [hBind]
  unfold arm64WpFuncM
  rw [wpFuncM_bind arm64V4Arch envCtx cfg]
  have hBuf : BufFuncMReaches [.init addr dq bs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [.orig (.load w addrVar)] env [] (fun e r => .ret (e, r)))
      (fun p m' => m' = [.init addr dq bs] ∧ p.2 = [] ∧ p.1 = Val.decodeLE w bs :: env) arm64BufRawSem := by
    have hWLe : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
    have hRd : (BufCell.init addr dq bs).read addr w = some (Val.decodeLE w bs) := by
      simp only [BufCell.read, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add,
        hLen, hWLe, Nat.le_refl, and_self, ↓reduceIte, List.drop_zero,
        List.take_of_length_le (Nat.le_of_eq hLen)]
    exact buf_step_load_at 0 (by rw [hAddr] : (envGet env addrVar).as64 = addr) rfl hRd (.ret ⟨rfl, rfl, rfl⟩)
  have hWp := wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) (F := F)
    (post := fun p => wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k))
    (tailPost := Qtail) hBuf
    (fun p m' ⟨hM', hR', hE'⟩ => by
      subst hM'; rw [hE', hR', interpBufMem_singleton_init]; exact hCont)
  rw [interpBufMem_singleton_init] at hWp
  exact hWp

private theorem kdec_step_load_slice
    {w : MemW} {addrVar : VarId} {base : BitVec 64} {off : Nat} {dq : Dfrac}
    {bs : List (BitVec 8)} {rest : List PromotedOp} {env : List Val}
    {k : List Val → RegEnv → FuncM StepOutcome} {F : SepProp}
    (hEnd : off + w.bytes ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hAddr : envGet env addrVar = .int .w64 (base + BitVec.ofNat 64 off))
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
          (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) [] k)) :
    (ptsTo base dq bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (PromotedOp.orig (.load w addrVar) :: rest) env [] k) := by
  have hSp := ptsTo_split3_slice (base := base) (dq := dq) (bs := bs) off w.bytes hEnd hBnd
  refine kdec_use (kdec_step_load_one (w := w) (addr := base + BitVec.ofNat 64 off) (dq := dq)
      (bs := (bs.drop off).take w.bytes) hAddr
      (by simp only [List.length_take, List.length_drop]; omega) ?_)
    (by rw [hSp]; sep_perm)
  exact kdec_use hCont (by rw [hSp]; sep_perm)

private theorem kdec_step_load_pair128_alloca
    {rest : List PromotedOp} {env : List Val}
    {k : List Val → RegEnv → FuncM StepOutcome} {bs32 : List (BitVec 8)} {F : SepProp}
    (off : Nat) (hLen : bs32.length = 32)
    (hCont : (ptsTo (ab 0 + BitVec.ofNat 64 off) .full bs32 ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
          (.v128 (Arm64.word128OfBytesLE (bs32.drop 16) 0) ::
           .int .w64 (ab 0 + BitVec.ofNat 64 (off + 16)) ::
           .v128 (Arm64.word128OfBytesLE (bs32.take 16) 0) ::
           .int .w64 (ab 0 + BitVec.ofNat 64 off) :: env) [] k)) :
    (ptsTo (ab 0 + BitVec.ofNat 64 off) .full bs32 ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          (.orig (.pure (.allocaAddr 0 (.ofNat off)) []) :: .orig (.load .w128 0) ::
           .orig (.pure (.allocaAddr 0 (.ofNat (off + 16))) []) :: .orig (.load .w128 0) :: rest)
          env [] k) := by
  have hOfInt (n : Nat) : BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n :=
    BitVec.ofInt_natCast 64 n
  rw [evalPromotedOps]; simp only [evalCorePureOp, hOfInt]
  refine kdec_step_load_slice (w := .w128) (addrVar := 0) (base := ab 0 + BitVec.ofNat 64 off) (off := 0) (dq := .full) (bs := bs32)
    (by simp [MemW.bytes, hLen]) (by omega) ?_ ?_
  · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, BitVec.add_zero]
  rw [evalPromotedOps]; simp only [evalCorePureOp, hOfInt, List.drop_zero, Val.decodeLE]
  refine kdec_step_load_slice (w := .w128) (base := ab 0 + BitVec.ofNat 64 off) (off := 16) (dq := .full) (bs := bs32)
    (by simp [MemW.bytes, hLen]) (by omega)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
  simpa only [Val.decodeLE, List.take_of_length_le (show (bs32.drop 16).length ≤ 16 by simp [hLen])] using hCont

private theorem kdec_step_store32_condBr_tail
    {tb eb : BlockId} {tVars eVars : List VarId} {env : List Val} {rs : RegEnv}
    {dstPtr : BitVec 64} {old32 : List (BitVec 8)} {v0 v1 : BitVec 128}
    {cond : Bool} {addrIdx condIdx : Nat} {F : SepProp}
    (hOldLen : old32.length = 32)
    (hAddr0 : envGet env addrIdx = .int .w64 dstPtr)
    (hV0 : envGet env 1 = .v128 v0) (hV1 : envGet env 0 = .v128 v1)
    (hCond : envGet env condIdx = .bool cond)
    (hCont : ∀ env' : List Val,
      env' = .bool (!cond) :: .int .w64 (dstPtr + 16#64) :: .int .w64 16#64 :: env →
      (ptsTo dstPtr .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) ∗ F) ⊢
        Q (if !cond then .jump tb (tVars.map (envGet env')) rs else .jump eb (eVars.map (envGet env')) rs)) :
    (ptsTo dstPtr .full old32 ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          ([.store .w128 addrIdx 1, .pure (.const .w64 16#64) [],
            .pure (.bin .add .w64) [addrIdx + 1, 0], .store .w128 0 2,
            .pure .boolNot [condIdx + 2]].map .orig)
          env rs (fun env' rs' => evalPromotedTerm (.condBr 0 tb tVars eb eVars) env' rs')) := by
  unfold arm64WpFuncM
  have hBuf := bufFuncMReaches_store32_condBr_tail (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
    (tb := tb) (eb := eb) (tVars := tVars) (eVars := eVars) (mPre := []) (rs := rs)
    (Q := fun out m' => ∃ env', env' = .bool (!cond) :: .int .w64 (dstPtr + 16#64) :: .int .w64 16#64 :: env ∧
      out = (if !cond then .jump tb (tVars.map (envGet env')) rs else .jump eb (eVars.map (envGet env')) rs) ∧
      m' = [.init dstPtr .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1)])
    hOldLen hAddr0 hV0 hV1 hCond fun env' hE' => ⟨env', hE', rfl, rfl⟩
  have hWp := wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) (F := F)
    (post := Q) (tailPost := Qtail) hBuf fun out m' ⟨env', hE', hOut, hM'⟩ => by
      subst hM'; rw [hOut, interpBufMem_singleton_init]; exact hCont env' hE'
  rw [List.nil_append, interpBufMem_singleton_init] at hWp
  exact hWp

/-- Fast generic lane-16 extraction from `word128OfBytesLE bs 0`. -/
private theorem kdec_lane16_word128OfBytesLE (bs : List (BitVec 8)) (j : Fin 8) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (Arm64.word128OfBytesLE bs 0) j =
      Arm64.word16OfBytesLE bs (2 * j.val) := by
  have h32 : ∀ off k r, k < 2 → r < 16 →
      (Arm64.word32OfBytesLE bs off).getLsbD (16 * k + r) = (Arm64.word16OfBytesLE bs (off + 2 * k)).getLsbD r := fun off k r hk hr => by
    simp only [Arm64.word32OfBytesLE, Arm64.word16OfBytesLE, BitVec.getLsbD_append]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> by_cases h8 : r < 8 <;>
      simp [h8, show ¬r < 8 → r - 8 < 8 by omega, show ¬(16 + r < 8) by omega,
        show ¬(16 + r - 8 < 8) by omega, show r < 8 → 16 + r - 8 - 8 < 8 by omega,
        show ¬r < 8 → ¬(16 + r - 8 - 8 < 8) by omega, show ¬r < 8 → 16 + r - 8 - 8 - 8 = r - 8 by omega,
        show off + 2 + 1 = off + 3 by omega]
    · congr 1; omega
  have h64 : ∀ off k r, k < 4 → r < 16 →
      (Arm64.word64OfBytesLE bs off).getLsbD (16 * k + r) = (Arm64.word16OfBytesLE bs (off + 2 * k)).getLsbD r := fun off k r hk hr => by
    simp only [Arm64.word64OfBytesLE, BitVec.getLsbD_append]
    by_cases h2 : k < 2
    · simp only [show 16 * k + r < 32 by omega, ↓reduceIte]; exact h32 off k r h2 hr
    · simp only [show ¬(16 * k + r < 32) by omega, ↓reduceIte, show 16 * k + r - 32 = 16 * (k - 2) + r by omega]
      rw [h32 (off + 4) (k - 2) r (by omega) hr, show off + 4 + 2 * (k - 2) = off + 2 * k by omega]
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane16, Arm64.word128OfBytesLE,
    BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, BitVec.getLsbD_append]
  by_cases h4 : j.val < 4
  · simp only [show 16 * j.val + r < 64 by omega, ↓reduceIte]; simpa only [Nat.zero_add] using h64 0 j.val r h4 hr
  · simp only [show ¬(16 * j.val + r < 64) by omega, ↓reduceIte, show 16 * j.val + r - 64 = 16 * (j.val - 4) + r by omega]
    rw [h64 8 (j.val - 4) r (by omega) hr, show 8 + 2 * (j.val - 4) = 2 * j.val by omega]

/-- Fast generic equivalence between 16 pair-prefix chunks and `poly32Bytes (PolyVec128 p)`. -/
private theorem kdec_polyPairPrefixBytes_16_eq_poly32Bytes (p : Poly16) :
    Ntt1024Deser12Base.polyPairPrefixBytes
      (fun c => (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨(2 * c) % 32, Nat.mod_lt _ (by omega)⟩,
                 HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by omega)⟩)) 16 =
    Ntt1024FwdBase.poly32Bytes (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p) := by
  let pairs : Nat → BitVec 128 × BitVec 128 := fun c =>
    (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨(2 * c) % 32, Nat.mod_lt _ (by omega)⟩,
     HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by omega)⟩)
  have h16 : (Ntt1024Deser12Base.polyPairPrefixBytes pairs 16).length = 512 := by simp
  rw [← Ntt1024FwdBase.poly32Bytes_polyVec128_bytesToPoly16 h16,
      Ntt1024Deser12Base.bytesToPoly16_polyPairPrefixBytes pairs]
  have hFn : HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
      (HookDischarge.CryptoMlKem.Poly.Lane16.vec128ToPoly16 fun v =>
        if v.val % 2 = 0 then (pairs (v.val / 2)).1 else (pairs (v.val / 2)).2) =
      HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p := by
    funext v
    rw [HookDischarge.CryptoMlKem.Poly.Lane16.polyVec128_vec128ToPoly16]
    by_cases hEv : v.val % 2 = 0
    · simp only [hEv, ↓reduceIte, pairs]
      exact congrArg (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p) (Fin.ext (by dsimp only; omega))
    · simp only [hEv, ↓reduceIte, pairs]
      exact congrArg (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p) (Fin.ext (by dsimp only; omega))
  rw [hFn]

private abbrev PV := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
private abbrev D16 := HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16
private abbrev Z := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt
private abbrev MM := HookDischarge.CryptoMlKem.Poly.Ntt.simdMontMul8h
private abbrev SMUL := HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
private abbrev SQDM := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
private abbrev SSHR := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
private abbrev SADD := HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
private abbrev SSUB := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h

private theorem poly32Bytes_slice16 (f : Fin 32 → BitVec 128) (i : Fin 32) :
    ((Ntt1024FwdBase.poly32Bytes f).drop (16 * i.val)).take 16 = Arm64.leBytes128 (f i) := by
  have hLen512 : (Ntt1024FwdBase.poly32Bytes f).length = 512 := Ntt1024FwdBase.poly32Bytes_length f
  have hLen16 : (Arm64.leBytes128 (f i)).length = 16 := AtomSep.Pure.leBytes128_length _
  apply List.ext_getElem
  · simp [hLen512, hLen16]; omega
  · intro j h1 h2
    have hj : j < 16 := by omega
    have hG := Ntt1024FwdBase.getD_poly32Bytes f (by omega : 16 * i.val + j < 512)
    rw [show (16 * i.val + j) % 16 = j by omega,
      show (⟨(16 * i.val + j) / 16, by omega⟩ : Fin 32) = i from Fin.ext (by dsimp only; omega)] at hG
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 16 * i.val + j < (Ntt1024FwdBase.poly32Bytes f).length),
      List.getElem?_eq_getElem (by omega : j < (Arm64.leBytes128 (f i)).length),
      Option.getD_some] at hG
    simp only [List.getElem_take, List.getElem_drop]; exact hG

private theorem kdec_poly32_drop_pair (f : Fin 32 → BitVec 128) (c : Nat) (hc : c < 16) :
    (Ntt1024FwdBase.poly32Bytes f).drop (32 * c) =
      (Arm64.leBytes128 (f ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (f ⟨2 * c + 1, by omega⟩)) ++
      (Ntt1024FwdBase.poly32Bytes f).drop (32 * (c + 1)) := by
  have hS1 : (Ntt1024FwdBase.poly32Bytes f).drop (32 * c) =
      ((Ntt1024FwdBase.poly32Bytes f).drop (32 * c)).take 16 ++
      (Ntt1024FwdBase.poly32Bytes f).drop (32 * c + 16) := by
    conv_lhs => rw [← List.take_append_drop 16 ((Ntt1024FwdBase.poly32Bytes f).drop (32 * c))]
    rw [List.drop_drop]
  have hS2 : (Ntt1024FwdBase.poly32Bytes f).drop (32 * c + 16) =
      ((Ntt1024FwdBase.poly32Bytes f).drop (32 * c + 16)).take 16 ++
      (Ntt1024FwdBase.poly32Bytes f).drop (32 * (c + 1)) := by
    conv_lhs => rw [← List.take_append_drop 16 ((Ntt1024FwdBase.poly32Bytes f).drop (32 * c + 16))]
    rw [List.drop_drop, show 32 * c + 16 + 16 = 32 * (c + 1) by omega]
  rw [hS1, hS2,
    show ((Ntt1024FwdBase.poly32Bytes f).drop (32 * c)).take 16 = Arm64.leBytes128 (f ⟨2 * c, by omega⟩) by
      simpa only [show 16 * (2 * c) = 32 * c by omega] using poly32Bytes_slice16 f ⟨2 * c, by omega⟩,
    show ((Ntt1024FwdBase.poly32Bytes f).drop (32 * c + 16)).take 16 = Arm64.leBytes128 (f ⟨2 * c + 1, by omega⟩) by
      simpa only [show 16 * (2 * c + 1) = 32 * c + 16 by omega] using poly32Bytes_slice16 f ⟨2 * c + 1, by omega⟩,
    List.append_assoc]

private theorem kdec_poly32_slice32 (f : Fin 32 → BitVec 128) (c : Nat) (hc : c < 16) :
    ((Ntt1024FwdBase.poly32Bytes f).drop (32 * c)).take 32 =
      Arm64.leBytes128 (f ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (f ⟨2 * c + 1, by omega⟩) := by
  rw [kdec_poly32_drop_pair f c hc, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes128_length]),
    List.take_of_length_le (by simp [AtomSep.Pure.leBytes128_length])]

private theorem kdec_poly16_write_loop_st {σ : Type}
    {blkId exitBlk : BlockId} {polyPtr : BitVec 64}
    {oldBs : List (BitVec 8)} {sOut : Poly16} {G : σ → SepProp}
    {mkArgs : Nat → σ → List Val} {exitArgs : σ → List Val} {s0 : σ}
    (hOld : oldBs.length = 512)
    (hStep : ∀ (c : Nat) (hc : c < 16) (s : σ) (F' : SepProp),
      (∀ s', c + 1 < 16 →
        (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full
            (Arm64.leBytes128 (PV sOut ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sOut ⟨2 * c + 1, by omega⟩)) ∗ G s' ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs (c + 1) s') []) →
      (∀ s', c + 1 = 16 →
        (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full
            (Arm64.leBytes128 (PV sOut ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sOut ⟨2 * c + 1, by omega⟩)) ∗ G s' ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk (exitArgs s') []) →
      (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full ((oldBs.drop (32 * c)).take 32) ∗ G s ∗ F') ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs c s) [])
    (hCont : ∀ sFin, (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV sOut)) ∗ G sFin) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk (exitArgs sFin) []) :
    (ptsTo polyPtr .full oldBs ∗ G s0) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs 0 s0) [] :=
  kdec_pairs16_write_loop_st (pairs := fun c => (PV sOut ⟨(2 * c) % 32, Nat.mod_lt _ (by omega)⟩, PV sOut ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by omega)⟩))
    hOld (fun c hc s F' hN hE => by
      simp only [Nat.mod_eq_of_lt (by omega : 2 * c < 32), Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 32)] at hN hE
      exact hStep c hc s F' hN hE)
    (fun sFin => by rw [kdec_polyPairPrefixBytes_16_eq_poly32Bytes sOut]; exact hCont sFin)

private theorem kdec_poly16_write_loop
    {blkId exitBlk : BlockId} {polyPtr : BitVec 64}
    {oldBs : List (BitVec 8)} {sOut : Poly16} {G : SepProp}
    {mkArgs : Nat → List Val} {exitArgs : List Val}
    (hOld : oldBs.length = 512)
    (hStep : ∀ (c : Nat) (hc : c < 16) (F' : SepProp),
      (c + 1 < 16 →
        (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full
            (Arm64.leBytes128 (PV sOut ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sOut ⟨2 * c + 1, by omega⟩)) ∗ G ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs (c + 1)) []) →
      (c + 1 = 16 →
        (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full
            (Arm64.leBytes128 (PV sOut ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sOut ⟨2 * c + 1, by omega⟩)) ∗ G ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk exitArgs []) →
      (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full ((oldBs.drop (32 * c)).take 32) ∗ G ∗ F') ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs c) [])
    (hCont : (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV sOut)) ∗ G) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk exitArgs []) :
    (ptsTo polyPtr .full oldBs ∗ G) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs 0) [] :=
  kdec_poly16_write_loop_st (σ := Unit) (G := fun _ => G) (mkArgs := fun c _ => mkArgs c)
    (exitArgs := fun _ => exitArgs) (s0 := ()) hOld (fun c hc _ F' hN hE => hStep c hc F' (hN ()) (hE ())) (fun _ => hCont)

private theorem kdec_poly16_inplace_loop
    {blkId exitBlk : BlockId} {polyPtr : BitVec 64}
    {sIn sOut : Poly16} {G : SepProp}
    {mkArgs : Nat → List Val} {exitArgs : List Val}
    (hStep : ∀ (c : Nat) (hc : c < 16) (F' : SepProp),
      (c + 1 < 16 →
        (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full
            (Arm64.leBytes128 (PV sOut ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sOut ⟨2 * c + 1, by omega⟩)) ∗ G ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs (c + 1)) []) →
      (c + 1 = 16 →
        (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full
            (Arm64.leBytes128 (PV sOut ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sOut ⟨2 * c + 1, by omega⟩)) ∗ G ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk exitArgs []) →
      (ptsTo (polyPtr + BitVec.ofNat 64 (32 * c)) .full
          (Arm64.leBytes128 (PV sIn ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sIn ⟨2 * c + 1, by omega⟩)) ∗ G ∗ F') ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs c) [])
    (hCont : (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV sOut)) ∗ G) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitBlk exitArgs []) :
    (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV sIn)) ∗ G) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost blkId (mkArgs 0) [] :=
  kdec_poly16_write_loop (Ntt1024FwdBase.poly32Bytes_length _) (fun c hc F' hN hE => by
    rw [kdec_poly32_slice32 (PV sIn) c hc]; exact hStep c hc F' hN hE) hCont

/-- Pure decompress-`d` vector bridge (`d = 11` in `b12`, `d = 5` in `b34`):
    connects `xtn + shrn + umlal + ushr d + trn1` on `deserializeChunk16Bytes d` to
    `PolyVec128 ((decodeAndDecompress d ctSlice).map (BitVec.ofNat 16))`. -/
private theorem kdec_decompress_vec_eq
    (d : Nat) (hd : d = 11 ∨ d = 5) (ctSlice : List (BitVec 8))
    (c half : Nat) (hc : c < 16) (hhalf : half < 2)
    (hSliceLen : 2 * d * 16 ≤ ctSlice.length)
    (v8 : BitVec 128) (hv8 : v8.truncate 64 = (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16).truncate 64) :
    let sIn := (ctSlice.drop (2 * d * c)).take (2 * d)
    let out32 := deserializeChunk16Bytes d sIn
    let vIn := Arm64.word128OfBytesLE (if half = 0 then out32.take 16 else out32.drop 16) 0
    let rnd := Ntt768SimdBase.dup4x32 (BitVec.ofNat 32 (2 ^ (d - 1)))
    HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h
      (Ntt768SimdBase.simdUshr4s
        (Ntt768SimdBase.simdUmlal4s rnd (SimdEval.simdXtn4h vIn) v8) d)
      (Ntt768SimdBase.simdUshr4s
        (Ntt768SimdBase.simdUmlal4s rnd (SimdEval.simdShrn4h16 vIn) v8) d) =
    HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
      ((decodeAndDecompress d ctSlice).map (BitVec.ofNat 16)) ⟨2 * c + half, by omega⟩ := by
  intro sIn out32 vIn rnd
  have hv8Lane : ∀ i : Fin 4, HookDischarge.CryptoMlKem.Poly.Lane16.lane16 v8 ⟨i.val, by omega⟩ = 3329#16 := fun i => by
    rw [show HookDischarge.CryptoMlKem.Poly.Lane16.lane16 v8 ⟨i.val, by omega⟩ = (v8.truncate 64 >>> (16 * i.val)).truncate 16 by
      fin_cases i <;> simp [HookDischarge.CryptoMlKem.Poly.Lane16.lane16] <;> bv_solve, hv8]; fin_cases i <;> decide
  have hOutByte : ∀ m < 16, out32.getD (2 * m) 0#8 = (PortableDeserializeBase.decodeCoeff16 d sIn m).truncate 8 ∧
      out32.getD (2 * m + 1) 0#8 = ((PortableDeserializeBase.decodeCoeff16 d sIn m) >>> 8).truncate 8 := fun m hm => by
    let f : Nat → List (BitVec 8) := fun i => [(PortableDeserializeBase.decodeCoeff16 d sIn i).truncate 8, ((PortableDeserializeBase.decodeCoeff16 d sIn i) >>> 8).truncate 8]
    have hPreLen : ∀ k : Nat, ((List.range k).flatMap f).length = 2 * k := fun k => by
      induction k with | zero => rfl | succ k' ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]; simp [f]; omega
    have hOutF : out32 = (List.range m).flatMap f ++ (f m ++ ((List.range (15 - m)).map (· + (m + 1))).flatMap f) := by
      have hR : List.range 16 = List.range m ++ [m] ++ (List.range (15 - m)).map (· + (m + 1)) := by
        conv_lhs => rw [show (16 : Nat) = m + 1 + (15 - m) by omega, List.range_add, List.range_succ]
        simp [List.append_assoc, Nat.add_comm]
      rw [show out32 = (List.range 16).flatMap f from rfl, hR, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    have hL := hPreLen m; rw [hOutF]
    exact ⟨by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl,
      by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL, show 2 * m + 1 - 2 * m = 1 by omega]; rfl⟩
  have hInLane : ∀ j : Fin 8, HookDischarge.CryptoMlKem.Poly.Lane16.lane16 vIn j = PortableDeserializeBase.decodeCoeff16 d sIn (8 * half + j.val) := fun j => by
    rw [kdec_lane16_word128OfBytesLE _ j]; dsimp only [Arm64.word16OfBytesLE]
    have hGet : ∀ k < 16, (if half = 0 then out32.take 16 else out32.drop 16).getD k 0#8 = out32.getD (16 * half + k) 0#8 :=
      fun k hk => by rcases (by omega : half = 0 ∨ half = 1) with rfl | rfl <;> simp [List.getD_eq_getElem?_getD, hk, List.getElem?_drop]
    have hM := hOutByte (8 * half + j.val) (by omega)
    rw [hGet (2 * j.val) (by omega), hGet (2 * j.val + 1) (by omega),
      show 16 * half + 2 * j.val = 2 * (8 * half + j.val) by omega,
      show 16 * half + (2 * j.val + 1) = 2 * (8 * half + j.val) + 1 by omega, hM.1, hM.2]
    exact (show ∀ x : BitVec 16, ((x >>> 8).truncate 8) ++ (x.truncate 8) = x from fun x => by bv_solve) _
  apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16; intro j
  have hLane32Low : ∀ (x : BitVec 128) (k : Fin 8), k.val % 2 = 0 →
      (HookDischarge.CryptoMlKem.Poly.Lane16.lane32 x ⟨k.val / 2, by omega⟩).truncate 16 = HookDischarge.CryptoMlKem.Poly.Lane16.lane16 x k := fun x k hE => by
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane16, HookDischarge.CryptoMlKem.Poly.Lane16.lane32, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, show r < 32 by omega, show 32 * (k.val / 2) + r = 16 * k.val + r by omega]
  have hLane32High : ∀ (x : BitVec 128) (k : Fin 8), k.val % 2 = 1 →
      ((HookDischarge.CryptoMlKem.Poly.Lane16.lane32 x ⟨k.val / 2, by omega⟩) >>> 16).truncate 16 = HookDischarge.CryptoMlKem.Poly.Lane16.lane16 x k := fun x k hO => by
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane16, HookDischarge.CryptoMlKem.Poly.Lane16.lane32, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, show 16 + r < 32 by omega, show 32 * (k.val / 2) + (16 + r) = 16 * k.val + r by omega]
  have hLhs : HookDischarge.CryptoMlKem.Poly.Lane16.lane16
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h
          (Ntt768SimdBase.simdUshr4s (Ntt768SimdBase.simdUmlal4s rnd (SimdEval.simdXtn4h vIn) v8) d)
          (Ntt768SimdBase.simdUshr4s (Ntt768SimdBase.simdUmlal4s rnd (SimdEval.simdShrn4h16 vIn) v8) d)) j =
      ((BitVec.ofNat 32 (2 ^ (d - 1)) + (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 vIn j).zeroExtend 32 * 3329#32) >>> d).truncate 16 := by
    have hv := hv8Lane ⟨j.val / 2, by omega⟩
    rw [HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    rcases (by omega : j.val % 2 = 0 ∨ j.val % 2 = 1) with hE | hO
    · simp only [hE, beq_self_eq_true, ↓reduceIte]
      rw [show (⟨(j.val / 2) * 2, by omega⟩ : Fin 8) = j from Fin.ext (by dsimp only; omega), ← hLane32Low _ j hE,
        Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s, Ntt768SimdBase.lane32_dup4x32,
        SimdEval.lane16_simdXtn4h, hv]; simp only [show j.val / 2 < 4 by omega, ↓reduceDIte]; rw [hLane32Low vIn j hE]; rfl
    · simp only [hO, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hL := (hLane32Low (Ntt768SimdBase.simdUshr4s (Ntt768SimdBase.simdUmlal4s rnd (SimdEval.simdShrn4h16 vIn) v8) d) ⟨(j.val / 2) * 2, by omega⟩ (by dsimp only; omega)).symm
      rw [show (⟨(⟨(j.val / 2) * 2, by omega⟩ : Fin 8).val / 2, by omega⟩ : Fin 4) = ⟨j.val / 2, by omega⟩ from Fin.ext (by dsimp only; omega)] at hL
      rw [hL, Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s, Ntt768SimdBase.lane32_dup4x32,
        SimdEval.lane16_simdShrn4h16, hv]; simp only [show j.val / 2 < 4 by omega, ↓reduceDIte]; rw [hLane32High vIn j hO]; rfl
  rw [hLhs, hInLane j, HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128]
  have hDecNat := PortableDeserializeBase.decodeCoeff16_chunk_toNat_eq_byteDecodeRaw d ctSlice c (8 * half + j.val) (by omega) (by omega) (by omega) (Nat.le_trans (Nat.mul_le_mul_left (2 * d) (by omega)) hSliceLen)
  have hLt : (PortableDeserializeBase.decodeCoeff16 d sIn (8 * half + j.val)).toNat < 2 ^ d := by
    set x := PortableDeserializeBase.decodeCoeff16 d sIn (8 * half + j.val)
    have hSInLen : sIn.length = 2 * d := by have := Nat.mul_le_mul_left (2 * d) (by omega : c + 1 ≤ 16); rw [Nat.mul_add, Nat.mul_one] at this; simp [sIn]; omega
    have hN := congrArg BitVec.toNat (show x = BitVec.ofNat 16 (x.toNat % 2 ^ d) by
      apply BitVec.eq_of_getLsbD_eq; intro r hr; simp only [BitVec.getLsbD_ofNat, hr, decide_true, Bool.true_and, Nat.testBit_mod_two_pow]
      by_cases hlt : r < d
      · simp [hlt, BitVec.getLsbD]
      · simp only [hlt, decide_false, Bool.false_and]; rw [PortableDeserializeBase.getLsbD_decodeCoeff16 d sIn (8 * half + j.val) r (by omega) (by rcases hd with rfl | rfl <;> omega)]; simp [hlt])
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by omega) (by omega)) : x.toNat % 2 ^ d < 2 ^ 16)] at hN
    rw [hN]; exact Nat.mod_lt _ (by positivity)
  have hRawSz : (byteDecodeRaw d ctSlice).size = 256 := Decaps768DecodePure.byteDecodeRaw_size d ctSlice
  simp only [Array.getD_eq_getD_getElem?, decodeAndDecompress, Array.getElem?_map,
    Array.getElem?_eq_getElem (by omega : 8 * (2 * c + half) + j.val < (byteDecodeRaw d ctSlice).size),
    Option.map_some, Option.getD_some]
  rw [show (byteDecodeRaw d ctSlice)[8 * (2 * c + half) + j.val]'(by omega) =
      (byteDecodeRaw d ctSlice).getD (16 * c + (8 * half + j.val)) 0 by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 16 * c + (8 * half + j.val) < (byteDecodeRaw d ctSlice).size),
          show 8 * (2 * c + half) + j.val = 16 * c + (8 * half + j.val) by omega], ← hDecNat]
  set x := PortableDeserializeBase.decodeCoeff16 d sIn (8 * half + j.val)
  apply BitVec.eq_of_toNat_eq
  rcases hd with rfl | rfl
  · simp only [CryptoGames.MLKEM.decompressCoeff, CryptoGames.MLKEM.mlkemQ, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (11 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, show 1 <<< (11 - 1) = 1024 from rfl]
    have hx : x.toNat < 2048 := by omega
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : x.toNat * 3329 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ (11 - 1) < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 ^ (11 - 1) + x.toNat * 3329 < 2 ^ 32),
      Nat.add_comm]; rfl
  · simp only [CryptoGames.MLKEM.decompressCoeff, CryptoGames.MLKEM.mlkemQ, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (5 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, show 1 <<< (5 - 1) = 16 from rfl]
    have hx : x.toNat < 32 := by omega
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : x.toNat * 3329 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ (5 - 1) < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 ^ (5 - 1) + x.toNat * 3329 < 2 ^ 32),
      Nat.add_comm]; rfl

/-- Spilled 128-bit FwdNTT constants + `ro2110/2120/2130` present in `hdr` (`[0..2560)`) after `b10`. -/
private def kdecFwdConstCache16 : List (Nat × BitVec 128) :=
  [ (384,  0x07060706030203020504050401000100#128),
    (400,  0x03020302030203020100010001000100#128),
    (2224, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 962#16),
    (2240, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 49846#16),
    (2256, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 61737#16),
    (2272, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1577#16),
    (2288, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 27758#16),
    (2304, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 622#16),
    (2320, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 44629#16),
    (2336, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 48842#16),
    (2352, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 28191#16),
    (2368, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 287#16),
    (2384, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 53134#16),
    (2400, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1422#16),
    (2416, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 13525#16),
    (2432, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1493#16),
    (2448, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 787#16),
    (2464, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 64019#16),
    (2480, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 14745#16),
    (2496, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 65177#16),
    (2528, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 31498#16),
    (2512, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
    (2544, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 64778#16),
    (2208, 0x0b0a0a09080707060504040302010100#128) ]

private theorem kdecFwdConstCache16_lookup (k : Nat) (v : BitVec 128)
    (hMem : (k, v) ∈ kdecFwdConstCache16) :
    MlKemV5BufSim.lookupNat kdecFwdConstCache16 k = some v := by
  simp only [kdecFwdConstCache16, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
  rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rfl

/-- Header invariant (`hdr` `[0..2560)`) after `b9..b10`: preserves all Stage-1 slots, adds
    `ctPtr` at `136`, `ro2120` at `400`, `ro2130` at `384`, and all 21 FwdNTT `dup8x16` spills. -/
private structure KdecHdrS2 (ab0 sretPtr skPtr ctPtr : BitVec 64) (hdr : List (BitVec 8)) : Prop where
  s1 : KdecHdrS1 ab0 sretPtr skPtr true true hdr
  ctPtr_eq : (hdr.drop 136).take 8 = AsmCore.leBytes64 ctPtr
  fwd_consts : ∀ k v, (k, v) ∈ kdecFwdConstCache16 →
    k % 16 = 0 ∧ k + 16 ≤ 2560 ∧ (hdr.drop k).take 16 = Arm64.leBytes128 v

private theorem kdec_step_b9_b10
    {sretPtr skPtr ctPtr ro2120Ptr ro2130Ptr : BitVec 64} {dqCt : Dfrac}
    {hdr scr0 scr13 s3 : List (BitVec 8)} {F : SepProp}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hSym3 : envCtx.symAddr 3 = ro2120Ptr) (hSym4 : envCtx.symAddr 4 = ro2130Ptr)
    (hHdr : KdecHdrS1 (ab 0) sretPtr skPtr true true hdr)
    (hScr0 : scr0.length = 512) (hScr13 : scr13.length = 1536) (hS3 : s3.length = 512)
    (hCont : ∀ hdr', KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr' →
      (ptsTo (ab 0) .full hdr' ∗
       ptsTo (ab 0 + 14560#64) .full (List.replicate 2048 0#8) ∗
       ptsTo (ab 0 + 32112#64) .full scr0 ∗
       ptsTo ro2120Ptr .discarded cst16_off2120Atom.bytes ∗
       ptsTo ro2130Ptr .discarded cst16_off2130Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 11
        [ .int .w64 ctPtr, .int .w64 (ab 0 + 28760#64), .int .w64 0#64,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 (ab 0 + 14576#64), .int .w64 62209#64,
          .int .w64 (ab 0 + 4288#64), .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16) ] []) :
    (ptsTo (ab 0) .full hdr ∗
     ptsTo (ab 0 + 14560#64) .full scr0 ∗
     ptsTo (ab 0 + 15072#64) .full scr13 ∗
     ptsTo (ab 0 + 32112#64) .full s3 ∗
     ptsTo ro2120Ptr .discarded cst16_off2120Atom.bytes ∗
     ptsTo ro2130Ptr .discarded cst16_off2130Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 9
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] [] := by
  have hBlk9 : kdecFn.blocks[9]? = some (kdecBlk 9) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk9 ?_
  have hSplit9 : (kdecBlk 9).ops = (kdecBlk 9).ops.take 13 ++
      (.call 2 1 [2, 5, 9] :: (((kdecBlk 9).ops.drop 14).take 9 ++
        (.call 0 1 [0, 4, 2] :: (kdecBlk 9).ops.drop 24))) := rfl
  have hTerm9 : (kdecBlk 9).term = .br 10 [2, 44, 98, 54, 96, 95, 0, 52, 46, 50, 63] := rfl
  rw [hSplit9, hTerm9, List.map_append, List.map_cons, List.map_append, List.map_cons]
  let sbHdr : SymBuf :=
    { base := ab 0, len := 2560, dq := .full, cache16 := [(2208, 0x0b0a0a09080707060504040302010100#128)],
      cache8 := [(128, sretPtr), (264, ab 0 + 30840#64), (2128, skPtr + 3104#64), (2160, skPtr + 3136#64), (2176, skPtr + 384#64), (2192, skPtr)] }
  have hSbM : SymBufsMatch [sbHdr] [.init (ab 0) .full hdr] :=
    symBufsMatch_cons (symBuf_matches_cache_mem hHdr.len (by omega) (fun _ h => by cases h)
      (fun k v h => by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, by rw [hHdr.ro2110_eq rfl, ro2110_bytes_eq]⟩)
      (fun k v h => by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
                       rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                       · exact ⟨by omega, by omega, hHdr.sretPtr_eq⟩
                       · exact ⟨by omega, by omega, hHdr.ptr264_eq⟩
                       · exact ⟨by omega, by omega, hHdr.hpkPtr_eq⟩
                       · exact ⟨by omega, by omega, hHdr.zPtr_eq⟩
                       · exact ⟨by omega, by omega, hHdr.sk384_eq rfl⟩
                       · exact ⟨by omega, by omega, hHdr.skPtr_eq⟩)) symBufsMatch_nil
  let sargs9 : List SymVal :=
    [ .val (.int .w64 (ab 0 + 28760#64)), .val (.int .w64 ctPtr),
      .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 (ab 0 + 34864#64)) ]
  have hAlloca9 : ∀ s sv, (if s == 0 then some (.ptr 0 0) else none) = some sv →
      SymVal.eval (symBases [sbHdr]) sv = .int .w64 (ab s) := fun s sv h => by
    split at h <;> cases h; rename_i hs; simp at hs; subst hs; rfl
  let am9 : AllocaId → Option SymVal := fun s => if s == 0 then some (.ptr 0 0) else none
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (sargs9.reverse.map (SymVal.eval (symBases [sbHdr]))) _ _)
  refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr]) (symMap := fun _ => none) (allocaMap := am9)
    (symBases_agree _) (fun _ _ h => by cases h) hAlloca9 rfl hSbM fun m1 hM1 => ?_) (by rw [interpBufMem_singleton_init]; sep_perm)
  refine kdec_use (kdec_step_memcpy_call hCalls (dstPtr := ab 0 + 32112#64) (srcPtr := ab 0 + 14560#64) (n := 512) rfl (by omega) hS3 hScr0
    (bv64_add_toNat_le (off := 32112) (n := 512) hAb (by omega))
    (bv64_add_toNat_le (off := 14560) (n := 512) hAb (by omega)) ?_)
  have hJoinScr : (ptsTo (ab 0 + 14560#64) .full scr0 ∗ ptsTo (ab 0 + 15072#64) .full scr13) =
      ptsTo (ab 0 + 14560#64) .full (scr0 ++ scr13) := by
    rw [ptsTo_append (by omega), hScr0, BitVec.add_assoc]; rfl
  refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr]) (symMap := fun _ => none) (allocaMap := am9)
    (symBases_agree _) (fun _ _ h => by cases h) hAlloca9 (senv := .val (.int .w64 (ab 0 + 32112#64)) :: _) rfl hM1 fun m2 hM2 => ?_)
  refine kdec_use (kdec_step_memset_full_call hCalls (dstPtr := ab 0 + 14560#64) (cVal := .int .w64 0#64) (n := 2048) (dstBs := scr0 ++ scr13) rfl (by omega)
    (by simp [hScr0, hScr13]) (bv64_add_toNat_le (off := 14560) (n := 2048) hAb (by omega)) ?_)
    (by rw [← hJoinScr]; sep_perm)
  rw [show (Val.int .w64 0#64).as64.truncate 8 = 0#8 from rfl,
    show ((kdecBlk 9).ops.drop 24).map PromotedOp.orig =
      (((kdecBlk 9).ops.drop 24).take 39).map PromotedOp.orig ++
      ((((kdecBlk 9).ops.drop 63).take 25).map PromotedOp.orig ++
       (((kdecBlk 9).ops.drop 88).map PromotedOp.orig ++ [])) by rfl]
  refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr]) (symMap := fun _ => none) (allocaMap := am9)
    (fun i sb h => by cases i <;> simp at h; subst h; rfl) (fun _ _ h => by cases h) hAlloca9
    (senv := .val (.int .w64 (ab 0 + 14560#64)) :: _) rfl hM2 fun m3 hM3 => ?_)
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr]) (symMap := fun _ => none) (allocaMap := am9)
    (fun i sb h => by cases i <;> simp at h; subst h; rfl) (fun _ _ h => by cases h) hAlloca9 rfl hM3 fun m4 hM4 => ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr]) (symMap := fun _ => none) (allocaMap := am9)
    (fun i sb h => by cases i <;> simp at h; subst h; rfl) (fun _ _ h => by cases h) hAlloca9 rfl hM4 fun m5 hM5 => ?_
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM, wpFuncM]
  rcases kdec_symBuf_elim1 hM5 with ⟨hdr5, rfl, _, hMhdr5⟩
  rw [interpBufMem_singleton_init]
  let sbRo2120 : SymBuf := { base := ro2120Ptr, len := 16, dq := .discarded, chunk16 := some (fun _ => 0x03020302030203020100010001000100#128) }
  let sbRo2130 : SymBuf := { base := ro2130Ptr, len := 16, dq := .discarded, chunk16 := some (fun _ => 0x07060706030203020504050401000100#128) }
  let sbHdr5 : SymBuf :=
    { base := ab 0, len := 2560, dq := .full,
      cache16 := [(2352, 28191#16), (2368, 287#16), (2384, 53134#16), (2400, 1422#16), (2416, 13525#16),
        (2432, 1493#16), (2448, 787#16), (2464, 64019#16), (2480, 14745#16), (2496, 65177#16),
        (2528, 31498#16), (2512, 3329#16), (2544, 64778#16)].map (fun p => (p.1, HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 p.2)) ++
        [(2208, 0x0b0a0a09080707060504040302010100#128)],
      cache8 := [(136, ctPtr), (128, sretPtr), (264, ab 0 + 30840#64),
        (2128, skPtr + 3104#64), (2160, skPtr + 3136#64), (2176, skPtr + 384#64), (2192, skPtr)] }
  let sargs10 : List SymVal :=
    [ .val (.int .w64 44629#64), .val (.int .w64 ctPtr), .val (.int .w64 (ab 0 + 28760#64)),
      .val (.int .w64 0#64), .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 (ab 0 + 34864#64)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 48842#16)),
      .val (.int .w64 (ab 0 + 14576#64)), .val (.int .w64 62209#64),
      .val (.int .w64 (ab 0 + 4288#64)), .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16)) ]
  rw [show envGetList _ [2, 44, 98, 54, 96, 95, 0, 52, 46, 50, 63] =
      sargs10.map (SymVal.eval (symBases [sbHdr5, sbRo2120, sbRo2130])) by
    dsimp only [envGetList, List.map, List.append, sargs9, sargs10, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, SymVal.eval, symBases, sbHdr, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      dite_true, show (0#64 : BitVec 64) ||| ctPtr = ctPtr by bv_solve]; rfl]
  have hBlk10 : kdecFn.blocks[10]? = some (kdecBlk 10) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk10 ?_
  rw [show (kdecBlk 10).ops.map PromotedOp.orig =
      ((kdecBlk 10).ops.take 27).map PromotedOp.orig ++ (((kdecBlk 10).ops.drop 27).map PromotedOp.orig ++ []) by rfl,
    show (kdecBlk 10).term = .br 11 [54, 53, 52, 51, 50, 48, 47, 46, 45] from rfl, ← List.map_reverse]
  have hMatch10 : SymBufsMatch [sbHdr5, sbRo2120, sbRo2130]
      [.init (ab 0) .full hdr5, .init ro2120Ptr .discarded cst16_off2120Atom.bytes,
       .init ro2130Ptr .discarded cst16_off2130Atom.bytes] :=
    symBufsMatch_cons hMhdr5 (symBufsMatch_cons (symBuf_matches_ro16 ro2120Ptr _ _ ro2120_bytes_eq)
      (symBufsMatch_cons (symBuf_matches_ro16 ro2130Ptr _ _ ro2130_bytes_eq) symBufsMatch_nil))
  have hSym10 : ∀ s sv, (if s == 3 then some (.ptr 1 0) else if s == 4 then some (.ptr 2 0) else none : Option SymVal) = some sv →
      sv.eval (symBases [sbHdr5, sbRo2120, sbRo2130]) = .int .w64 (envCtx.symAddr s) := fun s sv h => by
    split at h
    · cases h; rename_i h3; simp at h3; subst h3; simp [SymVal.eval, symBases, sbRo2120, hSym3]
    · split at h <;> cases h; rename_i h4; simp at h4; subst h4; simp [SymVal.eval, symBases, sbRo2130, hSym4]
  have hAlloca10 : ∀ s sv, (if s == 0 then some (.ptr 0 0) else none : Option SymVal) = some sv →
      sv.eval (symBases [sbHdr5, sbRo2120, sbRo2130]) = .int .w64 (ab s) := fun s sv h => by
    split at h <;> cases h; rename_i hs; simp at hs; subst hs; rfl
  let sm10 : SymId → Option SymVal := fun s => if s == 3 then some (.ptr 1 0) else if s == 4 then some (.ptr 2 0) else none
  refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr5, sbRo2120, sbRo2130])
    (symMap := sm10) (allocaMap := am9) (symBases_agree _) hSym10 hAlloca10 rfl hMatch10 fun m10a hM10a => ?_)
    (by rw [interpBufMem_triple_init]; sep_perm)
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbHdr5, sbRo2120, sbRo2130])
    (symMap := sm10) (allocaMap := am9) (fun i sb h => by rcases i with _ | _ | _ | i <;> simp at h <;> (subst h; rfl))
    hSym10 hAlloca10 rfl hM10a fun m10b hM10b => ?_
  rcases kdec_symBuf_elim3 hM10b with ⟨hdr', ro1Bs, ro2Bs, rfl, hHdr'Len, hMhdr', _, hMro1, _, hMro2⟩
  rw [symBuf_matches_ro16_eq hMro1 rfl rfl rfl ro2120_bytes_eq,
    symBuf_matches_ro16_eq hMro2 rfl rfl rfl ro2130_bytes_eq, interpBufMem_triple_init]
  let sbHdrFinal : SymBuf :=
    { base := ab 0, len := 2560, dq := .full, cache16 := kdecFwdConstCache16,
      cache8 := [(136, ctPtr), (128, sretPtr), (264, ab 0 + 30840#64),
        (2128, skPtr + 3104#64), (2160, skPtr + 3136#64), (2176, skPtr + 384#64), (2192, skPtr)] }
  have hMhdr'' : sbHdrFinal.Matches (.init (ab 0) .full hdr') := hMhdr'
  have hHdr2' : KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr' :=
    ⟨⟨hHdr'Len, symBuf_matches_get8 hMhdr'' rfl, symBuf_matches_get8 hMhdr'' rfl,
      symBuf_matches_get8 hMhdr'' rfl, symBuf_matches_get8 hMhdr'' rfl, symBuf_matches_get8 hMhdr'' rfl,
      (fun _ => by rw [symBuf_matches_get16 hMhdr'' rfl]; exact ro2110_bytes_eq.symm),
      (fun _ => symBuf_matches_get8 hMhdr'' rfl)⟩,
     symBuf_matches_get8 hMhdr'' rfl, fun k v hMem => by
       obtain ⟨bs, hCell, _, _, _, h16, _, _⟩ := hMhdr''; cases hCell
       exact h16 k v (kdecFwdConstCache16_lookup k v hMem)⟩
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM, wpFuncM]
  dsimp only [envGetList, List.map, List.append, sargs10, List.reverse, List.reverseAux]
  simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, SymVal.eval, symBases, sbHdr5, sbRo2120, sbRo2130]
  exact kdec_use (hCont hdr' hHdr2')

/-- Block `b11`: zeroes `u0` (`ab0 + 4288`, 512 B) via `arm64WpFuncM_zero128_chain` and enters `b12`. -/
private theorem kdec_step_b11
    {x19Ptr x24Ptr : BitVec 64} {j : Nat} {v8 : BitVec 128}
    {u0 : List (BitVec 8)} {F : SepProp}
    (hU0 : u0.length = 512)
    (hCont : ∀ u0', u0'.length = 512 →
      (ptsTo (ab 0 + 4288#64) .full u0' ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 12
        [ .int .w64 x19Ptr, .int .w64 (x19Ptr + 352#64), .int .w64 (ab 0 + 28760#64),
          .int .w64 (BitVec.ofNat 64 j), .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 0#64, .int .w64 x24Ptr, .int .w64 62209#64,
          .int .w64 (ab 0 + 4288#64), .v128 v8, .int .w64 (BitVec.ofNat 64 (j + 1)) ] []) :
    (ptsTo (ab 0 + 4288#64) .full u0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 11
        [ .int .w64 x19Ptr, .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 j),
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 x24Ptr, .int .w64 62209#64, .int .w64 (ab 0 + 4288#64), .v128 v8 ] [] := by
  have hBlk : kdecFn.blocks[11]? = some (kdecBlk 11) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  have hSplit : (kdecBlk 11).ops = (kdecBlk 11).ops.take 10 ++ (kdecBlk 11).ops.drop 10 := rfl
  have hTerm : (kdecBlk 11).term = .br 12 [36, 34, 49, 48, 47, 46, 38, 45, 44, 43, 42, 32] := rfl
  rw [hSplit, hTerm, List.map_append]
  let sargs11 : List SymVal :=
    [ .val (.int .w64 x19Ptr), .val (.int .w64 (ab 0 + 28760#64)), .val (.int .w64 (BitVec.ofNat 64 j)),
      .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 (ab 0 + 34864#64)),
      .val (.int .w64 x24Ptr), .val (.int .w64 62209#64), .val (.int .w64 (ab 0 + 4288#64)), .val (.v128 v8) ]
  have hRev : ([ .int .w64 x19Ptr, .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 j),
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
      .int .w64 x24Ptr, .int .w64 62209#64, .int .w64 (ab 0 + 4288#64), .v128 v8 ] : List Val).reverse =
      sargs11.reverse.map (SymVal.eval (fun _ => 0#64)) := rfl
  rw [hRev]
  rw [show (ptsTo (ab 0 + 4288#64) .full u0 ∗ F) =
      (interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0 + 4288#64) .full u0 ∗ F)) by
    simp [interpBufMem, AtomSep.emp_sepConj]]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := fun _ => 0#64)
    (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (senv := sargs11.reverse) (sbufs := []) rfl symBufsMatch_nil fun m1 hM1 => ?_
  have hm1 := symBufsMatch_nil_elim hM1; subst hm1
  rw [show (interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0 + 4288#64) .full u0 ∗ F)) =
      (ptsTo (ab 0 + 4288#64) .full u0 ∗ F) by simp [interpBufMem, AtomSep.emp_sepConj]]
  have hZero11 : checkZero128Chain 4288 512 ((kdecBlk 11).ops.drop 10) 9 = true := by decide
  refine arm64WpFuncM_zero128_chain 4288 512 9 (by omega) hZero11 hU0 rfl fun env' u0' hU0' hDrop => ?_
  simp only [evalPromotedTerm, arm64WpFuncM, wpFuncM]
  have hLenDrop : ((kdecBlk 11).ops.drop 10).length / 2 = 32 := rfl
  rw [hLenDrop] at hDrop
  rw [envGetList_of_drop_eq hDrop (by decide)]
  dsimp only [envGetList, List.map, sargs11, List.reverse, List.reverseAux]
  simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true]
  have hJ1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hOr0 : (0#64 : BitVec 64) ||| x19Ptr = x19Ptr := by bv_solve
  rw [hJ1, hOr0]
  exact hCont u0' hU0'

/-- Block `b12` 16-iteration loop: runs `deserialize_11` (`sym 5`) + NEON decompress-11 on
    `ctSlice` (352 B), storing `poly32Bytes (PolyVec128 ((decodeAndDecompress 11 ctSlice).map (BitVec.ofNat 16)))`
    at `ab0 + 4288` (`u0`, 512 B) while preserving `v8.truncate 64 = (dup4hLow 3329#16).truncate 64`. -/
private theorem kdec_step_b12
    {x19Ptr x24Ptr : BitVec 64} {j : Nat} {dqCt : Dfrac} {v8 : BitVec 128}
    {ctSlice u0 acc32 : List (BitVec 8)} {F : SepProp}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hCtSliceBnd : x19Ptr.toNat + 352 ≤ 2 ^ 64)
    (hCtLen : ctSlice.length = 352) (hU0Len : u0.length = 512) (hAccLen : acc32.length = 32)
    (hV8 : v8.truncate 64 = (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16).truncate 64)
    (hCont : ∀ (v8' : BitVec 128) (acc32' : List (BitVec 8)),
      v8'.truncate 64 = (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16).truncate 64 →
      acc32'.length = 32 →
      (ptsTo x19Ptr dqCt ctSlice ∗
       ptsTo (ab 0 + 4288#64) .full
         (Ntt1024FwdBase.poly32Bytes (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
           ((decodeAndDecompress 11 ctSlice).map (BitVec.ofNat 16)))) ∗
       ptsTo (ab 0 + 28496#64) .full acc32' ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 13
        [ .int .w64 (x19Ptr + 352#64), .int .w64 (ab 0 + 28760#64),
          .int .w64 (BitVec.ofNat 64 j), .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 x24Ptr, .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8', .int .w64 (BitVec.ofNat 64 (j + 1)) ] []) :
    (ptsTo x19Ptr dqCt ctSlice ∗ ptsTo (ab 0 + 4288#64) .full u0 ∗
     ptsTo (ab 0 + 28496#64) .full acc32 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 12
        [ .int .w64 x19Ptr, .int .w64 (x19Ptr + 352#64), .int .w64 (ab 0 + 28760#64),
          .int .w64 (BitVec.ofNat 64 j), .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 0#64, .int .w64 x24Ptr, .int .w64 62209#64,
          .int .w64 (ab 0 + 4288#64), .v128 v8, .int .w64 (BitVec.ofNat 64 (j + 1)) ] [] := by
  let uPoly : Poly16 := (decodeAndDecompress 11 ctSlice).map (BitVec.ofNat 16)
  let G : (BitVec 128 × List (BitVec 8)) → SepProp := fun ⟨v8c, acc⟩ =>
    ⌜acc.length = 32 ∧ v8c.truncate 64 = (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16).truncate 64⌝ ∗
    ptsTo x19Ptr dqCt ctSlice ∗ ptsTo (ab 0 + 28496#64) .full acc ∗ F
  let mkArgs : Nat → (BitVec 128 × List (BitVec 8)) → List Val := fun c ⟨v8c, _⟩ =>
    [ .int .w64 (x19Ptr + BitVec.ofNat 64 (22 * c)), .int .w64 (x19Ptr + 352#64),
      .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 j), .int .w64 (ab 0 + 28496#64),
      .int .w64 (ab 0 + 34864#64), .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 x24Ptr,
      .int .w64 62209#64, .int .w64 (ab 0 + 4288#64), .v128 v8c, .int .w64 (BitVec.ofNat 64 (j + 1)) ]
  let exitArgs : (BitVec 128 × List (BitVec 8)) → List Val := fun ⟨v8', _⟩ =>
    [ .int .w64 (x19Ptr + 352#64), .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 j),
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 x24Ptr,
      .int .w64 62209#64, .int .w64 (ab 0 + 4288#64), .v128 v8', .int .w64 (BitVec.ofNat 64 (j + 1)) ]
  refine Entails.trans (by
      refine Entails.trans ?_ (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.pure_sepConj_intro_left ⟨hAccLen, hV8⟩ (Entails.refl _)))
      sep_perm : _ ⊢ ptsTo (ab 0 + 4288#64) .full u0 ∗ G (v8, acc32)) ?_
  have hMk0 : mkArgs 0 (v8, acc32) =
      [ .int .w64 x19Ptr, .int .w64 (x19Ptr + 352#64), .int .w64 (ab 0 + 28760#64),
        .int .w64 (BitVec.ofNat 64 j), .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
        .int .w64 0#64, .int .w64 x24Ptr, .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
        .v128 v8, .int .w64 (BitVec.ofNat 64 (j + 1)) ] := by simp [mkArgs]
  rw [← hMk0]
  refine kdec_poly16_write_loop_st (exitBlk := 13) (sOut := uPoly) (G := G) (mkArgs := mkArgs) (exitArgs := exitArgs)
    (s0 := (v8, acc32)) hU0Len ?_ fun ⟨v8', acc'⟩ => ?_
  · intro c hc ⟨v8c, acc⟩ F' hNext hExit
    refine Entails.trans (by dsimp only [G]; sep_perm : _ ⊢ ⌜acc.length = 32 ∧ v8c.truncate 64 = (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16).truncate 64⌝ ∗ _)
      (AtomSep.pure_sepConj_elim_left fun ⟨hAcc, hV8c⟩ => ?_)
    have hBlk : kdecFn.blocks[12]? = some (kdecBlk 12) := kdecBlk_lookup
    refine arm64WpPromotedBlock_kdec_enter hBlk ?_
    have hSplit : (kdecBlk 12).ops = (kdecBlk 12).ops.take 7 ++
        (.call 5 2 [18, 4, 0] :: .isaRaw 280 [8] ::
          (.pure (.allocaAddr 0 (.ofNat 28496)) [] :: .load .w128 0 ::
           .pure (.allocaAddr 0 (.ofNat 28512)) [] :: .load .w128 0 ::
           (((kdecBlk 12).ops.drop 13).take 30 ++
            [.store .w128 23 1, .pure (.const .w64 16#64) [],
             .pure (.bin .add .w64) [24, 0], .store .w128 0 2, .pure .boolNot [16]]))) := rfl
    rw [hSplit, show (kdecBlk 12).term =
        .condBr 0 12 [13, 55, 54, 53, 52, 51, 22, 49, 48, 47, 37, 45]
                     13 [55, 54, 53, 52, 51, 49, 48, 47, 37, 45] from rfl]
    simp only [List.map_append, List.map_cons]
    have hCtSplit := ptsTo_split3_slice (base := x19Ptr) (dq := dqCt) (bs := ctSlice) (22 * c) 22 (by omega) (by omega)
    let sargs12 : List SymVal := (mkArgs c (v8c, acc)).map .val
    have hRev12 : (mkArgs c (v8c, acc)).reverse = sargs12.reverse.map (SymVal.eval (fun _ => 0#64)) := rfl
    rw [hRev12]
    refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := fun _ => 0#64)
      (symMap := fun _ => none) (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun s sv h => by split at h <;> cases h; rename_i hs; simp at hs; subst hs; rfl)
      (senv := sargs12.reverse) (sbufs := []) rfl symBufsMatch_nil fun m1 hM1 => ?_)
      (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl]; sep_perm)
    have hm1 := symBufsMatch_nil_elim hM1; subst hm1
    refine kdec_use (kdec_step_deserialize_call (d := 11) (inBs := (ctSlice.drop (22 * c)).take 22)
      (hCalls.deserialize11_ok _ _) (by
      dsimp only [envGetList, List.map, sargs12, mkArgs, List.reverse, List.reverseAux]
      simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true,
        show ab 0 + BitVec.ofInt 64 24576 + 3920#64 = ab 0 + 28496#64 by bv_solve]; rfl)
      (by rw [List.length_take, List.length_drop, hCtLen]; omega) hAcc
      (bv64_add_toNat_le (off := 22 * c) (n := 22) hCtSliceBnd (by omega))
      (bv64_add_toNat_le (off := 28496) (n := 32) hAb (by omega)) ?_)
      (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl, hCtSplit]; sep_perm)
    refine arm64WpFuncM_isaRaw_preserveLow64 (v := v8c) rfl fun v8' hV8' => ?_
    have hV8'Eq : v8'.truncate 64 = (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16).truncate 64 := hV8'.trans hV8c
    set s22 := (ctSlice.drop (22 * c)).take 22
    set out32 := deserializeChunk16Bytes 11 s22
    have hOut32Len : out32.length = 32 := PortableDeserializeBase.deserializeChunk16Bytes_length 11 s22
    refine kdec_use (kdec_step_load_pair128_alloca 28496 hOut32Len ?_)
    refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := fun _ => 0#64) (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (senv := .val (.v128 (Arm64.word128OfBytesLE (out32.drop 16) 0)) ::
               .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28496 + 16))) ::
               .val (.v128 (Arm64.word128OfBytesLE (out32.take 16) 0)) ::
               .val (.int .w64 (ab 0 + BitVec.ofNat 64 28496)) :: .val (.v128 v8') :: _)
      (sbufs := []) rfl symBufsMatch_nil fun m2 hM2 => ?_)
      (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl]; sep_perm)
    have hm2 := symBufsMatch_nil_elim hM2; subst hm2
    have hD0 := kdec_decompress_vec_eq 11 (Or.inl rfl) ctSlice c 0 hc (by omega) (by omega) v8' hV8'Eq
    have hD1 := kdec_decompress_vec_eq 11 (Or.inl rfl) ctSlice c 1 hc (by omega) (by omega) v8' hV8'Eq
    have hRnd11 : (81129638433496147631665632510976#128 : BitVec 128) =
        Ntt768SimdBase.dup4x32 (BitVec.ofNat 32 (2 ^ (11 - 1))) := by decide
    refine kdec_use (kdec_step_store32_condBr_tail
      (dstPtr := ab 0 + 4288#64 + BitVec.ofNat 64 (32 * c)) (old32 := (u0.drop (32 * c)).take 32)
      (v0 := PV uPoly ⟨2 * c, by omega⟩) (v1 := PV uPoly ⟨2 * c + 1, by omega⟩)
      (by simp [hU0Len]; omega)
      (by dsimp only [List.map, List.append, sargs12, mkArgs, List.reverse, List.reverseAux]
          simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true])
      (by dsimp only [List.map, List.append]
          simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, SymVal.eval, hRnd11]
          exact congrArg Val.v128 (Eq.trans (by simpa only [out32, hRnd11, ite_true] using hD0)
            (congrArg (PV uPoly) (Fin.ext (by dsimp only; omega)))))
      (by dsimp only [List.map, List.append]
          simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            Option.getD_some, SymVal.eval, hRnd11]
          exact congrArg Val.v128 (by simpa only [out32, hRnd11, show ¬(1 = 0) by omega, ite_false] using hD1))
      (by dsimp only [List.map, List.append, sargs12, mkArgs, List.reverse, List.reverseAux]
          simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true]
          exact congrArg Val.bool (kdec_eq512_bv c hc))
      fun env' hEnv' => ?_) (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl]; sep_perm)
    subst hEnv'
    have hPack : ∀ P : SepProp, (ptsTo (ab 0 + 4288#64 + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV uPoly ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV uPoly ⟨2 * c + 1, by omega⟩)) ∗ G (v8', out32) ∗ F') ⊢ P →
        (ptsTo (ab 0 + 4288#64 + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV uPoly ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV uPoly ⟨2 * c + 1, by omega⟩)) ∗
         (ptsTo (ab 0 + 28496#64) .full out32 ∗ ptsTo (x19Ptr + BitVec.ofNat 64 (22 * c)) dqCt s22 ∗
          ptsTo x19Ptr dqCt (ctSlice.take (22 * c)) ∗ ptsTo (x19Ptr + BitVec.ofNat 64 (22 * c + 22)) dqCt (ctSlice.drop (22 * c + 22)) ∗ F ∗ F')) ⊢ P := fun _ hP =>
      Entails.trans (by rw [hCtSplit]; sep_perm) (Entails.trans (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono (AtomSep.pure_sepConj_intro_left ⟨hOut32Len, hV8'Eq⟩ (Entails.refl _)) (Entails.refl _))) hP)
    rw [show (!decide (c + 1 = 16)) = decide (c + 1 < 16) by by_cases h16 : c + 1 = 16 <;> simp [h16]; omega]
    by_cases hLt : c + 1 < 16
    · simp only [hLt, decide_true, ↓reduceIte]
      dsimp only [List.map, List.append, sargs12, mkArgs, List.reverse, List.reverseAux]
      simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true,
        show (0#64 : BitVec 64) ||| (x19Ptr + BitVec.ofNat 64 (22 * c) + 22#64) = x19Ptr + BitVec.ofNat 64 (22 * (c + 1)) by
          rw [show (0#64 : BitVec 64) ||| (x19Ptr + BitVec.ofNat 64 (22 * c) + 22#64) = x19Ptr + BitVec.ofNat 64 (22 * c) + 22#64 by bv_solve, kdec_bv_add_mul _ 22 c],
        kdec_bv_step_mul 32 c]
      exact kdec_use (hPack _ (hNext (v8', out32) hLt))
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [List.map, List.append, sargs12, mkArgs, List.reverse, List.reverseAux]
      simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
      exact kdec_use (hPack _ (hExit (v8', out32) (by omega)))
  · exact Entails.trans (by dsimp only [G]; sep_perm : _ ⊢ ⌜acc'.length = 32 ∧ v8'.truncate 64 = (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16).truncate 64⌝ ∗ _)
      (AtomSep.pure_sepConj_elim_left fun ⟨hAcc', hV8'⟩ => kdec_use (hCont v8' acc' hV8' hAcc'))


/-! ### Section 4: Stage 2b (`b13..b26 → b27`) — FwdNTT Stages 1..5 in Tier-1 `BufReaches` -/

private theorem kdec_lookupNat_eq_of_eq {α : Type} {l : List (Nat × α)} {k : Nat} {v1 v2 : α}
    (h1 : MlKemV5BufSim.lookupNat l k = some v1) (h2 : v1 = v2) :
    MlKemV5BufSim.lookupNat l k = some v2 := by
  rw [h1, h2]

private theorem kdec_montMul_k (k : Nat) (hk : k < 128) (c cInv : BitVec 16)
    (hc : c = HookDischarge.CryptoMlKem.Poly.Arith.montZetaAt k)
    (hi : cInv = c * 0xf301#16) (b : BitVec 128) :
    SSUB (SSHR (SQDM b (D16 c)) 1) (SSHR (SQDM (SMUL b (D16 cInv)) (D16 3329#16)) 1) =
      MM b (D16 (Z k)) := by
  simpa only [show (3329#16 : BitVec 16) = 0x0d01#16 from rfl] using
    Decaps768DecodePure.hwMontMul128_eq b (D16 c) (D16 cInv) (D16 0x0d01#16) c k hk hc rfl (by rw [hi]) rfl

private theorem kdec_ntt_bf_addL {len dVec kInit : Nat} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 len kInit p).1)
    (hstage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (lo hi k : Nat) (hlo : lo < 32) (hhi : hi < 32) (hhiEq : hi = lo + dVec)
    (hblk : lo / (2 * dVec) = hi / (2 * dVec)) (hk : k < 128) (hkEq : k = kInit + lo / (2 * dVec)) :
    SADD (PV p ⟨lo, hlo⟩) (MM (PV p ⟨hi, hhi⟩) (D16 (Z k))) = PV s' ⟨lo, hlo⟩ := by
  subst hhiEq; subst hkEq
  have hdPos : 0 < dVec := by rcases hstage with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hModLt : lo % (2 * dVec) < dVec := by
    have hDiv := Nat.div_add_mod lo (2 * dVec)
    by_contra hc; push Not at hc
    have hGe : (lo / (2 * dVec) + 1) * (2 * dVec) ≤ lo + dVec := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (lo / (2 * dVec))]; omega
    have hDivGe : lo / (2 * dVec) + 1 ≤ (lo + dVec) / (2 * dVec) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hGe
    omega
  have hLoEq : lo / (2 * dVec) * 2 * dVec + lo % (2 * dVec) = lo := by
    have hDiv := Nat.div_add_mod lo (2 * dVec)
    rw [Nat.mul_assoc (lo / (2 * dVec)) 2 dVec, Nat.mul_comm (lo / (2 * dVec)) (2 * dVec)]
    exact hDiv
  have hPair := Decaps768DecodePure.nttStage8h_vec_pair hp hs hstage (lo / (2 * dVec)) (lo % (2 * dVec))
    (by rcases hstage with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
    hModLt hk (by omega) (by omega)
  have hEqLo : (⟨lo / (2 * dVec) * 2 * dVec + lo % (2 * dVec), by omega⟩ : Fin 32) = ⟨lo, hlo⟩ :=
    Fin.ext hLoEq
  have hEqHi : (⟨lo / (2 * dVec) * 2 * dVec + lo % (2 * dVec) + dVec, by omega⟩ : Fin 32) = ⟨lo + dVec, hhi⟩ :=
    Fin.ext (by dsimp only; omega)
  simpa only [hEqLo, hEqHi] using hPair.1

private theorem kdec_ntt_bf_addR {len dVec kInit : Nat} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 len kInit p).1)
    (hstage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (lo hi k : Nat) (hlo : lo < 32) (hhi : hi < 32) (hhiEq : hi = lo + dVec)
    (hblk : lo / (2 * dVec) = hi / (2 * dVec)) (hk : k < 128) (hkEq : k = kInit + lo / (2 * dVec)) :
    SADD (MM (PV p ⟨hi, hhi⟩) (D16 (Z k))) (PV p ⟨lo, hlo⟩) = PV s' ⟨lo, hlo⟩ := by
  dsimp only [SADD]
  rw [Ntt1024FwdBase.simdAdd8h_comm]
  exact kdec_ntt_bf_addL hp hs hstage lo hi k hlo hhi hhiEq hblk hk hkEq

private theorem kdec_ntt_bf_sub {len dVec kInit : Nat} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 len kInit p).1)
    (hstage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (lo hi k : Nat) (hlo : lo < 32) (hhi : hi < 32) (hhiEq : hi = lo + dVec)
    (hblk : lo / (2 * dVec) = hi / (2 * dVec)) (hk : k < 128) (hkEq : k = kInit + lo / (2 * dVec)) :
    SSUB (PV p ⟨lo, hlo⟩) (MM (PV p ⟨hi, hhi⟩) (D16 (Z k))) = PV s' ⟨hi, hhi⟩ := by
  subst hhiEq; subst hkEq
  have hdPos : 0 < dVec := by rcases hstage with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hModLt : lo % (2 * dVec) < dVec := by
    have hDiv := Nat.div_add_mod lo (2 * dVec)
    by_contra hc; push Not at hc
    have hGe : (lo / (2 * dVec) + 1) * (2 * dVec) ≤ lo + dVec := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (lo / (2 * dVec))]; omega
    have hDivGe : lo / (2 * dVec) + 1 ≤ (lo + dVec) / (2 * dVec) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hGe
    omega
  have hLoEq : lo / (2 * dVec) * 2 * dVec + lo % (2 * dVec) = lo := by
    have hDiv := Nat.div_add_mod lo (2 * dVec)
    rw [Nat.mul_assoc (lo / (2 * dVec)) 2 dVec, Nat.mul_comm (lo / (2 * dVec)) (2 * dVec)]
    exact hDiv
  have hPair := Decaps768DecodePure.nttStage8h_vec_pair hp hs hstage (lo / (2 * dVec)) (lo % (2 * dVec))
    (by rcases hstage with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
    hModLt hk (by omega) (by omega)
  have hEqLo : (⟨lo / (2 * dVec) * 2 * dVec + lo % (2 * dVec), by omega⟩ : Fin 32) = ⟨lo, hlo⟩ :=
    Fin.ext hLoEq
  have hEqHi : (⟨lo / (2 * dVec) * 2 * dVec + lo % (2 * dVec) + dVec, by omega⟩ : Fin 32) = ⟨lo + dVec, hhi⟩ :=
    Fin.ext (by dsimp only; omega)
  simpa only [hEqLo, hEqHi] using hPair.2.2

private theorem kdec_poly32Bytes_eq_of_chunks {bs : List (BitVec 8)} {f : Fin 32 → BitVec 128}
    (hLen : bs.length = 512)
    (hSl : ∀ i : Fin 32, (bs.drop (16 * i.val)).take 16 = Arm64.leBytes128 (f i)) :
    bs = Ntt1024FwdBase.poly32Bytes f := by
  have hP := Ntt1024FwdBase.poly32Bytes_length f
  refine List.ext_getElem (by omega) fun idx h1 h2 => ?_
  have hQ : idx / 16 < 32 := by omega
  have hR : idx % 16 < 16 := by omega
  have hE1 := congrArg (fun l => l[idx % 16]?) (hSl ⟨idx / 16, hQ⟩)
  have hE2 := congrArg (fun l => l[idx % 16]?) (poly32Bytes_slice16 f ⟨idx / 16, hQ⟩)
  rw [← hE2] at hE1
  simp only [List.getElem?_take_of_lt hR, List.getElem?_drop, show 16 * (idx / 16) + idx % 16 = idx by omega,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hE1
  exact hE1

private theorem kdec_shl9_lt4 (j : Nat) (hj : j < 4) :
    BitVec.ofNat 64 j <<< ((9#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (512 * j) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide

private def kdecFwdS1 (s0 : Poly16) : Poly16 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 128 1 s0).1
private def kdecFwdS2 (s0 : Poly16) : Poly16 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 64 2 (kdecFwdS1 s0)).1
private def kdecFwdS3 (s0 : Poly16) : Poly16 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 32 4 (kdecFwdS2 s0)).1
private def kdecFwdS4 (s0 : Poly16) : Poly16 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 16 8 (kdecFwdS3 s0)).1
private def kdecFwdS5 (s0 : Poly16) : Poly16 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 8 16 (kdecFwdS4 s0)).1

private def kdecFwdStage (s0 : Poly16) : Nat → Poly16
  | 0 => s0 | 1 => kdecFwdS1 s0 | 2 => kdecFwdS2 s0
  | 3 => kdecFwdS3 s0 | 4 => kdecFwdS4 s0 | _ => kdecFwdS5 s0

private theorem kdecFwdStage_size {s0 : Poly16} (hS0 : s0.size = 256) (stage : Nat) :
    (kdecFwdStage s0 stage).size = 256 := by
  have h1 : (kdecFwdS1 s0).size = 256 := Decaps768DecodePure.neonNttStage16_size 1 hS0 (by omega) (by decide)
  have h2 : (kdecFwdS2 s0).size = 256 := Decaps768DecodePure.neonNttStage16_size 2 h1 (by omega) (by decide)
  have h3 : (kdecFwdS3 s0).size = 256 := Decaps768DecodePure.neonNttStage16_size 4 h2 (by omega) (by decide)
  have h4 : (kdecFwdS4 s0).size = 256 := Decaps768DecodePure.neonNttStage16_size 8 h3 (by omega) (by decide)
  have h5 : (kdecFwdS5 s0).size = 256 := Decaps768DecodePure.neonNttStage16_size 16 h4 (by omega) (by decide)
  match stage with
  | 0 => exact hS0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | _ + 5 => exact h5

private def kdecFwdStageParams : Nat → Option (Nat × Nat × Nat)
  | 0 => some (128, 16, 1) | 1 => some (64, 8, 2) | 2 => some (32, 4, 4)
  | 3 => some (16, 2, 8) | 4 => some (8, 1, 16) | _ => none

private def kdecFwdZetaFind : Nat → BitVec 16 → BitVec 16 → Option Nat
  | 0, _, _ => none
  | k + 1, c, cInv =>
      if k + 1 < 32 && HookDischarge.CryptoMlKem.Poly.Arith.montZetaAt (k + 1) == c && c * 0xf301#16 == cInv then
        some (k + 1)
      else kdecFwdZetaFind k c cInv

private theorem kdecFwdZetaFind_sound {n : Nat} {c cInv : BitVec 16} {k : Nat}
    (h : kdecFwdZetaFind n c cInv = some k) :
    k < 128 ∧ c = HookDischarge.CryptoMlKem.Poly.Arith.montZetaAt k ∧ cInv = c * 0xf301#16 := by
  induction n with
  | zero => cases h
  | succ m ih =>
      simp only [kdecFwdZetaFind] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        cases h; exact ⟨by omega, hc.1.2.symm, hc.2.symm⟩
      · exact ih h

private inductive KdecFwdExpr where
  | st (stage idx : Nat)
  | dup16 (c : BitVec 16)
  | const128 (v : BitVec 128)
  | v8_2
  | anyV128
  | mul (e : KdecFwdExpr) (c : BitVec 16)
  | qdmulh (e : KdecFwdExpr) (c : BitVec 16)
  | qdmulhMul (e : KdecFwdExpr) (c : BitVec 16)
  | sshr1 (e : KdecFwdExpr)
  | mm (stage idx k : Nat)
  deriving DecidableEq

private def KdecFwdExpr.eval (s0 : Poly16) (v8_2 v8_1 : BitVec 128) : KdecFwdExpr → BitVec 128
  | .st s i => if h : i < 32 then PV (kdecFwdStage s0 s) ⟨i, h⟩ else 0#128
  | .dup16 c => D16 c
  | .const128 v => v
  | .v8_2 => v8_2
  | .anyV128 => v8_1
  | .mul e c => SMUL (e.eval s0 v8_2 v8_1) (D16 c)
  | .qdmulh e c => SQDM (e.eval s0 v8_2 v8_1) (D16 c)
  | .qdmulhMul e c => SQDM (SMUL (e.eval s0 v8_2 v8_1) (D16 c)) (D16 3329#16)
  | .sshr1 e => SSHR (e.eval s0 v8_2 v8_1) 1
  | .mm s i k => if h : i < 32 then MM (PV (kdecFwdStage s0 s) ⟨i, h⟩) (D16 (Z k)) else 0#128

private def kdecFwdConst128Expr (c : BitVec 128) : KdecFwdExpr :=
  if c == 945012447998944081030505509309251766#128 then .dup16 182#16
  else if c == 1048859969757069804220670949892686026#128 then .dup16 202#16
  else if c == 339223122199005581086834919937817182003#128 then .dup16 65331#16
  else if c == 339399662985994394816258201186809020245#128 then .dup16 65365#16
  else if c == 339612550405598552548798040340005060478#128 then .dup16 65406#16
  else .const128 c

private theorem kdecFwdConst128Expr_eval (s0 : Poly16) (v8_2 v8_1 c : BitVec 128) :
    (kdecFwdConst128Expr c).eval s0 v8_2 v8_1 = c := by
  unfold kdecFwdConst128Expr
  split; · rename_i h; rw [beq_iff_eq.mp h]; dsimp only [KdecFwdExpr.eval]; decide
  split; · rename_i h; rw [beq_iff_eq.mp h]; dsimp only [KdecFwdExpr.eval]; decide
  split; · rename_i h; rw [beq_iff_eq.mp h]; dsimp only [KdecFwdExpr.eval]; decide
  split; · rename_i h; rw [beq_iff_eq.mp h]; dsimp only [KdecFwdExpr.eval]; decide
  split; · rename_i h; rw [beq_iff_eq.mp h]; dsimp only [KdecFwdExpr.eval]; decide
  rfl

private def kdecFwdHdrLoad (off : Nat) : Option KdecFwdExpr :=
  match off with
  | 384 => some (.const128 0x07060706030203020504050401000100#128)
  | 400 => some (.const128 0x03020302030203020100010001000100#128)
  | 2208 => some (.const128 0x0b0a0a09080707060504040302010100#128)
  | 2224 => some (.dup16 962#16) | 2240 => some (.dup16 49846#16)
  | 2256 => some (.dup16 61737#16) | 2272 => some (.dup16 1577#16)
  | 2288 => some (.dup16 27758#16) | 2304 => some (.dup16 622#16)
  | 2320 => some (.dup16 44629#16) | 2336 => some (.dup16 48842#16)
  | 2352 => some (.dup16 28191#16) | 2368 => some (.dup16 287#16)
  | 2384 => some (.dup16 53134#16) | 2400 => some (.dup16 1422#16)
  | 2416 => some (.dup16 13525#16) | 2432 => some (.dup16 1493#16)
  | 2448 => some (.dup16 787#16) | 2464 => some (.dup16 64019#16)
  | 2480 => some (.dup16 14745#16) | 2496 => some (.dup16 65177#16)
  | 2512 => some (.dup16 3329#16) | 2528 => some (.dup16 31498#16)
  | 2544 => some (.dup16 64778#16)
  | _ => none

private theorem kdecFwdHdrLoad_mem {s0 : Poly16} {v8_2 v8_1 : BitVec 128} {off : Nat} {e : KdecFwdExpr}
    (h : kdecFwdHdrLoad off = some e) : (off, e.eval s0 v8_2 v8_1) ∈ kdecFwdConstCache16 := by
  unfold kdecFwdHdrLoad at h
  split at h <;> cases h <;> simp [kdecFwdConstCache16, KdecFwdExpr.eval]

private def kdecMkFwdMul : KdecFwdExpr → KdecFwdExpr → Option KdecFwdExpr
  | .st s i, .dup16 c => some (.mul (.st s i) c)
  | _, _ => none

private def kdecMkFwdQdmulh : KdecFwdExpr → KdecFwdExpr → Option KdecFwdExpr
  | .st s i, .dup16 c => some (.qdmulh (.st s i) c)
  | .mul (.st s i) c, .dup16 3329#16 => some (.qdmulhMul (.st s i) c)
  | _, _ => none

private def kdecMkFwdAdd : KdecFwdExpr → KdecFwdExpr → Option KdecFwdExpr
  | .st s lo, .mm s' hi k | .mm s' hi k, .st s lo =>
      if s == s' && lo < 32 && hi < 32 then
        match kdecFwdStageParams s with
        | some (_, dVec, kInit) =>
            if hi == lo + dVec && lo / (2 * dVec) == hi / (2 * dVec) && k == kInit + lo / (2 * dVec) && k < 128 then
              some (.st (s + 1) lo)
            else none
        | none => none
      else none
  | _, _ => none

private def kdecMkFwdSub : KdecFwdExpr → KdecFwdExpr → Option KdecFwdExpr
  | .sshr1 (.qdmulh (.st s i) c), .sshr1 (.qdmulhMul (.st s' i') cInv) =>
      if s == s' && i == i' && i < 32 then
        (kdecFwdZetaFind 32 c cInv).map fun k => .mm s i k
      else none
  | .st s lo, .mm s' hi k =>
      if s == s' && lo < 32 && hi < 32 then
        match kdecFwdStageParams s with
        | some (_, dVec, kInit) =>
            if hi == lo + dVec && lo / (2 * dVec) == hi / (2 * dVec) && k == kInit + lo / (2 * dVec) && k < 128 then
              some (.st (s + 1) hi)
            else none
        | none => none
      else none
  | _, _ => none

private theorem kdecMkFwdAdd_eval {s0 : Poly16} (hS0 : s0.size = 256) (v8_2 v8_1 : BitVec 128)
    {a b r : KdecFwdExpr} (h : kdecMkFwdAdd a b = some r) :
    SADD (a.eval s0 v8_2 v8_1) (b.eval s0 v8_2 v8_1) = r.eval s0 v8_2 v8_1 := by
  have hAux (s lo hi k : Nat) (hlo : lo < 32) (hhi : hi < 32)
      {len dVec kInit : Nat} (hP : kdecFwdStageParams s = some (len, dVec, kInit))
      (hhiE : hi = lo + dVec) (hblk : lo / (2 * dVec) = hi / (2 * dVec))
      (hkE : k = kInit + lo / (2 * dVec)) (hk : k < 128) :
      SADD (PV (kdecFwdStage s0 s) ⟨lo, hlo⟩) (MM (PV (kdecFwdStage s0 s) ⟨hi, hhi⟩) (D16 (Z k))) =
        PV (kdecFwdStage s0 (s + 1)) ⟨lo, hlo⟩ ∧
      SADD (MM (PV (kdecFwdStage s0 s) ⟨hi, hhi⟩) (D16 (Z k))) (PV (kdecFwdStage s0 s) ⟨lo, hlo⟩) =
        PV (kdecFwdStage s0 (s + 1)) ⟨lo, hlo⟩ := by
    have hst : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨
        (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1) := by
      match s with
      | 0 => cases hP; exact Or.inl ⟨rfl, rfl⟩
      | 1 => cases hP; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | 2 => cases hP; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | 3 => cases hP; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | 4 => cases hP; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      | _ + 5 => simp [kdecFwdStageParams] at hP
    have hsEq : kdecFwdStage s0 (s + 1) = (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 len kInit (kdecFwdStage s0 s)).1 := by
      match s with
      | 0 | 1 | 2 | 3 | 4 => cases hP; rfl
      | _ + 5 => simp [kdecFwdStageParams] at hP
    exact ⟨kdec_ntt_bf_addL (kdecFwdStage_size hS0 s) hsEq hst lo hi k hlo hhi hhiE hblk hk hkE,
           kdec_ntt_bf_addR (kdecFwdStage_size hS0 s) hsEq hst lo hi k hlo hhi hhiE hblk hk hkE⟩
  cases a <;> cases b <;> simp only [kdecMkFwdAdd] at h <;> try cases h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨rfl, hlo⟩, hhi⟩
      cases hP : kdecFwdStageParams _ with
      | none => rw [hP] at h; cases h
      | some p =>
          rcases p with ⟨len, dVec, kInit⟩; rw [hP] at h; dsimp only at h
          split at h
          · rename_i h2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
            cases h; simp only [KdecFwdExpr.eval, hlo, hhi, ↓reduceDIte]
            exact (hAux _ _ _ _ hlo hhi hP h2.1.1.1 h2.1.1.2 h2.1.2 h2.2).1
          · cases h
    · cases h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨rfl, hlo⟩, hhi⟩
      cases hP : kdecFwdStageParams _ with
      | none => rw [hP] at h; cases h
      | some p =>
          rcases p with ⟨len, dVec, kInit⟩; rw [hP] at h; dsimp only at h
          split at h
          · rename_i h2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
            cases h; simp only [KdecFwdExpr.eval, hlo, hhi, ↓reduceDIte]
            exact (hAux _ _ _ _ hlo hhi hP h2.1.1.1 h2.1.1.2 h2.1.2 h2.2).2
          · cases h
    · cases h

private theorem kdecMkFwdSub_eval {s0 : Poly16} (hS0 : s0.size = 256) (v8_2 v8_1 : BitVec 128)
    {a b r : KdecFwdExpr} (h : kdecMkFwdSub a b = some r) :
    SSUB (a.eval s0 v8_2 v8_1) (b.eval s0 v8_2 v8_1) = r.eval s0 v8_2 v8_1 := by
  unfold kdecMkFwdSub at h
  split at h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, hi⟩
      simp only [Option.map_eq_some_iff] at h; rcases h with ⟨k, hFind, rfl⟩
      have ⟨hk, hcEq, hiEq⟩ := kdecFwdZetaFind_sound hFind
      simp only [KdecFwdExpr.eval, hi, ↓reduceDIte]
      exact kdec_montMul_k k hk _ _ hcEq hiEq _
    · cases h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨rfl, hlo⟩, hhi⟩
      cases hP : kdecFwdStageParams _ with
      | none => rw [hP] at h; cases h
      | some p =>
          rcases p with ⟨len, dVec, kInit⟩; rw [hP] at h; dsimp only at h
          split at h
          · rename_i h2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
            cases h; simp only [KdecFwdExpr.eval, hlo, hhi, ↓reduceDIte]
            rename_i s lo hi k
            have hst : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨
                (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1) := by
              match s with
              | 0 => cases hP; exact Or.inl ⟨rfl, rfl⟩
              | 1 => cases hP; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              | 2 => cases hP; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              | 3 => cases hP; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              | 4 => cases hP; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
              | _ + 5 => simp [kdecFwdStageParams] at hP
            have hsEq : kdecFwdStage s0 (s + 1) = (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 len kInit (kdecFwdStage s0 s)).1 := by
              match s with
              | 0 | 1 | 2 | 3 | 4 => cases hP; rfl
              | _ + 5 => simp [kdecFwdStageParams] at hP
            exact kdec_ntt_bf_sub (kdecFwdStage_size hS0 s) hsEq hst lo hi k hlo hhi h2.1.1.1 h2.1.1.2 h2.2 h2.1.2
          · cases h
    · cases h
  · cases h

private inductive KdecFwdVal where
  | u64 (v : BitVec 64) | u32 (v : BitVec 32)
  | abOff (off : Nat) | polyOff (off : Nat)
  | x19Next | x24Ptr | zetasPtr | zetasPage | zetasPageOff | jPlus1 | jVal | j512
  | vec (e : KdecFwdExpr)
  deriving DecidableEq

private def KdecFwdVal.eval (ab0 polyPtr x19Next x24Ptr zetasPtr : BitVec 64) (j : Nat)
    (s0 : Poly16) (v8_2 v8_1 : BitVec 128) : KdecFwdVal → Val
  | .u64 v => .int .w64 v
  | .u32 v => .int .w32 v
  | .abOff off => .int .w64 (ab0 + BitVec.ofNat 64 off)
  | .polyOff off => .int .w64 (polyPtr + BitVec.ofNat 64 off)
  | .x19Next => .int .w64 x19Next
  | .x24Ptr => .int .w64 x24Ptr
  | .zetasPtr => .int .w64 zetasPtr
  | .zetasPage => .int .w64 (zetasPtr &&& 0xfffffffffffff000#64)
  | .zetasPageOff => .int .w64 (zetasPtr &&& 0x0000000000000fff#64)
  | .jPlus1 => .int .w64 (BitVec.ofNat 64 (j + 1))
  | .jVal => .int .w64 (BitVec.ofNat 64 j)
  | .j512 => .int .w64 (BitVec.ofNat 64 (512 * j))
  | .vec e => .v128 (e.eval s0 v8_2 v8_1)

private def kdecFwdValIs64 : KdecFwdVal → Bool
  | .u32 _ | .vec _ => false
  | _ => true

private def kdecUpdateNat {α : Type} : List (Nat × α) → Nat → α → List (Nat × α)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if Nat.beq k' k then (k, v) :: rest else (k', v') :: kdecUpdateNat rest k v

private theorem kdec_lookupNat_updateNat {α : Type} (xs : List (Nat × α)) (k k' : Nat) (v : α) :
    lookupNat (kdecUpdateNat xs k v) k' = if k = k' then some v else lookupNat xs k' := by
  induction xs with
  | nil => by_cases h : k = k' <;> simp [kdecUpdateNat, lookupNat, Nat.beq_eq, h]
  | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩; simp only [kdecUpdateNat]
      by_cases h0 : k0 = k
      · subst h0; by_cases h : k0 = k' <;> simp [lookupNat, Nat.beq_eq, h]
      · by_cases h1 : k0 = k'
        · subst h1; simp [lookupNat, Nat.beq_eq, h0, Ne.symm h0]
        · simp [lookupNat, Nat.beq_eq, h0, h1, ih]

private def kdecFwdStepOr64 (va vb : KdecFwdVal) : Option KdecFwdVal :=
  match va, vb with
  | .u64 a, .u64 b => some (.u64 (a ||| b))
  | .u64 a, v => if a == 0#64 && kdecFwdValIs64 v then some v else none
  | v, .u64 b => if b == 0#64 && kdecFwdValIs64 v then some v else none
  | _, _ => none

private theorem kdecFwdStepOr64_eval (ab0 polyPtr x19Next x24Ptr zetasPtr : BitVec 64) (j : Nat)
    (s0 : Poly16) (v8_2 v8_1 : BitVec 128) {va vb res : KdecFwdVal}
    (h : kdecFwdStepOr64 va vb = some res) :
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .or .w64)
      [KdecFwdVal.eval ab0 polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1 va,
       KdecFwdVal.eval ab0 polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1 vb] =
      KdecFwdVal.eval ab0 polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1 res := by
  cases va <;> cases vb <;>
    simp only [kdecFwdStepOr64, kdecFwdValIs64, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h <;>
    try cases h
  all_goals
    first
    | (split at h
       · rename_i hc; rw [beq_iff_eq] at hc; subst hc; cases h
         simp [KdecFwdVal.eval, evalCorePureOp, argAt, Val.asInt, evalBinOp, BitVec.zero_or, BitVec.or_zero]
       · cases h)
    | simp [KdecFwdVal.eval, evalCorePureOp, argAt, Val.asInt, evalBinOp]

private def kdecFwdStepOp (op : Op) (senv : List KdecFwdVal) (poly : List (Nat × KdecFwdExpr)) :
    Option (List KdecFwdVal × List (Nat × KdecFwdExpr)) :=
  match op with
  | .pure (.allocaAddr 0 (.ofNat off)) [] => some (.abOff off :: senv, poly)
  | .pure (.symAddr 6 (.ofNat 0)) [] => some (.zetasPtr :: senv, poly)
  | .pure (.const .w32 v) [] => some (.u32 v :: senv, poly)
  | .pure (.const .w64 v) [] => some (.u64 v :: senv, poly)
  | .pure (.const128 c) [] => some (.vec (kdecFwdConst128Expr c) :: senv, poly)
  | .pure (.zext .w32 .w64) [a] => match senv.getD a (.u64 0#64) with | .u32 v => some (.u64 (v.zeroExtend 64) :: senv, poly) | _ => none
  | .pure (.bin .or .w32) [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .u32 va, .u32 vb => some (.u32 (va ||| vb) :: senv, poly) | _, _ => none
  | .pure (.bin .or .w64) [a, b] => (kdecFwdStepOr64 (senv.getD a (.u64 0#64)) (senv.getD b (.u64 0#64))).map fun r => (r :: senv, poly)
  | .pure (.bin .and .w64) [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with
      | .zetasPtr, .u64 k => if k == 0xfffffffffffff000#64 then some (.zetasPage :: senv, poly) else if k == 0x0000000000000fff#64 then some (.zetasPageOff :: senv, poly) else none
      | _, _ => none
  | .pure (.bin .add .w64) [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with
      | .abOff off, .u64 k => some (.abOff (off + k.toNat) :: senv, poly)
      | .polyOff off, .u64 k => some (.polyOff (off + k.toNat) :: senv, poly)
      | .zetasPage, .zetasPageOff | .zetasPageOff, .zetasPage => some (.zetasPtr :: senv, poly)
      | .u64 va, .u64 vb => some (.u64 (va + vb) :: senv, poly)
      | _, _ => none
  | .load .w128 a => match senv.getD a (.u64 0#64) with
      | .abOff off => (kdecFwdHdrLoad off).map fun e => (.vec e :: senv, poly)
      | .polyOff off => if off < 512 && off % 16 == 0 then (lookupNat poly (off / 16)).map fun e => (.vec e :: senv, poly) else none
      | _ => none
  | .store .w128 a v => match senv.getD a (.u64 0#64), senv.getD v (.u64 0#64) with
      | .polyOff off, .vec e => if off < 512 && off % 16 == 0 then some (senv, kdecUpdateNat poly (off / 16) e) else none
      | _, _ => none
  | .isaRaw id args => match id, args with
      | 5153, [a] => match senv.getD a (.u64 0#64) with | .u64 x => some (.vec (.dup16 (x.truncate 16)) :: senv, poly) | _ => none
      | 816, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => (kdecMkFwdAdd ea eb).map fun r => (.vec r :: senv, poly) | _, _ => none
      | 944, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => (kdecMkFwdSub ea eb).map fun r => (.vec r :: senv, poly) | _, _ => none
      | 819, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => (kdecMkFwdMul ea eb).map fun r => (.vec r :: senv, poly) | _, _ => none
      | 822, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => (kdecMkFwdQdmulh ea eb).map fun r => (.vec r :: senv, poly) | _, _ => none
      | 835, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => if ea == eb then some (.vec ea :: senv, poly) else none | _, _ => none
      | 25568, [a] => match senv.getD a (.u64 0#64) with | .vec ea => some (.vec (.sshr1 ea) :: senv, poly) | _ => none
      | _, _ => none
  | _ => none

private def kdecFwdStepOps : List Op → List KdecFwdVal → List (Nat × KdecFwdExpr) →
    Option (List KdecFwdVal × List (Nat × KdecFwdExpr))
  | [], senv, poly => some (senv, poly)
  | op :: rest, senv, poly =>
      (kdecFwdStepOp op senv poly).bind fun (senv', poly') => kdecFwdStepOps rest senv' poly'

private def kdecFwdRunChain : Nat → BlockId → List KdecFwdVal → List (Nat × KdecFwdExpr) →
    Option (BlockId × List KdecFwdVal × List (Nat × KdecFwdExpr))
  | 0, b, sargs, poly => some (b, sargs, poly)
  | n + 1, b, sargs, poly =>
      match kdecFn.blocks[b]? with
      | none => none
      | some blk =>
          match blk.term with
          | .br nb argVars =>
              (kdecFwdStepOps blk.ops sargs.reverse poly).bind fun (senv', poly') =>
                kdecFwdRunChain n nb (argVars.map fun v => senv'.getD v (.u64 0#64)) poly'
          | _ => none

private def kdecFwdSenv15 : List KdecFwdVal :=
  [ .vec .v8_2, .polyOff 0, .polyOff 0, .u64 0#64, .polyOff 0,
    .j512, .u64 9#64, .abOff 4288, .u64 192#64, .abOff 14560,
    .u64 2272#64, .u64 512#64, .u32 512#32, .abOff 4096, .abOff 12288,
    .jPlus1, .vec .anyV128, .abOff 4288, .u64 62209#64, .x24Ptr,
    .abOff 34864, .abOff 28496, .jVal, .abOff 28760, .x19Next ]

private def kdecFwdInitPoly : List (Nat × KdecFwdExpr) :=
  (List.range 32).map fun i => (i, .st 0 i)

private def kdecFwdB27TargetArgs : List KdecFwdVal :=
  [ .u64 0#64, .x24Ptr, .x19Next, .abOff 28760, .polyOff 0,
    .abOff 28496, .abOff 34864, .x24Ptr, .u64 62209#64, .abOff 4288,
    .vec .v8_2, .jPlus1, .zetasPtr,
    .vec (.const128 0x03020302030203020100010001000100#128), .vec (.dup16 3329#16) ]

private def kdecFwd13to26B13Br : List VarId :=
  [70, 83, 115, 114, 95, 112, 111, 8, 6, 7, 110, 109, 108, 91, 106, 69, 1, 4, 0, 5, 3, 65, 45, 49, 2, 10, 24, 12, 25, 28, 9, 81, 73]

private def kdecFwd13to26CheckCore
    (stepRes : Option (List KdecFwdVal × List (Nat × KdecFwdExpr)))
    (runFn : List KdecFwdVal → List (Nat × KdecFwdExpr) → Option (BlockId × List KdecFwdVal × List (Nat × KdecFwdExpr)))
    (br13 : List VarId) : Bool :=
  match stepRes with
  | some (senv13, poly14) =>
      let args14 := br13.map fun v => senv13.getD v (.u64 0#64)
      match runFn args14 poly14 with
      | some (27, args27, poly27) =>
          args27 == kdecFwdB27TargetArgs &&
            (List.range 32).all fun i => lookupNat poly27 i == some (.st 5 i)
      | _ => false
  | none => false

private theorem kdecFwd13to26CheckCore_elim
    {stepRes : Option (List KdecFwdVal × List (Nat × KdecFwdExpr))}
    {runFn : List KdecFwdVal → List (Nat × KdecFwdExpr) → Option (BlockId × List KdecFwdVal × List (Nat × KdecFwdExpr))}
    {br13 : List VarId}
    (h : kdecFwd13to26CheckCore stepRes runFn br13 = true) :
    ∃ senv13 poly14 poly27,
      stepRes = some (senv13, poly14) ∧
      runFn (br13.map fun v => senv13.getD v (.u64 0#64)) poly14 = some (27, kdecFwdB27TargetArgs, poly27) ∧
      (∀ i ∈ List.range 32, lookupNat poly27 i = some (.st 5 i)) := by
  unfold kdecFwd13to26CheckCore at h
  cases h1 : stepRes with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨senv13, poly14⟩; rw [h1] at h; dsimp only at h
    cases h2 : runFn (br13.map fun v => senv13.getD v (.u64 0#64)) poly14 with
    | none => rw [h2] at h; cases h
    | some r2 =>
      rcases r2 with ⟨bEnd, args27, poly27⟩; rw [h2] at h
      split at h
      · rename_i args27' poly27' hEq
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        rcases h with ⟨rfl, hSlots⟩
        exact ⟨senv13, poly14, poly27, rfl, h2, hSlots⟩
      · cases h

private def kdecFwdStepOpFE (op : Op) (fe : KdecChunkEnv KdecFwdVal) (poly : KdecArr32 (Option KdecFwdExpr)) :
    Option (KdecChunkEnv KdecFwdVal × KdecArr32 (Option KdecFwdExpr)) :=
  match op with
  | .pure (.allocaAddr 0 (.ofNat off)) [] => some (fe.push (.abOff off), poly)
  | .pure (.symAddr 6 (.ofNat 0)) [] => some (fe.push .zetasPtr, poly)
  | .pure (.const .w32 v) [] => some (fe.push (.u32 v), poly)
  | .pure (.const .w64 v) [] => some (fe.push (.u64 v), poly)
  | .pure (.const128 c) [] => some (fe.push (.vec (kdecFwdConst128Expr c)), poly)
  | .pure (.zext .w32 .w64) [a] => match fe.getD a (.u64 0#64) with | .u32 v => some (fe.push (.u64 (v.zeroExtend 64)), poly) | _ => none
  | .pure (.bin .or .w32) [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .u32 va, .u32 vb => some (fe.push (.u32 (va ||| vb)), poly) | _, _ => none
  | .pure (.bin .or .w64) [a, b] => (kdecFwdStepOr64 (fe.getD a (.u64 0#64)) (fe.getD b (.u64 0#64))).map fun r => (fe.push r, poly)
  | .pure (.bin .and .w64) [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with
      | .zetasPtr, .u64 k => if k == 0xfffffffffffff000#64 then some (fe.push .zetasPage, poly) else if k == 0x0000000000000fff#64 then some (fe.push .zetasPageOff, poly) else none
      | _, _ => none
  | .pure (.bin .add .w64) [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with
      | .abOff off, .u64 k => some (fe.push (.abOff (off + k.toNat)), poly)
      | .polyOff off, .u64 k => some (fe.push (.polyOff (off + k.toNat)), poly)
      | .zetasPage, .zetasPageOff | .zetasPageOff, .zetasPage => some (fe.push .zetasPtr, poly)
      | .u64 va, .u64 vb => some (fe.push (.u64 (va + vb)), poly)
      | _, _ => none
  | .load .w128 a => match fe.getD a (.u64 0#64) with
      | .abOff off => (kdecFwdHdrLoad off).map fun e => (fe.push (.vec e), poly)
      | .polyOff off => if off < 512 && off % 16 == 0 then (poly.get (off / 16) none).map fun e => (fe.push (.vec e), poly) else none
      | _ => none
  | .store .w128 a v => match fe.getD a (.u64 0#64), fe.getD v (.u64 0#64) with
      | .polyOff off, .vec e => if off < 512 && off % 16 == 0 then some (fe, poly.set (off / 16) (some e)) else none
      | _, _ => none
  | .isaRaw id args => match id, args with
      | 5153, [a] => match fe.getD a (.u64 0#64) with | .u64 x => some (fe.push (.vec (.dup16 (x.truncate 16))), poly) | _ => none
      | 816, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => (kdecMkFwdAdd ea eb).map fun r => (fe.push (.vec r), poly) | _, _ => none
      | 944, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => (kdecMkFwdSub ea eb).map fun r => (fe.push (.vec r), poly) | _, _ => none
      | 819, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => (kdecMkFwdMul ea eb).map fun r => (fe.push (.vec r), poly) | _, _ => none
      | 822, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => (kdecMkFwdQdmulh ea eb).map fun r => (fe.push (.vec r), poly) | _, _ => none
      | 835, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => if ea == eb then some (fe.push (.vec ea), poly) else none | _, _ => none
      | 25568, [a] => match fe.getD a (.u64 0#64) with | .vec ea => some (fe.push (.vec (.sshr1 ea)), poly) | _ => none
      | _, _ => none
  | _ => none

private def kdecFwdStepOpsFE : List Op → KdecChunkEnv KdecFwdVal → KdecArr32 (Option KdecFwdExpr) →
    Option (KdecChunkEnv KdecFwdVal × KdecArr32 (Option KdecFwdExpr))
  | [], fe, poly => some (fe, poly)
  | op :: rest, fe, poly =>
      match kdecFwdStepOpFE op fe poly with
      | none => none
      | some (fe', poly') => kdecFwdStepOpsFE rest fe' poly'

private def kdecFwdRunChainFE : Nat → BlockId → List KdecFwdVal → KdecArr32 (Option KdecFwdExpr) →
    Option (BlockId × List KdecFwdVal × KdecArr32 (Option KdecFwdExpr))
  | 0, b, sargs, poly => some (b, sargs, poly)
  | n + 1, b, sargs, poly =>
      match kdecBlkTree.get? b with
      | none => none
      | some blk =>
          match blk.term with
          | .br nb argVars =>
              match kdecFwdStepOpsFE blk.ops (KdecChunkEnv.empty.pushList sargs) poly with
              | none => none
              | some (fe', poly') =>
                  kdecFwdRunChainFE n nb (argVars.map fun v => fe'.getD v (.u64 0#64)) poly'
          | _ => none

private def kdecFwdArrMatch (arr : KdecArr32 (Option KdecFwdExpr)) (poly : List (Nat × KdecFwdExpr)) : Prop :=
  ∀ k, k < 32 → arr.get k none = lookupNat poly k

private theorem kdecFwdStepOpFE_sound {op : Op} {fe fe' : KdecChunkEnv KdecFwdVal}
    {arr arr' : KdecArr32 (Option KdecFwdExpr)} {poly : List (Nat × KdecFwdExpr)}
    (hWf : fe.top.length = fe.topLen) (hM : kdecFwdArrMatch arr poly)
    (hStep : kdecFwdStepOpFE op fe arr = some (fe', arr')) :
    ∃ poly', fe'.top.length = fe'.topLen ∧ kdecFwdArrMatch arr' poly' ∧
      kdecFwdStepOp op fe.toList poly = some (fe'.toList, poly') := by
  have hGet : ∀ v, fe.getD v (.u64 0#64) = fe.toList.getD v (.u64 0#64) :=
    fun v => KdecChunkEnv.getD_eq hWf v _
  cases op with
  | pure p argVars =>
    cases p with
    | allocaAddr slot off =>
      cases slot <;> cases off <;> cases argVars <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; rfl⟩
    | symAddr s off =>
      by_cases h : s = 6 ∧ off = .ofNat 0 ∧ argVars = []
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [kdecFwdStepOpFE, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
        exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; rfl⟩
      · unfold kdecFwdStepOpFE at hStep
        split at hStep <;> simp_all
    | const w v =>
      cases w <;> cases argVars <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      all_goals
        simp only [kdecFwdStepOpFE, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
        exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; rfl⟩
    | const128 c =>
      cases argVars <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; rfl⟩
    | zext w1 w2 =>
      cases w1 <;> cases w2 <;> rcases argVars with _ | ⟨a, _ | _⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> cases hStep
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecFwdStepOp]; rw [hA]⟩
    | bin bop w =>
      cases bop <;> cases w <;> rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      · simp only [kdecFwdStepOpFE, hGet] at hStep
        cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> try cases hStep
        all_goals cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> cases hStep
        all_goals exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecFwdStepOp]; rw [hA, hB]⟩
      · simp only [kdecFwdStepOpFE, hGet] at hStep
        cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> try cases hStep
        cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> try cases hStep
        dsimp only at hStep
        split at hStep
        · rename_i h1; injection hStep with hP; injection hP with h1' h2'; subst h1'; subst h2'
          exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecFwdStepOp]; rw [hA, hB]; simp only [h1, ↓reduceIte]⟩
        · split at hStep
          · rename_i h1 h2; injection hStep with hP; injection hP with h1' h2'; subst h1'; subst h2'
            exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecFwdStepOp]; rw [hA, hB]; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]⟩
          · cases hStep
      · simp only [kdecFwdStepOpFE, hGet] at hStep
        cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> try cases hStep
        cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> cases hStep
        exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecFwdStepOp]; rw [hA, hB]⟩
      · simp only [kdecFwdStepOpFE, hGet] at hStep
        cases hO : kdecFwdStepOr64 (fe.toList.getD a (.u64 0#64)) (fe.toList.getD b (.u64 0#64)) with
        | none => rw [hO] at hStep; cases hStep
        | some r =>
          rw [hO] at hStep; cases hStep
          exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecFwdStepOp]; rw [hO]; rfl⟩
    | _ => simp [kdecFwdStepOpFE] at hStep
  | load w a =>
    cases w <;> try (simp [kdecFwdStepOpFE] at hStep; done)
    simp only [kdecFwdStepOpFE, hGet] at hStep
    cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> try cases hStep
    · rename_i off
      dsimp only at hStep
      cases hL : kdecFwdHdrLoad off with
      | none => rw [hL] at hStep; cases hStep
      | some e =>
        rw [hL] at hStep; cases hStep
        exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecFwdStepOp]; rw [hA]; dsimp only; rw [hL]; rfl⟩
    · rename_i off
      dsimp only at hStep
      split at hStep
      · rename_i hCond
        have hLt32 : off / 16 < 32 := by
          have ⟨h1, _⟩ : off < 512 ∧ off % 16 = 0 := by simpa [Bool.and_eq_true] using hCond
          omega
        rw [hM (off / 16) hLt32] at hStep
        cases hL : lookupNat poly (off / 16) with
        | none => rw [hL] at hStep; cases hStep
        | some e =>
          rw [hL] at hStep; cases hStep
          exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecFwdStepOp]; rw [hA]; simp only [hCond, ↓reduceIte, hL]; rfl⟩
      · cases hStep
  | store w a v =>
    cases w <;> try (simp [kdecFwdStepOpFE] at hStep; done)
    simp only [kdecFwdStepOpFE, hGet] at hStep
    cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> try cases hStep
    cases hV : fe.toList.getD v (.u64 0#64) <;> rw [hV] at hStep <;> try cases hStep
    rename_i off e; dsimp only at hStep
    split at hStep
    · rename_i hCond; injection hStep with hP; injection hP with h1' h2'; subst h1'; subst h2'
      have hLt32 : off / 16 < 32 := by
        have ⟨h1, _⟩ : off < 512 ∧ off % 16 = 0 := by simpa [Bool.and_eq_true] using hCond
        omega
      refine ⟨kdecUpdateNat poly (off / 16) e, hWf, fun k hk => ?_, by dsimp only [kdecFwdStepOp]; rw [hA, hV]; simp only [hCond, ↓reduceIte]⟩
      rw [KdecArr32.get_set _ _ _ _ _ hLt32, kdec_lookupNat_updateNat]
      by_cases hEq : off / 16 = k <;> simp [hEq, hM k hk]
    · cases hStep
  | isaRaw id args =>
    by_cases h5153 : id = 5153
    · subst h5153
      rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> cases hStep
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; simp only [kdecFwdStepOp]; rw [hA]⟩
    by_cases h816 : id = 816
    · subst h816
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> (try cases hStep)
      rename_i ea eb; dsimp only at hStep
      cases hR : kdecMkFwdAdd ea eb <;> rw [hR] at hStep <;> cases hStep
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; simp only [kdecFwdStepOp]; rw [hA, hB]; dsimp only; rw [hR]; rfl⟩
    by_cases h944 : id = 944
    · subst h944
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> (try cases hStep)
      rename_i ea eb; dsimp only at hStep
      cases hR : kdecMkFwdSub ea eb <;> rw [hR] at hStep <;> cases hStep
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; simp only [kdecFwdStepOp]; rw [hA, hB]; dsimp only; rw [hR]; rfl⟩
    by_cases h819 : id = 819
    · subst h819
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> (try cases hStep)
      rename_i ea eb; dsimp only at hStep
      cases hR : kdecMkFwdMul ea eb <;> rw [hR] at hStep <;> cases hStep
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; simp only [kdecFwdStepOp]; rw [hA, hB]; dsimp only; rw [hR]; rfl⟩
    by_cases h822 : id = 822
    · subst h822
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> (try cases hStep)
      rename_i ea eb; dsimp only at hStep
      cases hR : kdecMkFwdQdmulh ea eb <;> rw [hR] at hStep <;> cases hStep
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; simp only [kdecFwdStepOp]; rw [hA, hB]; dsimp only; rw [hR]; rfl⟩
    by_cases h835 : id = 835
    · subst h835
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> (try cases hStep)
      rename_i ea eb; dsimp only at hStep
      split at hStep <;> [skip; cases hStep]; rename_i hEq; injection hStep with hP; injection hP with h1' h2'; subst h1'; subst h2'
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; simp only [kdecFwdStepOp]; rw [hA, hB]; simp only [hEq, ↓reduceIte]⟩
    by_cases h25568 : id = 25568
    · subst h25568
      rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [kdecFwdStepOpFE] at hStep; done)
      simp only [kdecFwdStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> cases hStep
      exact ⟨poly, KdecChunkEnv.wf_push hWf _, hM, by rw [KdecChunkEnv.toList_push]; simp only [kdecFwdStepOp]; rw [hA]⟩
    simp only [kdecFwdStepOpFE] at hStep
    split at hStep <;> simp_all
  | _ => simp [kdecFwdStepOpFE] at hStep

private theorem kdecFwdStepOpsFE_sound {ops : List Op} {fe fe' : KdecChunkEnv KdecFwdVal}
    {arr arr' : KdecArr32 (Option KdecFwdExpr)} {poly : List (Nat × KdecFwdExpr)}
    (hWf : fe.top.length = fe.topLen) (hM : kdecFwdArrMatch arr poly)
    (hStep : kdecFwdStepOpsFE ops fe arr = some (fe', arr')) :
    ∃ poly', fe'.top.length = fe'.topLen ∧ kdecFwdArrMatch arr' poly' ∧
      kdecFwdStepOps ops fe.toList poly = some (fe'.toList, poly') := by
  induction ops generalizing fe arr poly with
  | nil => cases hStep; exact ⟨poly, hWf, hM, rfl⟩
  | cons op rest ih =>
    simp only [kdecFwdStepOpsFE] at hStep
    cases h1 : kdecFwdStepOpFE op fe arr with
    | none => rw [h1] at hStep; cases hStep
    | some p =>
      rcases p with ⟨fe1, arr1⟩; rw [h1] at hStep
      obtain ⟨poly1, hWf1, hM1, hOp1⟩ := kdecFwdStepOpFE_sound hWf hM h1
      obtain ⟨poly', hWf', hM', hRest⟩ := ih hWf1 hM1 hStep
      exact ⟨poly', hWf', hM', by simp only [kdecFwdStepOps, hOp1, Option.bind_some, hRest]⟩

private theorem kdecFwdRunChainFE_sound {n : Nat} {b bEnd : BlockId}
    {sargs sargsEnd : List KdecFwdVal} {arr arrEnd : KdecArr32 (Option KdecFwdExpr)}
    {poly : List (Nat × KdecFwdExpr)}
    (hM : kdecFwdArrMatch arr poly)
    (hRun : kdecFwdRunChainFE n b sargs arr = some (bEnd, sargsEnd, arrEnd)) :
    ∃ polyEnd, kdecFwdArrMatch arrEnd polyEnd ∧
      kdecFwdRunChain n b sargs poly = some (bEnd, sargsEnd, polyEnd) := by
  induction n generalizing b sargs arr poly with
  | zero => cases hRun; exact ⟨poly, hM, rfl⟩
  | succ k ih =>
    simp only [kdecFwdRunChainFE] at hRun
    cases hBlk : kdecBlkTree.get? b with
    | none => rw [hBlk] at hRun; cases hRun
    | some blk =>
      rw [hBlk] at hRun; dsimp only at hRun
      cases hTerm : blk.term with
      | br nb argVars =>
        rw [hTerm] at hRun; dsimp only at hRun
        cases hSt : kdecFwdStepOpsFE blk.ops (KdecChunkEnv.empty.pushList sargs) arr with
        | none => rw [hSt] at hRun; cases hRun
        | some p =>
          rcases p with ⟨fe1, arr1⟩; rw [hSt] at hRun; dsimp only at hRun
          have hWf0 : (KdecChunkEnv.empty.pushList sargs).top.length = (KdecChunkEnv.empty.pushList sargs).topLen :=
            KdecChunkEnv.wf_pushList rfl sargs
          have hTo0 : (KdecChunkEnv.empty.pushList sargs).toList = sargs.reverse := by
            rw [KdecChunkEnv.toList_pushList]; exact List.append_nil _
          obtain ⟨poly1, hWf1, hM1, hOps1⟩ := kdecFwdStepOpsFE_sound hWf0 hM hSt
          rw [hTo0] at hOps1
          have hArgsEq : (argVars.map fun v => fe1.getD v (.u64 0#64)) = (argVars.map fun v => fe1.toList.getD v (.u64 0#64)) :=
            List.map_congr_left fun v _ => KdecChunkEnv.getD_eq hWf1 v _
          rw [hArgsEq] at hRun
          obtain ⟨polyEnd, hMEnd, hRest⟩ := ih hM1 hRun
          refine ⟨polyEnd, hMEnd, ?_⟩
          simp only [kdecFwdRunChain, kdecBlk_eq_tree, hBlk, hTerm, hOps1, Option.bind_some, hRest]
      | _ => rw [hTerm] at hRun; cases hRun

private def kdecFwdInitPolyArr : KdecArr32 (Option KdecFwdExpr) :=
  { c0 := ⟨some (.st 0 0), some (.st 0 1), some (.st 0 2), some (.st 0 3),
           some (.st 0 4), some (.st 0 5), some (.st 0 6), some (.st 0 7)⟩,
    c1 := ⟨some (.st 0 8), some (.st 0 9), some (.st 0 10), some (.st 0 11),
           some (.st 0 12), some (.st 0 13), some (.st 0 14), some (.st 0 15)⟩,
    c2 := ⟨some (.st 0 16), some (.st 0 17), some (.st 0 18), some (.st 0 19),
           some (.st 0 20), some (.st 0 21), some (.st 0 22), some (.st 0 23)⟩,
    c3 := ⟨some (.st 0 24), some (.st 0 25), some (.st 0 26), some (.st 0 27),
           some (.st 0 28), some (.st 0 29), some (.st 0 30), some (.st 0 31)⟩ }

private theorem kdecFwdInitPolyArr_match : kdecFwdArrMatch kdecFwdInitPolyArr kdecFwdInitPoly := by
  intro k hk
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

private def kdecFwd13to26Check : Bool :=
  kdecFwd13to26CheckCore
    (kdecFwdStepOps ((kdecBlk 13).ops.drop 15) kdecFwdSenv15 kdecFwdInitPoly)
    (kdecFwdRunChain 13 14)
    kdecFwd13to26B13Br

private def kdecFwd13to26CheckFE : Bool :=
  match kdecFwdStepOpsFE ((kdecBlk 13).ops.drop 15) (KdecChunkEnv.ofListRev kdecFwdSenv15) kdecFwdInitPolyArr with
  | some (fe13, arr14) =>
      let args14 := kdecFwd13to26B13Br.map fun v => fe13.getD v (.u64 0#64)
      match kdecFwdRunChainFE 13 14 args14 arr14 with
      | some (27, args27, arr27) =>
          args27 == kdecFwdB27TargetArgs &&
            (List.range 32).all fun i => arr27.get i none == some (.st 5 i)
      | _ => false
  | none => false

private theorem kdecFwd13to26Check_of_FE (h : kdecFwd13to26CheckFE = true) :
    kdecFwd13to26Check = true := by
  unfold kdecFwd13to26CheckFE at h
  cases h1 : kdecFwdStepOpsFE ((kdecBlk 13).ops.drop 15) (KdecChunkEnv.ofListRev kdecFwdSenv15) kdecFwdInitPolyArr with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨fe13, arr14⟩; rw [h1] at h; dsimp only at h
    obtain ⟨poly14, hWf13, hM14, hOps13⟩ := kdecFwdStepOpsFE_sound (KdecChunkEnv.wf_ofListRev _) kdecFwdInitPolyArr_match h1
    rw [KdecChunkEnv.toList_ofListRev] at hOps13
    have hArgs14 : (kdecFwd13to26B13Br.map fun v => fe13.getD v (.u64 0#64)) =
        (kdecFwd13to26B13Br.map fun v => fe13.toList.getD v (.u64 0#64)) :=
      List.map_congr_left fun v _ => KdecChunkEnv.getD_eq hWf13 v _
    rw [hArgs14] at h
    cases h2 : kdecFwdRunChainFE 13 14 (kdecFwd13to26B13Br.map fun v => fe13.toList.getD v (.u64 0#64)) arr14 with
    | none => rw [h2] at h; cases h
    | some r2 =>
      rcases r2 with ⟨bEnd, args27, arr27⟩; rw [h2] at h
      split at h
      · rename_i args27' arr27' hEq
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        obtain ⟨poly27, hM27, hRun⟩ := kdecFwdRunChainFE_sound hM14 h2
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        rcases h with ⟨hArgs27, hAll⟩
        unfold kdecFwd13to26Check kdecFwd13to26CheckCore
        rw [hOps13]; simp only; rw [hRun]; simp only
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        exact ⟨hArgs27, fun i hi => by rw [← hM27 i (List.mem_range.mp hi)]; exact hAll i hi⟩
      · cases h

set_option maxRecDepth 2048 in
private theorem kdec_fwd13to26_ok : kdecFwd13to26Check = true := kdecFwd13to26Check_of_FE rfl

private def kdecFwdPolyMatches (s0 : Poly16) (v8_2 v8_1 : BitVec 128)
    (poly : List (Nat × KdecFwdExpr)) (bs : List (BitVec 8)) : Prop :=
  bs.length = 512 ∧
  ∀ k e, lookupNat poly k = some e → k < 32 →
    (bs.drop (16 * k)).take 16 = Arm64.leBytes128 (e.eval s0 v8_2 v8_1)

private theorem kdec_bufCell_read128_off {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hOff : off + 16 ≤ bs.length) (hLen : bs.length ≤ 2 ^ 64)
    (hSl : (bs.drop off).take 16 = Arm64.leBytes128 v) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w128 = some (.v128 v) := by
  have hSub : (base + BitVec.ofNat 64 off - base).toNat = off := by
    rw [show base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off by bv_solve,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BufCell.read, hSub, MemW.bytes, hOff, hLen, and_self, ↓reduceIte, hSl]
  exact congrArg some (Val.decodeLE_encodeLE (w := .w128) (v := .v128 v) rfl)

private theorem kdec_raw_step_cons {α β : Type} {ev : β → Val} {senv : List β} {v : β}
    {m : BufMem} {id : RawId} {argVars : List VarId} {rest : List PromotedOp}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hRaw : evalMlKemRaw id (envGetList (senv.map ev) argVars) = some [ev v])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest ((v :: senv).map ev) rs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) (senv.map ev) rs k) Q arm64BufRawSem := by
  obtain ⟨_, _, _, hTab, hDet⟩ := evalMlKemRaw_sound id _ [ev v] hRaw
  refine BufFuncMReaches.isaRaw_det1 hTab (fun outs' ⟨c, hRel⟩ => hDet c outs' hRel) ?_
  simpa only [List.reverse_singleton, List.singleton_append, ← List.map_cons] using hCont

private theorem kdec_poly_updateSlot_matches {α : Type} {evalE : α → BitVec 128}
    {poly : List (Nat × α)} {polyBs : List (BitVec 8)} {off : Nat} {e : α}
    (hLen : polyBs.length = 512) (hOff : off + 16 ≤ 512) (hMod : off % 16 = 0)
    (hSlots : ∀ k e', lookupNat poly k = some e' → k < 32 →
      (polyBs.drop (16 * k)).take 16 = Arm64.leBytes128 (evalE e')) :
    (updateBytes polyBs off (Arm64.leBytes128 (evalE e))).length = 512 ∧
    ∀ k' e', lookupNat (kdecUpdateNat poly (off / 16) e) k' = some e' → k' < 32 →
      ((updateBytes polyBs off (Arm64.leBytes128 (evalE e))).drop (16 * k')).take 16 =
        Arm64.leBytes128 (evalE e') := by
  have hP : (Arm64.leBytes128 (evalE e)).length = 16 := AtomSep.Pure.leBytes128_length _
  refine ⟨by rw [updateBytes_length (by omega), hLen], fun k' e' hLk hk' => ?_⟩
  rw [kdec_lookupNat_updateNat] at hLk
  by_cases hEq : off / 16 = k'
  · subst hEq; simp only [↓reduceIte, Option.some.injEq] at hLk; subst hLk
    rw [show 16 * (off / 16) = off by omega, ← hP]
    exact MlKemV5SymEngine.updateBytes_slice_eq (by omega)
  · simp only [hEq, ↓reduceIte] at hLk
    rw [MlKemV5SymEngine.updateBytes_slice_disjoint (by omega) (by rw [hP]; omega)]
    exact hSlots k' e' hLk hk'

private theorem kdec_bufFuncMReaches_fwdStepOps
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {sretPtr skPtr ctPtr polyPtr x19Next x24Ptr zetasPtr : BitVec 64} {j : Nat}
    {s0 : Poly16} {v8_2 v8_1 : BitVec 128} {hdr : List (BitVec 8)}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List KdecFwdVal} {poly poly' : List (Nat × KdecFwdExpr)}
    {rs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hS0 : s0.size = 256) (hSym6 : symAddr 6 = zetasPtr)
    (hHdr : KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr)
    (hStep : kdecFwdStepOps ops senv poly = some (senv', poly')) :
    ∀ {polyBs : List (BitVec 8)},
      kdecFwdPolyMatches s0 v8_2 v8_1 poly polyBs →
      (∀ polyBs', kdecFwdPolyMatches s0 v8_2 v8_1 poly' polyBs' →
        BufFuncMReaches [.init (ab 0) .full hdr, .init polyPtr .full polyBs']
          (evalPromotedOps symAddr ab tls rest
            (senv'.map (KdecFwdVal.eval (ab 0) polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1)) rs k)
          Q arm64BufRawSem) →
      BufFuncMReaches [.init (ab 0) .full hdr, .init polyPtr .full polyBs]
        (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
          (senv.map (KdecFwdVal.eval (ab 0) polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1)) rs k)
        Q arm64BufRawSem := by
  set ev := KdecFwdVal.eval (ab 0) polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1
  have hGet (se : List KdecFwdVal) (idx : Nat) : envGet (se.map ev) idx = ev (se.getD idx (.u64 0#64)) := by
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_map]; cases se[idx]? <;> rfl
  induction ops generalizing senv poly with
  | nil => intro polyBs hM hCont; cases hStep; exact hCont polyBs hM
  | cons op tl ih =>
      intro polyBs hM hCont
      simp only [kdecFwdStepOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨se1, p1⟩, hOp, hRest⟩
      simp only [List.map_cons, List.cons_append]
      cases op with
      | pure p argVars =>
          dsimp only [evalPromotedOps]
          cases p with
          | allocaAddr slot off =>
              cases slot <;> cases off <;> cases argVars <;> simp [kdecFwdStepOp] at hOp
              rename_i n; rcases hOp with ⟨rfl, rfl⟩
              rw [show evalCorePureOp symAddr ab tls (.allocaAddr 0 (.ofNat n)) (envGetList (senv.map ev) []) = ev (.abOff n) by simp [evalCorePureOp, ev, KdecFwdVal.eval], ← List.map_cons]
              exact ih hRest hM hCont
          | symAddr sid off =>
              rcases sid with _ | _ | _ | _ | _ | _ | _ | sid <;> try (simp only [kdecFwdStepOp] at hOp; cases hOp)
              cases off <;> try (simp only [kdecFwdStepOp] at hOp; cases hOp)
              rename_i o; cases o <;> try (simp only [kdecFwdStepOp] at hOp; cases hOp)
              cases argVars <;> simp only [kdecFwdStepOp] at hOp <;> cases hOp
              rw [show evalCorePureOp symAddr ab tls (.symAddr 6 (.ofNat 0)) (envGetList (senv.map ev) []) = ev .zetasPtr by simp [evalCorePureOp, ev, KdecFwdVal.eval, hSym6], ← List.map_cons]
              exact ih hRest hM hCont
          | const w v =>
              cases w <;> cases argVars <;> simp only [kdecFwdStepOp] at hOp <;> cases hOp <;> exact ih hRest hM hCont
          | const128 c =>
              cases argVars <;> simp only [kdecFwdStepOp] at hOp <;> cases hOp
              rw [show evalCorePureOp symAddr ab tls (.const128 c) (envGetList (senv.map ev) []) = ev (.vec (kdecFwdConst128Expr c)) by simp [evalCorePureOp, ev, KdecFwdVal.eval, kdecFwdConst128Expr_eval], ← List.map_cons]
              exact ih hRest hM hCont
          | zext w1 w2 =>
              cases w1 <;> cases w2 <;> rcases argVars with _ | ⟨a, _ | _⟩ <;> (dsimp only [kdecFwdStepOp] at hOp; try cases hOp)
              cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> dsimp only at hOp <;> cases hOp
              rename_i u
              rw [show evalCorePureOp symAddr ab tls (.zext .w32 .w64) (envGetList (senv.map ev) [a]) = ev (.u64 (BitVec.zeroExtend 64 u)) by simp only [envGetList, List.map_cons, List.map_nil, hGet, hA]; simp [evalCorePureOp, ev, KdecFwdVal.eval, argAt, Val.asInt], ← List.map_cons]
              exact ih hRest hM hCont
          | bin bop w =>
              cases bop <;> cases w <;> rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> (dsimp only [kdecFwdStepOp] at hOp; try cases hOp)
              · cases hA : senv.getD a (.u64 0#64) <;> cases hB : senv.getD b (.u64 0#64) <;>
                  rw [hA] at hOp <;> rw [hB] at hOp <;> dsimp only at hOp <;> cases hOp
                all_goals
                  have hRes := ih hRest hM hCont; rw [List.map_cons] at hRes; convert hRes using 3
                  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, hGet, hA, hB,
                    ev, KdecFwdVal.eval, argAt, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, evalBinOp]
                all_goals
                  first
                    | (congr 1; rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq])
                    | (congr 1; exact MlKemV5SymEngine.bv64_page_add_off _)
                    | (congr 1; rw [BitVec.add_comm]; exact MlKemV5SymEngine.bv64_page_add_off _)
              · cases hA : senv.getD a (.u64 0#64) <;> cases hB : senv.getD b (.u64 0#64) <;>
                  rw [hA] at hOp <;> rw [hB] at hOp <;> dsimp only at hOp <;> try cases hOp
                split at hOp
                · rename_i hEq; cases hOp; have hk := beq_iff_eq.mp hEq; subst hk
                  rw [show evalCorePureOp symAddr ab tls (.bin .and .w64) (envGetList (senv.map ev) [a, b]) = ev .zetasPage by simp only [envGetList, List.map_cons, List.map_nil, hGet, hA, hB]; simp [evalCorePureOp, ev, KdecFwdVal.eval, argAt, Val.asInt, evalBinOp], ← List.map_cons]
                  exact ih hRest hM hCont
                · split at hOp <;> [skip; cases hOp]
                  rename_i _ hEq; cases hOp; have hk := beq_iff_eq.mp hEq; subst hk
                  rw [show evalCorePureOp symAddr ab tls (.bin .and .w64) (envGetList (senv.map ev) [a, b]) = ev .zetasPageOff by simp only [envGetList, List.map_cons, List.map_nil, hGet, hA, hB]; simp [evalCorePureOp, ev, KdecFwdVal.eval, argAt, Val.asInt, evalBinOp], ← List.map_cons]
                  exact ih hRest hM hCont
              · cases hA : senv.getD a (.u64 0#64) <;> cases hB : senv.getD b (.u64 0#64) <;>
                  rw [hA] at hOp <;> rw [hB] at hOp <;> dsimp only at hOp <;> cases hOp
                rename_i x y
                rw [show evalCorePureOp symAddr ab tls (.bin .or .w32) (envGetList (senv.map ev) [a, b]) = ev (.u32 (x ||| y)) by simp only [envGetList, List.map_cons, List.map_nil, hGet, hA, hB]; simp [evalCorePureOp, ev, KdecFwdVal.eval, argAt, Val.asInt, evalBinOp], ← List.map_cons]
                exact ih hRest hM hCont
              · simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨res, hOr, hEq⟩; cases hEq
                have hEv : evalCorePureOp symAddr ab tls (.bin .or .w64) (envGetList (senv.map ev) [a, b]) = ev res := by
                  simpa only [envGetList, List.map_cons, List.map_nil, hGet, evalCorePureOp] using
                    kdecFwdStepOr64_eval (ab 0) polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1 hOr
                rw [hEv, ← List.map_cons]; exact ih hRest hM hCont
          | _ => dsimp only [kdecFwdStepOp] at hOp; cases hOp
      | load w a =>
          cases w <;> (dsimp only [kdecFwdStepOp] at hOp; try cases hOp)
          cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> dsimp only at hOp <;> try cases hOp
          · rename_i off; simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨e, hLd, hEq⟩; cases hEq
            have ⟨_, hLe, hSl⟩ := hHdr.fwd_consts off (e.eval s0 v8_2 v8_1) (kdecFwdHdrLoad_mem hLd)
            dsimp only [evalPromotedOps]
            refine buf_step_load_at 0 (by rw [hGet, hA]; rfl) rfl
              (show (BufCell.init (ab 0) .full hdr).read (ab 0 + BitVec.ofNat 64 off) .w128 = some (ev (.vec e)) from
                kdec_bufCell_read128_off (by rw [hHdr.s1.len]; exact hLe) (by rw [hHdr.s1.len]; omega) hSl) ?_
            rw [← List.map_cons]; exact ih hRest hM hCont
          · rename_i off; split at hOp <;> try cases hOp
            rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
            simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨e, hLk, hEq⟩; cases hEq
            have hSl := hM.2 (off / 16) e hLk (by omega); rw [show 16 * (off / 16) = off by omega] at hSl
            dsimp only [evalPromotedOps]
            refine buf_step_load_at 1 (by rw [hGet, hA]; rfl) rfl
              (show (BufCell.init polyPtr .full polyBs).read (polyPtr + BitVec.ofNat 64 off) .w128 = some (ev (.vec e)) from
                kdec_bufCell_read128_off (by rw [hM.1]; omega) (by rw [hM.1]; omega) hSl) ?_
            rw [← List.map_cons]; exact ih hRest hM hCont
      | store w a v =>
          cases w <;> (dsimp only [kdecFwdStepOp] at hOp; try cases hOp)
          cases hA : senv.getD a (.u64 0#64) <;> cases hV : senv.getD v (.u64 0#64) <;>
            rw [hA] at hOp <;> rw [hV] at hOp <;> dsimp only at hOp <;> try cases hOp
          rename_i off e; split at hOp <;> cases hOp
          rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
          have hWr : (BufCell.init polyPtr .full polyBs).write (polyPtr + BitVec.ofNat 64 off) .w128 (ev (.vec e)) =
              some [.init polyPtr .full (updateBytes polyBs off (Arm64.leBytes128 (e.eval s0 v8_2 v8_1)))] := by
            simpa only [Val.encodeLE, Val.as128, ev, KdecFwdVal.eval] using
              bufCell_write_init_off polyPtr polyBs off .w128 (ev (.vec e)) (by rw [hM.1]; omega) (by rw [hM.1]; simp only [MemW.bytes]; omega)
          dsimp only [evalPromotedOps]
          refine buf_step_store_at 1 (by rw [hGet, hA]; rfl) (by rw [hGet, hV]) rfl hWr ?_
          exact ih hRest (kdec_poly_updateSlot_matches hM.1 (by omega) hCond.2 hM.2) hCont
      | isaRaw id argVars =>
          cases id with
          | zero => dsimp only [kdecFwdStepOp] at hOp; cases hOp
          | succ n =>
              dsimp only [kdecFwdStepOp] at hOp; split at hOp
              · rename_i a hId; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> dsimp only at hOp <;> cases hOp
                exact kdec_raw_step_cons (by rw [hId]; simp only [envGetList, List.map_cons, List.map_nil, hGet, hA]; rfl) (ih hRest hM hCont)
              · rename_i a b hId; cases hA : senv.getD a (.u64 0#64) <;> cases hB : senv.getD b (.u64 0#64) <;> rw [hA] at hOp <;> rw [hB] at hOp <;> dsimp only at hOp <;> try cases hOp
                simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨r, hR, hEq⟩; cases hEq
                exact kdec_raw_step_cons (by rw [hId]; simp only [envGetList, List.map_cons, List.map_nil, hGet, hA, hB, ev, KdecFwdVal.eval, evalMlKemRaw, ← kdecMkFwdAdd_eval hS0 v8_2 v8_1 hR]) (ih hRest hM hCont)
              · rename_i a b hId; cases hA : senv.getD a (.u64 0#64) <;> cases hB : senv.getD b (.u64 0#64) <;> rw [hA] at hOp <;> rw [hB] at hOp <;> dsimp only at hOp <;> try cases hOp
                simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨r, hR, hEq⟩; cases hEq
                exact kdec_raw_step_cons (by rw [hId]; simp only [envGetList, List.map_cons, List.map_nil, hGet, hA, hB, ev, KdecFwdVal.eval, evalMlKemRaw, ← kdecMkFwdSub_eval hS0 v8_2 v8_1 hR]) (ih hRest hM hCont)
              · rename_i a b hId; cases hA : senv.getD a (.u64 0#64) <;> cases hB : senv.getD b (.u64 0#64) <;> rw [hA] at hOp <;> rw [hB] at hOp <;> dsimp only at hOp <;> try cases hOp
                simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨r, hR, hEq⟩; cases hEq
                exact kdec_raw_step_cons (by rw [hId]; unfold kdecMkFwdMul at hR; split at hR <;> cases hR; simp only [envGetList, List.map_cons, List.map_nil, hGet, hA, hB]; rfl) (ih hRest hM hCont)
              · rename_i a b hId; cases hA : senv.getD a (.u64 0#64) <;> cases hB : senv.getD b (.u64 0#64) <;> rw [hA] at hOp <;> rw [hB] at hOp <;> dsimp only at hOp <;> try cases hOp
                simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨r, hR, hEq⟩; cases hEq
                exact kdec_raw_step_cons (by rw [hId]; unfold kdecMkFwdQdmulh at hR; split at hR <;> cases hR <;> (simp only [envGetList, List.map_cons, List.map_nil, hGet, hA, hB]; rfl)) (ih hRest hM hCont)
              · rename_i a b hId; cases hA : senv.getD a (.u64 0#64) <;> cases hB : senv.getD b (.u64 0#64) <;> rw [hA] at hOp <;> rw [hB] at hOp <;> dsimp only at hOp <;> try cases hOp
                split at hOp <;> cases hOp; rename_i hEqE; have hEqE' := beq_iff_eq.mp hEqE; subst hEqE'
                exact kdec_raw_step_cons (by rw [hId]; simp only [envGetList, List.map_cons, List.map_nil, hGet, hA, hB, ev, KdecFwdVal.eval, evalMlKemRaw, BitVec.or_self]) (ih hRest hM hCont)
              · rename_i a hId; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> dsimp only at hOp <;> cases hOp
                exact kdec_raw_step_cons (by rw [hId]; simp only [envGetList, List.map_cons, List.map_nil, hGet, hA]; rfl) (ih hRest hM hCont)
              · cases hOp
      | _ => dsimp only [kdecFwdStepOp] at hOp; cases hOp

private theorem kdec_bufReaches_fwdRunChain
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {sretPtr skPtr ctPtr polyPtr x19Next x24Ptr zetasPtr : BitVec 64} {j : Nat}
    {s0 : Poly16} {v8_2 v8_1 : BitVec 128} {hdr : List (BitVec 8)}
    (hS0 : s0.size = 256) (hSym6 : symAddr 6 = zetasPtr)
    (hHdr : KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr) :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List KdecFwdVal}
      {poly polyEnd : List (Nat × KdecFwdExpr)} {polyBs : List (BitVec 8)},
      kdecFwdRunChain n b sargs poly = some (bEnd, sargsEnd, polyEnd) →
      kdecFwdPolyMatches s0 v8_2 v8_1 poly polyBs →
      (∀ polyBs', kdecFwdPolyMatches s0 v8_2 v8_1 polyEnd polyBs' →
        BufReaches (promoteFn kdecFn Mem2RegPlan.empty) symAddr ab tls Stop
          bEnd (sargsEnd.map (KdecFwdVal.eval (ab 0) polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1)) []
          [.init (ab 0) .full hdr, .init polyPtr .full polyBs'] arm64BufRawSem) →
      BufReaches (promoteFn kdecFn Mem2RegPlan.empty) symAddr ab tls Stop
        b (sargs.map (KdecFwdVal.eval (ab 0) polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1)) []
        [.init (ab 0) .full hdr, .init polyPtr .full polyBs] arm64BufRawSem := by
  let ev := KdecFwdVal.eval (ab 0) polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ hRun hM hCont; cases hRun; exact hCont _ hM
  | succ k ih =>
      intro b bEnd sargs sargsEnd poly polyEnd polyBs hRun hM hCont
      simp only [kdecFwdRunChain] at hRun
      cases hBlk : kdecFn.blocks[b]? with
      | none => rw [hBlk] at hRun; cases hRun
      | some blk =>
          rw [hBlk] at hRun; dsimp only at hRun
          cases hTerm : blk.term with
          | br nb argVars =>
              rw [hTerm] at hRun; simp only [Option.bind_eq_some_iff] at hRun
              rcases hRun with ⟨⟨senv1, poly1⟩, hStep, hRest⟩
              refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
              rw [← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] by simp]
              refine kdec_bufFuncMReaches_fwdStepOps hS0 hSym6 hHdr hStep hM fun polyBs1 hM1 => ?_
              simp only [evalPromotedOps, hTerm, evalPromotedTerm]
              refine BufFuncMReaches.ret ?_
              have hArgs : envGetList (senv1.map ev) argVars = (argVars.map fun v => senv1.getD v (.u64 0#64)).map ev := by
                simp only [envGetList, List.map_map]; apply List.map_congr_left; intro v _
                simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_map, Function.comp_apply]
                cases senv1[v]? <;> rfl
              rw [hArgs]; exact ih hRest hM1 hCont
          | _ => rw [hTerm] at hRun; cases hRun

/-- Blocks `b13..b26 → b27`: copies `u0` (`ab0 + 4288`) to `polyPtr = ab0 + 14560 + 512*j`
    and runs FwdNTT stages 1..5 in place via `kdec_fwd13to26_ok` (`decide +kernel`). -/
private theorem kdec_wpFuncM_env_eq {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ops : List PromotedOp} {rs : RegEnv} {k : List Val → RegEnv → FuncM α} {P : SepProp}
    {e1 e2 : List Val} (hEq : e1 = e2)
    (h : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps symAddr ab tls ops e2 rs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps symAddr ab tls ops e1 rs k) := by
  rw [hEq]; exact h

private theorem kdecFwdPolyMatches_init (s0 : Poly16) (v8_2 v8_1 : BitVec 128) :
    kdecFwdPolyMatches s0 v8_2 v8_1 kdecFwdInitPoly (Ntt1024FwdBase.poly32Bytes (PV s0)) := by
  refine ⟨Ntt1024FwdBase.poly32Bytes_length _, fun k e hLk hk => ?_⟩
  have hm := lookupNat_mem hLk
  simp only [kdecFwdInitPoly, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
  rcases hm with ⟨i, _, rfl, rfl⟩
  dsimp only [KdecFwdExpr.eval]; split
  · exact poly32Bytes_slice16 (PV s0) ⟨i, hk⟩
  · contradiction

private theorem kdecFwdPolyMatches_s5 {s0 : Poly16} {v8_2 v8_1 : BitVec 128}
    {poly27 : List (Nat × KdecFwdExpr)} {bs : List (BitVec 8)}
    (hM : kdecFwdPolyMatches s0 v8_2 v8_1 poly27 bs)
    (hSlots : ∀ x ∈ List.range 32, lookupNat poly27 x = some (.st 5 x)) :
    bs = Ntt1024FwdBase.poly32Bytes (PV (kdecFwdS5 s0)) :=
  kdec_poly32Bytes_eq_of_chunks hM.1 fun i => by
    have hSl := hM.2 i.val (.st 5 i.val) (hSlots i.val (List.mem_range.mpr i.isLt)) i.isLt
    dsimp only [KdecFwdExpr.eval] at hSl; split at hSl
    · exact hSl
    · exact absurd i.isLt ‹_›

private theorem kdec_step_b13_to_b27
    {sretPtr skPtr ctPtr x19Next x24Ptr zetasPtr : BitVec 64}
    {j : Nat} {dqCt : Dfrac} {v8_1 : BitVec 128}
    {hdr polyOld : List (BitVec 8)} {s0 : Poly16} {F : SepProp}
    (hj : j < 4) (hS0 : s0.size = 256)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hSym6 : envCtx.symAddr 6 = zetasPtr)
    (hHdr : KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr)
    (hPolyOldLen : polyOld.length = 512)
    (hCont : ∀ (v8_2 : BitVec 128) (hdr' : List (BitVec 8)),
      v8_2.truncate 64 = v8_1.truncate 64 →
      KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr' →
      let s1 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 128 1 s0).1
      let s2 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 64 2 s1).1
      let s3 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 32 4 s2).1
      let s4 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 16 8 s3).1
      let s5 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 8 16 s4).1
      (ptsTo (ab 0) .full hdr' ∗
       ptsTo (ab 0 + 4288#64) .full (Ntt1024FwdBase.poly32Bytes (PV s0)) ∗
       ptsTo (ab 0 + 14560#64 + BitVec.ofNat 64 (512 * j)) .full (Ntt1024FwdBase.poly32Bytes (PV s5)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 27
        [ .int .w64 0#64, .int .w64 x24Ptr, .int .w64 x19Next, .int .w64 (ab 0 + 28760#64),
          .int .w64 (ab 0 + 14560#64 + BitVec.ofNat 64 (512 * j)),
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 x24Ptr, .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 zetasPtr,
          .v128 0x03020302030203020100010001000100#128, .v128 (D16 3329#16) ] []) :
    (ptsTo (ab 0) .full hdr ∗
     ptsTo (ab 0 + 4288#64) .full (Ntt1024FwdBase.poly32Bytes (PV s0)) ∗
     ptsTo (ab 0 + 14560#64 + BitVec.ofNat 64 (512 * j)) .full polyOld ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 13
        [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 j),
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 x24Ptr, .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_1, .int .w64 (BitVec.ofNat 64 (j + 1)) ] [] := by
  set polyPtr := ab 0 + 14560#64 + BitVec.ofNat 64 (512 * j)
  have hBlk13 : kdecFn.blocks[13]? = some (kdecBlk 13) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk13 ?_
  have hSplit13 : (kdecBlk 13).ops = (kdecBlk 13).ops.take 13 ++
      (.call 2 1 [0, 5, 9] :: .isaRaw 280 [15] :: (kdecBlk 13).ops.drop 15) := rfl
  have hTerm13 : (kdecBlk 13).term =
      .br 14 [70, 83, 115, 114, 95, 112, 111, 8, 6, 7, 110, 109, 108, 91, 106, 69, 1, 4, 0, 5, 3, 65, 45, 49, 2, 10, 24, 12, 25, 28, 9, 81, 73] := rfl
  rw [hSplit13, hTerm13]; simp only [List.map_append, List.map_cons]
  have hPre13 : (kdecBlk 13).ops.take 13 =
      [.pure (.allocaAddr 0 12288) [], .pure (.allocaAddr 0 4096) [],
       .pure (.const .w32 512#32) [], .pure (.zext .w32 .w64) [0],
       .pure (.const .w64 2272#64) [], .pure (.bin .add .w64) [4, 0],
       .pure (.const .w64 192#64) [], .pure (.bin .add .w64) [5, 0],
       .pure (.const .w64 9#64) [], .pure (.bin .shl .w64) [16, 0],
       .pure (.bin .add .w64) [4, 0], .pure (.const .w64 0#64) [],
       .pure (.bin .or .w64) [0, 1]] := rfl
  have hShl9 : BitVec.ofNat 64 j <<< ((9#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (512 * j) := by
    rw [show (9#64 : BitVec 64).toNat % W.w64.bits = 9 from rfl]; exact kdec_shl9_lt4 j hj
  have hA12 : ab 0 + BitVec.ofInt 64 12288 = ab 0 + 12288#64 := by bv_solve
  have hA4 : ab 0 + BitVec.ofInt 64 4096 = ab 0 + 4096#64 := by bv_solve
  have hA12Add : ab 0 + 12288#64 + 2272#64 = ab 0 + 14560#64 := by bv_solve
  have hA4Add : ab 0 + 4096#64 + 192#64 = ab 0 + 4288#64 := by bv_solve
  have hPolyBnd : polyPtr.toNat + 512 ≤ 2 ^ 64 := by
    rw [show polyPtr = ab 0 + BitVec.ofNat 64 (14560 + 512 * j) by
      simp only [polyPtr, BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact bv64_add_toNat_le hAb (by omega)
  have hPure13 (rest : List PromotedOp) (k : List Val → RegEnv → FuncM StepOutcome) :
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase
        (((kdecBlk 13).ops.take 13).map .orig ++ rest)
        ([ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 j),
           .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
           .int .w64 x24Ptr, .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
           .v128 v8_1, .int .w64 (BitVec.ofNat 64 (j + 1)) ].reverse) [] k =
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
        [ .int .w64 polyPtr, .int .w64 0#64, .int .w64 polyPtr, .int .w64 (BitVec.ofNat 64 (512 * j)),
          .int .w64 9#64, .int .w64 (ab 0 + 4288#64), .int .w64 192#64, .int .w64 (ab 0 + 14560#64),
          .int .w64 2272#64, .int .w64 512#64, .int .w32 512#32, .int .w64 (ab 0 + 4096#64),
          .int .w64 (ab 0 + 12288#64), .int .w64 (BitVec.ofNat 64 (j + 1)), .v128 v8_1,
          .int .w64 (ab 0 + 4288#64), .int .w64 62209#64, .int .w64 x24Ptr,
          .int .w64 (ab 0 + 34864#64), .int .w64 (ab 0 + 28496#64), .int .w64 (BitVec.ofNat 64 j),
          .int .w64 (ab 0 + 28760#64), .int .w64 x19Next ] [] k := by
    rw [hPre13]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalPromotedOps,
      evalCorePureOp, evalBinOp, envGetList, envGet, List.reverse, List.reverseAux,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, argAt, Val.asInt, dite_true, hA12, hA4, hA12Add, hA4Add, hShl9,
      show BitVec.zeroExtend 64 512#32 = 512#64 from rfl, BitVec.zero_or, polyPtr]
  rw [hPure13]
  -- op 13: memcpy(polyPtr, ab0 + 4288, 512)
  refine kdec_use (kdec_step_memcpy_call hCalls (n := 512) rfl
    (by omega) hPolyOldLen (Ntt1024FwdBase.poly32Bytes_length (PV s0)) hPolyBnd
    (bv64_add_toNat_le (off := 4288) (n := 512) hAb (by omega)) ?_)
  -- op 14: isaRaw 280 (preserveLow64 v8_1 -> v8_2)
  refine arm64WpFuncM_isaRaw_preserveLow64 (v := v8_1) rfl fun v8_2 hV8_2 => ?_
  -- Unpack `kdec_fwd13to26_ok` (`decide +kernel`) without re-evaluating in kernel!
  obtain ⟨senv13, poly14, poly27, hStep13, hC14, hSlots27⟩ :=
    kdecFwd13to26CheckCore_elim kdec_fwd13to26_ok
  let ev := KdecFwdVal.eval (ab 0) polyPtr x19Next x24Ptr zetasPtr j s0 v8_2 v8_1
  let br13 : List VarId := kdecFwd13to26B13Br
  refine kdec_wpFuncM_env_eq (e2 := kdecFwdSenv15.map ev) (by
    simp [kdecFwdSenv15, ev, KdecFwdVal.eval, KdecFwdExpr.eval, polyPtr]) ?_
  have hInitM := kdecFwdPolyMatches_init s0 v8_2 v8_1
  let args14 := br13.map fun v => senv13.getD v (.u64 0#64)
  have hBuf13 : BufFuncMReaches [.init (ab 0) .full hdr, .init polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s0))]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((kdecBlk 13).ops.drop 15).map .orig ++ [])
        (kdecFwdSenv15.map ev) [] (fun env' regs' => evalPromotedTerm (.br 14 br13) env' regs'))
      (fun out m' => ∃ polyBs14, m' = [.init (ab 0) .full hdr, .init polyPtr .full polyBs14] ∧
        out = .jump 14 (args14.map ev) [] ∧ kdecFwdPolyMatches s0 v8_2 v8_1 poly14 polyBs14)
      arm64BufRawSem :=
    kdec_bufFuncMReaches_fwdStepOps hS0 hSym6 hHdr hStep13 hInitM fun polyBs14 hM14 => by
      simp only [evalPromotedOps, evalPromotedTerm]
      refine .ret ⟨polyBs14, rfl, ?_, hM14⟩
      congr 1; simp only [envGetList, args14, List.map_map]; apply List.map_congr_left; intro v _
      simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_map, Function.comp_apply]; cases senv13[v]? <;> rfl
  rw [show ((kdecBlk 13).ops.drop 15).map PromotedOp.orig = ((kdecBlk 13).ops.drop 15).map PromotedOp.orig ++ [] by simp]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0) .full hdr ∗ ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s0))) ∗
      (ptsTo (ab 0 + 4288#64) .full (Ntt1024FwdBase.poly32Bytes (PV s0)) ∗ F)) ?_
  rw [← interpBufMem_pair_init]
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (F := ptsTo (ab 0 + 4288#64) .full (Ntt1024FwdBase.poly32Bytes (PV s0)) ∗ F) hBuf13 ?_
  intro out m14 ⟨polyBs14, hM14Eq, hOutEq, hPoly14⟩
  subst hM14Eq; subst hOutEq
  have hReach14 : BufReaches (promoteFn kdecFn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => out = .jump 27 (kdecFwdB27TargetArgs.map ev) [] ∧
        ∃ polyBs27, m' = [.init (ab 0) .full hdr, .init polyPtr .full polyBs27] ∧
          kdecFwdPolyMatches s0 v8_2 v8_1 poly27 polyBs27)
      14 (args14.map ev) [] [.init (ab 0) .full hdr, .init polyPtr .full polyBs14] arm64BufRawSem :=
    kdec_bufReaches_fwdRunChain hS0 hSym6 hHdr 13 hC14 hPoly14 fun polyBs27 hM27 =>
      BufReaches.done _ _ _ _ ⟨rfl, polyBs27, rfl, hM27⟩
  refine arm64WpPromotedBlock_kdec_of_bufReaches hReach14
    (fun nb nvs nrs m27 ⟨hOut, polyBs27, hM27Eq, hPoly27⟩ => by
      cases hOut; subst hM27Eq
      have hPolyEq := kdecFwdPolyMatches_s5 hPoly27 hSlots27
      subst hPolyEq
      dsimp only [List.map, kdecFwdB27TargetArgs, ev, KdecFwdVal.eval, KdecFwdExpr.eval]
      simp only [BitVec.add_zero]
      exact kdec_use (hCont v8_2 hdr hV8_2 hHdr) (by rw [interpBufMem_pair_init]; sep_perm))
    (fun _ _ _ ⟨hOut, _⟩ => by cases hOut)

/-! ### Section 5: Stage 2c (`b27..b32 → b33`) & Complete Stage 2 (`b9 → b33`) -/

private theorem kdec_symBases_0 (sb0 : SymBuf) :
    symBases [sb0] 0 = sb0.base := rfl

private theorem kdec_loop16_cond_eq (stride c : Nat) (hS : 0 < stride) (hB : 16 * stride < 2 ^ 64) (hc : c < 16) :
    (!((BitVec.ofNat 64 (stride * c) + BitVec.ofNat 64 stride - BitVec.ofNat 64 (16 * stride)) == 0#64)) =
      decide (c + 1 < 16) := by
  rw [← BitVec.ofNat_add, show stride * c + stride = stride * (c + 1) from (Nat.mul_succ stride c).symm]
  by_cases h15 : c = 15
  · subst h15; rw [show stride * (15 + 1) = 16 * stride by rw [Nat.mul_comm], BitVec.sub_self]; decide
  · have hLt16 : stride * (c + 1) < 16 * stride := by rw [Nat.mul_comm 16 stride]; exact Nat.mul_lt_mul_of_pos_left (by omega) hS
    have hNe : (BitVec.ofNat 64 (stride * (c + 1)) - BitVec.ofNat 64 (16 * stride) == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun hEq => ?_
      have hTo := congrArg BitVec.toNat (show BitVec.ofNat 64 (stride * (c + 1)) = BitVec.ofNat 64 (16 * stride) by bv_solve)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stride * (c + 1) < 2 ^ 64), Nat.mod_eq_of_lt hB] at hTo; omega
    rw [hNe]; simp [show c + 1 < 16 by omega]

private theorem symBuf_matches_pair32_init (base : BitVec 64) (v0 v1 : BitVec 128) :
    ({ base := base, len := 32, dq := .full, cache16 := [(0, v0), (16, v1)] } : SymBuf).Matches
      (.init base .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1)) := by
  have hL0 : (Arm64.leBytes128 v0).length = 16 := AtomSep.Pure.leBytes128_length _
  have hL1 : (Arm64.leBytes128 v1).length = 16 := AtomSep.Pure.leBytes128_length _
  refine symBuf_matches_cache_mem (by rw [List.length_append, hL0, hL1]) (by omega)
    (fun _ h => by cases h)
    (fun k v h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by omega, by omega, ?_⟩
        simp only [List.drop_zero, List.take_append_of_le_length (Nat.le_of_eq hL0.symm),
          List.take_of_length_le (Nat.le_of_eq hL0), Val.encodeLE, Val.as128]
      · refine ⟨by omega, by omega, ?_⟩
        rw [show 16 = (Arm64.leBytes128 v0).length from hL0.symm, List.drop_left, hL0]
        simp only [List.take_of_length_le (Nat.le_of_eq hL1), Val.encodeLE, Val.as128])
    (fun _ _ h => by cases h)

private theorem symBuf_matches_pair32_eq {base : BitVec 64} {bs : List (BitVec 8)} {sb : SymBuf}
    (hM : sb.Matches (.init base .full bs)) (hLen : sb.len = 32)
    {v0 v1 : BitVec 128}
    (h0 : MlKemV5BufSim.lookupNat sb.cache16 0 = some v0)
    (h1 : MlKemV5BufSim.lookupNat sb.cache16 16 = some v1) :
    bs = Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1 := by
  obtain ⟨bs', hCell, hL, _, _, h16, _, _⟩ := hM
  injection hCell with _ _ hBsEq
  subst hBsEq
  have hBsLen : bs.length = 32 := hL.trans hLen
  have hSl0 := (h16 0 v0 h0).2.2
  have hSl1 := (h16 16 v1 h1).2.2
  simp only [List.drop_zero, Val.encodeLE, Val.as128] at hSl0 hSl1
  have hTake16 : bs = bs.take 16 ++ (bs.drop 16).take 16 := by
    have hD : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [hBsLen])
    rw [hD, List.take_append_drop]
  rw [hTake16, hSl0, hSl1]

private theorem kdec_eq_of_lane64 {u v : BitVec 128}
    (h0 : HookDischarge.CryptoMlKem.Poly.Lane16.lane64 u 0 = HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0)
    (h1 : HookDischarge.CryptoMlKem.Poly.Lane16.lane64 u 1 = HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1) :
    u = v := by
  simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane64] at h0 h1
  bv_solve

private theorem kdec_zip1_2d_eq (x y : BitVec 128) :
    Ntt768SimdBase.simdZip1_2d x y =
      HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 (fun i =>
        if i.val = 0 then HookDischarge.CryptoMlKem.Poly.Lane16.lane64 x 0
        else HookDischarge.CryptoMlKem.Poly.Lane16.lane64 y 0) :=
  kdec_eq_of_lane64
    (by simp [Ntt768SimdBase.lane64_simdZip1_2d])
    (by simp [Ntt768SimdBase.lane64_simdZip1_2d])

private theorem kdec_zip2_2d_eq (x y : BitVec 128) :
    Ntt768SimdBase.simdZip2_2d x y =
      HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 (fun i =>
        if i.val = 0 then HookDischarge.CryptoMlKem.Poly.Lane16.lane64 x 1
        else HookDischarge.CryptoMlKem.Poly.Lane16.lane64 y 1) :=
  kdec_eq_of_lane64
    (by simp [Ntt768SimdBase.lane64_simdZip2_2d])
    (by simp [Ntt768SimdBase.lane64_simdZip2_2d])

private theorem kdec_ins64_or_eq (x y : BitVec 128) :
    bvInsertBits 64 64 (x ||| x) y =
      HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 (fun i =>
        if i.val = 0 then HookDischarge.CryptoMlKem.Poly.Lane16.lane64 x 0
        else HookDischarge.CryptoMlKem.Poly.Lane16.lane64 y 0) := by
  simp only [bvInsertBits, HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64,
    HookDischarge.CryptoMlKem.Poly.Lane16.lane64]
  bv_solve

private theorem kdec_stage6_step_pair {s5 s6 : Poly16} (hS5 : s5.size = 256)
    (hS6 : s6 = (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 4 32 s5).1)
    (c : Nat) (hc : c < 16) :
    let vLo := PV s5 ⟨2 * c, by omega⟩
    let vHi := PV s5 ⟨2 * c + 1, by omega⟩
    let z4 := (Decaps768Defs.zetasAtom.bytes.drop (64 + 4 * c)).take 4
    let zVec := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      ((Arm64.word32OfBytesLE z4 0).zeroExtend 128) 0x03020302030203020100010001000100#128
    let b := Ntt768SimdBase.simdZip2_2d vLo vHi
    let a := Ntt768SimdBase.simdZip1_2d vLo vHi
    let t := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h b zVec) 1)
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
          (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
            (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h b
              (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 (BitVec.truncate 16 62209#64))) zVec)
          (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)) 1)
    let a' := HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h t a
    let b' := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a t
    bvInsertBits 64 64 (a' ||| a') b' = PV s6 ⟨2 * c, by omega⟩ ∧
    Ntt768SimdBase.simdZip2_2d a' b' = PV s6 ⟨2 * c + 1, by omega⟩ := by
  dsimp only
  have hRo : (0x03020302030203020100010001000100#128 : BitVec 128) =
      Arm64.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0 := by decide
  rw [hRo]
  have hTbl := Decaps768DecodePure.hwStage6_tbl_eq c hc
  change HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      ((Arm64.word32OfBytesLE ((Decaps768Defs.zetasAtom.bytes.drop (64 + 4 * c)).take 4) 0).zeroExtend 128)
      (Arm64.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0) = _ at hTbl
  rw [hTbl]
  rw [show BitVec.truncate 16 (62209#64 : BitVec 64) = 0xf301#16 from rfl,
      show (3329#16 : BitVec 16) = 0x0d01#16 from rfl]
  rw [Decaps768DecodePure.hwMontMulRuntime_eq _ _ _ _ rfl rfl]
  rw [Ntt1024FwdBase.simdAdd8h_comm, kdec_ins64_or_eq, kdec_zip2_2d_eq, kdec_zip1_2d_eq, kdec_zip2_2d_eq]
  exact Decaps768DecodePure.nttStage4_vec_pair hS5 hS6 c hc

private theorem kdec_stage7_step_pair {s6 s7 : Poly16} (hS6 : s6.size = 256)
    (hS7 : s7 = (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 2 64 s6).1)
    (c : Nat) (hc : c < 16) :
    let vLo := PV s6 ⟨2 * c, by omega⟩
    let vHi := PV s6 ⟨2 * c + 1, by omega⟩
    let z8 := (Decaps768Defs.zetasAtom.bytes.drop (128 + 8 * c)).take 8
    let zVec := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      ((Arm64.word64OfBytesLE z8 0).zeroExtend 128) 0x07060706030203020504050401000100#128
    let b := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_4s vLo vHi
    let a := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_4s vLo vHi
    let t := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h b zVec) 1)
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
          (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
            (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h b
              (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)) zVec)
          (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)) 1)
    let a' := HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h t a
    let b' := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a t
    HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_4s a' b' = PV s7 ⟨2 * c, by omega⟩ ∧
    HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_4s a' b' = PV s7 ⟨2 * c + 1, by omega⟩ := by
  dsimp only
  have hRo : (0x07060706030203020504050401000100#128 : BitVec 128) =
      Arm64.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0 := by decide
  rw [hRo]
  have hTbl := Decaps768DecodePure.hwStage7_tbl_eq c hc
  change HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      ((Arm64.word64OfBytesLE ((Decaps768Defs.zetasAtom.bytes.drop (128 + 8 * c)).take 8) 0).zeroExtend 128)
      (Arm64.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0) = _ at hTbl
  rw [hTbl]
  rw [show (62209#16 : BitVec 16) = 0xf301#16 from rfl,
      show (3329#16 : BitVec 16) = 0x0d01#16 from rfl]
  rw [Decaps768DecodePure.hwMontMulRuntime_eq _ _ _ _ rfl rfl]
  rw [Ntt1024FwdBase.simdAdd8h_comm]
  exact Decaps768DecodePure.nttStage2_vec_pair hS6 hS7 c hc

private theorem kdec_bv_step_48 (p : BitVec 64) (c : Nat) :
    p + BitVec.ofNat 64 (32 * c) + BitVec.ofNat 64 48 = p + BitVec.ofNat 64 (32 * (c + 1)) + 16#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, show 32 * c + 48 = 32 * (c + 1) + 16 by omega]

private theorem kdec_step_fwd_loop67
    {bid exitId k1 stride zBase : Nat} {w : MemW} {tVars eVars : List VarId}
    {polyPtr zetasPtr : BitVec 64} {dqZ : Dfrac} {sIn sOut : Poly16} {F : SepProp}
    {mkArgs : Nat → List Val} {exitArgs : List Val} {mkSArgs : Nat → List SymVal}
    (hBlk : kdecFn.blocks[bid]? = some (kdecBlk bid))
    (hSplit : (kdecBlk bid).ops = (kdecBlk bid).ops.take k1 ++
      (.load w 0 :: (((kdecBlk bid).ops.drop (k1 + 1)).take 17 ++ ((kdecBlk bid).ops.drop (k1 + 18) ++ []))))
    (hTerm : (kdecBlk bid).term = .condBr 0 bid tVars exitId eVars)
    (hW : w.bytes = stride) (hZBase : zBase + 16 * stride ≤ 256)
    (hRev : ∀ c (hc : c < 16),
      let sb : SymBuf :=
        { base := polyPtr + BitVec.ofNat 64 (32 * c), len := 32, dq := .full,
          cache16 := [(0, PV sIn ⟨2 * c, by omega⟩), (16, PV sIn ⟨2 * c + 1, by omega⟩)] }
      (mkArgs c).reverse = (mkSArgs c).reverse.map (SymVal.eval (symBases [sb])))
    (hBody : ∀ c (hc : c < 16),
      let baseC := polyPtr + BitVec.ofNat 64 (32 * c)
      let sb : SymBuf :=
        { base := baseC, len := 32, dq := .full,
          cache16 := [(0, PV sIn ⟨2 * c, by omega⟩), (16, PV sIn ⟨2 * c + 1, by omega⟩)] }
      let zBytes := (Decaps768Defs.zetasAtom.bytes.drop (zBase + stride * c)).take stride
      ∃ e1 sb1 e2 sb2 e3 sb3,
        stepMlKemOpsFast (fun _ => none) (fun _ => none) ((kdecBlk bid).ops.take k1) (mkSArgs c).reverse [sb] = some (e1, [sb1]) ∧
        envGet (e1.map (SymVal.eval (symBases [sb]))) 0 = .int .w64 (zetasPtr + BitVec.ofNat 64 (zBase + stride * c)) ∧
        stepMlKemOpsFast (fun _ => none) (fun _ => none) (((kdecBlk bid).ops.drop (k1 + 1)).take 17)
          (.val (Val.decodeLE w zBytes) :: e1) [sb1] = some (e2, [sb2]) ∧
        stepMlKemOpsFast (fun _ => none) (fun _ => none) ((kdecBlk bid).ops.drop (k1 + 18)) e2 [sb2] = some (e3, [sb3]) ∧
        sb3.base = baseC ∧ sb3.dq = .full ∧ sb3.len = 32 ∧
        MlKemV5BufSim.lookupNat sb3.cache16 0 = some (PV sOut ⟨2 * c, by omega⟩) ∧
        MlKemV5BufSim.lookupNat sb3.cache16 16 = some (PV sOut ⟨2 * c + 1, by omega⟩) ∧
        envGet (e3.map (SymVal.eval (symBases [sb]))) 0 = .bool (decide (c + 1 < 16)) ∧
        (c + 1 < 16 → envGetList (e3.map (SymVal.eval (symBases [sb]))) tVars = mkArgs (c + 1)) ∧
        (c + 1 = 16 → envGetList (e3.map (SymVal.eval (symBases [sb]))) eVars = exitArgs))
    (hCont : (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV sOut)) ∗
              ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost exitId exitArgs []) :
    (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV sIn)) ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost bid (mkArgs 0) [] := by
  refine kdec_poly16_inplace_loop (sIn := sIn) (sOut := sOut) (G := ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F)
    (mkArgs := mkArgs) ?_ hCont
  intro c hc F' hNext hExit
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  rw [hSplit, hTerm]; simp only [List.map_append, List.map_cons, List.map_nil]
  rcases hBody c hc with ⟨e1, sb1, e2, sb2, e3, sb3, hS1, hAddr, hS2, hS3, hB3, hDq3, hL3, hP0, hP1, hCond, hTEq, hEEq⟩
  rw [hRev c hc]
  have hZLen : Decaps768Defs.zetasAtom.bytes.length = 256 := Encaps2Defs.zetas_atom_length
  refine kdec_use (kdec_step_symOps (symBases_agree _) hS1 (symBufsMatch_cons (symBuf_matches_pair32_init _ _ _) symBufsMatch_nil) fun mA hMA => ?_)
    (by rw [interpBufMem_singleton_init]; sep_perm)
  refine kdec_use (kdec_step_load_slice (w := w) (base := zetasPtr) (off := zBase + stride * c) (dq := dqZ)
    (bs := Decaps768Defs.zetasAtom.bytes) (by
      rw [hW, hZLen]; have h1 : stride * c + stride = stride * (c + 1) := (Nat.mul_succ stride c).symm
      have h2 : stride * (c + 1) ≤ stride * 16 := Nat.mul_le_mul_left stride (by omega); omega) (by omega) hAddr ?_)
  rw [show Val.decodeLE w ((Decaps768Defs.zetasAtom.bytes.drop (zBase + stride * c)).take w.bytes) =
        SymVal.eval _ (.val (Val.decodeLE w ((Decaps768Defs.zetasAtom.bytes.drop (zBase + stride * c)).take stride))) by rw [hW]; rfl,
      ← List.map_cons]
  have hB1 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hS1 (symBases_agree _)
  have hB2 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hS2 hB1
  refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (symMap := fun _ => none) (allocaMap := fun _ => none)
    hB1 (fun _ _ h => by cases h) (fun _ _ h => by cases h) hS2 hMA fun mB hMB => ?_)
  refine arm64WpFuncM_of_stepMlKemOpsFast (symMap := fun _ => none) (allocaMap := fun _ => none)
    hB2 (fun _ _ h => by cases h) (fun _ _ h => by cases h) hS3 hMB fun mC hMC => ?_
  rcases kdec_symBuf_elim1 hMC with ⟨outBs, rfl, _, hMout⟩
  rw [hB3, hDq3] at hMout ⊢
  rw [symBuf_matches_pair32_eq hMout hL3 hP0 hP1, interpBufMem_singleton_init]
  simp only [evalPromotedOps, evalPromotedTerm, hCond, Val.asBool]
  by_cases hLt : c + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte, hTEq hLt]; exact kdec_use (hNext hLt)
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, hEEq (by omega)]; exact kdec_use (hExit (by omega))

/-- Block `b27` (16-iter loop): FwdNTT Stage 6 (`len = 4, kInit = 32`) in place. -/
private theorem kdec_step_b27
    {polyPtr x19Next zetasPtr : BitVec 64} {j : Nat} {dqZ : Dfrac} {v8_2 : BitVec 128}
    {s5 : Poly16} {F : SepProp}
    (hS5 : s5.size = 256)
    (hCont :
      let s6 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 4 32 s5).1
      (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s6)) ∗
       ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 28
        [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 polyPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
          .int .w64 (polyPtr + 16#64), .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 zetasPtr,
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) ] []) :
    (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s5)) ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 27
        [ .int .w64 0#64, .int .w64 (polyPtr + 16#64), .int .w64 x19Next, .int .w64 (ab 0 + 28760#64),
          .int .w64 polyPtr, .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 (polyPtr + 16#64), .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 zetasPtr,
          .v128 0x03020302030203020100010001000100#128,
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) ] [] := by
  set s6 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 4 32 s5).1
  let tailV : List Val :=
    [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 polyPtr,
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 (polyPtr + 16#64),
      .int .w64 62209#64, .int .w64 (ab 0 + 4288#64), .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)),
      .int .w64 zetasPtr, .v128 0x03020302030203020100010001000100#128,
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) ]
  let mkArgs : Nat → List Val := fun c =>
    .int .w64 (BitVec.ofNat 64 (4 * c)) :: .int .w64 (polyPtr + BitVec.ofNat 64 (32 * c) + 16#64) :: tailV
  change _ ⊢ arm64WpPromotedBlock _ _ _ _ _ _ _ _ _ (.int .w64 0#64 :: .int .w64 (polyPtr + 16#64) :: tailV) []
  rw [show (.int .w64 0#64 :: .int .w64 (polyPtr + 16#64) :: tailV) = mkArgs 0 by simp [mkArgs]]
  refine kdec_step_fwd_loop67 (bid := 27) (exitId := 28) (k1 := 10) (stride := 4) (zBase := 64) (w := .w32)
    (mkArgs := mkArgs) (mkSArgs := fun c => .val (.int .w64 (BitVec.ofNat 64 (4 * c))) :: .ptr 0 16 :: tailV.map .val)
    rfl rfl rfl rfl (by omega) (fun c _ => by simp [mkArgs, tailV, SymVal.eval, symBases]) (fun c hc => ?_) hCont
  have hPair := kdec_stage6_step_pair hS5 (s6 := s6) rfl c hc
  refine ⟨_, _, _, _, _, _, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    kdec_lookupNat_eq_of_eq rfl hPair.1, kdec_lookupNat_eq_of_eq rfl hPair.2, ?_, fun _ => ?_, fun _ => ?_⟩
  · dsimp only [List.map, tailV, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true,
      show zetasPtr + BitVec.ofNat 64 (4 * c) + 64#64 = zetasPtr + BitVec.ofNat 64 (64 + 4 * c) by
        rw [BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, Nat.add_comm]]
  · dsimp only [List.map, tailV, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      SymVal.eval, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, dite_true,
      kdec_loop16_cond_eq 4 c (by omega) (by decide) hc]
  · dsimp only [envGetList, List.map, List.append, tailV, mkArgs, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      show 16 + (32#64 : BitVec 64).toNat = 48 from rfl, SymVal.eval, kdec_symBases_0, evalCorePureOp, evalBinOp,
      argAt, Val.asInt, dite_true, kdec_bv_step_mul 4 c, kdec_bv_step_48]
  · dsimp only [envGetList, List.map, List.append, tailV, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true,
      show BitVec.truncate 16 (62209#64 : BitVec 64) = 62209#16 from rfl]

/-- Block `b28` (7 ops): loads `ro2130` (`0x07060706030203020504050401000100#128`) from `alloca 0 + 384` and jumps to `b29`. -/
private theorem kdec_step_b28
    {sretPtr skPtr ctPtr polyPtr x19Next zetasPtr : BitVec 64} {j : Nat} {v8_2 : BitVec 128}
    {hdr : List (BitVec 8)} {F : SepProp}
    (hHdr : KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr)
    (hCont :
      (ptsTo (ab 0) .full hdr ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 29
        [ .int .w64 0#64, .int .w64 (polyPtr + 16#64), .int .w64 x19Next, .int .w64 (ab 0 + 28760#64),
          .int .w64 polyPtr, .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
          .int .w64 (polyPtr + 16#64), .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 zetasPtr,
          .v128 0x07060706030203020504050401000100#128,
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) ] []) :
    (ptsTo (ab 0) .full hdr ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 28
        [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 polyPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
          .int .w64 (polyPtr + 16#64), .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 zetasPtr,
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) ] [] := by
  have hBlk : kdecFn.blocks[28]? = some (kdecBlk 28) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  have hSplit : (kdecBlk 28).ops = .pure (.allocaAddr 0 384) [] :: .load .w128 0 :: (kdecBlk 28).ops.drop 2 := rfl
  have hTerm : (kdecBlk 28).term = .br 29 [2, 0, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 5, 7] := rfl
  rw [hSplit, hTerm]
  simp only [List.map_cons, evalPromotedOps, evalCorePureOp]
  have h384 : (hdr.drop 384).take 16 = Val.encodeLE .w128 (.v128 0x07060706030203020504050401000100#128) :=
    (hHdr.fwd_consts 384 0x07060706030203020504050401000100#128 (by decide)).2.2
  refine kdec_use (kdec_step_load_slice (w := .w128) (base := ab 0) (off := 384) (dq := .full) (bs := hdr)
    (by simp [MemW.bytes, hHdr.s1.len]) (by rw [hHdr.s1.len]; omega) rfl ?_)
  rw [show Val.decodeLE .w128 ((hdr.drop 384).take 16) = .v128 0x07060706030203020504050401000100#128 by rw [h384]; decide,
      show (kdecBlk 28).ops.drop 2 =
        [.pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [1, 0],
         .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 12]] from rfl]
  simp only [List.map, evalPromotedOps, evalPromotedTerm, evalCorePureOp, evalBinOp,
    envGetList, envGet, List.reverse, List.reverseAux, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt,
    dite_true, arm64WpFuncM_ret, BitVec.zero_or]
  exact hCont

/-- Block `b29` (16-iter loop): FwdNTT Stage 7 (`len = 2, kInit = 64`) in place. -/
private theorem kdec_step_b29
    {polyPtr x19Next zetasPtr : BitVec 64} {j : Nat} {dqZ : Dfrac} {v8_2 : BitVec 128}
    {s6 : Poly16} {F : SepProp}
    (hS6 : s6.size = 256)
    (hCont :
      let s7 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 2 64 s6).1
      (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s7)) ∗
       ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 30
        [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 polyPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 (polyPtr + 16#64), .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)) ] []) :
    (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s6)) ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 29
        [ .int .w64 0#64, .int .w64 (polyPtr + 16#64), .int .w64 x19Next, .int .w64 (ab 0 + 28760#64),
          .int .w64 polyPtr, .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
          .int .w64 (polyPtr + 16#64), .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 zetasPtr,
          .v128 0x07060706030203020504050401000100#128,
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) ] [] := by
  set s7 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 2 64 s6).1
  let tailV : List Val :=
    [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 polyPtr,
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
      .int .w64 (polyPtr + 16#64), .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
      .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 zetasPtr,
      .v128 0x07060706030203020504050401000100#128,
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) ]
  let mkArgs : Nat → List Val := fun c =>
    .int .w64 (BitVec.ofNat 64 (8 * c)) :: .int .w64 (polyPtr + BitVec.ofNat 64 (32 * c) + 16#64) :: tailV
  change _ ⊢ arm64WpPromotedBlock _ _ _ _ _ _ _ _ _ (.int .w64 0#64 :: .int .w64 (polyPtr + 16#64) :: tailV) []
  rw [show (.int .w64 0#64 :: .int .w64 (polyPtr + 16#64) :: tailV) = mkArgs 0 by simp [mkArgs]]
  refine kdec_step_fwd_loop67 (bid := 29) (exitId := 30) (k1 := 9) (stride := 8) (zBase := 128) (w := .w64)
    (mkArgs := mkArgs) (mkSArgs := fun c => .val (.int .w64 (BitVec.ofNat 64 (8 * c))) :: .ptr 0 16 :: tailV.map .val)
    rfl rfl rfl rfl (by omega) (fun c _ => by simp [mkArgs, tailV, SymVal.eval, symBases]) (fun c hc => ?_) hCont
  have hPair := kdec_stage7_step_pair hS6 (s7 := s7) rfl c hc
  refine ⟨_, _, _, _, _, _, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    kdec_lookupNat_eq_of_eq rfl hPair.1, kdec_lookupNat_eq_of_eq rfl hPair.2, ?_, fun _ => ?_, fun _ => ?_⟩
  · dsimp only [List.map, tailV, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true,
      show zetasPtr + BitVec.ofNat 64 (8 * c) + 128#64 = zetasPtr + BitVec.ofNat 64 (128 + 8 * c) by
        rw [BitVec.add_assoc, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add, Nat.add_comm]]
  · dsimp only [List.map, tailV, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      SymVal.eval, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, dite_true,
      kdec_loop16_cond_eq 8 c (by omega) (by decide) hc]
  · dsimp only [envGetList, List.map, List.append, tailV, mkArgs, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      show 16 + (32#64 : BitVec 64).toNat = 48 from rfl, SymVal.eval, kdec_symBases_0, evalCorePureOp, evalBinOp,
      argAt, Val.asInt, dite_true, kdec_bv_step_mul 8 c, kdec_bv_step_48]
  · dsimp only [envGetList, List.map, List.append, tailV, List.reverse, List.reverseAux]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]

private theorem kdec_extBuf_matches_poly32 {bases : Nat → BitVec 64} {ptr : BitVec 64} {p : Poly16} :
    ExtBuf.Matches bases
      { base := ptr, len := 512, dq := .full, chunk16 := some fun i => PV p ⟨i % 32, Nat.mod_lt _ (by omega)⟩ }
      (.init ptr .full (Ntt1024FwdBase.poly32Bytes (PV p))) := by
  refine ⟨_, rfl, Ntt1024FwdBase.poly32Bytes_length _, by dsimp only; decide,
    fun _ _ _ h _ => (by cases h), fun f idx hF hIdx _ => ?_, fun _ _ _ h => (by cases h)⟩
  cases hF; dsimp only at hIdx
  simpa only [Val.encodeLE, Nat.mod_eq_of_lt (by omega : idx < 32)] using poly32Bytes_slice16 (PV p) ⟨idx, by omega⟩

private theorem kdec_allocaMapOfRegions_ok {bases : Nat → BitVec 64} {baseIdx : Nat}
    {regs : List (Nat × Nat × Nat)} (hBase : bases baseIdx = ab 0)
    (hRegs : ∀ s l bi, (s, l, bi) ∈ regs → bases bi = ab 0 + BitVec.ofNat 64 s) :
    ∀ slot off ev, MlKemV5SymEngine.allocaMapOfRegions baseIdx regs slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) := by
  intro slot off ev h
  cases slot with
  | succ _ => cases h
  | zero => cases off with
    | negSucc _ => cases h
    | ofNat n =>
        simp only [MlKemV5SymEngine.allocaMapOfRegions] at h; cases h
        exact MlKemV5SymEngine.allocaSliceLookup_matches hBase hRegs

private theorem kdec_extBuf_poly32_of_slots
    {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {f : Fin 32 → BitVec 128}
    (hM : eb.Matches bases (.init base dq bs)) (hLen : eb.len = 512)
    (hSlots : (List.range 32).map (fun i => MlKemV5SymEngine.lookupSlot (16 * i) .w128 eb.slots) =
      (List.range 32).map (fun i => some (.val (.v128 (f ⟨i % 32, Nat.mod_lt _ (by omega)⟩))))) :
    bs = Ntt1024FwdBase.poly32Bytes f := by
  have hBsLen : bs.length = 512 := by rcases hM with ⟨_, hC, hL, _⟩; cases hC; rw [hL, hLen]
  refine kdec_poly32Bytes_eq_of_chunks hBsLen fun i => ?_
  have hAt := congrArg (fun l => l[i.val]?) hSlots
  simp only [List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.some.injEq,
    Nat.mod_eq_of_lt i.isLt] at hAt
  exact (hM.get_slot128 hAt).2

/-- Blocks `b30..b32`: Barrett reduction over all 32 vectors of `s7`, branching to `b11` if `j + 1 < 4` else `b33`. -/
private theorem kdec_step_b30_to_b32
    {polyPtr x19Next x24Ptr : BitVec 64} {j : Nat} {v8_2 : BitVec 128}
    {s7 : Poly16} {F : SepProp}
    (hj : j < 4) (hS7 : s7.size = 256)
    (hTrue : j + 1 < 4 →
      (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV (s7.map CryptoGames.MLKEM.neonBarrettReduce16))) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 11
        [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 (j + 1)),
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 (x24Ptr + 512#64),
          .int .w64 62209#64, .int .w64 (ab 0 + 4288#64), .v128 v8_2 ] [])
    (hFalse : j + 1 = 4 →
      (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV (s7.map CryptoGames.MLKEM.neonBarrettReduce16))) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 33
        [ .int .w64 (ab 0 + 28760#64), .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] []) :
    (ptsTo polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s7)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 30
        [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 polyPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 x24Ptr, .int .w64 62209#64, .int .w64 (ab 0 + 4288#64),
          .v128 v8_2, .int .w64 (BitVec.ofNat 64 (j + 1)) ] [] := by
  let ecfg : ExtCfg := { align0 := false, allowAny := false }
  let bases : Nat → BitVec 64 := fun i => if i = 0 then polyPtr else 0#64
  let symMap : SymId → Int → Option ExtVal := fun _ _ => none
  let allocaMap : AllocaId → Int → Option ExtVal := fun _ _ => none
  let ebPoly : ExtBuf :=
    { base := polyPtr, len := 512, dq := .full,
      chunk16 := some fun i => PV s7 ⟨i % 32, Nat.mod_lt _ (by omega)⟩ }
  let sargs30 : List ExtVal :=
    [ .val (.int .w64 x19Next), .val (.int .w64 (ab 0 + 28760#64)), .ptr 0 0,
      .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 (ab 0 + 34864#64)),
      .val (.int .w64 x24Ptr), .val (.int .w64 62209#64), .val (.int .w64 (ab 0 + 4288#64)),
      .val (.v128 v8_2), .val (.int .w64 (BitVec.ofNat 64 (j + 1))) ]
  let barVec : Fin 32 → BitVec 128 := fun i =>
    HookDischarge.CryptoMlKem.Poly.SimdOps.simdMla8h (PV s7 i)
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
          (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h (PV s7 i)
            (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
          5316993114016037027336470557871834112#128) 11)
      323002139300386343124531078118684750591#128
  let tValsExpected : List Val :=
    [ .int .w64 x19Next, .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 (j + 1)),
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 (x24Ptr + 512#64),
      .int .w64 62209#64, .int .w64 (ab 0 + 4288#64), .v128 v8_2 ]
  let eValsExpected : List Val :=
    [ .int .w64 (ab 0 + 28760#64), .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ]
  have hPass :
      ((MlKemV5SymEngine.stepExtBr ecfg symMap allocaMap (kdecBlk 30) sargs30 [ebPoly]).bind fun (nb30, a31, b31) =>
        (MlKemV5SymEngine.stepExtBr ecfg symMap allocaMap (kdecBlk 31) a31 b31).bind fun (nb31, a32, b32) =>
          (MlKemV5SymEngine.stepExtCondBr ecfg symMap allocaMap (kdecBlk 32) a32 b32).bind fun (cv, tb, tArgs, eb, eArgs, bOut) =>
            match nb30, nb31, tb, eb, bOut with
            | 31, 32, 11, 33, [pOut] =>
                some (extEnvAllExact a31, extEnvAllExact a32, extEnvAllExact tArgs, extEnvAllExact eArgs, cv,
                  tArgs.map (ExtVal.eval bases), eArgs.map (ExtVal.eval bases), pOut.len, pOut.dq,
                  (List.range 32).map (fun i => MlKemV5SymEngine.lookupSlot (16 * i) .w128 pOut.slots))
            | _, _, _, _, _ => none) =
      some (true, true, true, true, .val (.bool (!(BitVec.ofNat 64 (j + 1) - 4#64 == 0#64))),
        tValsExpected, eValsExpected, 512, .full,
        (List.range 32).map (fun i => some (.val (.v128 (barVec ⟨i % 32, Nat.mod_lt _ (by omega)⟩))))) := by
    set_option maxRecDepth 20000 in rfl
  rcases kdec_opt_bind_some hPass with ⟨⟨nb30, a31, b31⟩, hS30, hP1⟩
  dsimp only at hP1
  rcases kdec_opt_bind_some hP1 with ⟨⟨nb31, a32, b32⟩, hS31, hP2⟩
  dsimp only at hP2
  rcases kdec_opt_bind_some hP2 with ⟨⟨cv, tb, tArgs, eb, eArgs, bOut⟩, hS32, hP3⟩
  dsimp only at hP3
  split at hP3; swap; · cases hP3
  rename_i pOut
  simp only [Option.some.injEq, Prod.mk.injEq] at hP3
  rcases hP3 with ⟨hEx31, hEx32, hExT, hExE, rfl, hTEq, hEEq, hPLen, hPDq, hPSlots⟩
  have hB0 : ∀ i eb, ([ebPoly] : List ExtBuf)[i]? = some eb → eb.base = bases i := fun i eb hi => by
    cases i <;> simp [bases, ebPoly] at hi ⊢; cases hi; rfl
  have hB31 := kdec_stepExtBr_bases hS30 hB0
  have hB32 := kdec_stepExtBr_bases hS31 hB31
  have hPBase : pOut.base = polyPtr := kdec_stepExtCondBr_bases hS32 hB32 0 pOut rfl
  have hM0 : ExtBufsMatch bases [ebPoly] [.init polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s7))] :=
    extBufsMatch_cons kdec_extBuf_matches_poly32 (extBufsMatch_nil bases)
  have hBarEq : ∀ i : Fin 32, barVec i = PV (s7.map CryptoGames.MLKEM.neonBarrettReduce16) i := fun i =>
    Decaps768DecodePure.hwBarrettVec_eq hS7 i _ _ _ rfl (by decide) (by decide)
  have hReach : BufReaches (promoteFn kdecFn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ((j + 1 < 4 ∧ out = .jump 11 tValsExpected []) ∨ (j + 1 = 4 ∧ out = .jump 33 eValsExpected [])) ∧
        ExtBufsMatch bases [pOut] m')
      30 (sargs30.map (ExtVal.eval bases)) [] [.init polyPtr .full (Ntt1024FwdBase.poly32Bytes (PV s7))] arm64BufRawSem :=
    MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast (kdecBlk_lookup : kdecFn.blocks[30]? = some (kdecBlk 30))
      (fun h => by cases h) hB0 (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl hEx31 hS30 hM0 fun m31 hM31 =>
    MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast (kdecBlk_lookup : kdecFn.blocks[31]? = some (kdecBlk 31))
      (fun h => by cases h) hB31 (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hEx31 hEx32 hS31 hM31 fun m32 hM32 =>
    MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast (cond := decide (j + 1 < 4))
      (kdecBlk_lookup : kdecFn.blocks[32]? = some (kdecBlk 32))
      (fun h => by cases h) hB32 (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hEx32 hExT hExE hS32
      rfl (by dsimp only [ExtVal.eval]; exact congrArg Val.bool (kdec_loop4_cond_eq j hj)) hM32 fun mOut hMOut => by
        by_cases hLt : j + 1 < 4
        · simp only [decide_eq_true hLt, ↓reduceIte, hTEq]; exact BufReaches.done _ _ _ _ ⟨Or.inl ⟨hLt, rfl⟩, hMOut⟩
        · simp only [decide_eq_false (by omega : ¬ j + 1 < 4), Bool.false_eq_true, ↓reduceIte, hEEq]
          exact BufReaches.done _ _ _ _ ⟨Or.inr ⟨by omega, rfl⟩, hMOut⟩
  refine kdec_use (arm64WpPromotedBlock_kdec_of_bufReaches (F := F) hReach
    (fun nb nvs nrs mOut ⟨hOut, hMOut⟩ => by
      rcases kdec_extBuf_elim1 hMOut with ⟨polyBs', rfl, _, hMP'⟩
      rw [hPBase, hPDq, kdec_extBuf_poly32_of_slots hMP' hPLen (by simpa only [hBarEq] using hPSlots), interpBufMem_singleton_init]
      rcases hOut with ⟨hLt, hJ⟩ | ⟨hEq, hJ⟩
      · cases hJ; exact hTrue hLt
      · cases hJ; exact hFalse hEq)
    (fun _ _ _ ⟨hOut, _⟩ => by rcases hOut with ⟨_, hJ⟩ | ⟨_, hJ⟩ <;> cases hJ))
    (by rw [interpBufMem_singleton_init]; sep_perm)

/-- Outer 4-poly loop `b11..b32 → b33`: deserializes `ct[0..1408)` (4 × 352 B via `deserialize_11`)
    and computes `u_hat[0..3]` (`neonPolyNtt16`) in place at `ab 0 + 14560#64` (2048 B). -/
private def kdecUHatPoly (ctBs : List (BitVec 8)) (j : Nat) : Poly16 :=
  HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNtt16
    ((decodeAndDecompress 11 ((ctBs.drop (352 * j)).take 352)).map (BitVec.ofNat 16))

private def kdecUHatPrefixBytes (ctBs : List (BitVec 8)) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => kdecUHatPrefixBytes ctBs n ++ Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs n))

private theorem kdecUHatPrefixBytes_length (ctBs : List (BitVec 8)) (n : Nat) :
    (kdecUHatPrefixBytes ctBs n).length = 512 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [kdecUHatPrefixBytes, List.length_append, ih, Ntt1024FwdBase.poly32Bytes_length]; omega

private theorem kdec_stage2_b9_to_b33
    {sretPtr skPtr ctPtr ro2120Ptr ro2130Ptr zetasPtr : BitVec 64}
    {dqCt dqZ : Dfrac}
    {hdr scr0 scr13 s3 u0 acc32 ctBs : List (BitVec 8)} {F : SepProp}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCt : ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hCtLen : ctBs.length = 1568)
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hSym3 : envCtx.symAddr 3 = ro2120Ptr)
    (hSym4 : envCtx.symAddr 4 = ro2130Ptr)
    (hSym6 : envCtx.symAddr 6 = zetasPtr)
    (hHdr : KdecHdrS1 (ab 0) sretPtr skPtr true true hdr)
    (hScr0 : scr0.length = 512) (hScr13 : scr13.length = 1536) (hS3 : s3.length = 512)
    (hU0 : u0.length = 512) (hAcc32 : acc32.length = 32)
    (hCont : ∀ (hdr' u0' acc32' : List (BitVec 8)),
      KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr' →
      u0'.length = 512 → acc32'.length = 32 →
      (ptsTo (ab 0) .full hdr' ∗
       ptsTo (ab 0 + 4288#64) .full u0' ∗
       ptsTo (ab 0 + 14560#64) .full (kdecUHatPrefixBytes ctBs 4) ∗
       ptsTo (ab 0 + 28496#64) .full acc32' ∗
       ptsTo (ab 0 + 32112#64) .full scr0 ∗
       ptsTo ctPtr dqCt ctBs ∗
       ptsTo ro2120Ptr .discarded cst16_off2120Atom.bytes ∗
       ptsTo ro2130Ptr .discarded cst16_off2130Atom.bytes ∗
       ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 33
        [ .int .w64 (ab 0 + 28760#64), .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] []) :
    (ptsTo (ab 0) .full hdr ∗
     ptsTo (ab 0 + 4288#64) .full u0 ∗
     ptsTo (ab 0 + 14560#64) .full scr0 ∗
     ptsTo (ab 0 + 15072#64) .full scr13 ∗
     ptsTo (ab 0 + 28496#64) .full acc32 ∗
     ptsTo (ab 0 + 32112#64) .full s3 ∗
     ptsTo ctPtr dqCt ctBs ∗
     ptsTo ro2120Ptr .discarded cst16_off2120Atom.bytes ∗
     ptsTo ro2130Ptr .discarded cst16_off2130Atom.bytes ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 9
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] [] := by
  refine kdec_use (kdec_step_b9_b10 hAb hCalls hSym3 hSym4 hHdr hScr0 hScr13 hS3 fun hdr0 hHdr0 => ?_)
  -- Outer 4-iteration loop at block 11 (`rem = 4 - j`)
  let Inv : Nat → List Val → RegEnv → SepProp := fun rem args regs =>
    AtomSep.sepExists fun hdrC : List (BitVec 8) =>
    AtomSep.sepExists fun u0C : List (BitVec 8) =>
    AtomSep.sepExists fun accC : List (BitVec 8) =>
    AtomSep.sepExists fun v8C : BitVec 128 =>
      ⌜1 ≤ rem ∧ rem ≤ 4 ∧ regs = [] ∧
        KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdrC ∧
        u0C.length = 512 ∧ accC.length = 32 ∧
        v8C.truncate 64 = (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16).truncate 64 ∧
        args = [ .int .w64 (ctPtr + BitVec.ofNat 64 (352 * (4 - rem))),
                 .int .w64 (ab 0 + 28760#64), .int .w64 (BitVec.ofNat 64 (4 - rem)),
                 .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
                 .int .w64 (ab 0 + 14560#64 + BitVec.ofNat 64 (512 * (4 - rem)) + 16#64),
                 .int .w64 62209#64, .int .w64 (ab 0 + 4288#64), .v128 v8C ]⌝ ∗
      ptsTo (ab 0) .full hdrC ∗
      ptsTo (ab 0 + 4288#64) .full u0C ∗
      ptsTo (ab 0 + 14560#64) .full (kdecUHatPrefixBytes ctBs (4 - rem)) ∗
      ptsTo (ab 0 + 14560#64 + BitVec.ofNat 64 (512 * (4 - rem))) .full (List.replicate (512 * rem) 0#8) ∗
      ptsTo (ab 0 + 28496#64) .full accC ∗
      ptsTo (ab 0 + 32112#64) .full scr0 ∗
      ptsTo ctPtr dqCt ctBs ∗
      ptsTo ro2120Ptr .discarded cst16_off2120Atom.bytes ∗
      ptsTo ro2130Ptr .discarded cst16_off2130Atom.bytes ∗
      ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F
  have hLoop := arm64WpPromotedBlock_loop_nat (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (fn := kdecFn) (plan := kdecPlan) (post := post) (tailPost := tailPost)
    11 Inv fun rem args regs ih => by
      refine AtomSep.sepExists_elim fun hdrC => AtomSep.sepExists_elim fun u0C =>
        AtomSep.sepExists_elim fun accC => AtomSep.sepExists_elim fun v8C => ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hRem1, hRem, hRegs, hHdrC, hU0C, hAccC, hV8C, hArgs⟩ => ?_
      subst hRegs; subst hArgs
      cases rem with
      | zero => exfalso; omega
      | succ rem' =>
        set j := 4 - (rem' + 1)
        have hj : j < 4 := by omega
        set polyPtr := ab 0 + 14560#64 + BitVec.ofNat 64 (512 * j)
        refine kdec_use (kdec_step_b11 hU0C fun u0Z hU0Z => ?_)
        have hCtSplit := ptsTo_split3_slice (base := ctPtr) (dq := dqCt) (bs := ctBs) (352 * j) 352 (by omega) (by rw [hCtLen]; omega)
        rw [hCtSplit]
        set ctSlice := (ctBs.drop (352 * j)).take 352
        have hCtSlLen : ctSlice.length = 352 := by simp [ctSlice, hCtLen]; omega
        have hCtSlBnd : (ctPtr + BitVec.ofNat 64 (352 * j)).toNat + 352 ≤ 2 ^ 64 :=
          bv64_add_toNat_le hCt (by omega)
        refine kdec_use (kdec_step_b12 hAb hCalls hCtSlBnd hCtSlLen hU0Z hAccC hV8C fun v8_1 acc1 hV8_1 hAcc1 => ?_)
        set s0 : Poly16 := (decodeAndDecompress 11 ctSlice).map (BitVec.ofNat 16)
        have hS0 : s0.size = 256 := by
          rw [show s0 = (decodeAndDecompress 11 ctSlice).map (BitVec.ofNat 16) from rfl, Array.size_map]
          exact Decaps768DecodePure.decodeAndDecompress_size 11 ctSlice
        have hRepSplit : List.replicate (512 * (rem' + 1)) (0#8 : BitVec 8) =
            List.replicate 512 0#8 ++ List.replicate (512 * rem') 0#8 := by
          rw [← List.replicate_add, show 512 + 512 * rem' = 512 * (rem' + 1) by omega]
        rw [hRepSplit, ptsTo_append (by simp only [List.length_replicate]; omega)]
        simp only [List.length_replicate]
        refine kdec_use (kdec_step_b13_to_b27 (polyOld := List.replicate 512 0#8) hj hS0 hAb hCalls hSym6 hHdrC
            (by simp only [List.length_replicate]) fun v8_2 hdr1 hV8_2 hHdr1 => ?_)
        dsimp only
        set s1 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 128 1 s0).1
        set s2 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 64 2 s1).1
        set s3p := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 32 4 s2).1
        set s4 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 16 8 s3p).1
        set s5 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 8 16 s4).1
        have hS1 : s1.size = 256 := Decaps768DecodePure.neonNttStage16_size 1 hS0 (by omega) (by decide)
        have hS2 : s2.size = 256 := Decaps768DecodePure.neonNttStage16_size 2 hS1 (by omega) (by decide)
        have hS3p : s3p.size = 256 := Decaps768DecodePure.neonNttStage16_size 4 hS2 (by omega) (by decide)
        have hS4 : s4.size = 256 := Decaps768DecodePure.neonNttStage16_size 8 hS3p (by omega) (by decide)
        have hS5 : s5.size = 256 := Decaps768DecodePure.neonNttStage16_size 16 hS4 (by omega) (by decide)
        refine kdec_use (kdec_step_b27 (dqZ := dqZ) hS5 ?_); dsimp only
        set s6 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 4 32 s5).1
        have hS6 : s6.size = 256 := Decaps768DecodePure.neonNttStage16_size 32 hS5 (by omega) (by decide)
        refine kdec_use (kdec_step_b28 hHdr1 ?_)
        refine kdec_use (kdec_step_b29 (dqZ := dqZ) hS6 ?_); dsimp only
        set s7 := (HookDischarge.CryptoMlKem.Poly.Ntt.neonNttStage16 2 64 s6).1
        have hS7 : s7.size = 256 := Decaps768DecodePure.neonNttStage16_size 64 hS6 (by omega) (by decide)
        have hNtt : s7.map CryptoGames.MLKEM.neonBarrettReduce16 = kdecUHatPoly ctBs j :=
          Decaps768DecodePure.neonPolyNtt16_of_stages rfl rfl rfl rfl rfl rfl rfl rfl
        refine kdec_use (kdec_step_b30_to_b32 hj hS7 ?_ ?_)
        · intro hLt; rw [hNtt]
          have hJNext : 4 - rem' = j + 1 := by omega
          have hNextP : polyPtr + 512#64 = ab 0 + 14560#64 + BitVec.ofNat 64 (512 * (j + 1)) := kdec_bv_add_mul _ 512 j
          rw [show ctPtr + BitVec.ofNat 64 (352 * j) + 352#64 = ctPtr + BitVec.ofNat 64 (352 * (4 - rem')) by rw [hJNext, kdec_bv_add_mul _ 352 j],
              show polyPtr + 16#64 + 512#64 = ab 0 + 14560#64 + BitVec.ofNat 64 (512 * (4 - rem')) + 16#64 by rw [hJNext, show polyPtr + 16#64 + 512#64 = polyPtr + 512#64 + 16#64 by bv_solve, hNextP],
              ← hJNext]
          refine Entails.trans ?_ (ih rem' (by omega) _ [])
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ hdr1)
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ (Ntt1024FwdBase.poly32Bytes (PV s0)))
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ acc1)
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ v8_2)
          refine AtomSep.pure_sepConj_intro_left ⟨by omega, by omega, rfl, hHdr1, Ntt1024FwdBase.poly32Bytes_length _, hAcc1, hV8_2.trans hV8_1, rfl⟩ ?_
          rw [hCtSplit, hJNext, hNextP, kdecUHatPrefixBytes, ptsTo_append (by rw [kdecUHatPrefixBytes_length, Ntt1024FwdBase.poly32Bytes_length]; omega), kdecUHatPrefixBytes_length]
          dsimp only [ctSlice, polyPtr]; sep_perm
        · intro hEq; rw [hNtt]
          exact kdec_use (hCont hdr1 (Ntt1024FwdBase.poly32Bytes (PV s0)) acc1 hHdr1 (Ntt1024FwdBase.poly32Bytes_length _) hAcc1)
            (by rw [hCtSplit, show rem' = 0 by omega, show 4 = j + 1 by omega, kdecUHatPrefixBytes,
                  ptsTo_append (by rw [kdecUHatPrefixBytes_length, Ntt1024FwdBase.poly32Bytes_length]; omega), kdecUHatPrefixBytes_length]
                simp only [Nat.mul_zero, List.replicate_zero, ptsTo_nil]; dsimp only [ctSlice, polyPtr]; sep_perm)
  refine Entails.trans ?_ (hLoop 4 _ [])
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ hdr0)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ u0)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ acc32)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow 3329#16))
  refine AtomSep.pure_sepConj_intro_left ⟨by omega, by omega, rfl, hHdr0, hU0, hAcc32, rfl, by simp⟩ ?_
  simp only [Nat.sub_self, Nat.mul_zero, kdecUHatPrefixBytes, BitVec.add_zero, ptsTo_nil, AtomSep.emp_sepConj]; sep_perm

/-! ### Section 6: Stage 3a (`b33..b34 → b35`: `memcpy u_hat` + `deserialize_5(v)`) -/

/-- Block `b33` (85 ops): copies `u_hat[0..3]` (2048 B) from `ab0 + 14560` into `ab0 + 4288`,
    reloads `ctPtr` from `hdr[136..144)`, zeroes `vBuf` (`ab0 + 26448`, 512 B), and jumps to `b34`. -/
private theorem kdec_step_b33
    {sretPtr skPtr ctPtr : BitVec 64} {dqCt : Dfrac}
    {hdr uBuf uHatBs vBuf : List (BitVec 8)} {F : SepProp}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hHdr : KdecHdrS2 (ab 0) sretPtr skPtr ctPtr hdr)
    (hUBuf : uBuf.length = 2048) (hUHat : uHatBs.length = 2048) (hVBuf : vBuf.length = 512)
    (hCont : ∀ vBuf' : List (BitVec 8), vBuf'.length = 512 →
      (ptsTo (ab 0) .full hdr ∗
       ptsTo (ab 0 + 4288#64) .full uHatBs ∗
       ptsTo (ab 0 + 14560#64) .full uHatBs ∗
       ptsTo (ab 0 + 26448#64) .full vBuf' ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 34
        [ .int .w64 (ab 0 + 26464#64), .int .w64 (ab 0 + 28760#64),
          .int .w64 3329#64, .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 1408#64 ] []) :
    (ptsTo (ab 0) .full hdr ∗
     ptsTo (ab 0 + 4288#64) .full uBuf ∗
     ptsTo (ab 0 + 14560#64) .full uHatBs ∗
     ptsTo (ab 0 + 26448#64) .full vBuf ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 33
        [ .int .w64 (ab 0 + 28760#64), .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64) ] [] := by
  have hBlk : kdecFn.blocks[33]? = some (kdecBlk 33) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  have hSplit : (kdecBlk 33).ops = (kdecBlk 33).ops.take 8 ++
      (.call 2 1 [2, 0, 4] :: (((kdecBlk 33).ops.drop 9).take 3 ++
        (.load .w64 0 :: (((kdecBlk 33).ops.drop 13).take 8 ++ (kdecBlk 33).ops.drop 21)))) := rfl
  rw [hSplit, show (kdecBlk 33).term = .br 34 [32, 55, 34, 40, 54, 53, 36] from rfl]
  simp only [List.map_append, List.map_cons]
  rw [show (kdecBlk 33).ops.take 8 =
      [.pure (.allocaAddr 0 4096) [], .pure (.allocaAddr 0 12288) [],
       .pure (.const .w32 2048#32) [], .pure (.zext .w32 .w64) [0],
       .pure (.const .w64 192#64) [], .pure (.bin .add .w64) [4, 0],
       .pure (.const .w64 2272#64) [], .pure (.bin .add .w64) [5, 0]] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons_append, evalPromotedOps,
    evalCorePureOp, evalBinOp, envGetList, envGet, List.reverse, List.reverseAux,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, argAt, Val.asInt, dite_true,
    show ab 0 + BitVec.ofInt 64 4096 + 192#64 = ab 0 + 4288#64 by rw [BitVec.add_assoc]; rfl,
    show ab 0 + BitVec.ofInt 64 12288 + 2272#64 = ab 0 + 14560#64 by rw [BitVec.add_assoc]; rfl,
    show (2048#32 : BitVec 32).zeroExtend 64 = 2048#64 from rfl]
  rw [List.nil_append]
  refine kdec_use (kdec_step_memcpy_call (n := 2048) hCalls rfl (by omega) hUBuf hUHat
    (bv64_add_toNat_le (off := 4288) (n := 2048) hAb (by omega))
    (bv64_add_toNat_le (off := 14560) (n := 2048) hAb (by omega)) ?_)
  rw [show ((kdecBlk 33).ops.drop 9).take 3 =
      [.pure (.const128 0#128) [], .pure (.allocaAddr 0 24576) [], .pure (.allocaAddr 0 136) []] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons_append, evalPromotedOps, evalCorePureOp]
  rw [List.nil_append]
  refine kdec_use (kdec_step_load_slice (w := .w64) (base := ab 0) (off := 136) (dq := .full) (bs := hdr)
    (by rw [hHdr.s1.len]; simp [MemW.bytes]) (by rw [hHdr.s1.len]; omega)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]; rfl) ?_)
  rw [hHdr.ctPtr_eq, ProofLib.Core.V5.val_decodeLE_leBytes64]
  rw [show ((kdecBlk 33).ops.drop 13).take 8 =
      [.pure (.const .w64 1872#64) [], .pure (.bin .add .w64) [3, 0],
       .pure (.const .w32 1408#32) [], .pure (.zext .w32 .w64) [0],
       .pure (.const .w32 3329#32) [], .pure (.zext .w32 .w64) [0],
       .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [5, 0]] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons_append, evalPromotedOps,
    evalCorePureOp, evalBinOp, envGetList, envGet, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, dite_true]
  rw [List.nil_append]
  refine kdec_use (arm64WpFuncM_zero128_chain 26448 512 11 (by omega)
    (by decide : checkZero128Chain 26448 512 ((kdecBlk 33).ops.drop 21) 11 = true) hVBuf rfl fun env' vBuf' hVBuf' hDrop => ?_)
  rw [show ((kdecBlk 33).ops.drop 21).length / 2 = 32 from rfl] at hDrop
  simp only [evalPromotedTerm, arm64WpFuncM_ret]
  have hGet : envGetList env' [32, 55, 34, 40, 54, 53, 36] =
      [ .int .w64 (ab 0 + 26464#64), .int .w64 (ab 0 + 28760#64), .int .w64 3329#64, .int .w64 ctPtr,
        .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 1408#64 ] := by
    rw [envGetList_of_drop_eq hDrop (by decide), show ([32, 55, 34, 40, 54, 53, 36].map (· - 32)) = [0, 23, 2, 8, 22, 21, 4] from rfl]
    simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, show ab 0 + BitVec.ofInt 64 24576 + 1872#64 + 16#64 = ab 0 + 26464#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
      show (1408#32 : BitVec 32).zeroExtend 64 = 1408#64 from rfl,
      show (3329#32 : BitVec 32).zeroExtend 64 = 3329#64 from rfl]
  rw [hGet]
  exact kdec_use (hCont vBuf' hVBuf')

private theorem kdec_b34_cond_eq (c : Nat) (hc : c < 16) :
    (!((BitVec.ofNat 64 (1408 + 10 * c) + 10#64 - 1568#64) == 0#64)) = decide (c + 1 < 16) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> first | decide | omega

/-- Block `b34` (16-iter loop): calls `deserialize_5` (`sym 7`) on `ct[1408 + 10*c .. +10)`
    and runs NEON decompress-5 into `vBuf` (`ab0 + 26448`, 512 B), exiting to `b35`. -/
private theorem kdec_step_b34
    {ctPtr : BitVec 64} {dqCt : Dfrac}
    {ctBs scr32 vBuf : List (BitVec 8)} {F : SepProp}
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCt : ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hCtLen : ctBs.length = 1568) (hScr32Len : scr32.length = 32) (hVLen : vBuf.length = 512)
    (hCont : ∀ scr32' : List (BitVec 8), scr32'.length = 32 →
      let vPoly : Poly16 := (decodeAndDecompress 5 ((ctBs.drop 1408).take 160)).map (BitVec.ofNat 16)
      (ptsTo ctPtr dqCt ctBs ∗
       ptsTo (ab 0 + 14560#64) .full scr32' ∗
       ptsTo (ab 0 + 26448#64) .full (Ntt1024FwdBase.poly32Bytes (PV vPoly)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 35
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] []) :
    (ptsTo ctPtr dqCt ctBs ∗
     ptsTo (ab 0 + 14560#64) .full scr32 ∗
     ptsTo (ab 0 + 26448#64) .full vBuf ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 34
        [ .int .w64 (ab 0 + 26464#64), .int .w64 (ab 0 + 28760#64),
          .int .w64 3329#64, .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 1408#64 ] [] := by
  set ctV : List (BitVec 8) := (ctBs.drop 1408).take 160
  have hCtVLen : ctV.length = 160 := by simp [ctV, hCtLen]
  set vPoly : Poly16 := (decodeAndDecompress 5 ctV).map (BitVec.ofNat 16)
  let G : List (BitVec 8) → SepProp := fun scrC =>
    ⌜scrC.length = 32⌝ ∗ ptsTo ctPtr dqCt ctBs ∗ ptsTo (ab 0 + 14560#64) .full scrC ∗ F
  let mkArgs : Nat → List (BitVec 8) → List Val := fun c _ =>
    [ .int .w64 (ab 0 + 26448#64 + BitVec.ofNat 64 (32 * c) + 16#64), .int .w64 (ab 0 + 28760#64),
      .int .w64 3329#64, .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
      .int .w64 (BitVec.ofNat 64 (1408 + 10 * c)) ]
  let exitArgs : List (BitVec 8) → List Val := fun _ =>
    [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ]
  refine Entails.trans (by
      refine Entails.trans ?_ (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.pure_sepConj_intro_left hScr32Len (Entails.refl _)))
      sep_perm : _ ⊢ ptsTo (ab 0 + 26448#64) .full vBuf ∗ G scr32) ?_
  have hMk0 : mkArgs 0 scr32 =
      [ .int .w64 (ab 0 + 26464#64), .int .w64 (ab 0 + 28760#64), .int .w64 3329#64, .int .w64 ctPtr,
        .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 1408#64 ] := by
    simp only [mkArgs, Nat.mul_zero, Nat.add_zero, show ab 0 + 26448#64 + 0#64 + 16#64 = ab 0 + 26464#64 by bv_solve]
  rw [← hMk0]
  refine kdec_poly16_write_loop_st (exitBlk := 35) (sOut := vPoly) (G := G) (mkArgs := mkArgs) (exitArgs := exitArgs)
    (s0 := scr32) hVLen ?_ fun scr' => ?_
  · intro c hc scrC F' hNext hExit
    refine Entails.trans (by dsimp only [G]; sep_perm : _ ⊢ ⌜scrC.length = 32⌝ ∗ _)
      (AtomSep.pure_sepConj_elim_left fun hScrC => ?_)
    have hBlk : kdecFn.blocks[34]? = some (kdecBlk 34) := kdecBlk_lookup
    refine arm64WpPromotedBlock_kdec_enter hBlk ?_
    have hSplit : (kdecBlk 34).ops = (kdecBlk 34).ops.take 6 ++
        (.call 7 2 [4, 2, 0] ::
          (.pure (.allocaAddr 0 (.ofNat 14560)) [] :: .load .w128 0 ::
           .pure (.allocaAddr 0 (.ofNat 14576)) [] :: .load .w128 0 ::
           (((kdecBlk 34).ops.drop 11).take 20 ++ (kdecBlk 34).ops.drop 31))) := rfl
    rw [hSplit, show (kdecBlk 34).term = .condBr 0 34 [1, 50, 49, 48, 47, 46, 27] 35 [50, 48, 47, 46] from rfl]
    simp only [List.map_append, List.map_cons]
    rw [show (kdecBlk 34).ops.take 6 =
        [.pure (.allocaAddr 0 12288) [], .pure (.bin .add .w64) [4, 1],
         .pure (.const .w32 10#32) [], .pure (.zext .w32 .w64) [0],
         .pure (.const .w64 2272#64) [], .pure (.bin .add .w64) [4, 0]] from rfl]
    simp only [List.map_cons, List.map_nil, List.cons_append, evalPromotedOps,
      evalCorePureOp, evalBinOp, envGetList, envGet, List.reverse,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, argAt, Val.asInt, dite_true]
    rw [List.nil_append]
    have hCtSplit := ptsTo_split3_slice (base := ctPtr) (dq := dqCt) (bs := ctBs) (1408 + 10 * c) 10 (by omega) (by omega)
    set s10 := (ctBs.drop (1408 + 10 * c)).take 10
    have hS10Len : s10.length = 10 := by rw [List.length_take, List.length_drop, hCtLen]; omega
    have hS10Eq : s10 = (ctV.drop (10 * c)).take 10 := by
      simp only [s10, ctV, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega : 10 ≤ 160 - 10 * c)]
    refine kdec_use (kdec_step_deserialize_call (d := 5) (hCalls.deserialize5_ok _ _)
      (by dsimp only [mkArgs, List.reverse, List.reverseAux]
          simp only [envGetList, envGet, List.map, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some,
            show ab 0 + BitVec.ofInt 64 12288 + 2272#64 = ab 0 + 14560#64 by bv_solve,
            show (10#32 : BitVec 32).zeroExtend 64 = 10#64 by decide]; rfl)
      hS10Len hScrC (bv64_add_toNat_le (off := 1408 + 10 * c) (n := 10) hCt (by omega))
      (bv64_add_toNat_le (off := 14560) (n := 32) hAb (by omega)) ?_)
      (by rw [hCtSplit]; sep_perm)
    set out32 := deserializeChunk16Bytes 5 s10
    have hOut32Len : out32.length = 32 := PortableDeserializeBase.deserializeChunk16Bytes_length 5 s10
    refine kdec_use (kdec_step_load_pair128_alloca 14560 hOut32Len ?_)
    set baseV := ab 0 + 26448#64 + BitVec.ofNat 64 (32 * c)
    let sbV32 : SymBuf := { base := baseV, len := 32, dq := .full }
    have hMV32 : SymBufsMatch [sbV32] [.init baseV .full ((vBuf.drop (32 * c)).take 32)] :=
      symBufsMatch_cons (symBuf_matches_cache_mem (by rw [List.length_take, List.length_drop, hVLen]; omega)
        (by omega) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)) symBufsMatch_nil
    let senv11 : List SymVal :=
      [ .val (.v128 (Arm64.word128OfBytesLE (out32.drop 16) 0)), .val (.int .w64 (ab 0 + BitVec.ofNat 64 (14560 + 16))),
        .val (.v128 (Arm64.word128OfBytesLE (out32.take 16) 0)), .val (.int .w64 (ab 0 + BitVec.ofNat 64 14560)),
        .val (.int .w64 (ab 0 + BitVec.ofInt 64 12288 + 2272#64)), .val (.int .w64 2272#64),
        .val (.int .w64 ((10#32 : BitVec 32).zeroExtend 64)), .val (.int .w32 10#32),
        .val (.int .w64 (ctPtr + BitVec.ofNat 64 (1408 + 10 * c))), .val (.int .w64 (ab 0 + BitVec.ofInt 64 12288)),
        .val (.int .w64 (BitVec.ofNat 64 (1408 + 10 * c))), .val (.int .w64 (ab 0 + 34864#64)),
        .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 ctPtr), .val (.int .w64 3329#64),
        .val (.int .w64 (ab 0 + 28760#64)), .ptr 0 16 ]
    change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv11.map (SymVal.eval (symBases [sbV32]))) _ _)
    rw [show (((kdecBlk 34).ops.drop 11).take 20).map PromotedOp.orig ++ ((kdecBlk 34).ops.drop 31).map PromotedOp.orig =
        (((kdecBlk 34).ops.drop 11).take 20).map PromotedOp.orig ++ (((kdecBlk 34).ops.drop 31).map PromotedOp.orig ++ []) by rw [List.append_nil]]
    refine kdec_use (kdec_step_symOps (symBases_agree _) rfl hMV32 fun mA hMA => ?_)
      (by rw [interpBufMem_singleton_init]; sep_perm)
    refine kdec_step_symOps (symBases_agree _) rfl hMA fun mB hMB => ?_
    rcases kdec_symBuf_elim1 hMB with ⟨outBs, rfl, _, hMout⟩
    have hRnd5 : (1267650600523377306744775507984#128 : BitVec 128) =
        Ntt768SimdBase.dup4x32 (BitVec.ofNat 32 (2 ^ (5 - 1))) := by decide
    have hD0 := kdec_decompress_vec_eq 5 (Or.inr rfl) ctV c 0 hc (by omega) (by omega)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow (BitVec.truncate 16 3329#64)) rfl
    have hD1 := kdec_decompress_vec_eq 5 (Or.inr rfl) ctV c 1 hc (by omega) (by omega)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow (BitVec.truncate 16 3329#64)) rfl
    have hOutEq : outBs = Arm64.leBytes128 (PV vPoly ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV vPoly ⟨2 * c + 1, by omega⟩) := by
      refine symBuf_matches_pair32_eq hMout rfl
        (kdec_lookupNat_eq_of_eq rfl (Eq.trans (by simpa only [out32, hS10Eq, hRnd5, ite_true] using hD0)
          (congrArg (PV vPoly) (Fin.ext (by dsimp only; omega)))))
        (kdec_lookupNat_eq_of_eq rfl (by simpa only [out32, hS10Eq, hRnd5, show ¬(1 = 0) by omega, ite_false] using hD1))
    rw [hOutEq, interpBufMem_singleton_init]
    simp only [evalPromotedOps, evalPromotedTerm]
    dsimp only [envGet, envGetList, List.map, List.append, senv11, sbV32]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      show 16 + (32#64 : BitVec 64).toNat = 48 from rfl, SymVal.eval, kdec_symBases_0,
      evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, dite_true, kdec_b34_cond_eq c hc]
    have hPack : ∀ P, (ptsTo baseV .full (Arm64.leBytes128 (PV vPoly ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV vPoly ⟨2 * c + 1, by omega⟩)) ∗ G out32 ∗ F') ⊢ P →
        (ptsTo baseV .full (Arm64.leBytes128 (PV vPoly ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV vPoly ⟨2 * c + 1, by omega⟩)) ∗
         (ptsTo (ab 0 + 14560#64) .full out32 ∗ ptsTo (ctPtr + BitVec.ofNat 64 (1408 + 10 * c)) dqCt s10 ∗
          ptsTo ctPtr dqCt (ctBs.take (1408 + 10 * c)) ∗ ptsTo (ctPtr + BitVec.ofNat 64 (1408 + 10 * c + 10)) dqCt (ctBs.drop (1408 + 10 * c + 10)) ∗ F ∗ F')) ⊢ P := fun _ h =>
      Entails.trans (by rw [hCtSplit]; sep_perm) (Entails.trans (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono (AtomSep.pure_sepConj_intro_left hOut32Len (Entails.refl _)) (Entails.refl _))) h)
    by_cases hLt : c + 1 < 16
    · simp only [hLt, decide_true, ↓reduceIte,
        show BitVec.ofNat 64 (1408 + 10 * c) + 10#64 = BitVec.ofNat 64 (1408 + 10 * (c + 1)) by
          rw [show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add, show 1408 + 10 * c + 10 = 1408 + 10 * (c + 1) by omega],
        show baseV + BitVec.ofNat 64 48 = ab 0 + 26448#64 + BitVec.ofNat 64 (32 * (c + 1)) + 16#64 by
          rw [show baseV = ab 0 + 26448#64 + BitVec.ofNat 64 (32 * c) from rfl, BitVec.add_assoc (ab 0 + 26448#64), ← BitVec.ofNat_add,
            BitVec.add_assoc (ab 0 + 26448#64), show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 32 * c + 48 = 32 * (c + 1) + 16 by omega]]
      exact kdec_use (hPack _ (hNext out32 hLt))
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact kdec_use (hPack _ (hExit out32 (by omega)))
  · exact Entails.trans (by dsimp only [G]; sep_perm : _ ⊢ ⌜scr'.length = 32⌝ ∗ _) (AtomSep.pure_sepConj_elim_left fun hScr' => kdec_use (hCont scr' hScr'))

/-! ### Section 7: Multi-Region `alloca 0` Stepper & Stage 3b (`b35..b44 → b45`, 4-Way Dot Product) -/

/-- Routes `Op.pure (.allocaAddr 0 (.ofNat n)) []` to one of up to 3 stack `SymBuf` regions:
    - `buf 0` (`spill`): `ab 0 + 2352#64`, len `208` (`2352..2560`),
    - `buf 1` (`acc`):   `ab 0 + 28496#64`, len `512` (`28496..29008`),
    - `buf 2` (`scr0`, when `useScr = true`): `ab 0 + 14560#64`, len `512` (`14560..15072`),
    falling back to `.val (.int .w64 (ab0 + BitVec.ofNat 64 n))` for non-dereferenced addresses. -/
private theorem kdec_extBuf_poly32_of_chunk16
    {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {f : Fin 32 → BitVec 128}
    (hM : eb.Matches bases (.init base dq bs)) (hLen : eb.len = 512)
    (hClob : eb.clobbered = [])
    (hC16 : eb.chunk16 = some fun i => f ⟨i % 32, Nat.mod_lt _ (by omega)⟩) :
    bs = Ntt1024FwdBase.poly32Bytes f := by
  rcases hM with ⟨bs', hCellEq, hBsLen', _, _, hC16M, _⟩; cases hCellEq
  refine kdec_poly32Bytes_eq_of_chunks (by rw [hBsLen', hLen]) fun i => ?_
  have hCh := hC16M _ i.val hC16 (by omega) (by rw [hClob]; rfl)
  simpa only [Val.encodeLE, Nat.mod_eq_of_lt i.isLt] using hCh

private abbrev kdecDotSpillCache (acc : Poly16) : List (Nat × BitVec 128) :=
  [ (0,   PV acc ⟨12, by omega⟩), (16,  PV acc ⟨11, by omega⟩),
    (32,  PV acc ⟨10, by omega⟩), (48,  PV acc ⟨9,  by omega⟩),
    (64,  PV acc ⟨8,  by omega⟩), (80,  PV acc ⟨7,  by omega⟩),
    (96,  PV acc ⟨6,  by omega⟩), (112, PV acc ⟨5,  by omega⟩),
    (128, PV acc ⟨4,  by omega⟩), (144, PV acc ⟨3,  by omega⟩),
    (160, PV acc ⟨2,  by omega⟩), (176, PV acc ⟨1,  by omega⟩),
    (192, PV acc ⟨0,  by omega⟩) ]

private abbrev kdecDotSbSpill (ab0 : BitVec 64) (acc : Poly16) : SymBuf :=
  { base := ab0 + 2352#64, len := 208, dq := .full, cache16 := kdecDotSpillCache acc }

private abbrev kdecDotB37Vals (ab0 ctPtr zetasPtr : BitVec 64) (j : Nat) (acc : Poly16) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 j),
    .int .w64 (ab0 + 30576#64 + BitVec.ofNat 64 (512 * j)),
    .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab0 + 28760#64), .int .w64 ctPtr,
    .int .w64 (ab0 + 28496#64), .int .w64 (ab0 + 34864#64),
    .v128 0#128,
    .v128 (PV acc ⟨31, by omega⟩), .v128 (PV acc ⟨23, by omega⟩),
    .int .w64 (ab0 + 4288#64 + BitVec.ofNat 64 (512 * j)),
    .v128 (PV acc ⟨25, by omega⟩), .v128 (PV acc ⟨26, by omega⟩), .v128 (PV acc ⟨27, by omega⟩),
    .v128 (PV acc ⟨13, by omega⟩), .v128 (PV acc ⟨14, by omega⟩), .v128 (PV acc ⟨15, by omega⟩),
    .v128 (PV acc ⟨16, by omega⟩), .v128 (PV acc ⟨17, by omega⟩), .v128 (PV acc ⟨20, by omega⟩),
    .v128 (PV acc ⟨24, by omega⟩), .v128 (PV acc ⟨18, by omega⟩), .v128 (PV acc ⟨19, by omega⟩),
    .v128 (PV acc ⟨21, by omega⟩), .v128 (PV acc ⟨22, by omega⟩),
    .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab0 + 14560#64),
    .v128 (PV acc ⟨28, by omega⟩), .v128 (PV acc ⟨29, by omega⟩), .v128 (PV acc ⟨30, by omega⟩) ]

private theorem kdec_extBuf_to_spillMatch
    {bases : Nat → BitVec 64} {eb : ExtBuf} {ab0 base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {acc : Poly16}
    (hM : eb.Matches bases (.init base dq bs)) (hLen : eb.len = 208)
    (hSlots : (List.range 13).map (fun i => MlKemV5SymEngine.lookupSlot (16 * i) .w128 eb.slots) =
      (List.range 13).map (fun i => some (.val (.v128 (PV acc ⟨12 - i, by omega⟩))))) :
    (kdecDotSbSpill ab0 acc).Matches (.init (ab0 + 2352#64) .full bs) := by
  have hBsLen : bs.length = 208 := by
    rcases hM with ⟨bs', hCellEq, hBsLen', _, _, _, _⟩; cases hCellEq; rw [hBsLen', hLen]
  refine ⟨bs, rfl, hBsLen, by dsimp only [kdecDotSbSpill]; decide, fun _ h => (by cases h), fun off v hLk => ?_,
    fun _ _ h => (by cases h), fun _ _ h _ _ => (by cases h)⟩
  have hm := lookupNat_mem hLk
  have hSlot (k : Nat) (hk : k < 13) : (bs.drop (16 * k)).take 16 = Arm64.leBytes128 (PV acc ⟨12 - k, by omega⟩) := by
    have hAt := congrArg (fun l => l[k]?) hSlots
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hAt
    exact (hM.get_slot128 hAt).2
  simp only [kdecDotSpillCache, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  dsimp only [kdecDotSbSpill]
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by omega, by omega, hSlot 0 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 1 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 2 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 3 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 4 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 5 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 6 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 7 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 8 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 9 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 10 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 11 (by omega)⟩
  · exact ⟨by omega, by omega, hSlot 12 (by omega)⟩

set_option maxRecDepth 4096 in
/-- Blocks `b35` + `b36` → `b37`: zeroes `spill[2352..2560)` and `accBuf[28496..29008)` and
    initializes all 19 NEON accumulator registers to `0#128 = PV zeroPoly16 i`. -/
private theorem kdec_step_b35_b36
    {ctPtr zetasPtr : BitVec 64} {spillBs accBs : List (BitVec 8)} {F : SepProp}
    (hSym8 : envCtx.symAddr 8 = zetasPtr + 134#64)
    (hSpill : spillBs.length = 208) (hAcc : accBs.length = 512)
    (hCont : ∀ spill0 acc0 : List (BitVec 8),
      (kdecDotSbSpill (ab 0) Decaps768CpaDecPure.zeroPoly16).Matches (.init (ab 0 + 2352#64) .full spill0) →
      acc0 = Ntt1024FwdBase.poly32Bytes (PV Decaps768CpaDecPure.zeroPoly16) →
      (ptsTo (ab 0 + 2352#64) .full spill0 ∗ ptsTo (ab 0 + 28496#64) .full acc0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 37
        (kdecDotB37Vals (ab 0) ctPtr zetasPtr 0 Decaps768CpaDecPure.zeroPoly16) []) :
    (ptsTo (ab 0 + 2352#64) .full spillBs ∗ ptsTo (ab 0 + 28496#64) .full accBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 35
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] [] := by
  let ecfg : ExtCfg := { align0 := false, allowAny := false }
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 + 2352#64 | 1 => ab 0 + 28496#64 | _ => ab 0
  let symMap : SymId → Int → Option ExtVal := fun s o => if s == 8 && o == 0 then some (.val (.int .w64 (zetasPtr + 134#64))) else none
  let allocaMap := MlKemV5SymEngine.allocaMapOfRegions 2 [(2352, 208, 0), (28496, 512, 1)]
  let ebSp : ExtBuf := { base := ab 0 + 2352#64, len := 208, dq := .full }
  let ebAc : ExtBuf := { base := ab 0 + 28496#64, len := 512, dq := .full }
  let sargs35 : List ExtVal :=
    [ .val (.int .w64 (ab 0 + 28760#64)), .val (.int .w64 ctPtr),
      .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 (ab 0 + 34864#64)) ]
  let a37Expected : List ExtVal :=
    [ .val (.int .w64 0#64), .ptr 1 2080, .val (.int .w64 (zetasPtr + 134#64)),
      .val (.int .w64 (ab 0 + 28760#64)), .val (.int .w64 ctPtr), .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 (ab 0 + 34864#64)),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .ptr 2 4288,
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0#128), .val (.v128 0#128), .val (.int .w64 62209#64), .val (.int .w64 3329#64), .ptr 2 14560,
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128) ]
  have hPass :
      ((MlKemV5SymEngine.stepExtBr ecfg symMap allocaMap (kdecBlk 35) sargs35 [ebSp, ebAc]).bind fun (nb35, a36, b36) =>
        (MlKemV5SymEngine.stepExtBr ecfg symMap allocaMap (kdecBlk 36) a36 b36).bind fun (nb36, a37, b37) =>
          match nb35, nb36, b37 with
          | 36, 37, [spOut, acOut] =>
              some (extEnvAllExact a36, extEnvAllExact a37, a37, spOut.len, acOut.len, spOut.dq, acOut.dq,
                (List.range 13).map (fun i => MlKemV5SymEngine.lookupSlot (16 * i) .w128 spOut.slots),
                (List.range 32).map (fun i => MlKemV5SymEngine.lookupSlot (16 * i) .w128 acOut.slots))
          | _, _, _ => none) =
      some (true, true, a37Expected, 208, 512, .full, .full,
        (List.range 13).map (fun _ => some (.val (.v128 0#128))),
        (List.range 32).map (fun _ => some (.val (.v128 0#128)))) := rfl
  rcases kdec_opt_bind_some hPass with ⟨⟨nb35, a36, b36⟩, hS35, hP1⟩
  dsimp only at hP1
  rcases kdec_opt_bind_some hP1 with ⟨⟨nb36, a37, b37⟩, hS36, hP2⟩
  dsimp only at hP2
  split at hP2; swap; · cases hP2
  rename_i spOut acOut
  simp only [Option.some.injEq, Prod.mk.injEq] at hP2
  rcases hP2 with ⟨hEx36, hEx37, rfl, hSpL, hAcL, hSpDq, hAcDq, hSpSlots, hAcSlots⟩
  have hSymOk : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)) := fun s addend ev h => by
    simp only [symMap] at h; split at h <;> cases h
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
    simp [ExtVal.Matches, hSym8]
  have hAllocaOk := kdec_allocaMapOfRegions_ok (ab := ab) (bases := bases) (baseIdx := 2)
    (regs := [(2352, 208, 0), (28496, 512, 1)]) rfl (fun s l bi hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl)
  have hB0 : ∀ i eb, ([ebSp, ebAc] : List ExtBuf)[i]? = some eb → eb.base = bases i := fun i eb hi => by
    rcases i with _ | _ | i <;> simp [bases, ebSp, ebAc] at hi ⊢ <;> (cases hi; rfl)
  have hB36 := kdec_stepExtBr_bases hS35 hB0
  have hB37 := kdec_stepExtBr_bases hS36 hB36
  have hM0 : ExtBufsMatch bases [ebSp, ebAc] [.init (ab 0 + 2352#64) .full spillBs, .init (ab 0 + 28496#64) .full accBs] :=
    extBufsMatch_cons (by have h := ExtBuf.Matches.init_scratch (bases := bases) (base := ab 0 + 2352#64) (bs := spillBs) (by rw [hSpill]; decide); rw [hSpill] at h; exact h)
      (extBufsMatch_cons (by have h := ExtBuf.Matches.init_scratch (bases := bases) (base := ab 0 + 28496#64) (bs := accBs) (by rw [hAcc]; decide); rw [hAcc] at h; exact h)
        (extBufsMatch_nil bases))
  have hReach : BufReaches (promoteFn kdecFn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => out = .jump 37 (a37Expected.map (ExtVal.eval bases)) [] ∧ ExtBufsMatch bases [spOut, acOut] m')
      35 (sargs35.map (ExtVal.eval bases)) [] [.init (ab 0 + 2352#64) .full spillBs, .init (ab 0 + 28496#64) .full accBs] arm64BufRawSem :=
    MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast (kdecBlk_lookup : kdecFn.blocks[35]? = some (kdecBlk 35))
      (fun h => by cases h) hB0 hSymOk hAllocaOk rfl hEx36 hS35 hM0 fun m36 hM36 =>
      MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast (kdecBlk_lookup : kdecFn.blocks[36]? = some (kdecBlk 36))
        (fun h => by cases h) hB36 hSymOk hAllocaOk hEx36 hEx37 hS36 hM36 fun m37 hM37 =>
        BufReaches.done _ _ _ _ ⟨rfl, hM37⟩
  have hA37Eq : a37Expected.map (ExtVal.eval bases) = kdecDotB37Vals (ab 0) ctPtr zetasPtr 0 Decaps768CpaDecPure.zeroPoly16 := by
    simp only [a37Expected, kdecDotB37Vals, List.map_cons, List.map_nil, ExtVal.eval, bases,
      Nat.mul_zero, BitVec.add_zero, Decaps768CpaDecPure.polyVec128_zeroPoly16,
      show ab 0 + 28496#64 + BitVec.ofNat 64 2080 = ab 0 + 30576#64 by bv_solve]
  refine kdec_use (arm64WpPromotedBlock_kdec_of_bufReaches (F := F) hReach
    (fun nb nvs nrs m37 ⟨hOut, hM37⟩ => by
      cases hOut; rw [hA37Eq]
      rcases kdec_extBuf_elim2 hM37 with ⟨spill0, acc0, rfl, _, hMSp0, _, hMAc0⟩
      rw [hB37 0 spOut rfl, hB37 1 acOut rfl, hSpDq, hAcDq]
      dsimp only [bases]
      exact kdec_use (hCont spill0 acc0
        (kdec_extBuf_to_spillMatch hMSp0 hSpL (by simpa only [Decaps768CpaDecPure.polyVec128_zeroPoly16] using hSpSlots))
        (kdec_extBuf_poly32_of_slots hMAc0 hAcL (by simpa only [Decaps768CpaDecPure.polyVec128_zeroPoly16] using hAcSlots)))
        (by rw [interpBufMem_pair_init]; sep_perm))
    (fun _ _ _ ⟨hOut, _⟩ => by cases hOut))
    (by rw [interpBufMem_pair_init]; sep_perm)

private theorem kdec_step_b37
    {ctPtr zetasPtr : BitVec 64} {j : Nat} {acc : Poly16}
    {scr0 : List (BitVec 8)} {F : SepProp}
    (hScr0 : scr0.length = 512)
    (hCont : ∀ scr0' : List (BitVec 8), scr0'.length = 512 →
      (ptsTo (ab 0 + 14560#64) .full scr0' ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 38
        ([ .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
         (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1 ++
         [ .int .w64 0#64, .int .w64 (zetasPtr + 134#64) ]) []) :
    (ptsTo (ab 0 + 14560#64) .full scr0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 37
        (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc) [] := by
  have hBlk : kdecFn.blocks[37]? = some (kdecBlk 37) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  have hSplit : (kdecBlk 37).ops = (kdecBlk 37).ops.take 7 ++ (kdecBlk 37).ops.drop 7 := rfl
  have hTerm : (kdecBlk 37).term =
      .br 38 [34, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36, 32] := rfl
  rw [hSplit, hTerm]
  simp only [List.map_append]
  have hPre7 : (kdecBlk 37).ops.take 7 =
      [.pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [1, 0],
       .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [34, 0],
       .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 34]] := rfl
  rw [hPre7]
  simp only [List.map_cons, List.map_nil, List.cons_append, evalPromotedOps,
    evalCorePureOp, evalBinOp, envGetList, envGet, List.reverse, List.reverseAux,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, argAt, Val.asInt, dite_true]
  rw [List.nil_append]
  have hZero37 : checkZero128Chain 14560 512 ((kdecBlk 37).ops.drop 7) 30 = true := by decide
  refine arm64WpFuncM_zero128_chain 14560 512 30 (by omega) hZero37 hScr0 rfl fun env' scr0' hScr0' hDrop => ?_
  have hLenDrop37 : ((kdecBlk 37).ops.drop 7).length / 2 = 32 := rfl
  rw [hLenDrop37] at hDrop
  simp only [evalPromotedTerm, arm64WpFuncM_ret]
  have hAddJ : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hGet : envGetList env' [34, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36, 32] =
      ([ .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
       (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1 ++
       [ .int .w64 0#64, .int .w64 (zetasPtr + 134#64) ]) := by
    rw [envGetList_of_drop_eq hDrop (by decide)]
    simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.drop, BitVec.zero_or, hAddJ]
    rfl
  rw [hGet]
  exact hCont scr0' hScr0'

/-- Helper: loading `word16OfBytesLE` from a 2-byte slice of `zetasAtom.bytes` at `2 * k`
    yields `zetaTableAt k` and fails the `== 0x8000#32` bounds-check trap. -/
private theorem kdec_zetas_load16_ne_trap (k : Nat) (hk : k < 128) :
    let w16 := Arm64.word16OfBytesLE ((Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2) 0
    w16 = HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt k ∧
    ((BitVec.truncate 32 (BitVec.zeroExtend 64 w16) - 32768#32) == 0#32) = false := by
  have hW16 : Arm64.word16OfBytesLE ((Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2) 0 =
      Arm64.word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k) := by
    simp only [Arm64.word16OfBytesLE, List.getD_eq_getElem?_getD, Nat.add_zero,
      List.getElem?_take, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega,
      ↓reduceIte, List.getElem?_drop]
  have hZeta : Arm64.word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k) =
      HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt k := by
    rw [Decaps768Defs.zetasAtom_word16_eq hk, HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt_eq_zetasTimesMontgomeryR hk]
  have hNe := Decaps768Defs.zetasAtom_u16_zext32_ne_0x8000 hk
  refine ⟨hW16.trans hZeta, ?_⟩
  rw [hW16]
  have hTrunc : BitVec.truncate 32 (BitVec.zeroExtend 64 (Arm64.word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k))) =
      (Arm64.word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).zeroExtend 32 := by bv_solve
  rw [hTrunc]
  cases hb : (((Arm64.word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).zeroExtend 32 - 32768#32) == 0#32)
  · rfl
  · exfalso
    have hEq : (Arm64.word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).zeroExtend 32 - 32768#32 = 0#32 := eq_of_beq hb
    have hEq2 : (Arm64.word16OfBytesLE Decaps768Defs.zetasAtom.bytes (2 * k)).zeroExtend 32 = 0x00008000#32 := by bv_solve
    rw [hEq2] at hNe; cases hNe

private theorem kdec_b42_zext16_trunc16 (z : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 z) = z := by bv_solve

private def kdecRawZetaVec (zA zB : BitVec 16) : BitVec 128 :=
  Ntt768SimdBase.simdIns16
    (Ntt768SimdBase.simdIns16
      (Ntt768SimdBase.simdIns16
        (BitVec.zeroExtend 128 (BitVec.truncate 32 (BitVec.zeroExtend 64 zA))) 1
        (BitVec.truncate 16 (BitVec.zeroExtend 64 zB))) 2
      (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 zA))))) 3
    (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 zB))))

private theorem kdec_b42_zeta_vec_eq (zA zB : BitVec 16) :
    kdecRawZetaVec zA zB = Decaps768CpaDecPure.hwNttZetaVec zA zB := by
  dsimp only [kdecRawZetaVec]
  rw [Decaps768CpaDecPure.zext128_trunc32_zext64_16, kdec_b42_zext16_trunc16,
      Decaps768CpaDecPure.neg32_zext64_trunc16, Decaps768CpaDecPure.neg32_zext64_trunc16]
  rfl

/-- Shared 12-op `b38..b41` bounds-checked `zetas[2*k]` load step (prunes panic branches `b382..b385`). -/
private theorem kdec_step_b38_b41_one
    {b tb fb : BlockId} {ldVar : VarId} {tVars fVars : List VarId}
    {args fArgs : List Val} {e2 : List Val}
    {zetasPtr : BitVec 64} {dqZ : Dfrac} {k : Nat} {F : SepProp}
    (hk : k < 128)
    (hBlk : kdecFn.blocks[b]? = some (kdecBlk b))
    (hSplit : (kdecBlk b).ops = (kdecBlk b).ops.take 2 ++ (.load .w16 ldVar ::
      [.pure (.zext .w16 .w64) [0], .pure (.trunc .w64 .w32) [0],
       .pure (.const .w32 32768#32) [], .pure (.bin .sub .w32) [1, 0],
       .pure (.const .w32 0#32) [], .pure (.cmp .slt .w32) [1, 0],
       .pure (.cmp .eq .w32) [2, 1], .pure (.cmp .uge .w32) [5, 4],
       .pure (.ovf .subS .w32) [6, 5]]))
    (hTerm : (kdecBlk b).term = .condBr 2 tb tVars fb fVars)
    (hPre2 : evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((kdecBlk b).ops.take 2).map .orig)
      args.reverse [] (fun e r => .ret (e, r)) = .ret (e2, []))
    (hAddr2 : envGet e2 ldVar = .int .w64 (zetasPtr + BitVec.ofNat 64 (2 * k)))
    (hFArgs :
      let z16 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt k
      let eEnd :=
        .bool (evalOvfPred .subS .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 z16)) 32768#32) ::
        .bool (evalCmpPred .uge .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 z16)) 32768#32) ::
        .bool (evalCmpPred .eq .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 z16) - 32768#32) 0#32) ::
        .bool (evalCmpPred .slt .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 z16) - 32768#32) 0#32) ::
        .int .w32 0#32 ::
        .int .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 z16) - 32768#32) ::
        .int .w32 32768#32 ::
        .int .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 z16)) ::
        .int .w64 (BitVec.zeroExtend 64 z16) ::
        .int .w16 z16 :: e2
      envGetList eEnd fVars = fArgs)
    (hCont : (ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost fb fArgs []) :
    (ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost b args [] := by
  have hZLen : Decaps768Defs.zetasAtom.bytes.length = 256 := Encaps2Defs.zetas_atom_length
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  rw [hSplit, hTerm]
  simp only [List.map_append, List.map_cons]
  rw [evalPromotedOps_append_bind envCtx.symAddr ab cfg.tlsBase ((kdecBlk b).ops.take 2) _ args.reverse [] _]
  rw [hPre2]
  simp only [FuncM.bind]
  refine kdec_step_load_slice (w := .w16) (base := zetasPtr) (off := 2 * k) (dq := dqZ)
    (bs := Decaps768Defs.zetasAtom.bytes) (by simp only [MemW.bytes, hZLen]; omega) (by omega) hAddr2 ?_
  have ⟨hW16, hNe⟩ := kdec_zetas_load16_ne_trap k hk
  have hDec : Val.decodeLE .w16 ((Decaps768Defs.zetasAtom.bytes.drop (2 * k)).take 2) =
      .int .w16 (HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt k) := by
    simp only [Val.decodeLE, hW16]
  rw [hDec]
  simp only [evalPromotedOps, evalCorePureOp, evalBinOp,
    envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, dite_true]
  rw [hW16] at hNe
  have hCmpEq : evalCmpPred .eq .w32
      (BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt k)) - 32768#32) 0#32 = false := hNe
  simp only [evalPromotedTerm, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.asBool, hCmpEq, Bool.false_eq_true, ↓reduceIte,
    arm64WpFuncM_ret]
  rw [← hCmpEq]
  exact Eq.mp (congrArg (fun a => _ ⊢ arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost fb a []) hFArgs.symm) hCont

private theorem kdec_b42_take2_rfl (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (rest : List PromotedOp) (z0 z1 z2 z3 : BitVec 16) (sPtr uPtr ab14560 offC : BitVec 64)
    (vJ1 vZetaNext w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 : Val)
    (k : List Val → RegEnv → FuncM StepOutcome) :
    let vals : List Val :=
      [.int .w64 (BitVec.zeroExtend 64 z3), .int .w64 (BitVec.zeroExtend 64 z1), vJ1,
       .int .w64 sPtr, w1, w2, w3, w4, w5, w6, w7, w8,
       .int .w64 uPtr, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22,
       .int .w64 62209#64, .int .w64 3329#64, .int .w64 ab14560, w23, w24, w25,
       .int .w64 offC, vZetaNext, .int .w64 (BitVec.zeroExtend 64 z0), .int .w64 (BitVec.zeroExtend 64 z2)]
    evalPromotedOps symAddr ab tls
      ([.pure (.bin .add .w64) [33, 3], .pure (.bin .add .w64) [25, 4]].map .orig ++ rest)
      vals.reverse [] k =
    evalPromotedOps symAddr ab tls rest
      (.int .w64 (uPtr + offC) :: .int .w64 (sPtr + offC) :: vals.reverse) [] k := rfl

private theorem kdec_b42_condBr_rfl
    {P : SepProp} {e : List Val} {cVar : VarId} {tb fb : BlockId} {tVars fVars : List VarId}
    {condB : Bool} {tOut fOut : List Val}
    (hCond : (envGet e cVar).asBool = condB)
    (hT : envGetList e tVars = tOut)
    (hF : envGetList e fVars = fOut)
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | StepOutcome.jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost nb nvs nrs
        | StepOutcome.ret vals _ => |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ tailPost vals))
      (if condB then FuncM.ret (StepOutcome.jump tb tOut []) else FuncM.ret (StepOutcome.jump fb fOut []))) :
    P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | StepOutcome.jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost nb nvs nrs
        | StepOutcome.ret vals _ => |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [] e []
        (fun env' regs' => evalPromotedTerm (.condBr cVar tb tVars fb fVars) env' regs')) := by
  simp only [evalPromotedOps, evalPromotedTerm, hCond, hT, hF]
  exact hCont

private def kdecB42Chunk1 : List Op := ((kdecBlk 42).ops.drop 2).take 15
private def kdecB42Chunk2 : List Op := ((kdecBlk 42).ops.drop 17).take 15
private def kdecB42Chunk3 : List Op := ((kdecBlk 42).ops.drop 32).take 15
private def kdecB42Chunk4 : List Op := ((kdecBlk 42).ops.drop 47).take 18
private def kdecB42Chunk5 : List Op := ((kdecBlk 42).ops.drop 65).take 18
private def kdecB42Chunk6 : List Op := (kdecBlk 42).ops.drop 83

private theorem kdec_b42_body_fe
    (sPtr uPtr ab14560 offC : BitVec 64) (z0 z1 z2 z3 : BitVec 16) (s0 s1 u0 u1 : BitVec 128)
    (vJ1 vZetaNext w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 : Val)
    (old32 : List (BitVec 8)) {F : SepProp} (hOld32 : old32.length = 32)
    (hCont :
      let out0 := Decaps768CpaDecPure.hwNttMulOut0 s0 s1 u0 u1
        (Decaps768CpaDecPure.hwNttZetaVec z0 z2) (Decaps768CpaDecPure.hwNttZetaVec z1 z3)
      let out1 := Decaps768CpaDecPure.hwNttMulOut1 s0 s1 u0 u1
        (Decaps768CpaDecPure.hwNttZetaVec z0 z2) (Decaps768CpaDecPure.hwNttZetaVec z1 z3)
      let baseArgs : List Val :=
        [vJ1, .int .w64 sPtr, w1, w2, w3, w4, w5, w6, w7, w8,
         .int .w64 uPtr, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22,
         .int .w64 62209#64, .int .w64 3329#64, .int .w64 ab14560, w23, w24, w25]
      (ptsTo (sPtr + offC) .full (Arm64.leBytes128 s0 ++ Arm64.leBytes128 s1) ∗
       ptsTo (uPtr + offC) .full (Arm64.leBytes128 u0 ++ Arm64.leBytes128 u1) ∗
       ptsTo (ab14560 + offC) .full (Arm64.leBytes128 out0 ++ Arm64.leBytes128 out1) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit
          (fun out => match out with
            | StepOutcome.jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost nb nvs nrs
            | StepOutcome.ret vals _ => |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ post vals))
          (fun vals => |==> (planKeptRes arm64V4Arch.logic kdecFn.allocas kdecPlan ab ∗ tailPost vals))
          (if !((offC + 32#64 - 512#64) == 0#64) then
            FuncM.ret (StepOutcome.jump 38 (baseArgs ++ [.int .w64 (offC + 32#64), vZetaNext]) [])
           else
            FuncM.ret (StepOutcome.jump 43 baseArgs []))) :
    let vals : List Val :=
      [.int .w64 (BitVec.zeroExtend 64 z3), .int .w64 (BitVec.zeroExtend 64 z1), vJ1,
       .int .w64 sPtr, w1, w2, w3, w4, w5, w6, w7, w8,
       .int .w64 uPtr, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22,
       .int .w64 62209#64, .int .w64 3329#64, .int .w64 ab14560, w23, w24, w25,
       .int .w64 offC, vZetaNext, .int .w64 (BitVec.zeroExtend 64 z0), .int .w64 (BitVec.zeroExtend 64 z2)]
    (ptsTo (sPtr + offC) .full (Arm64.leBytes128 s0 ++ Arm64.leBytes128 s1) ∗
     ptsTo (uPtr + offC) .full (Arm64.leBytes128 u0 ++ Arm64.leBytes128 u1) ∗
     ptsTo (ab14560 + offC) .full old32 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 42 vals [] := by
  intro vals
  have hBlk : kdecFn.blocks[42]? = some (kdecBlk 42) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  have hSplit : (kdecBlk 42).ops =
      (kdecBlk 42).ops.take 2 ++ (kdecB42Chunk1 ++ (kdecB42Chunk2 ++
      (kdecB42Chunk3 ++ (kdecB42Chunk4 ++ (kdecB42Chunk5 ++ kdecB42Chunk6))))) := by
    dsimp only [kdecB42Chunk1, kdecB42Chunk2, kdecB42Chunk3, kdecB42Chunk4, kdecB42Chunk5, kdecB42Chunk6]
    rw [show (kdecBlk 42).ops.drop 83 = ((kdecBlk 42).ops.drop 65).drop 18 by rw [List.drop_drop],
        List.take_append_drop,
        show (kdecBlk 42).ops.drop 65 = ((kdecBlk 42).ops.drop 47).drop 18 by rw [List.drop_drop],
        List.take_append_drop,
        show (kdecBlk 42).ops.drop 47 = ((kdecBlk 42).ops.drop 32).drop 15 by rw [List.drop_drop],
        List.take_append_drop,
        show (kdecBlk 42).ops.drop 32 = ((kdecBlk 42).ops.drop 17).drop 15 by rw [List.drop_drop],
        List.take_append_drop,
        show (kdecBlk 42).ops.drop 17 = ((kdecBlk 42).ops.drop 2).drop 15 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  have hTerm : (kdecBlk 42).term =
      .condBr 0 38 [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 40, 91]
                43 [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93] := rfl
  rw [hSplit, hTerm]
  simp only [List.map_append]
  rw [show (kdecBlk 42).ops.take 2 = [.pure (.bin .add .w64) [33, 3], .pure (.bin .add .w64) [25, 4]] from rfl]
  rw [kdec_b42_take2_rfl]
  let sbS32 : SymBuf := { base := sPtr + offC, len := 32, dq := .full, cache16 := [(0, s0), (16, s1)] }
  let sbU32 : SymBuf := { base := uPtr + offC, len := 32, dq := .full, cache16 := [(0, u0), (16, u1)] }
  let sbO32 : SymBuf := { base := ab14560 + offC, len := 32, dq := .full }
  have hM3 : SymBufsMatch [sbS32, sbU32, sbO32]
      [.init (sPtr + offC) .full (Arm64.leBytes128 s0 ++ Arm64.leBytes128 s1),
       .init (uPtr + offC) .full (Arm64.leBytes128 u0 ++ Arm64.leBytes128 u1),
       .init (ab14560 + offC) .full old32] :=
    symBufsMatch_cons (symBuf_matches_pair32_init (sPtr + offC) _ _)
      (symBufsMatch_cons (symBuf_matches_pair32_init (uPtr + offC) _ _)
        (symBufsMatch_cons (symBuf_matches_cache_mem hOld32 (by omega) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
          symBufsMatch_nil))
  let senv2 : List SymVal := .ptr 1 0 :: .ptr 0 0 :: vals.reverse.map .val
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv2.map (SymVal.eval (symBases [sbS32, sbU32, sbO32]))) _ _)
  refine kdec_use (kdec_step_symOps (symBases_agree _) rfl hM3 fun m1 hM1 => ?_)
    (by rw [interpBufMem_triple_init]; sep_perm)
  refine kdec_step_symOps (symBases_agree _) rfl hM1 fun m2 hM2 => ?_
  refine kdec_step_symOps (symBases_agree _) rfl hM2 fun m3 hM3' => ?_
  rw [List.map_cons,
    show SymVal.eval (symBases [sbS32, sbU32, sbO32])
        (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .add .w64)
          [.int .w64 ab14560, .int .w64 offC])) =
        SymVal.eval (symBases [sbS32, sbU32, sbO32]) (.ptr 2 0) from rfl,
    ← List.map_cons,
    show kdecB42Chunk6.map PromotedOp.orig = kdecB42Chunk6.map PromotedOp.orig ++ [] by simp]
  refine kdec_step_symOps (symBases_agree _) rfl hM3' fun m4 hM4 => ?_
  refine kdec_step_symOps (symBases_agree _) rfl hM4 fun m5 hM5 => ?_
  refine kdec_step_symOps (symBases_agree _) rfl hM5 fun m6 hM6 => ?_
  rcases kdec_symBuf_elim3 hM6 with ⟨sOutBs, uOutBs, oOutBs, rfl, _, hMsOut, _, hMuOut, _, hMoOut⟩
  have hOEq : oOutBs =
      Arm64.leBytes128 (Decaps768CpaDecPure.hwNttMulOut0 s0 s1 u0 u1
        (Decaps768CpaDecPure.hwNttZetaVec z0 z2) (Decaps768CpaDecPure.hwNttZetaVec z1 z3)) ++
      Arm64.leBytes128 (Decaps768CpaDecPure.hwNttMulOut1 s0 s1 u0 u1
        (Decaps768CpaDecPure.hwNttZetaVec z0 z2) (Decaps768CpaDecPure.hwNttZetaVec z1 z3)) := by
    refine symBuf_matches_pair32_eq hMoOut rfl ?_ ?_ <;>
    · refine kdec_lookupNat_eq_of_eq rfl ?_
      simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true,
        show BitVec.truncate 16 (62209#64 : BitVec 64) = 62209#16 from rfl,
        show BitVec.truncate 16 (3329#64 : BitVec 64) = 3329#16 from rfl,
        show Ntt768SimdBase.simdIns16
          (Ntt768SimdBase.simdIns16
            (Ntt768SimdBase.simdIns16
              (BitVec.zeroExtend 128 (BitVec.truncate 32 (BitVec.zeroExtend 64 z0))) 1
              (BitVec.truncate 16 (BitVec.zeroExtend 64 z2))) 2
            (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 z0))))) 3
          (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 z2)))) =
          Decaps768CpaDecPure.hwNttZetaVec z0 z2 from kdec_b42_zeta_vec_eq z0 z2,
        show Ntt768SimdBase.simdIns16
          (Ntt768SimdBase.simdIns16
            (Ntt768SimdBase.simdIns16
              (BitVec.zeroExtend 128 (BitVec.truncate 32 (BitVec.zeroExtend 64 z1))) 1
              (BitVec.truncate 16 (BitVec.zeroExtend 64 z3))) 2
            (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 z1))))) 3
          (BitVec.truncate 16 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 z3)))) =
          Decaps768CpaDecPure.hwNttZetaVec z1 z3 from kdec_b42_zeta_vec_eq z1 z3]
      rfl
  rw [symBuf_matches_pair32_eq hMsOut rfl rfl rfl, symBuf_matches_pair32_eq hMuOut rfl rfl rfl,
    hOEq, interpBufMem_triple_init]
  exact kdec_b42_condBr_rfl rfl rfl rfl (kdec_use hCont)

/-- Single iteration of `b42` (91 ops): multiplies 32 B of `sJ` and 32 B of `uJ` with the 4 zetas
    `z0, z1, z2, z3`, stores `(hwNttMulOut0, hwNttMulOut1)` into `scr0[32*c .. 32*c+32)`, and
    branches to `b38` (`c + 1 < 16`) or `b43` (`c = 15`). -/
private theorem kdec_step_b42_iter
    {ctPtr zetasPtr : BitVec 64} {j c : Nat}
    {sJ uJ acc : Poly16} {old32 : List (BitVec 8)} {F : SepProp}
    (hc : c < 16) (hOld32 : old32.length = 32)
    (hTrue : c + 1 < 16 →
      let sPtr := ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j)
      let uPtr := ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j)
      let prod := CryptoGames.MLKEM.neonPolyNttMul16 sJ uJ
      (ptsTo (sPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV sJ ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sJ ⟨2 * c + 1, by omega⟩)) ∗
       ptsTo (uPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV uJ ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV uJ ⟨2 * c + 1, by omega⟩)) ∗
       ptsTo (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV prod ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV prod ⟨2 * c + 1, by omega⟩)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 38
        ([ .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
         (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1 ++
         [ .int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
           .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1))) ]) [])
    (hFalse : c = 15 →
      let sPtr := ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j)
      let uPtr := ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j)
      let prod := CryptoGames.MLKEM.neonPolyNttMul16 sJ uJ
      (ptsTo (sPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV sJ ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sJ ⟨2 * c + 1, by omega⟩)) ∗
       ptsTo (uPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV uJ ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV uJ ⟨2 * c + 1, by omega⟩)) ∗
       ptsTo (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV prod ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV prod ⟨2 * c + 1, by omega⟩)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 43
        ([ .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
         (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1) []) :
    let sPtr := ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j)
    let uPtr := ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j)
    let z0 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c)
    let z1 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 1)
    let z2 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 2)
    let z3 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 3)
    (ptsTo (sPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV sJ ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV sJ ⟨2 * c + 1, by omega⟩)) ∗
     ptsTo (uPtr + BitVec.ofNat 64 (32 * c)) .full (Arm64.leBytes128 (PV uJ ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV uJ ⟨2 * c + 1, by omega⟩)) ∗
     ptsTo (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c)) .full old32 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 42
        ([ .int .w64 (BitVec.zeroExtend 64 z3), .int .w64 (BitVec.zeroExtend 64 z1),
           .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
         (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1 ++
         [ .int .w64 (BitVec.ofNat 64 (32 * c)),
           .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1))),
           .int .w64 (BitVec.zeroExtend 64 z0), .int .w64 (BitVec.zeroExtend 64 z2) ]) [] := by
  refine kdec_b42_body_fe
    (ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j))
    (ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j))
    (ab 0 + 14560#64) (BitVec.ofNat 64 (32 * c))
    (HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c))
    (HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 1))
    (HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 2))
    (HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 3))
    (PV sJ ⟨2 * c, by omega⟩) (PV sJ ⟨2 * c + 1, by omega⟩)
    (PV uJ ⟨2 * c, by omega⟩) (PV uJ ⟨2 * c + 1, by omega⟩)
    (.int .w64 (BitVec.ofNat 64 (j + 1)))
    (.int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1))))
    (.int .w64 (zetasPtr + 134#64)) (.int .w64 (ab 0 + 28760#64)) (.int .w64 ctPtr)
    (.int .w64 (ab 0 + 28496#64)) (.int .w64 (ab 0 + 34864#64)) (.v128 0#128)
    (.v128 (PV acc ⟨31, by omega⟩)) (.v128 (PV acc ⟨23, by omega⟩))
    (.v128 (PV acc ⟨25, by omega⟩)) (.v128 (PV acc ⟨26, by omega⟩)) (.v128 (PV acc ⟨27, by omega⟩))
    (.v128 (PV acc ⟨13, by omega⟩)) (.v128 (PV acc ⟨14, by omega⟩)) (.v128 (PV acc ⟨15, by omega⟩))
    (.v128 (PV acc ⟨16, by omega⟩)) (.v128 (PV acc ⟨17, by omega⟩)) (.v128 (PV acc ⟨20, by omega⟩))
    (.v128 (PV acc ⟨24, by omega⟩)) (.v128 (PV acc ⟨18, by omega⟩)) (.v128 (PV acc ⟨19, by omega⟩))
    (.v128 (PV acc ⟨21, by omega⟩)) (.v128 (PV acc ⟨22, by omega⟩))
    (.v128 (PV acc ⟨28, by omega⟩)) (.v128 (PV acc ⟨29, by omega⟩)) (.v128 (PV acc ⟨30, by omega⟩))
    old32 hOld32 ?_
  dsimp only
  rw [Decaps768CpaDecPure.hwNttMulOut0_eq_polyVec128 sJ uJ hc,
      Decaps768CpaDecPure.hwNttMulOut1_eq_polyVec128 sJ uJ hc,
      kdec_loop16_cond_eq 32 c (by omega) (by omega) hc]
  by_cases hLt : c + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte, arm64WpFuncM_ret]
    rw [kdec_bv_step_mul 32 c]
    exact hTrue hLt
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
    exact hFalse (by omega)

/-- Inner 16-iter loop `b38..b42 → b43`: computes `scr0 = neonPolyNttMul16 sJ uJ` in place
    at `ab 0 + 14560#64` (512 B). -/
private theorem kdec_step_b38_to_b43
    {ctPtr zetasPtr : BitVec 64} {dqZ : Dfrac} {j : Nat}
    {sJ uJ acc : Poly16} {scr0 : List (BitVec 8)} {F : SepProp}
    (hScr0 : scr0.length = 512)
    (hCont :
      let prod := CryptoGames.MLKEM.neonPolyNttMul16 sJ uJ
      (ptsTo (ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j)) .full (Ntt1024FwdBase.poly32Bytes (PV sJ)) ∗
       ptsTo (ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j)) .full (Ntt1024FwdBase.poly32Bytes (PV uJ)) ∗
       ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV prod)) ∗
       ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 43
        ([ .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
         (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1) []) :
    (ptsTo (ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j)) .full (Ntt1024FwdBase.poly32Bytes (PV sJ)) ∗
     ptsTo (ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j)) .full (Ntt1024FwdBase.poly32Bytes (PV uJ)) ∗
     ptsTo (ab 0 + 14560#64) .full scr0 ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 38
        ([ .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
         (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1 ++
         [ .int .w64 0#64, .int .w64 (zetasPtr + 134#64) ]) [] := by
  set prod : Poly16 := CryptoGames.MLKEM.neonPolyNttMul16 sJ uJ
  set sPtr := ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j)
  set uPtr := ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j)
  let baseArgs : List Val :=
    [ .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++ (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1
  let mkArgs : Nat → List Val := fun c =>
    baseArgs ++ [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)) ]
  have hMk0 : mkArgs 0 = baseArgs ++ [ .int .w64 0#64, .int .w64 (zetasPtr + 134#64) ] := by simp [mkArgs]
  rw [← hMk0]
  refine kdec_use (kdec_poly16_write_loop (polyPtr := ab 0 + 14560#64) (sOut := prod)
    (G := ptsTo sPtr .full (Ntt1024FwdBase.poly32Bytes (PV sJ)) ∗
          ptsTo uPtr .full (Ntt1024FwdBase.poly32Bytes (PV uJ)) ∗
          ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F)
    (mkArgs := mkArgs) (exitArgs := baseArgs) hScr0 ?_ (kdec_use hCont))
  intro c hc F' hNext hExit
  set z0 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c)
  set z1 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 1)
  set z2 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 2)
  set z3 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 3)
  have hZA (d : BitVec 64) (n k : Nat) (hd : d = -BitVec.ofNat 64 n) (h : 2 * k + n = 134 + 8 * c) :
      zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + d = zetasPtr + BitVec.ofNat 64 (2 * k) := by
    rw [hd, ← h, BitVec.ofNat_add]; bv_solve
  have hNextZ : zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 8#64 = zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)) := by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      show 134 + 8 * c + 8 = 134 + 8 * (c + 1) by omega]
  dsimp only [mkArgs]
  refine kdec_use (kdec_step_b38_b41_one (b := 38) (tb := 382) (fb := 39) (ldVar := 0) (k := 64 + 4 * c) (zetasPtr := zetasPtr) (dqZ := dqZ)
    (fArgs := baseArgs ++ [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)), .int .w64 (BitVec.zeroExtend 64 z0) ])
    (by omega) rfl rfl rfl
    (by rw [show (kdecBlk 38).ops.take 2 = [.pure (.const .w64 18446744073709551610#64) [], .pure (.bin .add .w64) [1, 0]] from rfl]
        dsimp only [baseArgs, kdecDotB37Vals, List.drop, List.cons_append, List.nil_append, List.reverse, List.reverseAux]
        simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp, envGetList, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, dite_true]; rfl)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, hZA 18446744073709551610#64 6 (64 + 4 * c) (by decide) (by omega)])
    (by dsimp only [baseArgs, kdecDotB37Vals, List.drop, List.cons_append, List.nil_append]; simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rfl) ?_)
  refine kdec_step_b38_b41_one (b := 39) (tb := 383) (fb := 40) (ldVar := 0) (k := 64 + 4 * c + 2)
    (fArgs := baseArgs ++ [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)), .int .w64 (BitVec.zeroExtend 64 z0), .int .w64 (BitVec.zeroExtend 64 z2) ])
    (by omega) rfl rfl rfl
    (by rw [show (kdecBlk 39).ops.take 2 = [.pure (.const .w64 18446744073709551614#64) [], .pure (.bin .add .w64) [2, 0]] from rfl]
        dsimp only [baseArgs, kdecDotB37Vals, List.drop, List.cons_append, List.nil_append, List.reverse, List.reverseAux]
        simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp, envGetList, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, dite_true]; rfl)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, hZA 18446744073709551614#64 2 (64 + 4 * c + 2) (by decide) (by omega)])
    (by dsimp only [baseArgs, kdecDotB37Vals, List.drop, List.cons_append, List.nil_append]; simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rfl) ?_
  refine kdec_step_b38_b41_one (b := 40) (tb := 384) (fb := 41) (ldVar := 0) (k := 64 + 4 * c + 1)
    (fArgs := .int .w64 (BitVec.zeroExtend 64 z1) :: baseArgs ++ [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)), .int .w64 (BitVec.zeroExtend 64 z0), .int .w64 (BitVec.zeroExtend 64 z2) ])
    (by omega) rfl rfl rfl
    (by rw [show (kdecBlk 40).ops.take 2 = [.pure (.const .w64 18446744073709551612#64) [], .pure (.bin .add .w64) [3, 0]] from rfl]
        dsimp only [baseArgs, kdecDotB37Vals, List.drop, List.cons_append, List.nil_append, List.reverse, List.reverseAux]
        simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp, envGetList, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, dite_true]; rfl)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, hZA 18446744073709551612#64 4 (64 + 4 * c + 1) (by decide) (by omega)])
    (by dsimp only [baseArgs, kdecDotB37Vals, List.drop, List.cons_append, List.nil_append]; simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rfl) ?_
  refine kdec_step_b38_b41_one (b := 41) (tb := 385) (fb := 42) (ldVar := 4) (k := 64 + 4 * c + 3)
    (fArgs := [ .int .w64 (BitVec.zeroExtend 64 z3), .int .w64 (BitVec.zeroExtend 64 z1), .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
      (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1 ++
      [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1))), .int .w64 (BitVec.zeroExtend 64 z0), .int .w64 (BitVec.zeroExtend 64 z2) ])
    (by omega) rfl rfl rfl
    (by rw [show (kdecBlk 41).ops.take 2 = [.pure (.const .w64 8#64) [], .pure (.bin .add .w64) [3, 0]] from rfl]
        dsimp only [baseArgs, kdecDotB37Vals, List.drop, List.cons_append, List.nil_append, List.reverse, List.reverseAux]
        simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp, envGetList, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, dite_true]; rfl)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, show 2 * (64 + 4 * c + 3) = 134 + 8 * c by omega])
    (by dsimp only [baseArgs, kdecDotB37Vals, List.drop, List.cons_append, List.nil_append]; simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hNextZ]; rfl) ?_
  have hSSplit := ptsTo_split3_slice (base := sPtr) (dq := .full) (bs := Ntt1024FwdBase.poly32Bytes (PV sJ)) (32 * c) 32
    (by rw [Ntt1024FwdBase.poly32Bytes_length]; omega) (by rw [Ntt1024FwdBase.poly32Bytes_length]; omega)
  have hUSplit := ptsTo_split3_slice (base := uPtr) (dq := .full) (bs := Ntt1024FwdBase.poly32Bytes (PV uJ)) (32 * c) 32
    (by rw [Ntt1024FwdBase.poly32Bytes_length]; omega) (by rw [Ntt1024FwdBase.poly32Bytes_length]; omega)
  rw [kdec_poly32_slice32 (PV sJ) c hc] at hSSplit
  rw [kdec_poly32_slice32 (PV uJ) c hc] at hUSplit
  refine kdec_use (kdec_step_b42_iter (sJ := sJ) (uJ := uJ) (old32 := (scr0.drop (32 * c)).take 32) hc (by rw [List.length_take, List.length_drop, hScr0]; omega) ?_ ?_)
    (by rw [hSSplit, hUSplit]; sep_perm)
  · intro hLt; exact kdec_use (hNext hLt) (by rw [hSSplit, hUSplit]; sep_perm)
  · intro hc15; exact kdec_use (hExit (by omega)) (by rw [hSSplit, hUSplit]; sep_perm)

set_option maxRecDepth 4096 in
private theorem kdec_step_b43_b44
    {ctPtr zetasPtr : BitVec 64} {j : Nat} {acc prod : Poly16}
    {spillBs accBs : List (BitVec 8)} {F : SepProp}
    (hj : j < 4)
    (hSpillM : (kdecDotSbSpill (ab 0) acc).Matches (.init (ab 0 + 2352#64) .full spillBs))
    (hAccLen : accBs.length = 512)
    (hTrue : j + 1 < 4 →
      ∀ spill' acc'Bs : List (BitVec 8),
        (kdecDotSbSpill (ab 0) (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 acc prod)).Matches (.init (ab 0 + 2352#64) .full spill') →
        acc'Bs = Ntt1024FwdBase.poly32Bytes (PV (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 acc prod)) →
        (ptsTo (ab 0 + 2352#64) .full spill' ∗ ptsTo (ab 0 + 28496#64) .full acc'Bs ∗
         ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV prod)) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 37
          (kdecDotB37Vals (ab 0) ctPtr zetasPtr (j + 1) (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 acc prod)) [])
    (hFalse : j + 1 = 4 →
      ∀ spill' : List (BitVec 8), spill'.length = 208 →
        (ptsTo (ab 0 + 2352#64) .full spill' ∗
         ptsTo (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 acc prod))) ∗
         ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV prod)) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 45
          [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
            .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] []) :
    (ptsTo (ab 0 + 2352#64) .full spillBs ∗
     ptsTo (ab 0 + 28496#64) .full accBs ∗
     ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV prod)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 43
        ([ .int .w64 (BitVec.ofNat 64 (j + 1)) ] ++
         (kdecDotB37Vals (ab 0) ctPtr zetasPtr j acc).drop 1) [] := by
  set acc' := HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 acc prod
  have hAdd := Decaps768CpaDecPure.simdAdd8h_comm_polyVec128 acc prod
  let ecfg : ExtCfg := { align0 := false, allowAny := false }
  let bases : Nat → BitVec 64 := fun i =>
    match i with | 0 => ab 0 + 2352#64 | 1 => ab 0 + 28496#64 | 2 => ab 0 + 14560#64 | _ => ab 0
  let symMap : SymId → Int → Option ExtVal := fun _ _ => none
  let allocaMap := MlKemV5SymEngine.allocaMapOfRegions 3 [(2352, 208, 0), (28496, 512, 1), (14560, 512, 2)]
  let ebSp : ExtBuf :=
    { base := ab 0 + 2352#64, len := 208, dq := .full,
      chunk16 := some fun i => PV acc ⟨12 - i, by omega⟩ }
  let ebAc : ExtBuf := { base := ab 0 + 28496#64, len := 512, dq := .full }
  let ebSc : ExtBuf :=
    { base := ab 0 + 14560#64, len := 512, dq := .full,
      chunk16 := some fun i => PV prod ⟨i % 32, Nat.mod_lt _ (by omega)⟩ }
  let fOut : Fin 32 → BitVec 128 := fun i => HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (PV prod i) (PV acc i)
  let sargs43 : List ExtVal :=
    [ .val (.int .w64 (BitVec.ofNat 64 (j + 1))),
      .val (.int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j))),
      .val (.int .w64 (zetasPtr + 134#64)),
      .val (.int .w64 (ab 0 + 28760#64)), .val (.int .w64 ctPtr),
      .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 (ab 0 + 34864#64)),
      .val (.v128 0#128), .val (.v128 (PV acc ⟨31, by omega⟩)), .val (.v128 (PV acc ⟨23, by omega⟩)),
      .val (.int .w64 (ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j))),
      .val (.v128 (PV acc ⟨25, by omega⟩)), .val (.v128 (PV acc ⟨26, by omega⟩)), .val (.v128 (PV acc ⟨27, by omega⟩)),
      .val (.v128 (PV acc ⟨13, by omega⟩)), .val (.v128 (PV acc ⟨14, by omega⟩)), .val (.v128 (PV acc ⟨15, by omega⟩)),
      .val (.v128 (PV acc ⟨16, by omega⟩)), .val (.v128 (PV acc ⟨17, by omega⟩)), .val (.v128 (PV acc ⟨20, by omega⟩)),
      .val (.v128 (PV acc ⟨24, by omega⟩)), .val (.v128 (PV acc ⟨18, by omega⟩)), .val (.v128 (PV acc ⟨19, by omega⟩)),
      .val (.v128 (PV acc ⟨21, by omega⟩)), .val (.v128 (PV acc ⟨22, by omega⟩)),
      .val (.int .w64 62209#64), .val (.int .w64 3329#64), .val (.int .w64 (ab 0 + 14560#64)),
      .val (.v128 (PV acc ⟨28, by omega⟩)), .val (.v128 (PV acc ⟨29, by omega⟩)), .val (.v128 (PV acc ⟨30, by omega⟩)) ]
  let tValsExpected : List Val :=
    [ .int .w64 (BitVec.ofNat 64 (j + 1)),
      .int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j) + 512#64),
      .int .w64 (zetasPtr + 134#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .v128 0#128,
      .v128 (fOut ⟨31, by omega⟩), .v128 (fOut ⟨23, by omega⟩),
      .int .w64 (ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j) + 512#64),
      .v128 (fOut ⟨25, by omega⟩), .v128 (fOut ⟨26, by omega⟩), .v128 (fOut ⟨27, by omega⟩),
      .v128 (fOut ⟨13, by omega⟩), .v128 (fOut ⟨14, by omega⟩), .v128 (fOut ⟨15, by omega⟩),
      .v128 (fOut ⟨16, by omega⟩), .v128 (fOut ⟨17, by omega⟩), .v128 (fOut ⟨20, by omega⟩),
      .v128 (fOut ⟨24, by omega⟩), .v128 (fOut ⟨18, by omega⟩), .v128 (fOut ⟨19, by omega⟩),
      .v128 (fOut ⟨21, by omega⟩), .v128 (fOut ⟨22, by omega⟩),
      .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
      .v128 (fOut ⟨28, by omega⟩), .v128 (fOut ⟨29, by omega⟩), .v128 (fOut ⟨30, by omega⟩) ]
  let eValsExpected : List Val :=
    [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ]
  have hPass :
      ((MlKemV5SymEngine.stepExtBr ecfg symMap allocaMap (kdecBlk 43) sargs43 [ebSp, ebAc, ebSc]).bind fun (nb43, a44, b44) =>
        (MlKemV5SymEngine.stepExtCondBr ecfg symMap allocaMap (kdecBlk 44) a44 b44).bind fun (cv, tb, tArgs, eb, eArgs, bOut) =>
          match nb43, tb, eb, bOut with
          | 44, 37, 45, [spOut, acOut, scOut] =>
              some (extEnvAllExact a44, extEnvAllExact tArgs, extEnvAllExact eArgs, cv,
                tArgs.map (ExtVal.eval bases), eArgs.map (ExtVal.eval bases),
                spOut.len, acOut.len, scOut.len, spOut.dq, acOut.dq, scOut.dq, scOut.clobbered, scOut.chunk16,
                (List.range 13).map (fun i => MlKemV5SymEngine.lookupSlot (16 * i) .w128 spOut.slots),
                (List.range 32).map (fun i => MlKemV5SymEngine.lookupSlot (16 * i) .w128 acOut.slots))
          | _, _, _, _ => none) =
      some (true, true, true, .val (.bool (!(BitVec.ofNat 64 (j + 1) - 4#64 == 0#64))),
        tValsExpected, eValsExpected, 208, 512, 512, .full, .full, .full, [], ebSc.chunk16,
        (List.range 13).map (fun i => some (.val (.v128 (fOut ⟨12 - i, by omega⟩)))),
        (List.range 32).map (fun i => some (.val (.v128 (fOut ⟨i % 32, Nat.mod_lt _ (by omega)⟩))))) := rfl
  rcases kdec_opt_bind_some hPass with ⟨⟨nb43, a44, b44⟩, hS43, hP1⟩
  dsimp only at hP1
  rcases kdec_opt_bind_some hP1 with ⟨⟨cv, tb, tArgs, eb, eArgs, bOut⟩, hS44, hP2⟩
  dsimp only at hP2
  split at hP2; swap; · cases hP2
  rename_i spOut acOut scOut
  simp only [Option.some.injEq, Prod.mk.injEq] at hP2
  rcases hP2 with ⟨hEx44, hExT, hExE, rfl, hTEq, hEEq, hSpL, hAcL, hScL, hSpDq, hAcDq, hScDq, hScClob, hScC16, hSpSlots, hAcSlots⟩
  have hAllocaOk := kdec_allocaMapOfRegions_ok (ab := ab) (bases := bases) (baseIdx := 3)
    (regs := [(2352, 208, 0), (28496, 512, 1), (14560, 512, 2)]) rfl (fun s l bi hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl)
  have hB0 : ∀ i eb, ([ebSp, ebAc, ebSc] : List ExtBuf)[i]? = some eb → eb.base = bases i := fun i eb hi => by
    rcases i with _ | _ | _ | i <;> simp [bases, ebSp, ebAc, ebSc] at hi ⊢ <;> (cases hi; rfl)
  have hB44 := kdec_stepExtBr_bases hS43 hB0
  have hBOut := kdec_stepExtCondBr_bases hS44 hB44
  have hEbSpM : ebSp.Matches bases (.init (ab 0 + 2352#64) .full spillBs) := by
    rcases hSpillM with ⟨bs', hEq', hLen', _, _, hC16', _, _⟩; cases hEq'
    refine ⟨spillBs, rfl, hLen', by dsimp only [ebSp]; decide,
      fun _ _ _ h _ => (by cases h), fun f idx hF hIdx _ => ?_, fun _ _ _ h => (by cases h)⟩
    cases hF; dsimp only [ebSp] at hIdx
    have hLk : lookupNat (kdecDotSpillCache acc) (16 * idx) = some (PV acc ⟨12 - idx, by omega⟩) := by
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨
        idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hC16' (16 * idx) _ hLk).2.2
  have hM0 : ExtBufsMatch bases [ebSp, ebAc, ebSc]
      [.init (ab 0 + 2352#64) .full spillBs, .init (ab 0 + 28496#64) .full accBs,
       .init (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV prod))] :=
    extBufsMatch_cons hEbSpM
      (extBufsMatch_cons (by have h := ExtBuf.Matches.init_scratch (bases := bases) (base := ab 0 + 28496#64) (bs := accBs) (by rw [hAccLen]; decide); rw [hAccLen] at h; exact h)
        (extBufsMatch_cons kdec_extBuf_matches_poly32 (extBufsMatch_nil bases)))
  have hTArgsEq : tValsExpected = kdecDotB37Vals (ab 0) ctPtr zetasPtr (j + 1) acc' := by
    have hFOut : ∀ i, fOut i = PV acc' i := hAdd
    simp only [tValsExpected, kdecDotB37Vals, hFOut, kdec_bv_add_mul _ 512 j]
  have hReach : BufReaches (promoteFn kdecFn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ((j + 1 < 4 ∧ out = .jump 37 (kdecDotB37Vals (ab 0) ctPtr zetasPtr (j + 1) acc') []) ∨
         (j + 1 = 4 ∧ out = .jump 45 eValsExpected [])) ∧ ExtBufsMatch bases [spOut, acOut, scOut] m')
      43 (sargs43.map (ExtVal.eval bases)) []
      [.init (ab 0 + 2352#64) .full spillBs, .init (ab 0 + 28496#64) .full accBs,
       .init (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV prod))] arm64BufRawSem :=
    MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast (kdecBlk_lookup : kdecFn.blocks[43]? = some (kdecBlk 43))
      (fun h => by cases h) hB0 (fun _ _ _ h => by cases h) hAllocaOk rfl hEx44 hS43 hM0 fun m44 hM44 =>
      MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast (cond := decide (j + 1 < 4))
        (kdecBlk_lookup : kdecFn.blocks[44]? = some (kdecBlk 44))
        (fun h => by cases h) hB44 (fun _ _ _ h => by cases h) hAllocaOk hEx44 hExT hExE hS44
        rfl (by dsimp only [ExtVal.eval]; exact congrArg Val.bool (kdec_loop4_cond_eq j hj)) hM44 fun mOut hMOut => by
          by_cases hLt : j + 1 < 4
          · simp only [decide_eq_true hLt, ↓reduceIte, hTEq, hTArgsEq]; exact BufReaches.done _ _ _ _ ⟨Or.inl ⟨hLt, rfl⟩, hMOut⟩
          · simp only [decide_eq_false (by omega : ¬ j + 1 < 4), Bool.false_eq_true, ↓reduceIte, hEEq]
            exact BufReaches.done _ _ _ _ ⟨Or.inr ⟨by omega, rfl⟩, hMOut⟩
  refine kdec_use (arm64WpPromotedBlock_kdec_of_bufReaches (F := F) hReach
    (fun nb nvs nrs mOut ⟨hOut, hMOut⟩ => by
      rcases kdec_extBuf_elim3 hMOut with ⟨spill', acc'Bs, scr'Bs, rfl, hSpL', hMSp', _, hMAc', _, hMSc'⟩
      have hAcEq := kdec_extBuf_poly32_of_slots hMAc' hAcL (by simpa only [fOut, hAdd] using hAcSlots)
      rw [hBOut 0 spOut rfl, hBOut 1 acOut rfl, hBOut 2 scOut rfl, hSpDq, hAcDq, hScDq,
        kdec_extBuf_poly32_of_chunk16 hMSc' hScL hScClob hScC16, interpBufMem_triple_init,
        AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      rcases hOut with ⟨hLt, hJ⟩ | ⟨hEq, hJ⟩
      · cases hJ; exact hTrue hLt spill' acc'Bs (kdec_extBuf_to_spillMatch hMSp' hSpL (by simpa only [fOut, hAdd] using hSpSlots)) hAcEq
      · cases hJ; rw [hAcEq]; exact hFalse hEq spill' (by rw [hSpL', hSpL]))
    (fun _ _ _ ⟨hOut, _⟩ => by rcases hOut with ⟨_, hJ⟩ | ⟨_, hJ⟩ <;> cases hJ))
    (by rw [interpBufMem_triple_init]; sep_perm)

/-- Complete Stage 3b (`b35..b44 → b45`): computes the 4-way dot product
    `dot16 = (((p0 + p1) + p2) + p3)` of `s_hat[0..3]` and `u_hat[0..3]` into `accBuf` (`ab0 + 28496`). -/

private theorem kdec_stage3b_b35_to_b45
    {ctPtr zetasPtr : BitVec 64} {dqZ : Dfrac}
    {sP uP : Fin 4 → Poly16} {spillBs accBs scr0 : List (BitVec 8)} {F : SepProp}
    (hSym8 : envCtx.symAddr 8 = zetasPtr + 134#64)
    (hSpill : spillBs.length = 208) (hAcc : accBs.length = 512) (hScr0 : scr0.length = 512)
    (hCont : ∀ spill' scr0' : List (BitVec 8), spill'.length = 208 → scr0'.length = 512 →
      let p0 := CryptoGames.MLKEM.neonPolyNttMul16 (sP 0) (uP 0)
      let p1 := CryptoGames.MLKEM.neonPolyNttMul16 (sP 1) (uP 1)
      let p2 := CryptoGames.MLKEM.neonPolyNttMul16 (sP 2) (uP 2)
      let p3 := CryptoGames.MLKEM.neonPolyNttMul16 (sP 3) (uP 3)
      let dot16 := HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
        (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
          (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 p0 p1) p2) p3
      (ptsTo (ab 0 + 2352#64) .full spill' ∗
       ptsTo (ab 0 + 4288#64) .full (Ntt1024FwdBase.poly32Bytes (PV (uP 0))) ∗
       ptsTo (ab 0 + 4800#64) .full (Ntt1024FwdBase.poly32Bytes (PV (uP 1))) ∗
       ptsTo (ab 0 + 5312#64) .full (Ntt1024FwdBase.poly32Bytes (PV (uP 2))) ∗
       ptsTo (ab 0 + 5824#64) .full (Ntt1024FwdBase.poly32Bytes (PV (uP 3))) ∗
       ptsTo (ab 0 + 14560#64) .full scr0' ∗
       ptsTo (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV dot16)) ∗
       ptsTo (ab 0 + 30576#64) .full (Ntt1024FwdBase.poly32Bytes (PV (sP 0))) ∗
       ptsTo (ab 0 + 31088#64) .full (Ntt1024FwdBase.poly32Bytes (PV (sP 1))) ∗
       ptsTo (ab 0 + 31600#64) .full (Ntt1024FwdBase.poly32Bytes (PV (sP 2))) ∗
       ptsTo (ab 0 + 32112#64) .full (Ntt1024FwdBase.poly32Bytes (PV (sP 3))) ∗
       ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 45
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] []) :
    (ptsTo (ab 0 + 2352#64) .full spillBs ∗
     ptsTo (ab 0 + 4288#64) .full (Ntt1024FwdBase.poly32Bytes (PV (uP 0))) ∗
     ptsTo (ab 0 + 4800#64) .full (Ntt1024FwdBase.poly32Bytes (PV (uP 1))) ∗
     ptsTo (ab 0 + 5312#64) .full (Ntt1024FwdBase.poly32Bytes (PV (uP 2))) ∗
     ptsTo (ab 0 + 5824#64) .full (Ntt1024FwdBase.poly32Bytes (PV (uP 3))) ∗
     ptsTo (ab 0 + 14560#64) .full scr0 ∗
     ptsTo (ab 0 + 28496#64) .full accBs ∗
     ptsTo (ab 0 + 30576#64) .full (Ntt1024FwdBase.poly32Bytes (PV (sP 0))) ∗
     ptsTo (ab 0 + 31088#64) .full (Ntt1024FwdBase.poly32Bytes (PV (sP 1))) ∗
     ptsTo (ab 0 + 31600#64) .full (Ntt1024FwdBase.poly32Bytes (PV (sP 2))) ∗
     ptsTo (ab 0 + 32112#64) .full (Ntt1024FwdBase.poly32Bytes (PV (sP 3))) ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 35
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] [] := by
  -- Step b35 + b36 -> b37
  refine kdec_use (kdec_step_b35_b36 hSym8 hSpill hAcc fun spill0 acc0 hMSp0 hAcc0Eq => ?_)
  have hIter : ∀ (j : Fin 4) (acc : Poly16) (spillC accC scrC : List (BitVec 8)) (G : SepProp),
      (kdecDotSbSpill (ab 0) acc).Matches (.init (ab 0 + 2352#64) .full spillC) →
      accC.length = 512 → scrC.length = 512 →
      (j.val + 1 < 4 → ∀ spill' acc' scr',
        (kdecDotSbSpill (ab 0) (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 acc (CryptoGames.MLKEM.neonPolyNttMul16 (sP j) (uP j)))).Matches
          (.init (ab 0 + 2352#64) .full spill') →
        acc'.length = 512 → scr'.length = 512 →
        (ptsTo (ab 0 + 2352#64) .full spill' ∗
         ptsTo (ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j.val)) .full (Ntt1024FwdBase.poly32Bytes (PV (uP j))) ∗
         ptsTo (ab 0 + 14560#64) .full scr' ∗ ptsTo (ab 0 + 28496#64) .full acc' ∗
         ptsTo (ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j.val)) .full (Ntt1024FwdBase.poly32Bytes (PV (sP j))) ∗
         ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ G) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 37
          (kdecDotB37Vals (ab 0) ctPtr zetasPtr (j.val + 1)
            (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 acc (CryptoGames.MLKEM.neonPolyNttMul16 (sP j) (uP j)))) []) →
      (j.val + 1 = 4 → ∀ spill' scr', spill'.length = 208 → scr'.length = 512 →
        (ptsTo (ab 0 + 2352#64) .full spill' ∗
         ptsTo (ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j.val)) .full (Ntt1024FwdBase.poly32Bytes (PV (uP j))) ∗
         ptsTo (ab 0 + 14560#64) .full scr' ∗
         ptsTo (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV
           (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 acc (CryptoGames.MLKEM.neonPolyNttMul16 (sP j) (uP j))))) ∗
         ptsTo (ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j.val)) .full (Ntt1024FwdBase.poly32Bytes (PV (sP j))) ∗
         ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ G) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 45
          [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
            .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] []) →
      (ptsTo (ab 0 + 2352#64) .full spillC ∗
       ptsTo (ab 0 + 4288#64 + BitVec.ofNat 64 (512 * j.val)) .full (Ntt1024FwdBase.poly32Bytes (PV (uP j))) ∗
       ptsTo (ab 0 + 14560#64) .full scrC ∗ ptsTo (ab 0 + 28496#64) .full accC ∗
       ptsTo (ab 0 + 30576#64 + BitVec.ofNat 64 (512 * j.val)) .full (Ntt1024FwdBase.poly32Bytes (PV (sP j))) ∗
       ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ G) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 37
        (kdecDotB37Vals (ab 0) ctPtr zetasPtr j.val acc) [] := by
    intro j acc spillC accC scrC G hMSp hAcL hScL hT hF
    refine kdec_use (kdec_step_b37 hScL fun scrZ hScrZ => ?_)
    refine kdec_use (kdec_step_b38_to_b43 (dqZ := dqZ) (sJ := sP j) (uJ := uP j) hScrZ ?_)
    dsimp only
    refine kdec_use (kdec_step_b43_b44 (prod := CryptoGames.MLKEM.neonPolyNttMul16 (sP j) (uP j)) j.isLt hMSp hAcL ?_ ?_)
    · intro hLt spill' acc'Bs hMSp' hAc'Eq
      exact kdec_use (hT hLt spill' acc'Bs (Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonPolyNttMul16 (sP j) (uP j)))) hMSp'
        (by rw [hAc'Eq]; exact Ntt1024FwdBase.poly32Bytes_length _) (Ntt1024FwdBase.poly32Bytes_length _))
    · intro hEq spill' hSpL
      exact kdec_use (hF hEq spill' (Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonPolyNttMul16 (sP j) (uP j)))) hSpL
        (Ntt1024FwdBase.poly32Bytes_length _))
  set p0 := CryptoGames.MLKEM.neonPolyNttMul16 (sP 0) (uP 0)
  set p1 := CryptoGames.MLKEM.neonPolyNttMul16 (sP 1) (uP 1)
  set p2 := CryptoGames.MLKEM.neonPolyNttMul16 (sP 2) (uP 2)
  set p3 := CryptoGames.MLKEM.neonPolyNttMul16 (sP 3) (uP 3)
  have hAcc0Len : acc0.length = 512 := by rw [hAcc0Eq]; exact Ntt1024FwdBase.poly32Bytes_length _
  -- Unroll j = 0, 1, 2, 3 using kdec_use!
  refine kdec_use (hIter 0 Decaps768CpaDecPure.zeroPoly16 spill0 acc0 scr0 _ hMSp0 hAcc0Len hScr0 ?_ (by omega))
    (by simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero]; sep_perm)
  intro _ spill1 acc1 scr1 hMSp1 hAc1L hSc1L
  rw [Decaps768CpaDecPure.polyAdd16_zeroPoly16_left (Decaps768CpaDecPure.neonPolyNttMul16_size _ _)] at hMSp1 ⊢
  refine kdec_use (hIter 1 p0 spill1 acc1 scr1 _ hMSp1 hAc1L hSc1L ?_ (by omega))
    (by simp only [BitVec.add_assoc]; sep_perm)
  intro _ spill2 acc2 scr2 hMSp2 hAc2L hSc2L
  refine kdec_use (hIter 2 (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 p0 p1) spill2 acc2 scr2 _ hMSp2 hAc2L hSc2L ?_ (by omega))
    (by simp only [BitVec.add_assoc]; sep_perm)
  intro _ spill3 acc3 scr3 hMSp3 hAc3L hSc3L
  refine kdec_use (hIter 3 (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 p0 p1) p2)
    spill3 acc3 scr3 _ hMSp3 hAc3L hSc3L (by omega) ?_)
    (by simp only [BitVec.add_assoc]; sep_perm)
  intro _ spill4 scr4 hSp4L hSc4L
  exact kdec_use (hCont spill4 scr4 hSp4L hSc4L)
    (by simp only [BitVec.add_assoc]; sep_perm)

/-! ### Section 8: Stage 3c (`b45..b73 → b74`, Inverse NTT + `memcpy`) -/

private theorem kdec_step_store_one
    {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64} {v : Val}
    {oldBs : List (BitVec 8)} {rest : List PromotedOp} {env : List Val}
    {k : List Val → RegEnv → FuncM StepOutcome} {F : SepProp}
    (hAddr : envGet env addrVar = .int .w64 addr)
    (hVal : envGet env valVar = v)
    (hLen : oldBs.length = w.bytes)
    (hCont : (ptsTo addr .full (Val.encodeLE w v) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env [] k)) :
    (ptsTo addr .full oldBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.store w addrVar valVar) :: rest) env [] k) := by
  have hBind : evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.store w addrVar valVar) :: rest) env [] k =
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [.orig (.store w addrVar valVar)] env [] (fun e r => .ret (e, r))).bind
        (fun p => evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k) :=
    evalPromotedOps_append_bind envCtx.symAddr ab cfg.tlsBase [.store w addrVar valVar] rest env [] k
  rw [hBind]
  unfold arm64WpFuncM
  rw [wpFuncM_bind arm64V4Arch envCtx cfg]
  have hEncLen : (Val.encodeLE w v).length = w.bytes := by
    cases w <;> simp [Val.encodeLE, Arm64.leBytes16, Arm64.leBytes32, Arm64.leBytes64,
      AtomSep.Pure.leBytes128_length]
  have hBuf : BufFuncMReaches [.init addr .full oldBs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [.orig (.store w addrVar valVar)] env [] (fun e r => .ret (e, r)))
      (fun p m' => m' = [.init addr .full (Val.encodeLE w v)] ∧ p.2 = [] ∧ p.1 = env) arm64BufRawSem := by
    have hWLe : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
    have hWr : (BufCell.init addr .full oldBs).write addr w v = some [.init addr .full (Val.encodeLE w v)] := by
      have h0 := BufCell.write_init_zero addr oldBs w v (by omega) (by omega)
      have hU : updateBytes oldBs 0 (Val.encodeLE w v) = Val.encodeLE w v := by
        simp [updateBytes, hEncLen, hLen]
      rwa [hU] at h0
    refine BufFuncMReaches.store_at (idx := 0) (cs' := [.init addr .full (Val.encodeLE w v)]) rfl ?_ (.ret ⟨rfl, rfl, rfl⟩)
    simp only [hAddr, hVal, Val.as64]; exact hWr
  have hWp := wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) (F := F)
    (post := fun p => wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k))
    (tailPost := Qtail) hBuf
    (fun p m' ⟨hM', hR', hE'⟩ => by
      subst hM'; rw [hE', hR', interpBufMem_singleton_init]; exact hCont)
  rw [interpBufMem_singleton_init] at hWp
  exact hWp

private theorem kdec_ro2140_eq_3f0 :
    cst16_off2140Atom.bytes = libcrux_ml_kem_cst16_off3f0Atom.bytes := by decide

private theorem kdec_ro2150_eq_400 :
    cst16_off2150Atom.bytes = libcrux_ml_kem_cst16_off400Atom.bytes := by decide

private theorem kdec_word128_leBytes128_id (bs : List (BitVec 8)) (hL : bs.length = 16) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs := by
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (Nat.le_of_eq hL)] using h

private theorem kdec_page_add_off (x : BitVec 64) :
    (x &&& 18446744073709547520#64) + (x &&& 4095#64) = x := by bv_solve

private theorem kdec_evalPromotedOps_pure
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (op : CorePureOp) (argVars : List VarId) (rest : List PromotedOp)
    (env : List Val) (rs : RegEnv) (k : List Val → RegEnv → FuncM StepOutcome) :
    evalPromotedOps symAddr ab tls (.orig (.pure op argVars) :: rest) env rs k =
      evalPromotedOps symAddr ab tls rest
        (evalCorePureOp symAddr ab tls op (envGetList env argVars) :: env) rs k := rfl

private theorem kdec_evalPromotedOps_nil
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (env : List Val) (rs : RegEnv) (k : List Val → RegEnv → FuncM StepOutcome) :
    evalPromotedOps symAddr ab tls [] env rs k = k env rs := rfl

private theorem kdec_b45_pre_rfl (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (rest : List PromotedOp) (a0 a1 a2 a3 : Val) (k : List Val → RegEnv → FuncM StepOutcome) :
    let s9 := symAddr 9 + BitVec.ofInt 64 0
    let p9 := s9 &&& 18446744073709547520#64
    let o9 := s9 &&& 4095#64
    evalPromotedOps symAddr ab tls
      ([.pure (.symAddr 9 0) [], .pure (.const .w64 18446744073709547520#64) [],
        .pure (.bin .and .w64) [1, 0], .pure (.allocaAddr 0 24576) [],
        .pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [1, 0], .pure (.symAddr 9 0) [],
        .pure (.const .w64 4095#64) [], .pure (.bin .and .w64) [1, 0],
        .pure (.bin .add .w64) [7, 0]].map .orig ++ rest)
      [a3, a2, a1, a0] [] k =
    evalPromotedOps symAddr ab tls rest
      [.int .w64 (p9 + o9), .int .w64 o9, .int .w64 4095#64, .int .w64 s9,
       .int .w64 (0#64 ||| 0#64), .int .w64 0#64, .int .w64 0#64, .int .w64 (ab 0 + BitVec.ofInt 64 24576),
       .int .w64 p9, .int .w64 18446744073709547520#64, .int .w64 s9, a3, a2, a1, a0] [] k := rfl

private theorem kdec_b45_post_rfl (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (vLoad e0 e1 e2 e3 e4 e5 e6 e8 e9 e10 a3 a2 a1 a0 : Val) (a24576 : BitVec 64) :
    evalPromotedOps symAddr ab tls
      ([.pure (.symAddr 10 0) [], .pure (.const128 5316993114016037027336470557871834112#128) [],
        .pure (.const128 323002139300386343124531078118684750591#128) [],
        .pure (.const .w64 3920#64) [], .pure (.bin .add .w64) [12, 0],
        .pure (.const .w32 20159#32) [], .pure (.zext .w32 .w64) [0],
        .pure (.const .w32 62209#32) [], .pure (.zext .w32 .w64) [0],
        .pure (.const .w32 3329#32) [], .pure (.zext .w32 .w64) [0]].map .orig)
      [vLoad, e0, e1, e2, e3, e4, e5, e6, .int .w64 a24576, e8, e9, e10, a3, a2, a1, a0] []
      (fun env' rs' => evalPromotedTerm (.br 46 [16, 10, 6, 26, 25, 24, 23, 9, 8, 4, 11, 2, 0]) env' rs') =
    .ret (.jump 46
      [e4, .int .w64 (symAddr 10 + BitVec.ofInt 64 0), .int .w64 (a24576 + 3920#64),
       a0, a1, a2, a3,
       .v128 5316993114016037027336470557871834112#128,
       .v128 323002139300386343124531078118684750591#128,
       .int .w64 20159#64, vLoad, .int .w64 62209#64, .int .w64 3329#64] []) := rfl

private theorem kdec_step_b45
    {ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr ctPtr : BitVec 64}
    {F : SepProp}
    (hSyms : KyberDecCpaDecSymsOk envCtx ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr
      ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr)
    (hCont : (ptsTo ro2140Ptr .discarded cst16_off2140Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 46
        [ .int .w64 0#64, .int .w64 (zetasPtr + 248#64), .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16),
          .int .w64 20159#64, .v128 (Arm64.word128OfBytesLE cst16_off2140Atom.bytes 0),
          .int .w64 62209#64, .int .w64 3329#64 ] []) :
    (ptsTo ro2140Ptr .discarded cst16_off2140Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 45
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64) ] [] := by
  have hBlk : kdecFn.blocks[45]? = some (kdecBlk 45) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  have hSplit : (kdecBlk 45).ops =
      [.pure (.symAddr 9 0) [], .pure (.const .w64 18446744073709547520#64) [],
       .pure (.bin .and .w64) [1, 0], .pure (.allocaAddr 0 24576) [],
       .pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [],
       .pure (.bin .or .w64) [1, 0], .pure (.symAddr 9 0) [],
       .pure (.const .w64 4095#64) [], .pure (.bin .and .w64) [1, 0],
       .pure (.bin .add .w64) [7, 0]] ++ (.load .w128 0 ::
      [.pure (.symAddr 10 0) [], .pure (.const128 5316993114016037027336470557871834112#128) [],
       .pure (.const128 323002139300386343124531078118684750591#128) [],
       .pure (.const .w64 3920#64) [], .pure (.bin .add .w64) [12, 0],
       .pure (.const .w32 20159#32) [], .pure (.zext .w32 .w64) [0],
       .pure (.const .w32 62209#32) [], .pure (.zext .w32 .w64) [0],
       .pure (.const .w32 3329#32) [], .pure (.zext .w32 .w64) [0]]) := rfl
  have hTerm : (kdecBlk 45).term =
      .br 46 [16, 10, 6, 26, 25, 24, 23, 9, 8, 4, 11, 2, 0] := rfl
  rw [hSplit, hTerm, List.map_append]
  dsimp only [List.reverse, List.reverseAux]
  rw [kdec_b45_pre_rfl, List.map_cons]
  refine kdec_step_load_one (w := .w128)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          hSyms.sym9, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, kdec_page_add_off])
    (by decide) ?_
  rw [kdec_b45_post_rfl, arm64WpFuncM_ret, BitVec.or_self, hSyms.sym10, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have h28496 : ab 0 + BitVec.ofInt 64 24576 + 3920#64 = ab 0 + 28496#64 := by
    rw [BitVec.add_assoc]; rfl
  have hC1024 : (5316993114016037027336470557871834112#128 : BitVec 128) =
      HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16 :=
    (kdec_dup8x16_eq 1024#16 _ rfl rfl rfl rfl rfl rfl rfl rfl).symm
  have hC62207 : (323002139300386343124531078118684750591#128 : BitVec 128) =
      HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16 :=
    (kdec_dup8x16_eq 62207#16 _ rfl rfl rfl rfl rfl rfl rfl rfl).symm
  rw [h28496, hC1024, hC62207]
  exact hCont

private theorem kdec_step_pure3_b46 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (rest : List PromotedOp) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Val) (a z o : BitVec 64)
    (k : List Val → RegEnv → FuncM StepOutcome) :
    evalPromotedOps symAddr ab tls
      (.orig (.pure (.bin .add .w64) [10, 12]) ::
       .orig (.pure (.const .w64 18446744073709551608#64) []) ::
       .orig (.pure (.bin .add .w64) [13, 0]) :: rest)
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, .int .w64 a, .int .w64 z, .int .w64 o] [] k =
    evalPromotedOps symAddr ab tls rest
      [.int .w64 (z + 18446744073709551608#64), .int .w64 18446744073709551608#64, .int .w64 (a + o),
       v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, .int .w64 a, .int .w64 z, .int .w64 o] [] k := rfl

private theorem kdec_b46_body
    (ab28496 ab28760 ctPtr ab34864 zPtr offC : BitVec 64)
    (dqZ : Dfrac) (zBytes : List (BitVec 8)) (v0 v1 ro2140 : BitVec 128) {F : SepProp}
    (hZBytes : zBytes.length = 8)
    (hCont :
      let pair := Decaps768InvNttPure.hwInvNttLayer2Pair v0 v1
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b ((Arm64.word64OfBytesLE zBytes 0).zeroExtend 128) ro2140)
      (ptsTo (ab28496 + offC) .full (Arm64.leBytes128 pair.1 ++ Arm64.leBytes128 pair.2) ∗
       ptsTo zPtr dqZ zBytes ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (if !((offC + 32#64 - 512#64) == 0#64) then
            .ret (.jump 46 [ .int .w64 (offC + 32#64), .int .w64 (zPtr + 18446744073709551608#64),
              .int .w64 ab28496, .int .w64 ab28760, .int .w64 ctPtr, .int .w64 ab28496, .int .w64 ab34864,
              .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
              .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16),
              .int .w64 20159#64, .v128 ro2140, .int .w64 62209#64, .int .w64 3329#64 ] [])
           else
            .ret (.jump 47 [ .int .w64 ab28760, .int .w64 ctPtr,
              .int .w64 ab28496, .int .w64 ab34864, .v128 ro2140 ] []))) :
    (ptsTo zPtr dqZ zBytes ∗
     ptsTo (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((kdecBlk 46).ops.map .orig)
          ([ .int .w64 offC, .int .w64 zPtr, .int .w64 ab28496, .int .w64 ab28760, .int .w64 ctPtr,
             .int .w64 ab28496, .int .w64 ab34864,
             .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
             .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16),
             .int .w64 20159#64, .v128 ro2140, .int .w64 62209#64, .int .w64 3329#64 ] : List Val).reverse []
          (fun env' regs' => evalPromotedTerm
            (.condBr 0 46 [29, 39, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42] 47 [51, 50, 49, 48, 44]) env' regs')) := by
  have hSplit46 : (kdecBlk 46).ops.map PromotedOp.orig =
      ((kdecBlk 46).ops.take 3).map PromotedOp.orig ++ [.orig (.load .w64 14)] ++
      ((((kdecBlk 46).ops.drop 4).take 10).map PromotedOp.orig ++
       ((((kdecBlk 46).ops.drop 14).take 10).map PromotedOp.orig ++
        ((((kdecBlk 46).ops.drop 24).take 10).map PromotedOp.orig ++ (((kdecBlk 46).ops.drop 34).map PromotedOp.orig ++ [])))) := rfl
  have hPre3 : (kdecBlk 46).ops.take 3 =
      [.pure (.bin .add .w64) [10, 12], .pure (.const .w64 18446744073709551608#64) [], .pure (.bin .add .w64) [13, 0]] := rfl
  rw [hSplit46, hPre3]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.reverse, List.reverseAux]
  rw [kdec_step_pure3_b46]
  refine kdec_step_load_one (w := .w64) rfl hZBytes ?_
  rw [show (ptsTo zPtr dqZ zBytes ∗ ptsTo (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) ∗ F) =
      (ptsTo (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) ∗ (ptsTo zPtr dqZ zBytes ∗ F)) by sep_perm]
  let sbAcc32 : SymBuf := { base := ab28496 + offC, len := 32, dq := .full, cache16 := [(0, v0), (16, v1)] }
  let senvMid : List SymVal :=
    [ .val (.int .w64 (Arm64.word64OfBytesLE zBytes 0)),
      .val (.int .w64 (zPtr + 18446744073709551608#64)), .val (.int .w64 18446744073709551608#64),
      .ptr 0 0, .val (.int .w64 3329#64), .val (.int .w64 62209#64), .val (.v128 ro2140),
      .val (.int .w64 20159#64), .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
      .val (.int .w64 ab34864), .val (.int .w64 ab28496), .val (.int .w64 ctPtr),
      .val (.int .w64 ab28760), .val (.int .w64 ab28496), .val (.int .w64 zPtr), .val (.int .w64 offC) ]
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senvMid.map (SymVal.eval (symBases [sbAcc32]))) _ _)
  have hM32 : SymBufsMatch [sbAcc32] [.init (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1)] :=
    symBufsMatch_cons (symBuf_matches_pair32_init _ v0 v1) symBufsMatch_nil
  rw [← interpBufMem_singleton_init (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1)]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbAcc32]) (symMap := fun _ => none) (allocaMap := fun _ => none)
    (symBases_agree _) (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl hM32 fun m1 hM1 => ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbAcc32]) (symMap := fun _ => none) (allocaMap := fun _ => none)
    (symBases_agree _) (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl hM1 fun m2 hM2 => ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbAcc32]) (symMap := fun _ => none) (allocaMap := fun _ => none)
    (symBases_agree _) (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl hM2 fun m3 hM3 => ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbAcc32]) (symMap := fun _ => none) (allocaMap := fun _ => none)
    (symBases_agree _) (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl hM3 fun mOut hMOut => ?_
  rcases kdec_symBuf_elim1 hMOut with ⟨bsOut, rfl, _, hSbOut'⟩
  have hBsOut : bsOut = Arm64.leBytes128 (Decaps768InvNttPure.hwInvNttLayer2Pair v0 v1 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b ((Arm64.word64OfBytesLE zBytes 0).zeroExtend 128) ro2140)).1 ++
      Arm64.leBytes128 (Decaps768InvNttPure.hwInvNttLayer2Pair v0 v1 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b ((Arm64.word64OfBytesLE zBytes 0).zeroExtend 128) ro2140)).2 := by
    refine symBuf_matches_pair32_eq hSbOut' rfl ?_ ?_ <;>
    · refine kdec_lookupNat_eq_of_eq rfl ?_
      dsimp only [Decaps768InvNttPure.hwInvNttLayer2Pair, Decaps768InvNttPure.hwBarrett8h, Decaps768InvNttPure.hwMontMulVec8h]
      simp only [show BitVec.truncate 16 (20159#64 : BitVec 64) = 20159#16 from rfl,
        show BitVec.truncate 16 (62209#64 : BitVec 64) = 62209#16 from rfl,
        show BitVec.truncate 16 (3329#64 : BitVec 64) = 3329#16 from rfl]
  rw [hBsOut, interpBufMem_singleton_init]
  dsimp only [sbAcc32, senvMid, evalPromotedOps, evalPromotedTerm, envGet, envGetList, List.map, List.append]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, dite_true]
  exact hCont

private theorem kdec_step_b46
    {zetasPtr ctPtr : BitVec 64} {dqZ : Dfrac} {dot16 : Poly16} {F : SepProp}
    (hDotSz : dot16.size = 256)
    (hCont : (ptsTo (ab 0 + 28496#64) .full
          (Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonInvNttStage16 2 127 true dot16).1)) ∗
        ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 47
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64),
          .v128 (Arm64.word128OfBytesLE cst16_off2140Atom.bytes 0) ] []) :
    (ptsTo (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV dot16)) ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 46
        [ .int .w64 0#64, .int .w64 (zetasPtr + 248#64), .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16),
          .int .w64 20159#64, .v128 (Arm64.word128OfBytesLE cst16_off2140Atom.bytes 0),
          .int .w64 62209#64, .int .w64 3329#64 ] [] := by
  set s1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true dot16).1
  set ro2140 := Arm64.word128OfBytesLE cst16_off2140Atom.bytes 0
  let mkArgs : Nat → List Val := fun c =>
    [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)),
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16),
      .int .w64 20159#64, .v128 ro2140, .int .w64 62209#64, .int .w64 3329#64 ]
  have hZLen : Decaps768Defs.zetasAtom.bytes.length = 256 := Encaps2Defs.zetas_atom_length
  refine kdec_poly16_inplace_loop (sIn := dot16) (sOut := s1)
    (G := ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) (mkArgs := mkArgs) ?_ hCont
  intro c hc F' hNext hExit
  have hBlk : kdecFn.blocks[46]? = some (kdecBlk 46) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  rw [show (kdecBlk 46).term = .condBr 0 46 [29, 39, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42] 47 [51, 50, 49, 48, 44] from rfl]
  have hZSplit := ptsTo_split3_slice (base := zetasPtr) (dq := dqZ) (bs := Decaps768Defs.zetasAtom.bytes)
    (248 - 8 * c) 8 (by omega) (by rw [hZLen]; omega)
  refine kdec_use (kdec_b46_body (ab 0 + 28496#64) (ab 0 + 28760#64) ctPtr (ab 0 + 34864#64)
    (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)) (BitVec.ofNat 64 (32 * c))
    dqZ ((Decaps768Defs.zetasAtom.bytes.drop (248 - 8 * c)).take 8)
    (PV dot16 ⟨2 * c, by omega⟩) (PV dot16 ⟨2 * c + 1, by omega⟩) ro2140
    (by simp [hZLen]; omega) ?_) (by rw [hZSplit]; sep_perm)
  dsimp only
  have hPair := Decaps768InvNttPure.polyVec128_invNttStage2 hDotSz hc
  have hZTbl : HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      ((Arm64.word64OfBytesLE ((Decaps768Defs.zetasAtom.bytes.drop (248 - 8 * c)).take 8) 0).zeroExtend 128) ro2140 =
      Decaps768InvNttPure.hwZetaTblLayer2 c := by
    simp only [Decaps768InvNttPure.hwZetaTblLayer2, ro2140, AtomSep.Pure.readSlice, kdec_ro2140_eq_3f0, Decaps768Defs.zetasAtom]
  rw [hZTbl, ← hPair, kdec_loop16_cond_eq 32 c (by omega) (by omega) hc]
  by_cases hLt : c + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte, arm64WpFuncM_ret]
    rw [kdec_bv_step_mul 32 c, kdec_bv_step_sub zetasPtr 248 8 c 18446744073709551608#64 (by omega) (by decide)]
    exact kdec_use (hNext hLt) (by rw [hZSplit]; sep_perm)
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
    exact kdec_use (hExit (by omega)) (by rw [hZSplit]; sep_perm)

set_option maxRecDepth 1024 in
private theorem kdec_step_b47
    {ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr skPtr ctPtr : BitVec 64}
    {old160 : List (BitVec 8)} {F : SepProp}
    (hSyms : KyberDecCpaDecSymsOk envCtx ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr
      ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr)
    (hOld160 : old160.length = 16)
    (hCont : (ptsTo ro2150Ptr .discarded cst16_off2150Atom.bytes ∗
        ptsTo (ab 0 + 2176#64) .full (AsmCore.leBytes64 (skPtr + 384#64)) ∗
        ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 48
        [ .int .w64 0#64, .int .w64 (zetasPtr + 124#64), .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
          .int .w64 (skPtr + 384#64),
          .v128 (Arm64.word128OfBytesLE cst16_off2150Atom.bytes 0) ] []) :
    (ptsTo ro2150Ptr .discarded cst16_off2150Atom.bytes ∗
     ptsTo (ab 0 + 2176#64) .full (AsmCore.leBytes64 (skPtr + 384#64)) ∗
     ptsTo (ab 0 + 160#64) .full old160 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 47
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64),
          .v128 (Arm64.word128OfBytesLE cst16_off2140Atom.bytes 0) ] [] := by
  have hBlk : kdecFn.blocks[47]? = some (kdecBlk 47) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  have hSplit : (kdecBlk 47).ops =
      (kdecBlk 47).ops.take 13 ++ [.load .w128 0] ++
      [.pure (.allocaAddr 0 24576) [], .pure (.allocaAddr 0 2176) []] ++ [.load .w64 0] ++
      [.pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [1, 0],
       .pure (.symAddr 12 0) [], .pure (.const .w64 3920#64) [], .pure (.bin .add .w64) [7, 0],
       .pure (.allocaAddr 0 160) []] ++ [.store .w128 0 24] := rfl
  have hTerm : (kdecBlk 47).term = .br 48 [4, 3, 1, 28, 27, 26, 25, 16, 15, 7, 10] := rfl
  rw [hSplit, hTerm]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  let sargs47 : List SymVal :=
    [ .val (.int .w64 (ab 0 + 28760#64)), .val (.int .w64 ctPtr), .val (.int .w64 (ab 0 + 28496#64)),
      .val (.int .w64 (ab 0 + 34864#64)), .val (.v128 (Arm64.word128OfBytesLE cst16_off2140Atom.bytes 0)) ]
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (sargs47.reverse.map (SymVal.eval (symBases []))) _ _)
  refine kdec_use (arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [])
    (symMap := fun s => if s == 11 then some (.val (.int .w64 ro2150Ptr)) else none) (allocaMap := fun _ => none)
    (fun _ _ h => by cases h) (fun s sv h => by split at h <;> cases h; rename_i hEq; simp at hEq; subst hEq; exact congrArg (Val.int .w64) hSyms.sym11.symm)
    (fun _ _ h => by cases h) rfl symBufsMatch_nil fun m0 hM0 => ?_)
    (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl]; sep_perm)
  cases symBufsMatch_nil_elim hM0; rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl, AtomSep.emp_sepConj]
  refine kdec_step_load_one (w := .w128) (by dsimp only [sargs47, List.reverse, List.reverseAux, List.append]; simp only [List.map, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, kdec_page_add_off, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]) (by decide) ?_
  simp only [Val.decodeLE, kdec_evalPromotedOps_pure, evalCorePureOp]
  refine kdec_use (kdec_step_load_one (w := .w64) (addr := ab 0 + 2176#64) (dq := .full) (bs := AsmCore.leBytes64 (skPtr + 384#64))
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, show ab 0 + BitVec.ofInt 64 2176 = ab 0 + 2176#64 by bv_solve])
    (by rw [AtomSep.Pure.leBytes64_length]) ?_)
  simp only [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64, kdec_evalPromotedOps_pure, evalCorePureOp, evalBinOp,
    envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, dite_true, hSyms.sym12]
  refine kdec_use (kdec_step_store_one (w := .w128) (v := .v128 (Arm64.word128OfBytesLE cst16_off2140Atom.bytes 0))
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]; rfl)
    (by dsimp only [sargs47, List.reverse, List.reverseAux, List.append]; simp only [List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]) hOld160 ?_)
  dsimp only [sargs47, List.reverse, List.reverseAux, List.append]
  simp only [Val.encodeLE, Val.as128, kdec_word128_leBytes128_id cst16_off2140Atom.bytes (by decide),
    kdec_evalPromotedOps_nil, evalPromotedTerm, envGetList, List.map, envGet, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval, arm64WpFuncM_ret,
    BitVec.or_self, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    show ab 0 + BitVec.ofInt 64 24576 + 3920#64 = ab 0 + 28496#64 by bv_solve,
    show BitVec.truncate 16 (BitVec.zeroExtend W.w64.bits (62209#32 : BitVec 32)) = 62209#16 from rfl,
    show BitVec.truncate 16 (BitVec.zeroExtend W.w64.bits (3329#32 : BitVec 32)) = 3329#16 from rfl]
  exact kdec_use hCont

private theorem kdec_step_pure3_b48 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (rest : List PromotedOp) (v0 v1 v2 v3 v4 v5 v6 v7 : Val) (a z o : BitVec 64)
    (k : List Val → RegEnv → FuncM StepOutcome) :
    evalPromotedOps symAddr ab tls
      (.orig (.pure (.bin .add .w64) [8, 10]) ::
       .orig (.pure (.const .w64 18446744073709551612#64) []) ::
       .orig (.pure (.bin .add .w64) [11, 0]) :: rest)
      [v0, v1, v2, v3, v4, v5, v6, v7, .int .w64 a, .int .w64 z, .int .w64 o] [] k =
    evalPromotedOps symAddr ab tls rest
      [.int .w64 (z + 18446744073709551612#64), .int .w64 18446744073709551612#64, .int .w64 (a + o),
       v0, v1, v2, v3, v4, v5, v6, v7, .int .w64 a, .int .w64 z, .int .w64 o] [] k := rfl

private theorem kdec_b48_body
    (ab28496 ab28760 ctPtr ab34864 sk384 zPtr offC : BitVec 64)
    (dqZ : Dfrac) (zBytes : List (BitVec 8)) (v0 v1 ro2150 : BitVec 128) {F : SepProp}
    (hZBytes : zBytes.length = 4)
    (hCont :
      let pair := Decaps768InvNttPure.hwInvNttLayer4Pair v0 v1
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b ((Arm64.word32OfBytesLE zBytes 0).zeroExtend 128) ro2150)
      (ptsTo (ab28496 + offC) .full (Arm64.leBytes128 pair.1 ++ Arm64.leBytes128 pair.2) ∗
       ptsTo zPtr dqZ zBytes ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (if !((offC + 32#64 - 512#64) == 0#64) then
            .ret (.jump 48 [ .int .w64 (offC + 32#64), .int .w64 (zPtr + 18446744073709551612#64),
              .int .w64 ab28496, .int .w64 ab28760, .int .w64 ctPtr, .int .w64 ab28496, .int .w64 ab34864,
              .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
              .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
              .int .w64 sk384, .v128 ro2150 ] [])
           else
            .ret (.jump 49 [ .int .w64 ab28760, .int .w64 ctPtr,
              .int .w64 ab28496, .int .w64 ab34864, .int .w64 sk384, .v128 ro2150 ] []))) :
    (ptsTo zPtr dqZ zBytes ∗
     ptsTo (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((kdecBlk 48).ops.map .orig)
          ([ .int .w64 offC, .int .w64 zPtr, .int .w64 ab28496, .int .w64 ab28760, .int .w64 ctPtr,
             .int .w64 ab28496, .int .w64 ab34864,
             .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
             .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
             .int .w64 sk384, .v128 ro2150 ] : List Val).reverse []
          (fun env' regs' => evalPromotedTerm
            (.condBr 0 48 [25, 33, 44, 43, 42, 41, 40, 39, 38, 37, 36] 49 [43, 42, 41, 40, 37, 36]) env' regs')) := by
  have hSplit48 : (kdecBlk 48).ops.map PromotedOp.orig =
      ((kdecBlk 48).ops.take 3).map PromotedOp.orig ++ [.orig (.load .w32 12)] ++
      ((((kdecBlk 48).ops.drop 4).take 10).map PromotedOp.orig ++
       ((((kdecBlk 48).ops.drop 14).take 10).map PromotedOp.orig ++ (((kdecBlk 48).ops.drop 24).map PromotedOp.orig ++ []))) := rfl
  have hPre3 : (kdecBlk 48).ops.take 3 =
      [.pure (.bin .add .w64) [8, 10], .pure (.const .w64 18446744073709551612#64) [], .pure (.bin .add .w64) [11, 0]] := rfl
  rw [hSplit48, hPre3]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.reverse, List.reverseAux]
  rw [kdec_step_pure3_b48]
  refine kdec_step_load_one (w := .w32) rfl hZBytes ?_
  rw [show (ptsTo zPtr dqZ zBytes ∗ ptsTo (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) ∗ F) =
      (ptsTo (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) ∗ (ptsTo zPtr dqZ zBytes ∗ F)) by sep_perm]
  let sbAcc32 : SymBuf := { base := ab28496 + offC, len := 32, dq := .full, cache16 := [(0, v0), (16, v1)] }
  let senvMid : List SymVal :=
    [ .val (.int .w32 (Arm64.word32OfBytesLE zBytes 0)),
      .val (.int .w64 (zPtr + 18446744073709551612#64)), .val (.int .w64 18446744073709551612#64),
      .ptr 0 0, .val (.v128 ro2150), .val (.int .w64 sk384),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
      .val (.int .w64 ab34864), .val (.int .w64 ab28496), .val (.int .w64 ctPtr),
      .val (.int .w64 ab28760), .val (.int .w64 ab28496), .val (.int .w64 zPtr), .val (.int .w64 offC) ]
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senvMid.map (SymVal.eval (symBases [sbAcc32]))) _ _)
  have hM32 : SymBufsMatch [sbAcc32] [.init (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1)] :=
    symBufsMatch_cons (symBuf_matches_pair32_init _ v0 v1) symBufsMatch_nil
  rw [← interpBufMem_singleton_init (ab28496 + offC) .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1)]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbAcc32]) (symMap := fun _ => none) (allocaMap := fun _ => none)
    (symBases_agree _) (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl hM32 fun m1 hM1 => ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbAcc32]) (symMap := fun _ => none) (allocaMap := fun _ => none)
    (symBases_agree _) (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl hM1 fun m2 hM2 => ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbAcc32]) (symMap := fun _ => none) (allocaMap := fun _ => none)
    (symBases_agree _) (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl hM2 fun mOut hMOut => ?_
  rcases kdec_symBuf_elim1 hMOut with ⟨bsOut, rfl, _, hSbOut'⟩
  have hBsOut : bsOut = Arm64.leBytes128 (Decaps768InvNttPure.hwInvNttLayer4Pair v0 v1 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b ((Arm64.word32OfBytesLE zBytes 0).zeroExtend 128) ro2150)).1 ++
      Arm64.leBytes128 (Decaps768InvNttPure.hwInvNttLayer4Pair v0 v1 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b ((Arm64.word32OfBytesLE zBytes 0).zeroExtend 128) ro2150)).2 := by
    refine symBuf_matches_pair32_eq hSbOut' rfl ?_ ?_
    · refine kdec_lookupNat_eq_of_eq rfl ?_
      dsimp only [Decaps768InvNttPure.hwInvNttLayer4Pair, Decaps768InvNttPure.hwMontMulVec8h]
      simp only [argAt, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as128, kdec_ins64_or_eq, ← kdec_zip1_2d_eq]
    · refine kdec_lookupNat_eq_of_eq rfl ?_
      dsimp only [Decaps768InvNttPure.hwInvNttLayer4Pair, Decaps768InvNttPure.hwMontMulVec8h]
  rw [hBsOut, interpBufMem_singleton_init]
  dsimp only [sbAcc32, senvMid, evalPromotedOps, evalPromotedTerm, envGet, envGetList, List.map, List.append]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, dite_true]
  exact hCont

private theorem kdec_step_b48
    {zetasPtr skPtr ctPtr : BitVec 64} {dqZ : Dfrac} {s1 : Poly16} {F : SepProp}
    (hS1Sz : s1.size = 256)
    (hCont : (ptsTo (ab 0 + 28496#64) .full
          (Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonInvNttStage16 4 63 false s1).1)) ∗
        ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 49
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64), .int .w64 (skPtr + 384#64),
          .v128 (Arm64.word128OfBytesLE cst16_off2150Atom.bytes 0) ] []) :
    (ptsTo (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV s1)) ∗
     ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 48
        [ .int .w64 0#64, .int .w64 (zetasPtr + 124#64), .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
          .int .w64 (skPtr + 384#64),
          .v128 (Arm64.word128OfBytesLE cst16_off2150Atom.bytes 0) ] [] := by
  set s2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false s1).1
  set ro2150 := Arm64.word128OfBytesLE cst16_off2150Atom.bytes 0
  let mkArgs : Nat → List Val := fun c =>
    [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)),
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
      .int .w64 (skPtr + 384#64), .v128 ro2150 ]
  have hZLen : Decaps768Defs.zetasAtom.bytes.length = 256 := Encaps2Defs.zetas_atom_length
  refine kdec_poly16_inplace_loop (sIn := s1) (sOut := s2)
    (G := ptsTo zetasPtr dqZ Decaps768Defs.zetasAtom.bytes ∗ F) (mkArgs := mkArgs) ?_ hCont
  intro c hc F' hNext hExit
  have hBlk : kdecFn.blocks[48]? = some (kdecBlk 48) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  rw [show (kdecBlk 48).term = .condBr 0 48 [25, 33, 44, 43, 42, 41, 40, 39, 38, 37, 36] 49 [43, 42, 41, 40, 37, 36] from rfl]
  have hZSplit := ptsTo_split3_slice (base := zetasPtr) (dq := dqZ) (bs := Decaps768Defs.zetasAtom.bytes)
    (124 - 4 * c) 4 (by omega) (by rw [hZLen]; omega)
  refine kdec_use (kdec_b48_body (ab 0 + 28496#64) (ab 0 + 28760#64) ctPtr (ab 0 + 34864#64) (skPtr + 384#64)
    (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)) (BitVec.ofNat 64 (32 * c))
    dqZ ((Decaps768Defs.zetasAtom.bytes.drop (124 - 4 * c)).take 4)
    (PV s1 ⟨2 * c, by omega⟩) (PV s1 ⟨2 * c + 1, by omega⟩) ro2150
    (by simp [hZLen]; omega) ?_) (by rw [hZSplit]; sep_perm)
  dsimp only
  have hPair := Decaps768InvNttPure.polyVec128_invNttStage4 hS1Sz hc
  have hZTbl : HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      ((Arm64.word32OfBytesLE ((Decaps768Defs.zetasAtom.bytes.drop (124 - 4 * c)).take 4) 0).zeroExtend 128) ro2150 =
      Decaps768InvNttPure.hwZetaTblLayer4 c := by
    simp only [Decaps768InvNttPure.hwZetaTblLayer4, ro2150, AtomSep.Pure.readSlice, kdec_ro2150_eq_400, Decaps768Defs.zetasAtom]
  rw [hZTbl, ← hPair, kdec_loop16_cond_eq 32 c (by omega) (by omega) hc]
  by_cases hLt : c + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte, arm64WpFuncM_ret]
    rw [kdec_bv_step_mul 32 c, kdec_bv_step_sub zetasPtr 124 4 c 18446744073709551612#64 (by omega) (by decide)]
    exact kdec_use (hNext hLt) (by rw [hZSplit]; sep_perm)
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
    exact kdec_use (hExit (by omega)) (by rw [hZSplit]; sep_perm)


/-! #### Closed Ground Symbolic Folding Executor for Straight-Line InvNTT (`b49..b73`) -/

private def kdecInvStageVec32 (inVecs : Fin 32 → BitVec 128) (stage : Nat) : Decaps768InvNttPure.Vec32 :=
  let s0 := Decaps768InvNttPure.Vec32.ofFn inVecs
  match stage with
  | 0 => s0
  | 1 => Decaps768InvNttPure.hwStage3 s0
  | 2 => Decaps768InvNttPure.hwStage4 (Decaps768InvNttPure.hwStage3 s0)
  | 3 => Decaps768InvNttPure.hwStage5 (Decaps768InvNttPure.hwStage4 (Decaps768InvNttPure.hwStage3 s0))
  | 4 => Decaps768InvNttPure.hwStage6 (Decaps768InvNttPure.hwStage5 (Decaps768InvNttPure.hwStage4 (Decaps768InvNttPure.hwStage3 s0)))
  | 5 => Decaps768InvNttPure.hwStage7 (Decaps768InvNttPure.hwStage6 (Decaps768InvNttPure.hwStage5 (Decaps768InvNttPure.hwStage4 (Decaps768InvNttPure.hwStage3 s0))))
  | _ => Decaps768InvNttPure.hwStage8Barrett (Decaps768InvNttPure.hwStage7 (Decaps768InvNttPure.hwStage6 (Decaps768InvNttPure.hwStage5 (Decaps768InvNttPure.hwStage4 (Decaps768InvNttPure.hwStage3 s0)))))

private def kdecInvStageVec (inVecs : Fin 32 → BitVec 128) (stage idx : Nat) : BitVec 128 :=
  if h : idx < 32 then (kdecInvStageVec32 inVecs stage).get ⟨idx, h⟩ else 0#128

private theorem kdecInvStageVec_eq (inVecs : Fin 32 → BitVec 128) (stage : Nat) {idx : Nat} (h : idx < 32) :
    kdecInvStageVec inVecs stage idx = (kdecInvStageVec32 inVecs stage).get ⟨idx, h⟩ := by
  simp only [kdecInvStageVec, h, ↓reduceDIte]

private theorem kdec_hwStage3_even (v : Decaps768InvNttPure.Vec32) (b : Fin 16) :
    (Decaps768InvNttPure.hwStage3 v).get ⟨2 * b.val, by omega⟩ = SADD (v.get ⟨2 * b.val, by omega⟩) (v.get ⟨2 * b.val + 1, by omega⟩) := by fin_cases b <;> rfl
private theorem kdec_hwStage3_odd (v : Decaps768InvNttPure.Vec32) (b : Fin 16) :
    (Decaps768InvNttPure.hwStage3 v).get ⟨2 * b.val + 1, by omega⟩ = Decaps768InvNttPure.hwMontMulTwisted8h (SSUB (v.get ⟨2 * b.val + 1, by omega⟩) (v.get ⟨2 * b.val, by omega⟩)) (31 - b.val) := by fin_cases b <;> rfl
private theorem kdec_hwStage4_lo (v : Decaps768InvNttPure.Vec32) (b : Fin 8) (j : Fin 2) :
    (Decaps768InvNttPure.hwStage4 v).get ⟨4 * b.val + j.val, by omega⟩ = Decaps768InvNttPure.hwBarrett8h (SADD (v.get ⟨4 * b.val + j.val + 2, by omega⟩) (v.get ⟨4 * b.val + j.val, by omega⟩)) := by fin_cases b <;> fin_cases j <;> rfl
private theorem kdec_hwStage4_hi (v : Decaps768InvNttPure.Vec32) (b : Fin 8) (j : Fin 2) :
    (Decaps768InvNttPure.hwStage4 v).get ⟨4 * b.val + j.val + 2, by omega⟩ = Decaps768InvNttPure.hwMontMulTwisted8h (SSUB (v.get ⟨4 * b.val + j.val + 2, by omega⟩) (v.get ⟨4 * b.val + j.val, by omega⟩)) (15 - b.val) := by fin_cases b <;> fin_cases j <;> rfl
private theorem kdec_hwStage5_lo (v : Decaps768InvNttPure.Vec32) (b : Fin 4) (j : Fin 4) :
    (Decaps768InvNttPure.hwStage5 v).get ⟨8 * b.val + j.val, by omega⟩ = Decaps768InvNttPure.hwBarrett8h (SADD (v.get ⟨8 * b.val + j.val + 4, by omega⟩) (v.get ⟨8 * b.val + j.val, by omega⟩)) := by fin_cases b <;> fin_cases j <;> rfl
private theorem kdec_hwStage5_hi (v : Decaps768InvNttPure.Vec32) (b : Fin 4) (j : Fin 4) :
    (Decaps768InvNttPure.hwStage5 v).get ⟨8 * b.val + j.val + 4, by omega⟩ = Decaps768InvNttPure.hwMontMulTwisted8h (SSUB (v.get ⟨8 * b.val + j.val + 4, by omega⟩) (v.get ⟨8 * b.val + j.val, by omega⟩)) (7 - b.val) := by fin_cases b <;> fin_cases j <;> rfl
private theorem kdec_hwStage6_lo (v : Decaps768InvNttPure.Vec32) (b : Fin 2) (j : Fin 8) :
    (Decaps768InvNttPure.hwStage6 v).get ⟨16 * b.val + j.val, by omega⟩ = Decaps768InvNttPure.hwBarrett8h (SADD (v.get ⟨16 * b.val + j.val + 8, by omega⟩) (v.get ⟨16 * b.val + j.val, by omega⟩)) := by fin_cases b <;> fin_cases j <;> rfl
private theorem kdec_hwStage6_hi (v : Decaps768InvNttPure.Vec32) (b : Fin 2) (j : Fin 8) :
    (Decaps768InvNttPure.hwStage6 v).get ⟨16 * b.val + j.val + 8, by omega⟩ = Decaps768InvNttPure.hwMontMulTwisted8h (SSUB (v.get ⟨16 * b.val + j.val + 8, by omega⟩) (v.get ⟨16 * b.val + j.val, by omega⟩)) (3 - b.val) := by fin_cases b <;> fin_cases j <;> rfl
private theorem kdec_hwStage7_lo (v : Decaps768InvNttPure.Vec32) (j : Fin 16) :
    (Decaps768InvNttPure.hwStage7 v).get ⟨j.val, by omega⟩ = Decaps768InvNttPure.hwBarrett8h (SADD (v.get ⟨j.val + 16, by omega⟩) (v.get ⟨j.val, by omega⟩)) := by fin_cases j <;> rfl
private theorem kdec_hwStage7_hi (v : Decaps768InvNttPure.Vec32) (j : Fin 16) :
    (Decaps768InvNttPure.hwStage7 v).get ⟨j.val + 16, by omega⟩ = Decaps768InvNttPure.hwMontMulTwisted8h (SSUB (v.get ⟨j.val + 16, by omega⟩) (v.get ⟨j.val, by omega⟩)) 1 := by fin_cases j <;> rfl
private theorem kdec_hwStage8_get (v : Decaps768InvNttPure.Vec32) (i : Fin 32) :
    (Decaps768InvNttPure.hwStage8Barrett v).get i = Decaps768InvNttPure.hwBarrett8h (v.get i) := by fin_cases i <;> rfl
private theorem kdec_simdMul8h_comm (a b : BitVec 128) : SMUL a b = SMUL b a := by
  apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16; intro i; simp [HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdMul8h, BitVec.mul_comm]

private theorem kdec_simdAdd8h_comm (a b : BitVec 128) :
    HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h a b =
      HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h b a := by
  apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16; intro i
  simp [HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h, BitVec.add_comm]

private inductive KdecInvExpr where
  | st (stage idx : Nat)
  | ro2150
  | dup16 (c : BitVec 16)
  | add (a b : KdecInvExpr)
  | sub (a b : KdecInvExpr)
  | mul (a b : KdecInvExpr)
  | sqdmulh (a b : KdecInvExpr)
  | mla (acc a b : KdecInvExpr)
  | sshr1 (a : KdecInvExpr)
  | sshr11 (a : KdecInvExpr)
  deriving DecidableEq

private def KdecInvExpr.eval (inVecs : Fin 32 → BitVec 128) (ro2150 : BitVec 128) :
    KdecInvExpr → BitVec 128
  | .st s i => kdecInvStageVec inVecs s i
  | .ro2150 => ro2150
  | .dup16 c => HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 c
  | .add a b => HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (a.eval inVecs ro2150) (b.eval inVecs ro2150)
  | .sub a b => HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h (a.eval inVecs ro2150) (b.eval inVecs ro2150)
  | .mul a b => HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h (a.eval inVecs ro2150) (b.eval inVecs ro2150)
  | .sqdmulh a b => HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h (a.eval inVecs ro2150) (b.eval inVecs ro2150)
  | .mla acc a b => HookDischarge.CryptoMlKem.Poly.SimdOps.simdMla8h (acc.eval inVecs ro2150) (a.eval inVecs ro2150) (b.eval inVecs ro2150)
  | .sshr1 a => HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h (a.eval inVecs ro2150) 1
  | .sshr11 a => HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h (a.eval inVecs ro2150) 11

private def kdecInvPairInfo (s i j : Nat) : Option (Nat × Nat × Nat × Bool) :=
  let (lo, hi) := if i < j then (i, j) else (j, i)
  match s with
  | 0 => if lo + 1 == hi && lo % 2 < 1 && hi < 32 then some (lo, hi, 31 - lo / 2, false) else none
  | 1 => if lo + 2 == hi && lo % 4 < 2 && hi < 32 then some (lo, hi, 15 - lo / 4, true) else none
  | 2 => if lo + 4 == hi && lo % 8 < 4 && hi < 32 then some (lo, hi, 7 - lo / 8, true) else none
  | 3 => if lo + 8 == hi && lo % 16 < 8 && hi < 32 then some (lo, hi, 3 - lo / 16, true) else none
  | 4 => if lo + 16 == hi && lo < 16 && hi < 32 then some (lo, hi, 1, true) else none
  | _ => none

private def kdecMkInvAdd (a b : KdecInvExpr) : KdecInvExpr :=
  match a, b with
  | .st 0 i, .st 0 j =>
    match kdecInvPairInfo 0 i j with
    | some (lo, _, _, false) => .st 1 lo
    | _ => .add a b
  | _, _ => .add a b


private def kdecInvMulTw (d1 m1 m2 : KdecInvExpr) : Option (BitVec 16) :=
  if m1 == d1 then match m2 with | .dup16 c => some c | _ => none
  else if m2 == d1 then match m1 with | .dup16 c => some c | _ => none
  else none

private def kdecMkInvSub (a b : KdecInvExpr) : KdecInvExpr :=
  match a, b with
  | .sshr1 (.sqdmulh d1 (.dup16 z)), .sshr1 (.sqdmulh (.mul m1 m2) (.dup16 q)) =>
    if q == 3329#16 then
      match kdecInvMulTw d1 m1 m2, d1 with
      | some zTw, .sub (.st s hiC) (.st s' loC) =>
        if s == s' then
          match kdecInvPairInfo s loC hiC with
          | some (lo, hi, k, _) =>
            if lo == loC && hi == hiC && Decaps768InvNttPure.hwMontZeta k == z &&
               Decaps768InvNttPure.hwMontZetaTw k == zTw then .st (s + 1) hiC
            else .sub a b
          | none => .sub a b
        else .sub a b
      | _, _ => .sub a b
    else .sub a b
  | _, _ => .sub a b

private def kdecMkInvMla (acc a b : KdecInvExpr) : KdecInvExpr :=
  match a, b with
  | .sshr11 (.add (.sqdmulh v (.dup16 c20159)) (.dup16 c1024)), .dup16 cB =>
    if c20159 == 20159#16 && c1024 == 1024#16 && cB == 62207#16 && v == acc then
      match acc with
      | .add (.st s i) (.st s' j) =>
        if s == s' then
          match kdecInvPairInfo s i j with
          | some (lo, _, _, true) => .st (s + 1) lo
          | _ => .mla acc a b
        else .mla acc a b
      | .st 5 idx => if idx < 32 then .st 6 idx else .mla acc a b
      | _ => .mla acc a b
    else .mla acc a b
  | _, _ => .mla acc a b

private theorem kdecInvPairInfo_elim {s i j lo hi k : Nat} {bf : Bool}
    (h : kdecInvPairInfo s i j = some (lo, hi, k, bf)) :
    ((i = lo ∧ j = hi) ∨ (i = hi ∧ j = lo)) ∧ hi < 32 ∧
      ((s = 0 ∧ hi = lo + 1 ∧ lo % 2 = 0 ∧ k = 31 - lo / 2 ∧ bf = false) ∨
       (s = 1 ∧ hi = lo + 2 ∧ lo % 4 < 2 ∧ k = 15 - lo / 4 ∧ bf = true) ∨
       (s = 2 ∧ hi = lo + 4 ∧ lo % 8 < 4 ∧ k = 7 - lo / 8 ∧ bf = true) ∨
       (s = 3 ∧ hi = lo + 8 ∧ lo % 16 < 8 ∧ k = 3 - lo / 16 ∧ bf = true) ∨
       (s = 4 ∧ hi = lo + 16 ∧ lo < 16 ∧ k = 1 ∧ bf = true)) := by
  rcases s with _ | _ | _ | _ | _ | _ <;> dsimp only [kdecInvPairInfo] at h <;> try cases h
  all_goals by_cases hLt : i < j <;> simp only [hLt, ↓reduceIte] at h
  all_goals
    split at h <;> [rename_i hP; cases h]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hP h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, ?_⟩
    · first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    · simp; omega

private theorem kdecMkInvAdd_eval (inVecs : Fin 32 → BitVec 128) (ro2150 : BitVec 128)
    (a b : KdecInvExpr) :
    (kdecMkInvAdd a b).eval inVecs ro2150 =
      HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (a.eval inVecs ro2150) (b.eval inVecs ro2150) := by
  unfold kdecMkInvAdd; split
  · rename_i i j
    cases hPi : kdecInvPairInfo 0 i j with
    | none => rfl
    | some info =>
      rcases info with ⟨lo, hi, k, bf⟩
      cases bf with
      | true => rfl
      | false =>
        rcases kdecInvPairInfo_elim hPi with ⟨hOrd, hHi, hSt⟩
        rcases hSt with ⟨_, h1, h2, _, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> try omega
        have hSum : HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (kdecInvStageVec inVecs 0 i) (kdecInvStageVec inVecs 0 j) =
            HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (kdecInvStageVec inVecs 0 lo) (kdecInvStageVec inVecs 0 hi) := by
          rcases hOrd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · rfl
          · exact kdec_simdAdd8h_comm _ _
        simp only [KdecInvExpr.eval, hSum, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHi]
        rw [show (⟨lo, show lo < 32 by omega⟩ : Fin 32) = ⟨2 * (lo / 2), by omega⟩ from Fin.ext (by dsimp only; omega),
            show (⟨hi, hHi⟩ : Fin 32) = ⟨2 * (lo / 2) + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
        exact kdec_hwStage3_even (kdecInvStageVec32 inVecs 0) ⟨lo / 2, by omega⟩
  · rfl

private theorem kdecMkInvSub_eval (inVecs : Fin 32 → BitVec 128) (ro2150 : BitVec 128)
    (a b : KdecInvExpr) :
    (kdecMkInvSub a b).eval inVecs ro2150 =
      HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h (a.eval inVecs ro2150) (b.eval inVecs ro2150) := by
  unfold kdecMkInvSub; split
  · rename_i d1 z m1 m2 q
    by_cases hQ : (q == 3329#16) = true
    · have hQEq : q = 3329#16 := beq_iff_eq.mp hQ; subst hQEq; simp only [beq_self_eq_true, ↓reduceIte]
      cases hOpt : kdecInvMulTw d1 m1 m2 with
      | none => rfl
      | some zTw =>
        have hMul : HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h (m1.eval inVecs ro2150) (m2.eval inVecs ro2150) =
            HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h (d1.eval inVecs ro2150) (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 zTw) := by
          unfold kdecInvMulTw at hOpt
          split at hOpt
          · rename_i h1; cases m2 <;> cases hOpt; rw [beq_iff_eq.mp h1]; rfl
          · split at hOpt
            · rename_i _ h2; cases m1 <;> cases hOpt; rw [beq_iff_eq.mp h2]; exact kdec_simdMul8h_comm _ _
            · cases hOpt
        cases d1 with
        | sub e1 e2 =>
          cases e1 with
          | st s hiC =>
            cases e2 with
            | st s' loC =>
              dsimp only
              by_cases hSs : s = s'
              · subst hSs; simp only [beq_self_eq_true, ↓reduceIte]
                cases hPi : kdecInvPairInfo s loC hiC with
                | none => rfl
                | some info =>
                  rcases info with ⟨lo, hi, k, bf⟩; dsimp only
                  by_cases hCond : (lo == loC && hi == hiC && Decaps768InvNttPure.hwMontZeta k == z &&
                      Decaps768InvNttPure.hwMontZetaTw k == zTw) = true
                  · simp only [hCond, ↓reduceIte]
                    have ⟨⟨⟨hLo, hHi⟩, hZ⟩, hZTw⟩ : ((lo = loC ∧ hi = hiC) ∧ Decaps768InvNttPure.hwMontZeta k = z) ∧
                        Decaps768InvNttPure.hwMontZetaTw k = zTw := by simpa [Bool.and_eq_true] using hCond
                    subst hLo; subst hHi; subst hZ; subst hZTw
                    have hMont : HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
                        (KdecInvExpr.eval inVecs ro2150 (.sshr1 (.sqdmulh (.sub (.st s hi) (.st s lo)) (.dup16 (Decaps768InvNttPure.hwMontZeta k)))))
                        (KdecInvExpr.eval inVecs ro2150 (.sshr1 (.sqdmulh (.mul m1 m2) (.dup16 3329#16)))) =
                        Decaps768InvNttPure.hwMontMulTwisted8h (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h (kdecInvStageVec inVecs s hi) (kdecInvStageVec inVecs s lo)) k := by
                      simp only [KdecInvExpr.eval, hMul, Decaps768InvNttPure.hwMontMulTwisted8h]
                    rw [hMont]; rcases kdecInvPairInfo_elim hPi with ⟨_, hHiLt, hSt⟩
                    rcases hSt with ⟨rfl, h1, h2, rfl, _⟩ | ⟨rfl, h1, h2, rfl, _⟩ | ⟨rfl, h1, h2, rfl, _⟩ | ⟨rfl, h1, h2, rfl, _⟩ | ⟨rfl, h1, h2, rfl, _⟩
                    · simp only [KdecInvExpr.eval, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                      rw [show (⟨lo, show lo < 32 by omega⟩ : Fin 32) = ⟨2 * (lo / 2), by omega⟩ from Fin.ext (by dsimp only; omega),
                          show (⟨hi, hHiLt⟩ : Fin 32) = ⟨2 * (lo / 2) + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
                      exact kdec_hwStage3_odd (kdecInvStageVec32 inVecs 0) ⟨lo / 2, by omega⟩
                    · simp only [KdecInvExpr.eval, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                      rw [show (⟨lo, show lo < 32 by omega⟩ : Fin 32) = ⟨4 * (lo / 4) + lo % 4, by omega⟩ from Fin.ext (by dsimp only; omega),
                          show (⟨hi, hHiLt⟩ : Fin 32) = ⟨4 * (lo / 4) + lo % 4 + 2, by omega⟩ from Fin.ext (by dsimp only; omega)]
                      exact kdec_hwStage4_hi (kdecInvStageVec32 inVecs 1) ⟨lo / 4, by omega⟩ ⟨lo % 4, by omega⟩
                    · simp only [KdecInvExpr.eval, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                      rw [show (⟨lo, show lo < 32 by omega⟩ : Fin 32) = ⟨8 * (lo / 8) + lo % 8, by omega⟩ from Fin.ext (by dsimp only; omega),
                          show (⟨hi, hHiLt⟩ : Fin 32) = ⟨8 * (lo / 8) + lo % 8 + 4, by omega⟩ from Fin.ext (by dsimp only; omega)]
                      exact kdec_hwStage5_hi (kdecInvStageVec32 inVecs 2) ⟨lo / 8, by omega⟩ ⟨lo % 8, by omega⟩
                    · simp only [KdecInvExpr.eval, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                      rw [show (⟨lo, show lo < 32 by omega⟩ : Fin 32) = ⟨16 * (lo / 16) + lo % 16, by omega⟩ from Fin.ext (by dsimp only; omega),
                          show (⟨hi, hHiLt⟩ : Fin 32) = ⟨16 * (lo / 16) + lo % 16 + 8, by omega⟩ from Fin.ext (by dsimp only; omega)]
                      exact kdec_hwStage6_hi (kdecInvStageVec32 inVecs 3) ⟨lo / 16, by omega⟩ ⟨lo % 16, by omega⟩
                    · simp only [KdecInvExpr.eval, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                      rw [show (⟨hi, hHiLt⟩ : Fin 32) = ⟨lo + 16, by omega⟩ from Fin.ext (by dsimp only; omega)]
                      exact kdec_hwStage7_hi (kdecInvStageVec32 inVecs 4) ⟨lo, by omega⟩
                  · simp only [Bool.eq_false_iff.mpr hCond, Bool.false_eq_true, ↓reduceIte]; rfl
              · simp only [beq_eq_false_iff_ne.mpr hSs, Bool.false_eq_true, ↓reduceIte]; rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
    · simp only [Bool.eq_false_iff.mpr hQ, Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl

private theorem kdecMkInvMla_eval (inVecs : Fin 32 → BitVec 128) (ro2150 : BitVec 128)
    (acc a b : KdecInvExpr) :
    (kdecMkInvMla acc a b).eval inVecs ro2150 =
      HookDischarge.CryptoMlKem.Poly.SimdOps.simdMla8h (acc.eval inVecs ro2150) (a.eval inVecs ro2150) (b.eval inVecs ro2150) := by
  unfold kdecMkInvMla; split
  · rename_i v c20159v c1024v cB
    by_cases hC : (c20159v == 20159#16 && c1024v == 1024#16 && cB == 62207#16 && v == acc) = true
    · simp only [hC, ↓reduceIte]
      have ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ : ((c20159v = 20159#16 ∧ c1024v = 1024#16) ∧ cB = 62207#16) ∧ v = acc := by
        simpa [Bool.and_eq_true] using hC
      subst h1; subst h2; subst h3; subst h4
      have hBar : HookDischarge.CryptoMlKem.Poly.SimdOps.simdMla8h (v.eval inVecs ro2150)
          (KdecInvExpr.eval inVecs ro2150 (.sshr11 (.add (.sqdmulh v (.dup16 20159#16)) (.dup16 1024#16))))
          (KdecInvExpr.eval inVecs ro2150 (.dup16 62207#16)) = Decaps768InvNttPure.hwBarrett8h (v.eval inVecs ro2150) := rfl
      split
      · rename_i s i s' j
        by_cases hSs : s = s'
        · subst hSs; simp only [beq_self_eq_true, ↓reduceIte]
          cases hPi : kdecInvPairInfo s i j with
          | none => rfl
          | some info =>
            rcases info with ⟨lo, hi, k, bf⟩
            cases bf with
            | false => rfl
            | true =>
              rw [hBar]; rcases kdecInvPairInfo_elim hPi with ⟨hOrd, hHiLt, hSt⟩
              have hSum : HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (kdecInvStageVec inVecs s i) (kdecInvStageVec inVecs s j) =
                  HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (kdecInvStageVec inVecs s hi) (kdecInvStageVec inVecs s lo) := by
                rcases hOrd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · exact kdec_simdAdd8h_comm _ _
                · rfl
              rcases hSt with ⟨_, _, _, _, hBf⟩ | ⟨rfl, h1, h2, _, _⟩ | ⟨rfl, h1, h2, _, _⟩ | ⟨rfl, h1, h2, _, _⟩ | ⟨rfl, h1, h2, _, _⟩
              · cases hBf
              · simp only [KdecInvExpr.eval, hSum, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                rw [show (⟨lo, show lo < 32 by omega⟩ : Fin 32) = ⟨4 * (lo / 4) + lo % 4, by omega⟩ from Fin.ext (by dsimp only; omega),
                    show (⟨hi, hHiLt⟩ : Fin 32) = ⟨4 * (lo / 4) + lo % 4 + 2, by omega⟩ from Fin.ext (by dsimp only; omega)]
                exact kdec_hwStage4_lo (kdecInvStageVec32 inVecs 1) ⟨lo / 4, by omega⟩ ⟨lo % 4, by omega⟩
              · simp only [KdecInvExpr.eval, hSum, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                rw [show (⟨lo, show lo < 32 by omega⟩ : Fin 32) = ⟨8 * (lo / 8) + lo % 8, by omega⟩ from Fin.ext (by dsimp only; omega),
                    show (⟨hi, hHiLt⟩ : Fin 32) = ⟨8 * (lo / 8) + lo % 8 + 4, by omega⟩ from Fin.ext (by dsimp only; omega)]
                exact kdec_hwStage5_lo (kdecInvStageVec32 inVecs 2) ⟨lo / 8, by omega⟩ ⟨lo % 8, by omega⟩
              · simp only [KdecInvExpr.eval, hSum, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                rw [show (⟨lo, show lo < 32 by omega⟩ : Fin 32) = ⟨16 * (lo / 16) + lo % 16, by omega⟩ from Fin.ext (by dsimp only; omega),
                    show (⟨hi, hHiLt⟩ : Fin 32) = ⟨16 * (lo / 16) + lo % 16 + 8, by omega⟩ from Fin.ext (by dsimp only; omega)]
                exact kdec_hwStage6_lo (kdecInvStageVec32 inVecs 3) ⟨lo / 16, by omega⟩ ⟨lo % 16, by omega⟩
              · simp only [KdecInvExpr.eval, hSum, kdecInvStageVec_eq _ _ (show lo < 32 by omega), kdecInvStageVec_eq _ _ hHiLt]
                rw [show (⟨hi, hHiLt⟩ : Fin 32) = ⟨lo + 16, by omega⟩ from Fin.ext (by dsimp only; omega)]
                exact kdec_hwStage7_lo (kdecInvStageVec32 inVecs 4) ⟨lo, by omega⟩
        · simp only [beq_eq_false_iff_ne.mpr hSs, Bool.false_eq_true, ↓reduceIte]; rfl
      · rename_i idx
        by_cases hIdx : idx < 32
        · simp only [hIdx, ↓reduceIte]; rw [hBar]; simp only [KdecInvExpr.eval, kdecInvStageVec_eq _ _ hIdx]
          exact kdec_hwStage8_get _ ⟨idx, hIdx⟩
        · simp only [hIdx, ↓reduceIte]; rfl
      · rfl
    · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl

private inductive KdecInvVal where
  | abOff (off : Nat)
  | ctPtr
  | sk384
  | u32 (v : BitVec 32)
  | u64 (v : BitVec 64)
  | vec (e : KdecInvExpr)
  deriving DecidableEq

private def KdecInvVal.eval (ab0 ctPtr skPtr : BitVec 64)
    (inVecs : Fin 32 → BitVec 128) (ro2150 : BitVec 128) : KdecInvVal → Val
  | .abOff off => .int .w64 (ab0 + BitVec.ofNat 64 off)
  | .ctPtr => .int .w64 ctPtr
  | .sk384 => .int .w64 (skPtr + 384#64)
  | .u32 v => .int .w32 v
  | .u64 v => .int .w64 v
  | .vec e => .v128 (e.eval inVecs ro2150)

private structure KdecInvMem where
  hdr144 : Option KdecInvExpr
  spill : List (Nat × KdecInvExpr)
  acc : List (Nat × KdecInvExpr)
  deriving DecidableEq

private def kdecInvSlotOk (inVecs : Fin 32 → BitVec 128) (ro2150 : BitVec 128)
    (bs : List (BitVec 8)) (k : Nat) (e : KdecInvExpr) : Prop :=
  16 * k + 16 ≤ bs.length ∧ (bs.drop (16 * k)).take 16 = Arm64.leBytes128 (e.eval inVecs ro2150)

private def KdecInvMem.Matches (inVecs : Fin 32 → BitVec 128) (ro2150 : BitVec 128)
    (ab0 : BitVec 64) (im : KdecInvMem) (m : BufMem) : Prop :=
  ∃ bsHdr bsSpill bsAcc,
    m = [BufCell.init (ab0 + 144#64) .full bsHdr,
         BufCell.init (ab0 + 2352#64) .full bsSpill,
         BufCell.init (ab0 + 28496#64) .full bsAcc] ∧
    bsHdr.length = 16 ∧ bsSpill.length = 208 ∧ bsAcc.length = 512 ∧
    (∀ e, im.hdr144 = some e → bsHdr = Arm64.leBytes128 (e.eval inVecs ro2150)) ∧
    (∀ k e, lookupNat im.spill k = some e → kdecInvSlotOk inVecs ro2150 bsSpill k e) ∧
    (∀ k e, lookupNat im.acc k = some e → kdecInvSlotOk inVecs ro2150 bsAcc k e)

private def kdecConst128To16 (c : BitVec 128) : Option (BitVec 16) :=
  if c == 1048859969757069804220670949892686026#128 then some 202#16
  else if c == 323002139300386343124531078118684750591#128 then some 62207#16
  else if c == 339223122199005581086834919937817182003#128 then some 65331#16
  else if c == 339399662985994394816258201186809020245#128 then some 65365#16
  else if c == 339612550405598552548798040340005060478#128 then some 65406#16
  else if c == 5316993114016037027336470557871834112#128 then some 1024#16
  else if c == 945012447998944081030505509309251766#128 then some 182#16
  else none

private theorem kdecConst128To16_sound {c : BitVec 128} {c16 : BitVec 16}
    (h : kdecConst128To16 c = some c16) :
    HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 c16 = c := by
  unfold kdecConst128To16 at h
  repeat (split at h; · (rename_i hEq; injection h with hC; subst hC; rw [beq_iff_eq.mp hEq]; exact kdec_dup8x16_eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl))
  cases h

private def kdecInvStepOp (op : Op) (senv : List KdecInvVal) (im : KdecInvMem) : Option (List KdecInvVal × KdecInvMem) :=
  match op with
  | .pure (.allocaAddr 0 (.ofNat off)) [] => some (.abOff off :: senv, im)
  | .pure (.const .w32 v) [] => some (.u32 v :: senv, im)
  | .pure (.const .w64 v) [] => some (.u64 v :: senv, im)
  | .pure (.const128 c) [] => match kdecConst128To16 c with | some c16 => some (.vec (.dup16 c16) :: senv, im) | none => none
  | .pure (.zext .w32 .w64) [a] => match senv.getD a (.u64 0#64) with | .u32 v => some (.u64 (v.zeroExtend 64) :: senv, im) | _ => none
  | .pure (.bin .add .w64) [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .abOff off, .u64 k => some (.abOff (off + k.toNat) :: senv, im) | _, _ => none
  | .load .w128 a => match senv.getD a (.u64 0#64) with
    | .abOff off =>
      if 2352 ≤ off && off < 2560 && (off - 2352) % 16 == 0 then match lookupNat im.spill ((off - 2352) / 16) with | some e => some (.vec e :: senv, im) | none => none
      else if 28496 ≤ off && off < 29008 && (off - 28496) % 16 == 0 then match lookupNat im.acc ((off - 28496) / 16) with | some e => some (.vec e :: senv, im) | none => none
      else none
    | _ => none
  | .store .w128 a v => match senv.getD a (.u64 0#64), senv.getD v (.u64 0#64) with
    | .abOff off, .vec e =>
      if off == 144 then some (senv, { im with hdr144 := some e })
      else if 2352 ≤ off && off < 2560 && (off - 2352) % 16 == 0 then some (senv, { im with spill := kdecUpdateNat im.spill ((off - 2352) / 16) e })
      else if 28496 ≤ off && off < 29008 && (off - 28496) % 16 == 0 then some (senv, { im with acc := kdecUpdateNat im.acc ((off - 28496) / 16) e })
      else none
    | _, _ => none
  | .isaRaw id args => match id, args with
    | 5153, [a] => match senv.getD a (.u64 0#64) with | .u64 x => some (.vec (.dup16 (x.truncate 16)) :: senv, im) | _ => none
    | 816, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => some (.vec (kdecMkInvAdd ea eb) :: senv, im) | _, _ => none
    | 944, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => some (.vec (kdecMkInvSub ea eb) :: senv, im) | _, _ => none
    | 819, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => some (.vec (.mul ea eb) :: senv, im) | _, _ => none
    | 822, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => some (.vec (.sqdmulh ea eb) :: senv, im) | _, _ => none
    | 818, [acc, a, b] => match senv.getD acc (.u64 0#64), senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec eAcc, .vec ea, .vec eb => some (.vec (kdecMkInvMla eAcc ea eb) :: senv, im) | _, _, _ => none
    | 835, [a, b] => match senv.getD a (.u64 0#64), senv.getD b (.u64 0#64) with | .vec ea, .vec eb => if ea == eb then some (.vec ea :: senv, im) else none | _, _ => none
    | 25568, [a] => match senv.getD a (.u64 0#64) with | .vec ea => some (.vec (.sshr1 ea) :: senv, im) | _ => none
    | 25248, [a] => match senv.getD a (.u64 0#64) with | .vec ea => some (.vec (.sshr11 ea) :: senv, im) | _ => none
    | _, _ => none
  | _ => none

private def kdecInvStepOps : List Op → List KdecInvVal → KdecInvMem → Option (List KdecInvVal × KdecInvMem)
  | [], senv, im => some (senv, im)
  | op :: rest, senv, im =>
    match kdecInvStepOp op senv im with
    | none => none
    | some (senv', im') => kdecInvStepOps rest senv' im'

private def kdecInvRunChain : Nat → BlockId → List KdecInvVal → KdecInvMem →
    Option (BlockId × List KdecInvVal × KdecInvMem)
  | 0, b, sargs, im => some (b, sargs, im)
  | n + 1, b, sargs, im =>
    match kdecFn.blocks[b]? with
    | none => none
    | some blk =>
      match blk.term with
      | .br nb argVars =>
        match kdecInvStepOps blk.ops sargs.reverse im with
        | none => none
        | some (senv', im') =>
          kdecInvRunChain n nb (argVars.map fun v => senv'.getD v (.u64 0#64)) im'
      | _ => none

private theorem kdec_envGet_map_invVal (ab0 ctPtr skPtr : BitVec 64)
    (inVecs : Fin 32 → BitVec 128) (ro2150 : BitVec 128)
    (senv : List KdecInvVal) (v : VarId) :
    envGet (senv.map (KdecInvVal.eval ab0 ctPtr skPtr inVecs ro2150)) v =
      (senv.getD v (.u64 0#64)).eval ab0 ctPtr skPtr inVecs ro2150 := by
  simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases senv[v]? <;> rfl

private theorem kdec_invSlots_update {n : Nat} {inVecs : Fin 32 → BitVec 128} {ro2150 : BitVec 128}
    {slots : List (Nat × KdecInvExpr)} {bs : List (BitVec 8)} {kIdx : Nat} {e : KdecInvExpr}
    (hLen : bs.length = 16 * n) (hK : kIdx < n)
    (hSlots : ∀ k e', lookupNat slots k = some e' → kdecInvSlotOk inVecs ro2150 bs k e') :
    let bs' := updateBytes bs (16 * kIdx) (Val.encodeLE .w128 (.v128 (e.eval inVecs ro2150)))
    bs'.length = 16 * n ∧
    ∀ k' e', lookupNat (kdecUpdateNat slots kIdx e) k' = some e' → kdecInvSlotOk inVecs ro2150 bs' k' e' := by
  intro bs'
  have hPL : (Val.encodeLE .w128 (.v128 (e.eval inVecs ro2150))).length = 16 := AtomSep.Pure.leBytes128_length _
  have hBs'Len : bs'.length = 16 * n := (MlKemV5SymEngine.updateBytes_length (by omega)).trans hLen
  refine ⟨hBs'Len, fun k' e' hLk' => ?_⟩
  rw [kdec_lookupNat_updateNat] at hLk'
  by_cases hEqK : kIdx = k'
  · subst hEqK; simp only [↓reduceIte, Option.some.injEq] at hLk'; subst hLk'
    have hEq := MlKemV5SymEngine.updateBytes_slice_eq (bs := bs)
      (patch := Val.encodeLE .w128 (.v128 (e.eval inVecs ro2150))) (off := 16 * kIdx) (by omega)
    rw [hPL] at hEq; exact ⟨by omega, hEq⟩
  · simp only [hEqK, ↓reduceIte] at hLk'; have ⟨hIn', hSl'⟩ := hSlots k' e' hLk'
    exact ⟨by omega, by
      dsimp only [bs']
      rw [MlKemV5SymEngine.updateBytes_slice_disjoint (off := 16 * kIdx) (off' := 16 * k') (len' := 16) (by simp [hPL]; omega) (by simp [hPL]; omega)]
      exact hSl'⟩

private theorem kdec_bufFuncMReaches_invStepOps
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ctPtr skPtr : BitVec 64} {inVecs : Fin 32 → BitVec 128} {ro2150 : BitVec 128}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List KdecInvVal} {im im' : KdecInvMem} {rs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hStep : kdecInvStepOps ops senv im = some (senv', im'))
    (hMatch : im.Matches inVecs ro2150 (ab 0) m)
    (hCont : ∀ m', im'.Matches inVecs ro2150 (ab 0) m' →
      BufFuncMReaches m'
        (evalPromotedOps symAddr ab tls rest (senv'.map (KdecInvVal.eval (ab 0) ctPtr skPtr inVecs ro2150)) rs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
        (senv.map (KdecInvVal.eval (ab 0) ctPtr skPtr inVecs ro2150)) rs k)
      Q arm64BufRawSem := by
  let ev := KdecInvVal.eval (ab 0) ctPtr skPtr inVecs ro2150
  induction ops generalizing senv im m with
  | nil => cases hStep; exact hCont m hMatch
  | cons op tail ih =>
    simp only [kdecInvStepOps] at hStep
    cases hOp : kdecInvStepOp op senv im with
    | none => rw [hOp] at hStep; cases hStep
    | some pair =>
      rcases pair with ⟨senv1, im1⟩; rw [hOp] at hStep
      have hNext := fun m1 (hM1 : im1.Matches inVecs ro2150 (ab 0) m1) => ih hStep hM1
      simp only [List.map_cons, List.cons_append]
      cases op with
      | pure p argVars =>
        simp only [evalPromotedOps]
        cases p with
        | allocaAddr slot off =>
          cases slot <;> cases off <;> cases argVars <;> try (simp [kdecInvStepOp] at hOp; done)
          dsimp only [kdecInvStepOp] at hOp; cases hOp
          simpa only [evalCorePureOp, List.map_cons, ev, KdecInvVal.eval, Int.ofNat_eq_natCast, BitVec.ofInt_natCast] using hNext m hMatch
        | const w v =>
          cases w <;> cases argVars <;> try (simp [kdecInvStepOp] at hOp; done)
          · dsimp only [kdecInvStepOp] at hOp; cases hOp
            simpa only [evalCorePureOp, envGetList, List.map_nil, List.map_cons, KdecInvVal.eval] using hNext m hMatch
          · dsimp only [kdecInvStepOp] at hOp; cases hOp
            simpa only [evalCorePureOp, envGetList, List.map_nil, List.map_cons, KdecInvVal.eval] using hNext m hMatch
        | const128 c =>
          cases argVars <;> try (simp [kdecInvStepOp] at hOp; done)
          simp only [kdecInvStepOp] at hOp
          cases hC : kdecConst128To16 c with
          | none => rw [hC] at hOp; cases hOp
          | some c16 =>
            rw [hC] at hOp; cases hOp
            simpa only [evalCorePureOp, List.map_cons, ev, KdecInvVal.eval, KdecInvExpr.eval, kdecConst128To16_sound hC] using hNext m hMatch
        | zext w1 w2 =>
          cases w1 <;> cases w2 <;> rcases argVars with _ | ⟨a, _ | _⟩ <;> try (simp [kdecInvStepOp] at hOp; done)
          simp only [kdecInvStepOp] at hOp
          cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> cases hOp
          rename_i u
          rw [show evalCorePureOp symAddr ab tls (.zext .w32 .w64) (envGetList (senv.map ev) [a]) :: senv.map ev =
              (KdecInvVal.u64 (BitVec.zeroExtend 64 u) :: senv).map ev by
            dsimp only [ev]; rw [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA]; rfl]
          exact hNext m hMatch
        | bin bop w =>
          cases bop <;> cases w <;> rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecInvStepOp] at hOp; done)
          simp only [kdecInvStepOp] at hOp
          cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> try cases hOp
          cases hB : senv.getD b (.u64 0#64) <;> rw [hB] at hOp <;> cases hOp
          rename_i off k
          have hE : evalCorePureOp symAddr ab tls (.bin .add .w64) (envGetList (senv.map ev) [a, b]) :: senv.map ev =
              (KdecInvVal.abOff (off + k.toNat) :: senv).map ev := by
            dsimp only [ev]; rw [envGetList, List.map_cons, List.map_cons, List.map_nil, kdec_envGet_map_invVal, kdec_envGet_map_invVal, hA, hB]
            simp only [evalCorePureOp, evalBinOp, argAt, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, dite_true, KdecInvVal.eval, List.map_cons]
            rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          rw [hE]; exact hNext m hMatch
        | _ => simp [kdecInvStepOp] at hOp
      | load w aVar =>
        cases w <;> try (simp [kdecInvStepOp] at hOp; done)
        simp only [kdecInvStepOp] at hOp
        cases hA : senv.getD aVar (.u64 0#64) <;> rw [hA] at hOp <;> try cases hOp
        rename_i off; obtain ⟨bsHdr, bsSpill, bsAcc, hM, hLH, hLS, hLA, hHdr, hSp, hAc⟩ := hMatch; subst hM
        simp only [evalPromotedOps]; dsimp only at hOp
        have hAddrEq : (envGet (senv.map ev) aVar).as64 = ab 0 + BitVec.ofNat 64 off := by
          dsimp only [ev]; rw [kdec_envGet_map_invVal, hA]; rfl
        split at hOp
        · rename_i hSpCond; have ⟨⟨hLo, hHi⟩, hMod⟩ : (2352 ≤ off ∧ off < 2560) ∧ (off - 2352) % 16 = 0 := by simpa [Bool.and_eq_true] using hSpCond
          cases hLk : lookupNat im.spill ((off - 2352) / 16) with
          | none => rw [hLk] at hOp; cases hOp
          | some e =>
            rw [hLk] at hOp; cases hOp; have ⟨hIn, hSl⟩ := hSp _ _ hLk
            have hOffEq : ab 0 + BitVec.ofNat 64 off = (ab 0 + 2352#64) + BitVec.ofNat 64 (16 * ((off - 2352) / 16)) := by
              rw [BitVec.add_assoc, show (2352#64 : BitVec 64) = BitVec.ofNat 64 2352 from rfl, ← BitVec.ofNat_add, show 2352 + 16 * ((off - 2352) / 16) = off by omega]
            refine BufFuncMReaches.load_at (idx := 1) (v := .v128 (e.eval inVecs ro2150)) rfl
              (by rw [hAddrEq, hOffEq]; exact kdec_bufCell_read128_off (by omega) (by omega) hSl)
              (hNext _ ⟨bsHdr, bsSpill, bsAcc, rfl, hLH, hLS, hLA, hHdr, hSp, hAc⟩)
        · split at hOp <;> [skip; cases hOp]
          rename_i _ hAcCond; have ⟨⟨hLo, hHi⟩, hMod⟩ : (28496 ≤ off ∧ off < 29008) ∧ (off - 28496) % 16 = 0 := by simpa [Bool.and_eq_true] using hAcCond
          cases hLk : lookupNat im.acc ((off - 28496) / 16) with
          | none => rw [hLk] at hOp; cases hOp
          | some e =>
            rw [hLk] at hOp; cases hOp; have ⟨hIn, hSl⟩ := hAc _ _ hLk
            have hOffEq : ab 0 + BitVec.ofNat 64 off = (ab 0 + 28496#64) + BitVec.ofNat 64 (16 * ((off - 28496) / 16)) := by
              rw [BitVec.add_assoc, show (28496#64 : BitVec 64) = BitVec.ofNat 64 28496 from rfl, ← BitVec.ofNat_add, show 28496 + 16 * ((off - 28496) / 16) = off by omega]
            refine BufFuncMReaches.load_at (idx := 2) (v := .v128 (e.eval inVecs ro2150)) rfl
              (by rw [hAddrEq, hOffEq]; exact kdec_bufCell_read128_off (by omega) (by omega) hSl)
              (hNext _ ⟨bsHdr, bsSpill, bsAcc, rfl, hLH, hLS, hLA, hHdr, hSp, hAc⟩)
      | store w aVar vVar =>
        cases w <;> try (simp [kdecInvStepOp] at hOp; done)
        simp only [kdecInvStepOp] at hOp
        cases hA : senv.getD aVar (.u64 0#64) <;> rw [hA] at hOp <;> try cases hOp
        cases hV : senv.getD vVar (.u64 0#64) <;> rw [hV] at hOp <;> try cases hOp
        rename_i off e; obtain ⟨bsHdr, bsSpill, bsAcc, hM, hLH, hLS, hLA, hHdr, hSp, hAc⟩ := hMatch; subst hM
        simp only [evalPromotedOps]; dsimp only at hOp
        have hAddrEq : (envGet (senv.map ev) aVar).as64 = ab 0 + BitVec.ofNat 64 off := by
          dsimp only [ev]; rw [kdec_envGet_map_invVal, hA]; rfl
        have hValEq : envGet (senv.map ev) vVar = .v128 (e.eval inVecs ro2150) := by
          dsimp only [ev]; rw [kdec_envGet_map_invVal, hV]; rfl
        split at hOp
        · rename_i hOff144; have hO : off = 144 := by simpa using hOff144
          subst hO; cases hOp
          set bsHdr' := updateBytes bsHdr 0 (Val.encodeLE .w128 (.v128 (e.eval inVecs ro2150)))
          refine BufFuncMReaches.store_at (idx := 0) (cs' := [.init (ab 0 + 144#64) .full bsHdr']) rfl
            (by rw [hAddrEq, hValEq, BufCell.write_init_zero _ _ .w128 _ (by omega) (by simp [MemW.bytes]; omega)])
            (hNext _ ⟨bsHdr', bsSpill, bsAcc, rfl,
              (MlKemV5SymEngine.updateBytes_length (by simp [Val.encodeLE, AtomSep.Pure.leBytes128_length, hLH])).trans hLH,
              hLS, hLA, fun e' hE' => by injection hE' with hEq; subst hEq; simp [bsHdr', updateBytes, Val.encodeLE, AtomSep.Pure.leBytes128_length, hLH],
              hSp, hAc⟩)
        · split at hOp
          · rename_i _ hSpCond; have ⟨⟨hLo, hHi⟩, hMod⟩ : (2352 ≤ off ∧ off < 2560) ∧ (off - 2352) % 16 = 0 := by simpa [Bool.and_eq_true] using hSpCond
            cases hOp; set kIdx := (off - 2352) / 16
            have hOffEq : ab 0 + BitVec.ofNat 64 off = (ab 0 + 2352#64) + BitVec.ofNat 64 (16 * kIdx) := by
              rw [BitVec.add_assoc, show (2352#64 : BitVec 64) = BitVec.ofNat 64 2352 from rfl, ← BitVec.ofNat_add, show 2352 + 16 * kIdx = off by omega]
            have ⟨hLS', hSp'⟩ := kdec_invSlots_update (n := 13) hLS (kIdx := kIdx) (e := e) (by omega) hSp
            refine BufFuncMReaches.store_at (idx := 1) rfl
              (by rw [hAddrEq, hValEq, hOffEq, BufCell.write_init_at _ _ _ .w128 _ (by omega) (by simp [MemW.bytes]; omega)])
              (hNext _ ⟨bsHdr, _, bsAcc, rfl, hLH, hLS', hLA, hHdr, hSp', hAc⟩)
          · split at hOp <;> [skip; cases hOp]
            rename_i _ _ hAcCond; have ⟨⟨hLo, hHi⟩, hMod⟩ : (28496 ≤ off ∧ off < 29008) ∧ (off - 28496) % 16 = 0 := by simpa [Bool.and_eq_true] using hAcCond
            cases hOp; set kIdx := (off - 28496) / 16
            have hOffEq : ab 0 + BitVec.ofNat 64 off = (ab 0 + 28496#64) + BitVec.ofNat 64 (16 * kIdx) := by
              rw [BitVec.add_assoc, show (28496#64 : BitVec 64) = BitVec.ofNat 64 28496 from rfl, ← BitVec.ofNat_add, show 28496 + 16 * kIdx = off by omega]
            have ⟨hLA', hAc'⟩ := kdec_invSlots_update (n := 32) hLA (kIdx := kIdx) (e := e) (by omega) hAc
            refine BufFuncMReaches.store_at (idx := 2) rfl
              (by rw [hAddrEq, hValEq, hOffEq, BufCell.write_init_at _ _ _ .w128 _ (by omega) (by simp [MemW.bytes]; omega)])
              (hNext _ ⟨bsHdr, bsSpill, _, rfl, hLH, hLS, hLA', hHdr, hSp, hAc'⟩)
      | isaRaw rawId argVars =>
        simp only [kdecInvStepOp] at hOp; split at hOp <;> try cases hOp
        · rename_i a; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA, KdecInvVal.eval, evalMlKemRaw, KdecInvExpr.eval]) (hNext m hMatch)
        · rename_i a b; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> (try cases hOp); cases hB : senv.getD b (.u64 0#64) <;> rw [hB] at hOp <;> cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA, hB, KdecInvVal.eval, evalMlKemRaw, kdecMkInvAdd_eval]) (hNext m hMatch)
        · rename_i a b; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> (try cases hOp); cases hB : senv.getD b (.u64 0#64) <;> rw [hB] at hOp <;> cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA, hB, KdecInvVal.eval, evalMlKemRaw, kdecMkInvSub_eval]) (hNext m hMatch)
        · rename_i a b; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> (try cases hOp); cases hB : senv.getD b (.u64 0#64) <;> rw [hB] at hOp <;> cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA, hB, KdecInvVal.eval, evalMlKemRaw, KdecInvExpr.eval]) (hNext m hMatch)
        · rename_i a b; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> (try cases hOp); cases hB : senv.getD b (.u64 0#64) <;> rw [hB] at hOp <;> cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA, hB, KdecInvVal.eval, evalMlKemRaw, KdecInvExpr.eval]) (hNext m hMatch)
        · rename_i acc a b; cases hAcc : senv.getD acc (.u64 0#64) <;> rw [hAcc] at hOp <;> (try cases hOp); cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> (try cases hOp); cases hB : senv.getD b (.u64 0#64) <;> rw [hB] at hOp <;> cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hAcc, hA, hB, KdecInvVal.eval, evalMlKemRaw, kdecMkInvMla_eval]) (hNext m hMatch)
        · rename_i a b; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> (try cases hOp); cases hB : senv.getD b (.u64 0#64) <;> rw [hB] at hOp <;> (try cases hOp)
          dsimp only at hOp; split at hOp <;> [skip; cases hOp]; rename_i hEq; cases beq_iff_eq.mp hEq; cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA, hB, KdecInvVal.eval, evalMlKemRaw, BitVec.or_self]) (hNext m hMatch)
        · rename_i a; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA, KdecInvVal.eval, evalMlKemRaw, KdecInvExpr.eval]) (hNext m hMatch)
        · rename_i a; cases hA : senv.getD a (.u64 0#64) <;> rw [hA] at hOp <;> cases hOp
          exact kdec_raw_step_cons (by simp only [envGetList, List.map_cons, List.map_nil, kdec_envGet_map_invVal, hA, KdecInvVal.eval, evalMlKemRaw, KdecInvExpr.eval]) (hNext m hMatch)
      | _ => simp [kdecInvStepOp] at hOp

private theorem kdec_bufReaches_invRunChain
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {ctPtr skPtr : BitVec 64} {inVecs : Fin 32 → BitVec 128} {ro2150 : BitVec 128}
    {n : Nat} {b bEnd : BlockId} {sargs sargsEnd : List KdecInvVal} {im imEnd : KdecInvMem} {m : BufMem}
    (hRun : kdecInvRunChain n b sargs im = some (bEnd, sargsEnd, imEnd))
    (hMatch : im.Matches inVecs ro2150 (ab 0) m)
    (hCont : ∀ m', imEnd.Matches inVecs ro2150 (ab 0) m' →
      BufReaches (promoteFn kdecFn Mem2RegPlan.empty) symAddr ab tls Stop bEnd
        (sargsEnd.map (KdecInvVal.eval (ab 0) ctPtr skPtr inVecs ro2150)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn kdecFn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (KdecInvVal.eval (ab 0) ctPtr skPtr inVecs ro2150)) [] m arm64BufRawSem := by
  let ev := KdecInvVal.eval (ab 0) ctPtr skPtr inVecs ro2150
  induction n generalizing b sargs im m with
  | zero => cases hRun; exact hCont m hMatch
  | succ k ih =>
    simp only [kdecInvRunChain] at hRun
    cases hBlk : kdecFn.blocks[b]? with
    | none => rw [hBlk] at hRun; cases hRun
    | some blk =>
      rw [hBlk] at hRun; dsimp only at hRun
      cases hTerm : blk.term with
      | br nb argVars =>
        rw [hTerm] at hRun; dsimp only at hRun
        cases hStep : kdecInvStepOps blk.ops sargs.reverse im with
        | none => rw [hStep] at hRun; cases hRun
        | some pair =>
          rcases pair with ⟨senv1, im1⟩; rw [hStep] at hRun; dsimp only at hRun
          refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
          rw [← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] by simp]
          refine kdec_bufFuncMReaches_invStepOps hStep hMatch fun m1 hM1 => ?_
          simp only [evalPromotedOps, hTerm, evalPromotedTerm]
          refine BufFuncMReaches.ret ?_
          rw [show envGetList (senv1.map ev) argVars = (argVars.map fun v => senv1.getD v (.u64 0#64)).map ev by
            simp only [envGetList, List.map_map]; exact List.map_congr_left fun v _ => kdec_envGet_map_invVal ..]
          exact ih hRun hM1
      | _ => rw [hTerm] at hRun; cases hRun

private def kdecInvB49Args : List KdecInvVal :=
  [.abOff 28760, .ctPtr, .abOff 28496, .abOff 34864, .sk384, .vec .ro2150]

private def kdecInvInitMem : KdecInvMem :=
  { hdr144 := none, spill := [], acc := (List.range 32).map fun i => (i, .st 0 i) }

private def kdecInv49to73CheckCore
    (runRes : Option (BlockId × List KdecInvVal × KdecInvMem))
    (stepFn : List KdecInvVal → KdecInvMem → Option (List KdecInvVal × KdecInvMem)) :
    Option (List KdecInvVal × KdecInvMem) := do
  let (73, sargs73, im73) ← runRes | none
  let (senv73, imPre) ← stepFn sargs73 im73
  if imPre.hdr144 == some .ro2150 &&
     ((List.range 32).all fun i => lookupNat imPre.acc i == some (.st 6 i)) &&
     ([52, 51, 50].map fun v => senv73.getD v (.u64 0#64)) == [.abOff 14560, .abOff 28496, .u64 512#64] &&
     lookupNat imPre.spill 6 == some (.dup16 20159#16) &&
     lookupNat imPre.spill 11 == some (.dup16 3329#16) &&
     ([49, 48, 47, 46, 45, 41].map fun v => senv73.getD v (.u64 0#64)) ==
       [.abOff 14560, .abOff 28760, .ctPtr, .abOff 28496, .abOff 34864, .sk384] then
    some (senv73, imPre)
  else none

private theorem kdecInv49to73CheckCore_elim
    {runRes : Option (BlockId × List KdecInvVal × KdecInvMem)}
    {stepFn : List KdecInvVal → KdecInvMem → Option (List KdecInvVal × KdecInvMem)}
    (hCheck : (kdecInv49to73CheckCore runRes stepFn).isSome = true) :
    ∃ sargs73 im73 senv73 imPre,
      runRes = some (73, sargs73, im73) ∧
      stepFn sargs73 im73 = some (senv73, imPre) ∧
      imPre.hdr144 = some .ro2150 ∧
      (∀ i ∈ List.range 32, lookupNat imPre.acc i = some (.st 6 i)) ∧
      ([52, 51, 50].map fun v => senv73.getD v (.u64 0#64)) = [.abOff 14560, .abOff 28496, .u64 512#64] ∧
      lookupNat imPre.spill 6 = some (.dup16 20159#16) ∧
      lookupNat imPre.spill 11 = some (.dup16 3329#16) ∧
      ([49, 48, 47, 46, 45, 41].map fun v => senv73.getD v (.u64 0#64)) =
        [.abOff 14560, .abOff 28760, .ctPtr, .abOff 28496, .abOff 34864, .sk384] := by
  unfold kdecInv49to73CheckCore at hCheck
  cases hRun : runRes with
  | none => rw [hRun] at hCheck; cases hCheck
  | some triple =>
    rcases triple with ⟨bEnd, sargs73, im73⟩; rw [hRun] at hCheck; dsimp only [bind, Option.bind] at hCheck
    split at hCheck <;> [skip; cases hCheck]
    rename_i sargs73' im73' hEq; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
    cases hPre : stepFn sargs73 im73 with
    | none => rw [hPre] at hCheck; cases hCheck
    | some prePair =>
      rcases prePair with ⟨senv73, imPre⟩; rw [hPre] at hCheck; dsimp only at hCheck
      split at hCheck <;> [skip; cases hCheck]; rename_i hCond
      have ⟨⟨⟨⟨⟨hHdr144, hAccAll⟩, hCallArgs⟩, hSp6⟩, hSp11⟩, hKeep⟩ :
          ((((imPre.hdr144 = some .ro2150 ∧ ∀ i ∈ List.range 32, lookupNat imPre.acc i = some (.st 6 i)) ∧
             ([52, 51, 50].map fun v => senv73.getD v (.u64 0#64)) = [.abOff 14560, .abOff 28496, .u64 512#64]) ∧
            lookupNat imPre.spill 6 = some (.dup16 20159#16)) ∧ lookupNat imPre.spill 11 = some (.dup16 3329#16)) ∧
          ([49, 48, 47, 46, 45, 41].map fun v => senv73.getD v (.u64 0#64)) =
            [.abOff 14560, .abOff 28760, .ctPtr, .abOff 28496, .abOff 34864, .sk384] := by
        simpa [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] using hCond
      exact ⟨sargs73, im73, senv73, imPre, rfl, hPre, hHdr144, hAccAll, hCallArgs, hSp6, hSp11, hKeep⟩

private structure KdecInvMemFE where
  hdr144 : Option KdecInvExpr
  spill : KdecArr16 (Option KdecInvExpr)
  acc : KdecArr32 (Option KdecInvExpr)

private def KdecInvMemFE.MatchesMem (imFE : KdecInvMemFE) (im : KdecInvMem) : Prop :=
  imFE.hdr144 = im.hdr144 ∧
  (∀ k, k < 13 → imFE.spill.get k none = lookupNat im.spill k) ∧
  (∀ k, k < 32 → imFE.acc.get k none = lookupNat im.acc k)

private def kdecInvStepOpFE (op : Op) (fe : KdecChunkEnv KdecInvVal) (im : KdecInvMemFE) :
    Option (KdecChunkEnv KdecInvVal × KdecInvMemFE) :=
  match op with
  | .pure (.allocaAddr 0 (.ofNat off)) [] => some (fe.push (.abOff off), im)
  | .pure (.const .w32 v) [] => some (fe.push (.u32 v), im)
  | .pure (.const .w64 v) [] => some (fe.push (.u64 v), im)
  | .pure (.const128 c) [] => match kdecConst128To16 c with | some c16 => some (fe.push (.vec (.dup16 c16)), im) | none => none
  | .pure (.zext .w32 .w64) [a] => match fe.getD a (.u64 0#64) with | .u32 v => some (fe.push (.u64 (v.zeroExtend 64)), im) | _ => none
  | .pure (.bin .add .w64) [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .abOff off, .u64 k => some (fe.push (.abOff (off + k.toNat)), im) | _, _ => none
  | .load .w128 a => match fe.getD a (.u64 0#64) with
    | .abOff off =>
      if 2352 ≤ off && off < 2560 && (off - 2352) % 16 == 0 then match im.spill.get ((off - 2352) / 16) none with | some e => some (fe.push (.vec e), im) | none => none
      else if 28496 ≤ off && off < 29008 && (off - 28496) % 16 == 0 then match im.acc.get ((off - 28496) / 16) none with | some e => some (fe.push (.vec e), im) | none => none
      else none
    | _ => none
  | .store .w128 a v => match fe.getD a (.u64 0#64), fe.getD v (.u64 0#64) with
    | .abOff off, .vec e =>
      if off == 144 then some (fe, { im with hdr144 := some e })
      else if 2352 ≤ off && off < 2560 && (off - 2352) % 16 == 0 then some (fe, { im with spill := im.spill.set ((off - 2352) / 16) (some e) })
      else if 28496 ≤ off && off < 29008 && (off - 28496) % 16 == 0 then some (fe, { im with acc := im.acc.set ((off - 28496) / 16) (some e) })
      else none
    | _, _ => none
  | .isaRaw id args => match id, args with
    | 5153, [a] => match fe.getD a (.u64 0#64) with | .u64 x => some (fe.push (.vec (.dup16 (x.truncate 16))), im) | _ => none
    | 816, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => some (fe.push (.vec (kdecMkInvAdd ea eb)), im) | _, _ => none
    | 944, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => some (fe.push (.vec (kdecMkInvSub ea eb)), im) | _, _ => none
    | 819, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => some (fe.push (.vec (.mul ea eb)), im) | _, _ => none
    | 822, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => some (fe.push (.vec (.sqdmulh ea eb)), im) | _, _ => none
    | 818, [acc, a, b] => match fe.getD acc (.u64 0#64), fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec eAcc, .vec ea, .vec eb => some (fe.push (.vec (kdecMkInvMla eAcc ea eb)), im) | _, _, _ => none
    | 835, [a, b] => match fe.getD a (.u64 0#64), fe.getD b (.u64 0#64) with | .vec ea, .vec eb => if ea == eb then some (fe.push (.vec ea), im) else none | _, _ => none
    | 25568, [a] => match fe.getD a (.u64 0#64) with | .vec ea => some (fe.push (.vec (.sshr1 ea)), im) | _ => none
    | 25248, [a] => match fe.getD a (.u64 0#64) with | .vec ea => some (fe.push (.vec (.sshr11 ea)), im) | _ => none
    | _, _ => none
  | _ => none

private def kdecInvStepOpsFE : List Op → KdecChunkEnv KdecInvVal → KdecInvMemFE → Option (KdecChunkEnv KdecInvVal × KdecInvMemFE)
  | [], fe, im => some (fe, im)
  | op :: rest, fe, im =>
    match kdecInvStepOpFE op fe im with
    | none => none
    | some (fe', im') => kdecInvStepOpsFE rest fe' im'

private def kdecInvRunChainFE : Nat → BlockId → List KdecInvVal → KdecInvMemFE →
    Option (BlockId × List KdecInvVal × KdecInvMemFE)
  | 0, b, sargs, im => some (b, sargs, im)
  | n + 1, b, sargs, im =>
    match kdecBlkTree.get? b with
    | none => none
    | some blk =>
      match blk.term with
      | .br nb argVars =>
        match kdecInvStepOpsFE blk.ops (KdecChunkEnv.empty.pushList sargs) im with
        | none => none
        | some (fe', im') =>
          kdecInvRunChainFE n nb (argVars.map fun v => fe'.getD v (.u64 0#64)) im'
      | _ => none

private theorem kdecInvStepOpFE_sound {op : Op} {fe fe' : KdecChunkEnv KdecInvVal}
    {imFE imFE' : KdecInvMemFE} {im : KdecInvMem}
    (hWf : fe.top.length = fe.topLen) (hM : imFE.MatchesMem im)
    (hStep : kdecInvStepOpFE op fe imFE = some (fe', imFE')) :
    ∃ im', fe'.top.length = fe'.topLen ∧ imFE'.MatchesMem im' ∧
      kdecInvStepOp op fe.toList im = some (fe'.toList, im') := by
  have hGet : ∀ v, fe.getD v (.u64 0#64) = fe.toList.getD v (.u64 0#64) :=
    fun v => KdecChunkEnv.getD_eq hWf v _
  obtain ⟨hHdr, hSp, hAc⟩ := hM
  cases op with
  | pure p argVars =>
    cases p with
    | allocaAddr slot off =>
      cases slot <;> cases off <;> cases argVars <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; rfl⟩
    | const w v =>
      cases w <;> cases argVars <;> try (simp [kdecInvStepOpFE] at hStep; done)
      all_goals
        simp only [kdecInvStepOpFE, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
        exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; rfl⟩
    | const128 c =>
      cases argVars <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE] at hStep
      cases hC : kdecConst128To16 c with
      | none => rw [hC] at hStep; cases hStep
      | some c16 =>
        rw [hC] at hStep; cases hStep
        exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecInvStepOp]; rw [hC]⟩
    | zext w1 w2 =>
      cases w1 <;> cases w2 <;> rcases argVars with _ | ⟨a, _ | _⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecInvStepOp]; rw [hA]⟩
    | bin bop w =>
      cases bop <;> cases w <;> rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecInvStepOp]; rw [hA, hB]⟩
    | _ => simp [kdecInvStepOpFE] at hStep
  | load w a =>
    cases w <;> try (simp [kdecInvStepOpFE] at hStep; done)
    simp only [kdecInvStepOpFE, hGet] at hStep
    cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> try cases hStep
    rename_i off; dsimp only at hStep
    split at hStep
    · rename_i hSpCond
      have hLt : (off - 2352) / 16 < 13 := by
        have ⟨⟨h1, h2⟩, _⟩ : (2352 ≤ off ∧ off < 2560) ∧ (off - 2352) % 16 = 0 := by simpa [Bool.and_eq_true] using hSpCond
        omega
      rw [hSp _ hLt] at hStep
      cases hLk : lookupNat im.spill ((off - 2352) / 16) with
      | none => rw [hLk] at hStep; cases hStep
      | some e =>
        rw [hLk] at hStep; cases hStep
        exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecInvStepOp]; rw [hA]; simp only [hSpCond, ↓reduceIte, hLk]⟩
    · rename_i hNotSp
      split at hStep <;> [skip; cases hStep]
      rename_i hAcCond
      have hLt : (off - 28496) / 16 < 32 := by
        have ⟨⟨h1, h2⟩, _⟩ : (28496 ≤ off ∧ off < 29008) ∧ (off - 28496) % 16 = 0 := by simpa [Bool.and_eq_true] using hAcCond
        omega
      rw [hAc _ hLt] at hStep
      cases hLk : lookupNat im.acc ((off - 28496) / 16) with
      | none => rw [hLk] at hStep; cases hStep
      | some e =>
        rw [hLk] at hStep; cases hStep
        exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; dsimp only [kdecInvStepOp]; rw [hA]; simp only [hNotSp, hAcCond, Bool.false_eq_true, ↓reduceIte, hLk]⟩
  | store w a v =>
    cases w <;> try (simp [kdecInvStepOpFE] at hStep; done)
    simp only [kdecInvStepOpFE, hGet] at hStep
    cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> try cases hStep
    cases hV : fe.toList.getD v (.u64 0#64) <;> rw [hV] at hStep <;> try cases hStep
    rename_i off e; dsimp only at hStep
    split at hStep
    · rename_i h144; injection hStep with hP; injection hP with h1' h2'; subst h1'; subst h2'
      exact ⟨{ im with hdr144 := some e }, hWf, ⟨rfl, hSp, hAc⟩, by dsimp only [kdecInvStepOp]; rw [hA, hV]; simp only [h144, ↓reduceIte]⟩
    · rename_i hN144
      split at hStep
      · rename_i hSpCond; injection hStep with hP; injection hP with h1' h2'; subst h1'; subst h2'
        have hLt : (off - 2352) / 16 < 16 := by
          have ⟨⟨h1, h2⟩, _⟩ : (2352 ≤ off ∧ off < 2560) ∧ (off - 2352) % 16 = 0 := by simpa [Bool.and_eq_true] using hSpCond
          omega
        refine ⟨{ im with spill := kdecUpdateNat im.spill ((off - 2352) / 16) e }, hWf,
          ⟨hHdr, fun k hk => ?_, hAc⟩, by dsimp only [kdecInvStepOp]; rw [hA, hV]; simp only [hN144, hSpCond, Bool.false_eq_true, ↓reduceIte]⟩
        rw [KdecArr16.get_set _ _ _ _ _ hLt, kdec_lookupNat_updateNat]
        by_cases hEq : (off - 2352) / 16 = k <;> simp [hEq, hSp k hk]
      · rename_i hNSp
        split at hStep <;> [skip; cases hStep]
        rename_i hAcCond; injection hStep with hP; injection hP with h1' h2'; subst h1'; subst h2'
        have hLt : (off - 28496) / 16 < 32 := by
          have ⟨⟨h1, h2⟩, _⟩ : (28496 ≤ off ∧ off < 29008) ∧ (off - 28496) % 16 = 0 := by simpa [Bool.and_eq_true] using hAcCond
          omega
        refine ⟨{ im with acc := kdecUpdateNat im.acc ((off - 28496) / 16) e }, hWf,
          ⟨hHdr, hSp, fun k hk => ?_⟩, by dsimp only [kdecInvStepOp]; rw [hA, hV]; simp only [hN144, hNSp, hAcCond, Bool.false_eq_true, ↓reduceIte]⟩
        rw [KdecArr32.get_set _ _ _ _ _ hLt, kdec_lookupNat_updateNat]
        by_cases hEq : (off - 28496) / 16 = k <;> simp [hEq, hAc k hk]
  | isaRaw id args =>
    by_cases h5153 : id = 5153
    · subst h5153
      rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hA]⟩
    by_cases h816 : id = 816
    · subst h816
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hA, hB]⟩
    by_cases h944 : id = 944
    · subst h944
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hA, hB]⟩
    by_cases h819 : id = 819
    · subst h819
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hA, hB]⟩
    by_cases h822 : id = 822
    · subst h822
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hA, hB]⟩
    by_cases h818 : id = 818
    · subst h818
      rcases args with _ | ⟨acc, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hAcc : fe.toList.getD acc (.u64 0#64) <;> rw [hAcc] at hStep <;> (try cases hStep)
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hAcc, hA, hB]⟩
    by_cases h835 : id = 835
    · subst h835
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> (try cases hStep)
      cases hB : fe.toList.getD b (.u64 0#64) <;> rw [hB] at hStep <;> (try cases hStep)
      dsimp only at hStep
      split at hStep <;> [skip; cases hStep]; rename_i hEq; injection hStep with hP; injection hP with h1' h2'; subst h1'; subst h2'
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hA, hB]; simp only [hEq, ↓reduceIte]⟩
    by_cases h25568 : id = 25568
    · subst h25568
      rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hA]⟩
    by_cases h25248 : id = 25248
    · subst h25248
      rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [kdecInvStepOpFE] at hStep; done)
      simp only [kdecInvStepOpFE, hGet] at hStep
      cases hA : fe.toList.getD a (.u64 0#64) <;> rw [hA] at hStep <;> cases hStep
      exact ⟨im, KdecChunkEnv.wf_push hWf _, ⟨hHdr, hSp, hAc⟩, by rw [KdecChunkEnv.toList_push]; simp only [kdecInvStepOp]; rw [hA]⟩
    simp only [kdecInvStepOpFE] at hStep
    split at hStep <;> simp_all
  | _ => simp [kdecInvStepOpFE] at hStep

private theorem kdecInvStepOpsFE_sound {ops : List Op} {fe fe' : KdecChunkEnv KdecInvVal}
    {imFE imFE' : KdecInvMemFE} {im : KdecInvMem}
    (hWf : fe.top.length = fe.topLen) (hM : imFE.MatchesMem im)
    (hStep : kdecInvStepOpsFE ops fe imFE = some (fe', imFE')) :
    ∃ im', fe'.top.length = fe'.topLen ∧ imFE'.MatchesMem im' ∧
      kdecInvStepOps ops fe.toList im = some (fe'.toList, im') := by
  induction ops generalizing fe imFE im with
  | nil => cases hStep; exact ⟨im, hWf, hM, rfl⟩
  | cons op rest ih =>
    simp only [kdecInvStepOpsFE] at hStep
    cases h1 : kdecInvStepOpFE op fe imFE with
    | none => rw [h1] at hStep; cases hStep
    | some p =>
      rcases p with ⟨fe1, imFE1⟩; rw [h1] at hStep
      obtain ⟨im1, hWf1, hM1, hOp1⟩ := kdecInvStepOpFE_sound hWf hM h1
      obtain ⟨im', hWf', hM', hRest⟩ := ih hWf1 hM1 hStep
      exact ⟨im', hWf', hM', by simp only [kdecInvStepOps, hOp1, hRest]⟩

private theorem kdecInvRunChainFE_sound {n : Nat} {b bEnd : BlockId}
    {sargs sargsEnd : List KdecInvVal} {imFE imFEEnd : KdecInvMemFE} {im : KdecInvMem}
    (hM : imFE.MatchesMem im)
    (hRun : kdecInvRunChainFE n b sargs imFE = some (bEnd, sargsEnd, imFEEnd)) :
    ∃ imEnd, imFEEnd.MatchesMem imEnd ∧
      kdecInvRunChain n b sargs im = some (bEnd, sargsEnd, imEnd) := by
  induction n generalizing b sargs imFE im with
  | zero => cases hRun; exact ⟨im, hM, rfl⟩
  | succ k ih =>
    simp only [kdecInvRunChainFE] at hRun
    cases hBlk : kdecBlkTree.get? b with
    | none => rw [hBlk] at hRun; cases hRun
    | some blk =>
      rw [hBlk] at hRun; dsimp only at hRun
      cases hTerm : blk.term with
      | br nb argVars =>
        rw [hTerm] at hRun; dsimp only at hRun
        cases hSt : kdecInvStepOpsFE blk.ops (KdecChunkEnv.empty.pushList sargs) imFE with
        | none => rw [hSt] at hRun; cases hRun
        | some p =>
          rcases p with ⟨fe1, imFE1⟩; rw [hSt] at hRun; dsimp only at hRun
          have hWf0 : (KdecChunkEnv.empty.pushList sargs).top.length = (KdecChunkEnv.empty.pushList sargs).topLen :=
            KdecChunkEnv.wf_pushList rfl sargs
          have hTo0 : (KdecChunkEnv.empty.pushList sargs).toList = sargs.reverse := by
            rw [KdecChunkEnv.toList_pushList]; exact List.append_nil _
          obtain ⟨im1, hWf1, hM1, hOps1⟩ := kdecInvStepOpsFE_sound hWf0 hM hSt
          rw [hTo0] at hOps1
          have hArgsEq : (argVars.map fun v => fe1.getD v (.u64 0#64)) = (argVars.map fun v => fe1.toList.getD v (.u64 0#64)) :=
            List.map_congr_left fun v _ => KdecChunkEnv.getD_eq hWf1 v _
          rw [hArgsEq] at hRun
          obtain ⟨imEnd, hMEnd, hRest⟩ := ih hM1 hRun
          refine ⟨imEnd, hMEnd, ?_⟩
          simp only [kdecInvRunChain, kdecBlk_eq_tree, hBlk, hTerm, hOps1, hRest]
      | _ => rw [hTerm] at hRun; cases hRun

private def kdecInvInitMemFE : KdecInvMemFE :=
  let none8 : KdecArr8 (Option KdecInvExpr) := ⟨none, none, none, none, none, none, none, none⟩
  { hdr144 := none,
    spill := ⟨none8, none8⟩,
    acc := {
      c0 := ⟨some (.st 0 0), some (.st 0 1), some (.st 0 2), some (.st 0 3),
             some (.st 0 4), some (.st 0 5), some (.st 0 6), some (.st 0 7)⟩,
      c1 := ⟨some (.st 0 8), some (.st 0 9), some (.st 0 10), some (.st 0 11),
             some (.st 0 12), some (.st 0 13), some (.st 0 14), some (.st 0 15)⟩,
      c2 := ⟨some (.st 0 16), some (.st 0 17), some (.st 0 18), some (.st 0 19),
             some (.st 0 20), some (.st 0 21), some (.st 0 22), some (.st 0 23)⟩,
      c3 := ⟨some (.st 0 24), some (.st 0 25), some (.st 0 26), some (.st 0 27),
             some (.st 0 28), some (.st 0 29), some (.st 0 30), some (.st 0 31)⟩ } }

private theorem kdecInvInitMemFE_match : kdecInvInitMemFE.MatchesMem kdecInvInitMem := by
  refine ⟨rfl, fun k hk => ?_, fun k hk => ?_⟩
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _ + 13 => omega
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
    | _ + 32 => omega

private def kdecInv49to73Check : Option (List KdecInvVal × KdecInvMem) :=
  kdecInv49to73CheckCore
    (kdecInvRunChain 24 49 kdecInvB49Args kdecInvInitMem)
    (fun sargs73 im73 => kdecInvStepOps ((kdecBlk 73).ops.take 35) sargs73.reverse im73)

private def kdecInv49to73CheckFE : Bool :=
  match kdecInvRunChainFE 24 49 kdecInvB49Args kdecInvInitMemFE with
  | some (73, sargs73, im73) =>
      match kdecInvStepOpsFE ((kdecBlk 73).ops.take 35) (KdecChunkEnv.empty.pushList sargs73) im73 with
      | some (fe73, imPre) =>
          imPre.hdr144 == some .ro2150 &&
          ((List.range 32).all fun i => imPre.acc.get i none == some (.st 6 i)) &&
          ([52, 51, 50].map fun v => fe73.getD v (.u64 0#64)) == [.abOff 14560, .abOff 28496, .u64 512#64] &&
          imPre.spill.get 6 none == some (.dup16 20159#16) &&
          imPre.spill.get 11 none == some (.dup16 3329#16) &&
          ([49, 48, 47, 46, 45, 41].map fun v => fe73.getD v (.u64 0#64)) ==
            [.abOff 14560, .abOff 28760, .ctPtr, .abOff 28496, .abOff 34864, .sk384]
      | none => false
  | _ => false

private theorem kdecInv49to73Check_of_FE (h : kdecInv49to73CheckFE = true) :
    kdecInv49to73Check.isSome = true := by
  unfold kdecInv49to73CheckFE at h
  cases h1 : kdecInvRunChainFE 24 49 kdecInvB49Args kdecInvInitMemFE with
  | none => rw [h1] at h; cases h
  | some t =>
    rcases t with ⟨bEnd, sargs73, imFE73⟩; rw [h1] at h
    split at h
    · rename_i sargs73' imFE73' hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      cases h2 : kdecInvStepOpsFE ((kdecBlk 73).ops.take 35) (KdecChunkEnv.empty.pushList sargs73) imFE73 with
      | none => rw [h2] at h; cases h
      | some p =>
        rcases p with ⟨fe73, imFEPre⟩; rw [h2] at h; dsimp only at h
        obtain ⟨im73, hM73, hRun⟩ := kdecInvRunChainFE_sound kdecInvInitMemFE_match h1
        have hWf0 : (KdecChunkEnv.empty.pushList sargs73).top.length = (KdecChunkEnv.empty.pushList sargs73).topLen :=
          KdecChunkEnv.wf_pushList rfl sargs73
        have hTo0 : (KdecChunkEnv.empty.pushList sargs73).toList = sargs73.reverse := by
          rw [KdecChunkEnv.toList_pushList]; exact List.append_nil _
        obtain ⟨imPre, hWf73, ⟨hHdr, hSp, hAc⟩, hOps73⟩ := kdecInvStepOpsFE_sound hWf0 hM73 h2
        rw [hTo0] at hOps73
        have hGet73 : ∀ vs : List VarId, (vs.map fun v => fe73.getD v (.u64 0#64)) = (vs.map fun v => fe73.toList.getD v (.u64 0#64)) :=
          fun vs => List.map_congr_left fun v _ => KdecChunkEnv.getD_eq hWf73 v _
        unfold kdecInv49to73Check kdecInv49to73CheckCore
        rw [hRun]; simp only [bind, Option.bind]; rw [hOps73]; simp only
        have hCondEq :
            (imPre.hdr144 == some .ro2150 &&
             ((List.range 32).all fun i => lookupNat imPre.acc i == some (.st 6 i)) &&
             ([52, 51, 50].map fun v => fe73.toList.getD v (.u64 0#64)) == [.abOff 14560, .abOff 28496, .u64 512#64] &&
             lookupNat imPre.spill 6 == some (.dup16 20159#16) &&
             lookupNat imPre.spill 11 == some (.dup16 3329#16) &&
             ([49, 48, 47, 46, 45, 41].map fun v => fe73.toList.getD v (.u64 0#64)) ==
               [.abOff 14560, .abOff 28760, .ctPtr, .abOff 28496, .abOff 34864, .sk384]) = true := by
          rw [← hHdr, ← hSp 6 (by omega), ← hSp 11 (by omega), ← hGet73 [52, 51, 50], ← hGet73 [49, 48, 47, 46, 45, 41]]
          have hAccEq : ((List.range 32).all fun i => lookupNat imPre.acc i == some (.st 6 i)) =
              ((List.range 32).all fun i => imFEPre.acc.get i none == some (.st 6 i)) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true]
            exact ⟨fun hf i hi => by rw [hAc i (List.mem_range.mp hi)]; exact hf i hi,
                   fun hf i hi => by rw [← hAc i (List.mem_range.mp hi)]; exact hf i hi⟩
          rw [hAccEq]; exact h
        rw [hCondEq]; rfl
    · cases h

set_option maxRecDepth 2048 in
private theorem kdec_inv49to73_ok : kdecInv49to73Check.isSome = true := kdecInv49to73Check_of_FE rfl

set_option maxRecDepth 1024 in
/-- Straight-line InvNTT stages 3..8 (`b49..b73`) plus `b73` `memcpy(scr0, accBuf, 512)`
    and post-call setup for `b74`. -/
private theorem kdec_step_b49_to_b74
    {skPtr ctPtr : BitVec 64} {dqCt : Dfrac} {dot16 : Poly16}
    {old144 spillIn scrIn : List (BitVec 8)} {F : SepProp}
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hDotSz : dot16.size = 256)
    (hOld144 : old144.length = 16) (hSpillIn : spillIn.length = 208) (hScrIn : scrIn.length = 512)
    (hCont : ∀ spillOut : List (BitVec 8), spillOut.length = 208 →
      (ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
       ptsTo (ab 0 + 2352#64) .full spillOut ∗
       ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16))) ∗
       ptsTo (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16))) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 74
        [ .int .w64 0#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 (skPtr + 384#64),
          .int .w64 (ab 0 + 26448#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16) ] []) :
    let s1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true dot16).1
    let s2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false s1).1
    (ptsTo (ab 0 + 144#64) .full old144 ∗
     ptsTo (ab 0 + 2352#64) .full spillIn ∗
     ptsTo (ab 0 + 14560#64) .full scrIn ∗
     ptsTo (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV s2)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 49
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
          .int .w64 (ab 0 + 34864#64), .int .w64 (skPtr + 384#64),
          .v128 (Arm64.word128OfBytesLE cst16_off2150Atom.bytes 0) ] [] := by
  intro s1 s2
  set ro2150 := Arm64.word128OfBytesLE cst16_off2150Atom.bytes 0
  have hBlk73 : kdecFn.blocks[73]? = some (kdecBlk 73) := kdecBlk_lookup
  obtain ⟨sargs73, im73, senv73, imPre, hRun, hPre, hHdr144, hAccAll, hCallArgs, hSp6, hSp11, hKeep⟩ :=
    kdecInv49to73CheckCore_elim kdec_inv49to73_ok
  -- Build initial InvMem match on [hdr144, spill, acc]
  have hMInit : kdecInvInitMem.Matches (PV s2) ro2150 (ab 0)
      [BufCell.init (ab 0 + 144#64) .full old144,
       BufCell.init (ab 0 + 2352#64) .full spillIn,
       BufCell.init (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV s2))] := by
    refine ⟨old144, spillIn, Ntt1024FwdBase.poly32Bytes (PV s2), rfl, hOld144, hSpillIn,
      Ntt1024FwdBase.poly32Bytes_length _, (fun _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
    intro k e hLk
    have hMem : (k, e) ∈ (List.range 32).map (fun i => (i, KdecInvExpr.st 0 i)) := lookupNat_mem hLk
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hMem
    rcases hMem with ⟨i, hi, rfl, rfl⟩
    refine ⟨by rw [Ntt1024FwdBase.poly32Bytes_length]; omega, ?_⟩
    simpa [KdecInvExpr.eval, kdecInvStageVec, kdecInvStageVec32, Decaps768InvNttPure.Vec32.get_ofFn, hi] using poly32Bytes_slice16 (PV s2) ⟨i, hi⟩
  rw [show ([ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr, .int .w64 (ab 0 + 28496#64),
      .int .w64 (ab 0 + 34864#64), .int .w64 (skPtr + 384#64), .v128 ro2150 ] : List Val) =
      kdecInvB49Args.map (KdecInvVal.eval (ab 0) ctPtr skPtr (PV s2) ro2150) from rfl]
  refine kdec_use (arm64WpPromotedBlock_kdec_of_bufReaches
    (Stop := fun out m73 => out = .jump 73 (sargs73.map (KdecInvVal.eval (ab 0) ctPtr skPtr (PV s2) ro2150)) [] ∧
      im73.Matches (PV s2) ro2150 (ab 0) m73)
    (kdec_bufReaches_invRunChain hRun hMInit fun m73 hM73 => BufReaches.done _ _ _ _ ⟨rfl, hM73⟩)
    (fun nb nvs nrs m73 ⟨hOut, hM73⟩ => ?_) (fun _ _ _ ⟨hOut, _⟩ => by cases hOut))
    (by rw [interpBufMem_triple_init]; sep_perm)
  injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
  refine arm64WpPromotedBlock_kdec_enter hBlk73 ?_
  have hSplit73 : (kdecBlk 73).ops = (kdecBlk 73).ops.take 35 ++ [.call 2 1 [52, 51, 50]] ++ (kdecBlk 73).ops.drop 36 := rfl
  have hTerm73 : (kdecBlk 73).term = .br 74 [6, 4, 2, 66, 65, 64, 63, 62, 58, 0, 10, 12, 15, 14] := rfl
  rw [hSplit73, hTerm73]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, ← List.map_reverse]
  rw [evalPromotedOps_append_bind envCtx.symAddr ab cfg.tlsBase ((kdecBlk 73).ops.take 35) _ _ []]
  unfold arm64WpFuncM; rw [wpFuncM_bind arm64V4Arch envCtx cfg]
  have hBufPre : BufFuncMReaches m73
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((kdecBlk 73).ops.take 35).map .orig ++ [])
        (sargs73.reverse.map (KdecInvVal.eval (ab 0) ctPtr skPtr (PV s2) ro2150)) [] (fun e r => .ret (e, r)))
      (fun p mPre => p = (senv73.map (KdecInvVal.eval (ab 0) ctPtr skPtr (PV s2) ro2150), []) ∧
        imPre.Matches (PV s2) ro2150 (ab 0) mPre) arm64BufRawSem :=
    kdec_bufFuncMReaches_invStepOps hPre hM73 fun mPre hMPre => BufFuncMReaches.ret ⟨rfl, hMPre⟩
  simp only [List.append_nil] at hBufPre
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hBufPre ?_
  intro p mPre ⟨hP, hMPre⟩; subst hP
  obtain ⟨bsHdr, bsSpill, bsAcc, hMP, hLH, hLS, hLA, hHdrP, hSpP, hAcP⟩ := hMPre; subst hMP
  have hHdrEq : bsHdr = cst16_off2150Atom.bytes := by
    have h1 := hHdrP .ro2150 hHdr144; dsimp only [KdecInvExpr.eval, ro2150] at h1
    rw [kdec_word128_leBytes128_id cst16_off2150Atom.bytes (by decide)] at h1; exact h1
  have hTailEq : Decaps768InvNttPure.hwInvNttTailVecs (PV s2) = PV (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16) :=
    Decaps768InvNttPure.hwInvNttFull_polyVec128 hDotSz
      (fun c hc => Decaps768InvNttPure.polyVec128_invNttStage2 hDotSz hc)
      (fun c hc => Decaps768InvNttPure.polyVec128_invNttStage4
        (Decaps768InvNttPure.neonInvNttStage16_size hDotSz (by omega) (by decide)) hc)
  have hAccEq : bsAcc = Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16)) := by
    refine kdec_poly32Bytes_eq_of_chunks hLA fun i => ?_
    have ⟨_, hSl⟩ := hAcP i.val (.st 6 i.val) (hAccAll i.val (List.mem_range.mpr i.isLt))
    rw [hSl, ← hTailEq]
    simp [KdecInvExpr.eval, kdecInvStageVec, kdecInvStageVec32, i.isLt, Decaps768InvNttPure.hwInvNttTailVecs]
  rw [hHdrEq, hAccEq, interpBufMem_triple_init]
  set envPre := senv73.map (KdecInvVal.eval (ab 0) ctPtr skPtr (PV s2) ro2150)
  have hCallArgsEq : envGetList envPre [52, 51, 50] =
      [.int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 28496#64), .int .w64 (BitVec.ofNat 64 512)] := by
    have hMap := congrArg (List.map (KdecInvVal.eval (ab 0) ctPtr skPtr (PV s2) ro2150)) hCallArgs
    simp only [envGetList, List.map_cons, List.map_nil, envPre, kdec_envGet_map_invVal] at hMap ⊢; exact hMap
  change ((ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
      ptsTo (ab 0 + 2352#64) .full bsSpill ∗
      ptsTo (ab 0 + 28496#64) .full (Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16)))) ∗
      (ptsTo (ab 0 + 14560#64) .full scrIn ∗ F)) ⊢ arm64WpFuncM envCtx cfg onExit _ _ _
  refine kdec_use (kdec_step_memcpy_call (dstPtr := ab 0 + 14560#64) (srcPtr := ab 0 + 28496#64)
    (dstBs := scrIn) (srcBs := Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16)))
    hCalls hCallArgsEq (by omega) hScrIn
    (Ntt1024FwdBase.poly32Bytes_length _)
    (bv64_add_toNat_le (off := 14560) (n := 512) hAb (by omega))
    (bv64_add_toNat_le (off := 28496) (n := 512) hAb (by omega)) ?_)
  rw [show ((kdecBlk 73).ops.drop 36) =
      [.pure (.const128 5316993114016037027336470557871834112#128) [],
       .pure (.const128 323002139300386343124531078118684750591#128) [],
       .pure (.allocaAddr 0 2448) []] ++ [.load .w128 0] ++
      [.pure (.allocaAddr 0 2528) [], .load .w128 0] ++
      [.pure (.allocaAddr 0 24576) [], .pure (.const .w64 0#64) [],
       .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [1, 0],
       .pure (.const .w32 1441#32) [], .pure (.zext .w32 .w64) [0],
       .pure (.const .w32 55457#32) [], .pure (.zext .w32 .w64) [0],
       .pure (.const .w64 1872#64) [], .pure (.bin .add .w64) [8, 0]] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, kdec_evalPromotedOps_pure, evalCorePureOp]
  have ⟨_, hSl6⟩ := hSpP 6 (.dup16 20159#16) hSp6
  have ⟨_, hSl11⟩ := hSpP 11 (.dup16 3329#16) hSp11
  refine kdec_use (kdec_step_load_slice (w := .w128) (base := ab 0 + 2352#64) (off := 96) (dq := .full) (bs := bsSpill)
    (by simp [MemW.bytes, hLS]) (by omega)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          show ab 0 + BitVec.ofInt 64 2448 = ab 0 + 2352#64 + BitVec.ofNat 64 96 by bv_solve]) ?_)
  simp only [kdec_evalPromotedOps_pure, evalCorePureOp]
  refine kdec_use (kdec_step_load_slice (w := .w128) (base := ab 0 + 2352#64) (off := 176) (dq := .full) (bs := bsSpill)
    (by simp [MemW.bytes, hLS]) (by omega)
    (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          show ab 0 + BitVec.ofInt 64 2528 = ab 0 + 2352#64 + BitVec.ofNat 64 176 by bv_solve]) ?_)
  simp only [Val.decodeLE, show (bsSpill.drop 96).take 16 = Arm64.leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16) from hSl6,
    show (bsSpill.drop 176).take 16 = Arm64.leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) from hSl11,
    AtomSep.Pure.word128OfBytesLE_leBytes128,
    kdec_evalPromotedOps_pure, kdec_evalPromotedOps_nil, evalPromotedTerm, evalCorePureOp, evalBinOp, envGetList, List.map,
    envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, argAt, Val.asInt, dite_true, arm64WpFuncM_ret, BitVec.or_self,
    show BitVec.zeroExtend W.w64.bits (1441#32 : BitVec 32) = 1441#64 from rfl,
    show BitVec.zeroExtend W.w64.bits (55457#32 : BitVec 32) = 55457#64 from rfl]
  have hKeepMap := congrArg (List.map (KdecInvVal.eval (ab 0) ctPtr skPtr (PV s2) ro2150)) hKeep
  simp only [List.map] at hKeepMap
  rcases List.cons.inj hKeepMap with ⟨hK49, hR1⟩; rcases List.cons.inj hR1 with ⟨hK48, hR2⟩
  rcases List.cons.inj hR2 with ⟨hK47, hR3⟩; rcases List.cons.inj hR3 with ⟨hK46, hR4⟩
  rcases List.cons.inj hR4 with ⟨hK45, hR5⟩; rcases List.cons.inj hR5 with ⟨hK41, _⟩
  have hG : ∀ idx, (envPre[idx]?).getD (.int .w64 0#64) =
      (senv73.getD idx (.u64 0#64)).eval (ab 0) ctPtr skPtr (PV s2) ro2150 := fun idx => by
    rw [← List.getD_eq_getElem?_getD]; exact kdec_envGet_map_invVal (ab 0) ctPtr skPtr (PV s2) ro2150 senv73 idx
  rw [hG 49, hG 48, hG 47, hG 46, hG 45, hG 41, hK49, hK48, hK47, hK46, hK45, hK41]
  dsimp only [KdecInvVal.eval]
  rw [show ab 0 + BitVec.ofInt 64 24576 + 1872#64 = ab 0 + 26448#64 by bv_solve,
    show (5316993114016037027336470557871834112#128 : BitVec 128) = HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16 from
      (kdec_dup8x16_eq 1024#16 _ rfl rfl rfl rfl rfl rfl rfl rfl).symm,
    show (323002139300386343124531078118684750591#128 : BitVec 128) = HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16 from
      (kdec_dup8x16_eq 62207#16 _ rfl rfl rfl rfl rfl rfl rfl rfl).symm]
  exact kdec_use (hCont bsSpill hLS)

/-! ### Section 9: Stage 3d (`b74..b76 → b77`, `v - su` + Compress-1/Serialize-1) & Top-Level Theorem -/

private theorem kdec_step_b74
    {skPtr ctPtr : BitVec 64} {vPoly invW : Poly16} {F : SepProp}
    (hCont :
      let diff16 := Decaps768CpaDecPure.cpaDecDiff16 vPoly invW
      (ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV diff16)) ∗
       ptsTo (ab 0 + 26448#64) .full (Ntt1024FwdBase.poly32Bytes (PV vPoly)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 75
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 (skPtr + 384#64) ] []) :
    (ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV invW)) ∗
     ptsTo (ab 0 + 26448#64) .full (Ntt1024FwdBase.poly32Bytes (PV vPoly)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 74
        [ .int .w64 0#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 (skPtr + 384#64),
          .int .w64 (ab 0 + 26448#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16) ] [] := by
  set diff16 := Decaps768CpaDecPure.cpaDecDiff16 vPoly invW
  let mkArgs : Nat → List Val := fun c =>
    [ .int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 1441#64, .int .w64 55457#64,
      .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
      .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64), .int .w64 (skPtr + 384#64),
      .int .w64 (ab 0 + 26448#64),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
      .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16) ]
  refine kdec_poly16_inplace_loop (sIn := invW) (sOut := diff16)
    (G := ptsTo (ab 0 + 26448#64) .full (Ntt1024FwdBase.poly32Bytes (PV vPoly)) ∗ F) (mkArgs := mkArgs) ?_ hCont
  intro c hc F' hNext hExit
  have hBlk : kdecFn.blocks[74]? = some (kdecBlk 74) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  rw [show (kdecBlk 74).term = .condBr 0 74 [36, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46] 75 [55, 54, 53, 52, 51] from rfl]
  have hVLen : (Ntt1024FwdBase.poly32Bytes (PV vPoly)).length = 512 := Ntt1024FwdBase.poly32Bytes_length _
  have hVSplit := ptsTo_split3_slice (base := ab 0 + 26448#64) (dq := .full) (bs := Ntt1024FwdBase.poly32Bytes (PV vPoly))
    (32 * c) 32 (by omega) (by rw [hVLen]; omega)
  rw [kdec_poly32_slice32 (PV vPoly) c hc] at hVSplit
  set offC := BitVec.ofNat 64 (32 * c)
  set inv0 := PV invW ⟨2 * c, by omega⟩; set inv1 := PV invW ⟨2 * c + 1, by omega⟩
  set v0 := PV vPoly ⟨2 * c, by omega⟩; set v1 := PV vPoly ⟨2 * c + 1, by omega⟩
  let sbInv : SymBuf := { base := ab 0 + 14560#64 + offC, len := 32, dq := .full, cache16 := [(0, inv0), (16, inv1)] }
  let sbV : SymBuf := { base := ab 0 + 26448#64 + offC, len := 32, dq := .full, cache16 := [(0, v0), (16, v1)] }
  let senv0 : List SymVal :=
    [ .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
      .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 (skPtr + 384#64)), .val (.int .w64 (ab 0 + 34864#64)),
      .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 ctPtr), .val (.int .w64 (ab 0 + 28760#64)),
      .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 55457#64), .val (.int .w64 1441#64), .val (.int .w64 offC) ]
  rw [show (kdecBlk 74).ops.map PromotedOp.orig =
      ((kdecBlk 74).ops.take 1).map PromotedOp.orig ++
      ((((kdecBlk 74).ops.drop 1).take 7).map PromotedOp.orig ++
       ((((kdecBlk 74).ops.drop 8).take 20).map PromotedOp.orig ++ (((kdecBlk 74).ops.drop 28).map PromotedOp.orig ++ []))) from rfl,
    show (kdecBlk 74).ops.take 1 = [.pure (.bin .add .w64) [10, 13]] from rfl]
  simp only [mkArgs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalPromotedOps,
    evalCorePureOp, evalBinOp, envGetList, envGet, List.reverse, List.reverseAux,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, dite_true]
  let senv1 : List SymVal := .ptr 0 0 :: senv0
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv1.map (SymVal.eval (symBases [sbInv, sbV]))) _ _)
  refine kdec_use (kdec_step_symOps (symBases_agree _) rfl
    (symBufsMatch_cons (symBuf_matches_pair32_init _ inv0 inv1)
      (symBufsMatch_cons (symBuf_matches_pair32_init _ v0 v1) symBufsMatch_nil)) fun m1 hM1 => ?_)
    (by rw [hVSplit, interpBufMem_pair_init]; sep_perm)
  rw [List.map_cons, show SymVal.eval (symBases [sbInv, sbV])
        (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .add .w64)
          [.int .w64 (ab 0 + 26448#64), .int .w64 offC])) =
        SymVal.eval (symBases [sbInv, sbV]) (.ptr 1 0) from rfl, ← List.map_cons]
  refine kdec_step_symOps (symBases_agree _) rfl hM1 fun m2 hM2 => ?_
  refine kdec_step_symOps (symBases_agree _) rfl hM2 fun mOut hMOut => ?_
  rcases kdec_symBuf_elim2 hMOut with ⟨bsInv, bsV, rfl, _, hSbInv', _, hSbV'⟩
  have hBsInv : bsInv = Arm64.leBytes128 (PV diff16 ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV diff16 ⟨2 * c + 1, by omega⟩) := by
    rw [show PV diff16 ⟨2 * c, by omega⟩ = _ from (Decaps768CpaDecPure.hwCpaSubVecL_eq vPoly invW hc).symm,
      show PV diff16 ⟨2 * c + 1, by omega⟩ = _ from (Decaps768CpaDecPure.hwCpaSubVecR_eq vPoly invW hc).symm]
    refine symBuf_matches_pair32_eq hSbInv' rfl ?_ ?_ <;>
    · refine kdec_lookupNat_eq_of_eq rfl ?_
      dsimp only [inv0, inv1, v0, v1, Decaps768CpaDecPure.hwBarrettMla8h, Decaps768CpaDecPure.hwNegMont1441_8h]
      simp only [show BitVec.truncate 16 (1441#64 : BitVec 64) = 1441#16 from rfl,
        show BitVec.truncate 16 (55457#64 : BitVec 64) = 55457#16 from rfl]
  rw [hBsInv, symBuf_matches_pair32_eq hSbV' rfl rfl rfl, interpBufMem_pair_init]
  dsimp only [sbInv, sbV, senv1, senv0, evalPromotedOps, evalPromotedTerm, envGet, envGetList, List.map, List.append]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, dite_true,
    show (!((offC + 32#64 - 512#64) == 0#64)) = decide (c + 1 < 16) from
      kdec_loop16_cond_eq 32 c (by omega) (by omega) hc]
  by_cases hLt : c + 1 < 16
  · simp only [hLt, decide_true, ↓reduceIte, arm64WpFuncM_ret]
    rw [kdec_bv_step_mul 32 c]
    exact kdec_use (hNext hLt) (by rw [hVSplit]; sep_perm)
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
    exact kdec_use (hExit (by omega)) (by rw [hVSplit]; sep_perm)

set_option maxRecDepth 2048 in
private theorem kdec_step_b75
    {ro2160Ptr ro2170Ptr skPtr ctPtr : BitVec 64} {dqCt : Dfrac}
    {diffBs accBs : List (BitVec 8)} {F : SepProp}
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSym13 : envCtx.symAddr 13 = ro2160Ptr)
    (hSym14 : envCtx.symAddr 14 = ro2170Ptr)
    (hDiffLen : diffBs.length = 512) (hAccLen : accBs.length = 512)
    (hCont :
      (ptsTo (ab 0 + 14560#64) .full diffBs ∗
       ptsTo (ab 0 + 28496#64) .full (List.replicate 32 0#8) ∗
       ptsTo (ab 0 + 28528#64) .full (diffBs.drop 32) ∗
       ptsTo ro2160Ptr .discarded cst16_off2160Atom.bytes ∗
       ptsTo ro2170Ptr .discarded cst16_off2170Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 76
        [ .int .w64 0#64, .int .w64 (ab 0 + 14560#64 + 16#64),
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1664#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfcc0#16),
          .v128 0x00800040002000100008000400020001#128,
          .int .w64 (skPtr + 384#64),
          .v128 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 ] []) :
    (ptsTo (ab 0 + 14560#64) .full diffBs ∗
     ptsTo (ab 0 + 28496#64) .full accBs ∗
     ptsTo ro2160Ptr .discarded cst16_off2160Atom.bytes ∗
     ptsTo ro2170Ptr .discarded cst16_off2170Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 75
        [ .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .int .w64 (skPtr + 384#64) ] [] := by
  have hBlk : kdecFn.blocks[75]? = some (kdecBlk 75) := kdecBlk_lookup
  refine arm64WpPromotedBlock_kdec_enter hBlk ?_
  have hSplit : (kdecBlk 75).ops =
      (kdecBlk 75).ops.take 14 ++
      (.call 2 1 [8, 6, 10] :: (((kdecBlk 75).ops.drop 15).take 8 ++
        (.call 2 1 [2, 0, 4] :: (kdecBlk 75).ops.drop 24))) := rfl
  rw [hSplit, show (kdecBlk 75).term = .br 76 [4, 2, 42, 58, 57, 56, 55, 18, 17, 7, 54, 12] from rfl]
  simp only [List.map_append, List.map_cons]
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 + 28496#64 | 1 => ro2160Ptr | _ => ro2170Ptr
  let symBase75 : SymId → Option ExtVal := fun s => if s == 13 then some (.ptr 1 0) else if s == 14 then some (.ptr 2 0) else none
  let symMap := symMapOfBase symBase75
  let allocaMap : AllocaId → Int → Option ExtVal := fun s o =>
    if s == 0 then if o == 28496 then some (.ptr 0 0) else if o == 28512 then some (.ptr 0 16)
      else some (.val (.int .w64 (ab 0 + BitVec.ofInt 64 o))) else none
  have hSymM := symMapOfBase_sound (bases := bases) (symAddr := envCtx.symAddr) (f := symBase75) fun s ev h => by
    dsimp only [symBase75] at h; split at h
    · cases h; rename_i hs; simp at hs; subst hs; simp [ExtVal.Matches, bases, hSym13]
    · split at h <;> cases h; rename_i hs; simp at hs; subst hs; simp [ExtVal.Matches, bases, hSym14]
  have hAllocaM : ∀ s o ev, allocaMap s o = some ev → ev.Matches bases (.int .w64 (ab s + BitVec.ofInt 64 o)) := fun s o ev h => by
    dsimp only [allocaMap] at h; split at h; swap; · cases h
    rename_i hs; simp at hs; subst hs
    split at h
    · cases h; rename_i ho; simp at ho; subst ho; simp [ExtVal.Matches, bases]
    · split at h
      · cases h; rename_i ho; simp at ho; subst ho; simp [ExtVal.Matches, bases]
      · cases h; rfl
  let sargs75 : List ExtVal :=
    [ .val (.int .w64 (ab 0 + 28760#64)), .val (.int .w64 ctPtr),
      .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 (ab 0 + 34864#64)), .val (.int .w64 (skPtr + 384#64)) ]
  change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (sargs75.reverse.map (ExtVal.eval bases)) _ _)
  let ecfg75 : ExtCfg := { align0 := false, allowAny := false }
  refine kdec_use (MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast (ecfg := ecfg75) (bases := bases) (symMap := symMap)
    (allocaMap := allocaMap) (fun h => by cases h) (fun _ _ h => by cases h) hSymM hAllocaM
    (senv := sargs75.reverse) (ebufs := []) rfl rfl rfl (extBufsMatch_nil bases) fun m1 hM1 => ?_)
    (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl]; sep_perm)
  have hm1 := extBufsMatch_nil_elim hM1; subst hm1
  refine kdec_use (kdec_step_memcpy_call (n := 512) hCalls
    (by dsimp only [envGetList, List.map, sargs75, List.reverse, List.reverseAux]
        simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ExtVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true,
          show ab 0 + BitVec.ofInt 64 24576 + 3920#64 = ab 0 + 28496#64 by bv_solve,
          show ab 0 + BitVec.ofInt 64 12288 + 2272#64 = ab 0 + 14560#64 by bv_solve]; rfl)
    (by omega) hAccLen hDiffLen (bv64_add_toNat_le (off := 28496) (n := 512) hAb (by omega))
    (bv64_add_toNat_le (off := 14560) (n := 512) hAb (by omega)) ?_)
    (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl]; sep_perm)
  refine kdec_use (MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast (ecfg := ecfg75) (bases := bases) (symMap := symMap)
    (allocaMap := allocaMap) (fun h => by cases h) (fun _ _ h => by cases h) hSymM hAllocaM
    (senv := .val (.int .w64 (ab 0 + 28496#64)) :: _) (ebufs := []) rfl rfl rfl (extBufsMatch_nil bases) fun m2 hM2 => ?_)
    (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl]; sep_perm)
  have hm2 := extBufsMatch_nil_elim hM2; subst hm2
  refine kdec_use (kdec_step_memcpy_call (n := 512) hCalls
    (by dsimp only [envGetList, List.map, sargs75, List.reverse, List.reverseAux]
        simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ExtVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true,
          show ab 0 + BitVec.ofInt 64 24576 + 3920#64 = ab 0 + 28496#64 by bv_solve,
          show ab 0 + BitVec.ofInt 64 12288 + 2272#64 = ab 0 + 14560#64 by bv_solve]; rfl)
    (by omega) hDiffLen hDiffLen (bv64_add_toNat_le (off := 14560) (n := 512) hAb (by omega))
    (bv64_add_toNat_le (off := 28496) (n := 512) hAb (by omega)) ?_)
    (by rw [show interpBufMem arm64V4Arch.logic [] = emp from rfl]; sep_perm)
  have hSplitD : ptsTo (ab 0 + 28496#64) .full diffBs =
      (ptsTo (ab 0 + 28496#64) .full (diffBs.take 32) ∗ ptsTo (ab 0 + 28528#64) .full (diffBs.drop 32)) := by
    rw [ptsTo_split_prefix _ diffBs 32 (by omega) (by omega), BitVec.add_assoc]; rfl
  let ebAcc : ExtBuf := { base := ab 0 + 28496#64, len := 32 }
  let eb2160 : ExtBuf := { base := ro2160Ptr, len := 16, dq := .discarded, constBytes := some cst16_off2160Atom.bytes }
  let eb2170 : ExtBuf := { base := ro2170Ptr, len := 16, dq := .discarded, constBytes := some cst16_off2170Atom.bytes }
  have hRoM : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length = 16 →
      ExtBuf.Matches bases { base := p, len := 16, dq := .discarded, constBytes := some bs } (.init p .discarded bs) :=
    fun p bs hL => ⟨bs, rfl, hL, by dsimp only; decide, fun _ _ _ h _ => by cases h; rfl, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  have hM3 : MlKemV5SymEngine.ExtBufsMatch bases [ebAcc, eb2160, eb2170]
      [.init (ab 0 + 28496#64) .full (diffBs.take 32), .init ro2160Ptr .discarded cst16_off2160Atom.bytes,
       .init ro2170Ptr .discarded cst16_off2170Atom.bytes] :=
    extBufsMatch_cons (by have h := ExtBuf.Matches.init_scratch (bases := bases) (base := ab 0 + 28496#64) (bs := diffBs.take 32) (by simp [hDiffLen]); rw [show (diffBs.take 32).length = 32 by simp [hDiffLen]] at h; exact h)
      (extBufsMatch_cons (hRoM ro2160Ptr _ (by decide)) (extBufsMatch_cons (hRoM ro2170Ptr _ (by decide)) (extBufsMatch_nil bases)))
  rw [show ((kdecBlk 75).ops.drop 24).map PromotedOp.orig = ((kdecBlk 75).ops.drop 24).map PromotedOp.orig ++ [] by simp]
  refine kdec_use (MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast (ecfg := ecfg75) (bases := bases) (symMap := symMap)
    (allocaMap := allocaMap) (fun h => by cases h)
    (fun i eb h => by rcases i with _ | _ | _ | i <;> simp [bases, ebAcc, eb2160, eb2170] at h ⊢ <;> (cases h; rfl))
    hSymM hAllocaM (senv := .val (.int .w64 (ab 0 + 14560#64)) :: _) (ebufs := [ebAcc, eb2160, eb2170])
    rfl rfl rfl hM3 fun m3 hM3' => ?_) (by rw [hSplitD, interpBufMem_triple_init]; sep_perm)
  rcases kdec_extBuf_elim3 hM3' with ⟨z32, r60, r70, rfl, hZ32Len, hMc0, hR60Len, hMc1, hR70Len, hMc2⟩
  dsimp only [ebAcc, eb2160, eb2170] at hZ32Len hR60Len hR70Len
  have hR60Eq := kdec_extBuf_ro16_eq hMc1 hR60Len (by decide) rfl rfl
  have hR70Eq := kdec_extBuf_ro16_eq hMc2 hR70Len (by decide) rfl rfl
  have hZ32Eq : z32 = List.replicate 32 0#8 := by
    have h0 := (hMc0.get_slot128 (off := 0) (v := 0#128) rfl).2
    have h1 := (hMc0.get_slot128 (off := 16) (v := 0#128) rfl).2
    rw [show z32 = z32.take 16 ++ (z32.drop 16).take 16 by
      conv_lhs => rw [← List.take_append_drop 16 z32, ← List.take_of_length_le (show (z32.drop 16).length ≤ 16 by simp [hZ32Len])]]
    simp only [List.drop_zero] at h0; rw [h0, h1]; decide
  subst hR60Eq; subst hR70Eq; subst hZ32Eq
  dsimp only [sargs75, List.reverse, List.reverseAux]
  simp only [kdec_evalPromotedOps_nil, evalPromotedTerm, envGetList, List.map, envGet,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ExtVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true, arm64WpFuncM_ret,
    show ab 0 + BitVec.ofInt 64 12288 + 2272#64 = ab 0 + 14560#64 by bv_solve,
    show ab 0 + BitVec.ofInt 64 24576 + 3920#64 = ab 0 + 28496#64 by bv_solve,
    show BitVec.truncate 16 (BitVec.zeroExtend W.w64.bits (1664#32 : BitVec 32)) = 1664#16 from rfl,
    show BitVec.truncate 16 (BitVec.zeroExtend W.w64.bits (64704#32 : BitVec 32)) = 0xfcc0#16 from rfl]
  exact kdec_use hCont (by rw [interpBufMem_triple_init]; sep_perm)

private theorem kdec_step_b76
    {skPtr ctPtr : BitVec 64} {diff16 : Poly16} {outInit : List (BitVec 8)} {F : SepProp}
    (hOutInit : outInit.length = 32)
    (hCont :
      let m' := ((List.range 16).map (Decaps768CpaDecPure.ser1ChunkAt diff16)).flatten
      (ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV diff16)) ∗
       ptsTo (ab 0 + 28496#64) .full m' ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 77
        (kyberDecB77Args (ab 0) skPtr ctPtr) []) :
    (ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV diff16)) ∗
     ptsTo (ab 0 + 28496#64) .full outInit ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 76
        [ .int .w64 0#64, .int .w64 (ab 0 + 14560#64 + 16#64),
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
          .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1664#16),
          .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfcc0#16),
          .v128 0x00800040002000100008000400020001#128,
          .int .w64 (skPtr + 384#64),
          .v128 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 ] [] := by
  let serPref : Nat → List (BitVec 8) := fun c =>
    ((List.range c).map (Decaps768CpaDecPure.ser1ChunkAt diff16)).flatten
  have hSerLen : ∀ c, (serPref c).length = 2 * c := by
    intro c; induction c with
    | zero => rfl
    | succ k ih =>
      simp only [serPref, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, ih, Decaps768CpaDecPure.ser1ChunkAt, List.length_cons, List.length_nil]
      omega
  have hDiffLen : (Ntt1024FwdBase.poly32Bytes (PV diff16)).length = 512 := Ntt1024FwdBase.poly32Bytes_length _
  have hLoop : ∀ rem : Nat, 1 ≤ rem → rem ≤ 16 →
      let c := 16 - rem
      (ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV diff16)) ∗
       ptsTo (ab 0 + 28496#64) .full (serPref c) ∗
       ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (2 * c)) .full (outInit.drop (2 * c)) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit kdecFn kdecPlan post tailPost 76
          [ .int .w64 (BitVec.ofNat 64 c), .int .w64 (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c) + 16#64),
            .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 28760#64), .int .w64 ctPtr,
            .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64),
            .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1664#16),
            .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfcc0#16),
            .v128 0x00800040002000100008000400020001#128,
            .int .w64 (skPtr + 384#64),
            .v128 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 ] [] := by
    intro rem
    induction rem with
    | zero => intro h1 _; omega
    | succ r ih =>
      intro _ hLe
      have hc : 16 - (r + 1) < 16 := by omega
      set c := 16 - (r + 1)
      have hBlk : kdecFn.blocks[76]? = some (kdecBlk 76) := kdecBlk_lookup
      refine arm64WpPromotedBlock_kdec_enter hBlk ?_
      have hTerm : (kdecBlk 76).term =
          .condBr 0 76 [40, 38, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50]
                     77 [58, 57, 56, 55, 51] := rfl
      rw [hTerm]
      have hD32 : ((Ntt1024FwdBase.poly32Bytes (PV diff16)).drop (32 * c)).take 32 =
          Arm64.leBytes128 (PV diff16 ⟨2 * c, by omega⟩) ++ Arm64.leBytes128 (PV diff16 ⟨2 * c + 1, by omega⟩) :=
        kdec_poly32_slice32 (PV diff16) c hc
      have hShl1 : (BitVec.ofNat 64 c <<< 1) = BitVec.ofNat 64 (2 * c) := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
      have hSplitOut : ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (2 * c)) .full (outInit.drop (2 * c)) =
          (ptsTo (ab 0 + 28496#64 + (BitVec.ofNat 64 c <<< 1)) .full ((outInit.drop (2 * c)).take 2) ∗
           ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (2 * (c + 1))) .full (outInit.drop (2 * (c + 1)))) := by
        conv_lhs => rw [← List.take_append_drop 2 (outInit.drop (2 * c))]
        rw [ptsTo_append (by simp [hOutInit]; omega), List.length_take, List.length_drop, hOutInit,
          Nat.min_eq_left (by omega), hShl1, List.drop_drop, show 2 * c + 2 = 2 * (c + 1) by omega]
        have hAddr : ab 0 + 28496#64 + BitVec.ofNat 64 (2 * c) + 2#64 =
            ab 0 + 28496#64 + BitVec.ofNat 64 (2 * (c + 1)) := by
          rw [show 2 * (c + 1) = 2 * c + 2 by omega, BitVec.ofNat_add]; bv_solve
        rw [show (BitVec.ofNat 64 2) = 2#64 from rfl, hAddr]
      have hDSplit := ptsTo_split3_slice (base := ab 0 + 14560#64) (dq := .full)
        (bs := Ntt1024FwdBase.poly32Bytes (PV diff16)) (32 * c) 32 (by omega) (by rw [hDiffLen]; omega)
      rw [hD32] at hDSplit
      set inBase := ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c)
      set v0 := PV diff16 ⟨2 * c, by omega⟩; set v1 := PV diff16 ⟨2 * c + 1, by omega⟩
      let sbIn : SymBuf := { base := inBase, len := 32, dq := .full, cache16 := [(0, v0), (16, v1)] }
      let senv0 : List SymVal :=
        [ .val (.v128 0xfff8fff7fff6fff5fff4fff3fff2fff1#128), .val (.int .w64 (skPtr + 384#64)),
          .val (.v128 0x00800040002000100008000400020001#128),
          .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfcc0#16)),
          .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1664#16)),
          .val (.int .w64 (ab 0 + 34864#64)), .val (.int .w64 (ab 0 + 28496#64)), .val (.int .w64 ctPtr),
          .val (.int .w64 (ab 0 + 28760#64)), .val (.int .w64 (ab 0 + 28496#64)), .ptr 0 16,
          .val (.int .w64 (BitVec.ofNat 64 c)) ]
      rw [show (kdecBlk 76).ops.map PromotedOp.orig =
          ((kdecBlk 76).ops.take 20).map PromotedOp.orig ++
          ((((kdecBlk 76).ops.drop 20).take 15).map PromotedOp.orig ++
           ((((kdecBlk 76).ops.drop 35).take 14).map PromotedOp.orig ++
            [.orig (.store .w16 1 0), .orig (.pure .boolNot [32])])) from rfl]
      change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ (senv0.map (SymVal.eval (symBases [sbIn]))) _ _)
      refine kdec_use (kdec_step_symOps (symBases_agree _) rfl (symBufsMatch_cons (symBuf_matches_pair32_init inBase v0 v1) symBufsMatch_nil) fun m1 hM1 => ?_)
        (by rw [hSplitOut, hDSplit, hShl1, interpBufMem_singleton_init]; sep_perm)
      refine kdec_step_symOps (symBases_agree _) rfl hM1 fun m2 hM2 => ?_
      refine kdec_step_symOps (symBases_agree _) rfl hM2 fun m3 hM3 => ?_
      rcases kdec_symBuf_elim1 hM3 with ⟨bsIn, rfl, _, hSbIn'⟩
      rw [symBuf_matches_pair32_eq hSbIn' rfl rfl rfl, interpBufMem_singleton_init]
      dsimp only [sbIn]
      refine kdec_use (kdec_step_store_one (w := .w16) (addr := ab 0 + 28496#64 + (BitVec.ofNat 64 c <<< 1))
        (oldBs := (outInit.drop (2 * c)).take 2)
        (by dsimp only [sbIn, senv0, envGet, List.map]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true,
              BitVec.zero_or, show (1#64 : BitVec 64).toNat % W.w64.bits = 1 from rfl])
        rfl (by simp only [MemW.bytes, List.length_take, List.length_drop, hOutInit]; omega) ?_)
        (by rw [hShl1]; sep_perm)
      have hOut2Eq : ∀ (h0 h1 : BitVec 16),
          Val.encodeLE .w16
            (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.trunc .w64 .w16)
              [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.zext .w32 .w64)
                [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.insertBits .w32 8 24)
                  [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.trunc .w64 .w32)
                    [.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 128 h0)))],
                   evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.trunc .w64 .w32)
                    [.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 128 h1)))]]]]) =
          [h0.truncate 8, h1.truncate 8] := fun h0 h1 => by
        simp only [Val.encodeLE, evalCorePureOp, argAt, Val.asInt, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true, bvInsertBits, AsmCore.leBytes16]
        congr 1; · bv_solve
        · congr 1; bv_solve
      dsimp only [sbIn, senv0, evalPromotedOps, evalPromotedTerm, envGet, envGetList, List.map, List.append]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, SymVal.eval, hOut2Eq]
      have hPreEq : ∀ v : BitVec 128,
          HookDischarge.CryptoMlKem.Poly.Serialize.Common.simdAddv8h
            (HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshl8h
              (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
                (HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmltZero8h
                  (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
                    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
                      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmltZero8h v &&& HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16) v)
                    (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1664#16)) ^^^
                  HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
                    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
                      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmltZero8h v &&& HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62207#16) v)
                    (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1664#16))
                (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 64704#16))
              340246020209092539039013124533159919601#128 &&& 664619068533544770747334646890102785#128) =
          HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift8h v) := fun v => by
        unfold HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf
        refine congrArg (fun t => HookDischarge.CryptoMlKem.Poly.Serialize.Common.simdAddv8h (HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshl8h t _ &&& _)) ?_
        apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16; intro i
        have hXorLane : ∀ (x y : BitVec 128) (j : Fin 8), HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (x ^^^ y) j =
            HookDischarge.CryptoMlKem.Poly.Lane16.lane16 x j ^^^ HookDischarge.CryptoMlKem.Poly.Lane16.lane16 y j :=
          fun x y j => by dsimp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane16]; fin_cases j <;> bv_solve
        have hSshr15 : ∀ x : BitVec 16, (if x.toInt < 0 then 65535#16 else 0#16) = x.sshiftRight 15 := fun x => by
          have hIff : (x.toInt < 0) ↔ (x.slt 0#16 = true) := by simpa using (@BitVec.slt_iff_toInt_lt 16 x 0#16).symm
          simp only [hIff]; bv_solve
        simp only [HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h, hXorLane, HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdCmltZero8h,
          HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdSub8h, HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_and,
          HookDischarge.CryptoMlKem.Poly.Lane16.lane16_dup8x16, HookDischarge.CryptoMlKem.Poly.Compress.lane16_neonCompress1PreShift8h,
          HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift16, hSshr15]
      rw [hPreEq v0, hPreEq v1]
      simp only [show (32#64 : BitVec 64).toNat = 32 from rfl, show 16 + 32 = 48 from rfl, symBases, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, dite_true,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, show inBase + 48#64 = inBase + 16#64 + 32#64 by bv_solve]
      have hChunk : [ (HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift8h (PV diff16 ⟨2 * c, by omega⟩))).truncate 8,
            (HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift8h (PV diff16 ⟨2 * c + 1, by omega⟩))).truncate 8 ] =
            Decaps768CpaDecPure.ser1ChunkAt diff16 c := by simp only [Decaps768CpaDecPure.ser1ChunkAt, Nat.mod_eq_of_lt hc]
      rw [hChunk, hShl1]
      have hSnoc : (ptsTo (ab 0 + 28496#64) .full (serPref c) ∗ ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (2 * c)) .full (Decaps768CpaDecPure.ser1ChunkAt diff16 c)) =
          ptsTo (ab 0 + 28496#64) .full (serPref (c + 1)) := by
        have hEq : serPref (c + 1) = serPref c ++ Decaps768CpaDecPure.ser1ChunkAt diff16 c := by
          simp only [serPref, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [hEq, ptsTo_append (by rw [hSerLen]; simp [Decaps768CpaDecPure.ser1ChunkAt]; omega), hSerLen]
      rw [show (!((BitVec.ofNat 64 c + 1#64 - 16#64) == 0#64)) = decide (c + 1 < 16) by simpa only [Nat.one_mul] using kdec_loop16_cond_eq 1 c (by omega) (by omega) hc]
      cases r with
      | zero =>
        simp only [decide_eq_false (show ¬(c + 1 < 16) by omega), Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
        exact kdec_use hCont (by rw [← show c + 1 = 16 by omega, List.drop_eq_nil_of_le (by omega : outInit.length ≤ 2 * (c + 1)), AtomSep.ptsTo_nil, ← hSnoc, hDSplit]; sep_perm)
      | succ r' =>
        simp only [decide_eq_true_eq.mpr (show c + 1 < 16 by omega), ↓reduceIte, arm64WpFuncM_ret]
        have hNext : 16 - (r' + 1) = c + 1 := by omega
        rw [show BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) by rw [← BitVec.ofNat_add],
          show ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c) + 16#64 + 32#64 = ab 0 + 14560#64 + BitVec.ofNat 64 (32 * (c + 1)) + 16#64 by
            rw [show 32 * (c + 1) = 32 * c + 32 by omega, BitVec.ofNat_add]; bv_solve, ← hNext]
        exact kdec_use (ih (by omega) (by omega)) (by rw [hNext, ← hSnoc, hDSplit]; sep_perm)
  have h0 := hLoop 16 (by omega) (by omega)
  simp only [Nat.sub_self, Nat.mul_zero, serPref, List.range_zero, List.map_nil, List.flatten_nil,
    BitVec.add_zero, List.drop_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj] at h0
  exact h0

private theorem kdec_cpaDec_compress1_eq_polySub_k4
    {vPoly16 dot16 : Poly16} {vPolyF dotF : Poly}
    (hv_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 vPoly16)
    (hv_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents vPoly16 vPolyF)
    (hdot_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 8704 dot16)
    (hdot_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresentsMontInv dot16 dotF)
    (hdot_can : HookDischarge.CryptoMlKem.Poly.InvNtt.PolyCanonical dotF) :
    let diff16 := Decaps768CpaDecPure.cpaDecDiff16 vPoly16 (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16)
    ((List.range 16).map (Decaps768CpaDecPure.ser1ChunkAt diff16)).flatten =
      compressAndEncode 1 (polySub vPolyF (polyInvNtt dotF)) := by
  intro diff16
  have hWSpec := Ntt1024InvBase.wDecPostPoly16_spec hdot_b hdot_r hdot_can hv_b hv_r
  have hEqDef : diff16 = Ntt1024InvBase.wDecPostPoly16 vPoly16 (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16) := rfl
  rw [← hEqDef] at hWSpec
  rcases hWSpec with ⟨hDiffB, hDiffR⟩
  rw [HookDischarge.CryptoMlKem.Poly.Serialize.Common.compressAndEncode_eq_flatten_chunks 1 (by omega)]
  refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
  rw [List.mem_range] at hc; dsimp only [Decaps768CpaDecPure.ser1ChunkAt]; simp only [Nat.mod_eq_of_lt hc]
  rw [HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeChunk_eq_append_half]
  have hSz : (polySub vPolyF (polyInvNtt dotF)).size = 256 := by simp [polySub]
  have hHalf : ∀ half (hh : half < 2), [(HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf
        (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift8h (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 diff16 ⟨2 * c + half, by omega⟩))).truncate 8] =
      HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeHalf 1 (fun j => BitVec.ofNat 16 (((polySub vPolyF (polyInvNtt dotF)).map
        (CryptoGames.MLKEM.compressCoeff 1)).getD (16 * c + (8 * half + j.val)) 0)) := fun half hh => by
    rw [HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow.neonSerialize1MsbHalf_eq]
    refine congrArg (HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeHalf 1) (funext fun j => ?_)
    simp only [HookDischarge.CryptoMlKem.Poly.Compress.lane16_neonCompress1PreShift8h, HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128,
      show 8 * (2 * c + half) + j.val = 16 * c + (8 * half + j.val) by omega]
    have hLt : 16 * c + (8 * half + j.val) < 256 := by omega
    have hB := hDiffB.2 _ hLt; have hR := hDiffR.2 _ hLt
    have hComp := HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1Lane16_of_mod (by omega) (by omega) hR
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (by omega : 16 * c + (8 * half + j.val) < (polySub vPolyF (polyInvNtt dotF)).size), Option.map_some, Option.getD_some]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← Array.getD_eq_getD_getElem?]
    rw [← show (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1PreShift16 (diff16.getD (16 * c + (8 * half + j.val)) 0#16) >>> 15).toNat =
        CryptoGames.MLKEM.compressCoeff 1 ((polySub vPolyF (polyInvNtt dotF))[16 * c + (8 * half + j.val)]'(by omega)) by
      simpa only [HookDischarge.CryptoMlKem.Poly.Compress.neonCompress1Lane16, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega : 16 * c + (8 * half + j.val) < (polySub vPolyF (polyInvNtt dotF)).size), Option.getD_some] using hComp,
      Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hL := hHalf 0 (by omega); simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hL
  have hR' := hHalf 1 (by omega); simp only [Nat.mul_one] at hR'
  rw [← hL, ← hR']; rfl

private theorem kdec_hdr_split_rejoin (ab0 : BitVec 64) (hdr new144 new160 newSpill : List (BitVec 8))
    (hLen : hdr.length = 2560) (h144 : new144.length = 16) (h160 : new160.length = 16)
    (hSpill : newSpill.length = 208) :
    let h0 := hdr.take 144
    let h1 := (hdr.drop 176).take 2000
    let h2 := (hdr.drop 2176).take 8
    let h3 := (hdr.drop 2184).take 168
    let hdrOut := h0 ++ new144 ++ new160 ++ h1 ++ h2 ++ h3 ++ newSpill
    ptsTo ab0 .full hdr =
      (ptsTo ab0 .full h0 ∗
       ptsTo (ab0 + 144#64) .full ((hdr.drop 144).take 16) ∗
       ptsTo (ab0 + 160#64) .full ((hdr.drop 160).take 16) ∗
       ptsTo (ab0 + 176#64) .full h1 ∗
       ptsTo (ab0 + 2176#64) .full h2 ∗
       ptsTo (ab0 + 2184#64) .full h3 ∗
       ptsTo (ab0 + 2352#64) .full (hdr.drop 2352)) ∧
    ptsTo ab0 .full hdrOut =
      (ptsTo ab0 .full h0 ∗
       ptsTo (ab0 + 144#64) .full new144 ∗
       ptsTo (ab0 + 160#64) .full new160 ∗
       ptsTo (ab0 + 176#64) .full h1 ∗
       ptsTo (ab0 + 2176#64) .full h2 ∗
       ptsTo (ab0 + 2184#64) .full h3 ∗
       ptsTo (ab0 + 2352#64) .full newSpill) ∧
    hdrOut.length = 2560 ∧
    (∀ off w, off + w ≤ 144 → (hdrOut.drop off).take w = (hdr.drop off).take w) ∧
    (hdrOut.drop 144).take 16 = new144 ∧
    (hdrOut.drop 160).take 16 = new160 ∧
    (∀ off w, 176 ≤ off → off + w ≤ 2352 → (hdrOut.drop off).take w = (hdr.drop off).take w) := by
  intro h0 h1 h2 h3 hdrOut
  have hL0 : h0.length = 144 := by simp [h0, hLen]
  have hL1 : h1.length = 2000 := by simp [h1, hLen]
  have hL2 : h2.length = 8 := by simp [h2, hLen]
  have hL3 : h3.length = 168 := by simp [h3, hLen]
  have hJoin7 : ∀ (a0 a1 a2 a3 a4 a5 a6 : List (BitVec 8)),
      a0.length = 144 → a1.length = 16 → a2.length = 16 → a3.length = 2000 →
      a4.length = 8 → a5.length = 168 → a6.length = 208 →
      ptsTo ab0 .full (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6) =
        (ptsTo ab0 .full a0 ∗ ptsTo (ab0 + 144#64) .full a1 ∗ ptsTo (ab0 + 160#64) .full a2 ∗
         ptsTo (ab0 + 176#64) .full a3 ∗ ptsTo (ab0 + 2176#64) .full a4 ∗
         ptsTo (ab0 + 2184#64) .full a5 ∗ ptsTo (ab0 + 2352#64) .full a6) := by
    intro a0 a1 a2 a3 a4 a5 a6 l0 l1 l2 l3 l4 l5 l6
    rw [show a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 = a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ a6))))) by simp [List.append_assoc],
      ptsTo_append (by simp [l0, l1, l2, l3, l4, l5, l6]), l0,
      ptsTo_append (by simp [l1, l2, l3, l4, l5, l6]), l1,
      ptsTo_append (by simp [l2, l3, l4, l5, l6]), l2,
      ptsTo_append (by simp [l3, l4, l5, l6]), l3,
      ptsTo_append (by simp [l4, l5, l6]), l4, ptsTo_append (by simp [l5, l6]), l5]
    simp only [BitVec.add_assoc, show (144#64 : BitVec 64) + 16#64 = 160#64 from rfl,
      show (160#64 : BitVec 64) + 16#64 = 176#64 from rfl, show (176#64 : BitVec 64) + 2000#64 = 2176#64 from rfl,
      show (2176#64 : BitVec 64) + 8#64 = 2184#64 from rfl, show (2184#64 : BitVec 64) + 168#64 = 2352#64 from rfl]
  have hDropSplit : ∀ {a b : Nat} (xs : List (BitVec 8)), xs.drop a = (xs.drop a).take b ++ xs.drop (a + b) := fun {a b} xs => by
    rw [← List.drop_drop]; exact (List.take_append_drop b (xs.drop a)).symm
  have hHdrEq : hdr = h0 ++ (hdr.drop 144).take 16 ++ (hdr.drop 160).take 16 ++ h1 ++ h2 ++ h3 ++ hdr.drop 2352 := by
    conv_lhs => rw [← List.take_append_drop 144 hdr, hDropSplit (a := 144) (b := 16),
      hDropSplit (a := 160) (b := 16), hDropSplit (a := 176) (b := 2000),
      hDropSplit (a := 2176) (b := 8), hDropSplit (a := 2184) (b := 168)]
    simp [h0, h1, h2, h3, List.append_assoc]
  have hMidEq : h1 ++ h2 ++ h3 = (hdr.drop 176).take 2176 := by
    have hD : hdr.drop 176 = (h1 ++ h2 ++ h3) ++ hdr.drop 2352 := by
      conv_lhs => rw [hDropSplit (a := 176) (b := 2000), hDropSplit (a := 2176) (b := 8), hDropSplit (a := 2184) (b := 168)]
      simp [h1, h2, h3, List.append_assoc]
    rw [hD, List.take_append_of_le_length (by simp [hL1, hL2, hL3]), List.take_of_length_le (by simp [hL1, hL2, hL3])]
  refine ⟨by conv_lhs => rw [hHdrEq]
             exact hJoin7 _ _ _ _ _ _ _ hL0 (by simp [hLen]) (by simp [hLen]) hL1 hL2 hL3 (by simp [hLen]),
    hJoin7 _ _ _ _ _ _ _ hL0 h144 h160 hL1 hL2 hL3 hSpill, by simp [hdrOut, hL0, h144, h160, hL1, hL2, hL3, hSpill],
    fun off w hw => by
      rw [show hdrOut = h0 ++ (new144 ++ new160 ++ h1 ++ h2 ++ h3 ++ newSpill) by simp [hdrOut, List.append_assoc],
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hL0]; omega),
        show h0 = hdr.take 144 from rfl, List.drop_take, List.take_take, Nat.min_eq_left (by omega)],
    by rw [show hdrOut = h0 ++ (new144 ++ (new160 ++ h1 ++ h2 ++ h3 ++ newSpill)) by simp [hdrOut, List.append_assoc],
        ← hL0, List.drop_left, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)],
    by have hPL : (h0 ++ new144).length = 160 := by simp [hL0, h144]
       rw [show hdrOut = (h0 ++ new144) ++ (new160 ++ (h1 ++ h2 ++ h3 ++ newSpill)) by simp [hdrOut, List.append_assoc],
         ← hPL, List.drop_left, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)],
    fun off w hGe hLe => by
      have hPL : (h0 ++ new144 ++ new160).length = 176 := by simp [hL0, h144, h160]
      have hML : (h1 ++ h2 ++ h3).length = 2176 := by simp [hL1, hL2, hL3]
      rw [show hdrOut = (h0 ++ new144 ++ new160) ++ ((h1 ++ h2 ++ h3) ++ newSpill) by simp [hdrOut, List.append_assoc],
        List.drop_append, List.drop_eq_nil_of_le (by rw [hPL]; omega), List.nil_append, hPL,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop, hML]; omega),
        hMidEq, List.drop_take, List.take_take, List.drop_drop, show 176 + (off - 176) = off by omega, Nat.min_eq_left (by omega)]⟩

private theorem kdec_arr4_getD {α : Type} (a0 a1 a2 a3 d : α) :
    #[a0, a1, a2, a3].getD 0 d = a0 ∧
    #[a0, a1, a2, a3].getD 1 d = a1 ∧
    #[a0, a1, a2, a3].getD 2 d = a2 ∧
    #[a0, a1, a2, a3].getD 3 d = a3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem kdec_cpaDec_msg_eq
    (skBs ctBs : List (BitVec 8)) (hSkLen : skBs.length = 3168) :
    let sP : Fin 4 → Poly16 := fun i =>
      (byteDecodeRaw 12 ((skBs.drop (384 * i.val)).take 384)).map (BitVec.ofNat 16)
    let uP : Fin 4 → Poly16 := fun i => kdecUHatPoly ctBs i.val
    let vP : Poly16 := (decodeAndDecompress 5 ((ctBs.drop 1408).take 160)).map (BitVec.ofNat 16)
    let dot16 := HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
      (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
        (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
          (CryptoGames.MLKEM.neonPolyNttMul16 (sP 0) (uP 0))
          (CryptoGames.MLKEM.neonPolyNttMul16 (sP 1) (uP 1)))
        (CryptoGames.MLKEM.neonPolyNttMul16 (sP 2) (uP 2)))
      (CryptoGames.MLKEM.neonPolyNttMul16 (sP 3) (uP 3))
    (∀ i : Fin 4,
      Ntt1024Deser12Base.polyPairPrefixBytes
        (Ntt1024Deser12Base.deser12RawPairAt ((skBs.drop (384 * i.val)).take 384)) 16 =
      Ntt1024FwdBase.poly32Bytes (PV (sP i))) ∧
    dot16.size = 256 ∧
    vP.size = 256 ∧
    HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 vP ∧
    HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents vP (decodeAndDecompress 5 ((ctBs.drop 1408).take 160)) ∧
    HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 8704 dot16 ∧
    HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresentsMontInv dot16
      (vecDotNtt 4
        #[byteDecodeMod 12 ((skBs.drop 0).take 384),
          byteDecodeMod 12 ((skBs.drop 384).take 384),
          byteDecodeMod 12 ((skBs.drop 768).take 384),
          byteDecodeMod 12 ((skBs.drop 1152).take 384)]
        #[polyNtt (decodeAndDecompress 11 ((ctBs.drop 0).take 352)),
          polyNtt (decodeAndDecompress 11 ((ctBs.drop 352).take 352)),
          polyNtt (decodeAndDecompress 11 ((ctBs.drop 704).take 352)),
          polyNtt (decodeAndDecompress 11 ((ctBs.drop 1056).take 352))]) := by
  intro sP uP vP dot16
  have hS : ∀ i : Fin 4, HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 (sP i) ∧
      HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (sP i) (byteDecodeMod 12 ((skBs.drop (384 * i.val)).take 384)) :=
    fun i => Decaps768DecodePure.byteDecodeRaw12_poly16_spec _
  have hU : ∀ i : Fin 4, HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 (uP i) ∧
      HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (uP i) (polyNtt (decodeAndDecompress 11 ((ctBs.drop (352 * i.val)).take 352))) := fun i => by
    have hD := HookDischarge.CryptoMlKem.Poly.Compress.decodeAndDecompress_poly16_spec (d := 11) ((ctBs.drop (352 * i.val)).take 352) (by omega)
      (fun j hj => HookDischarge.CryptoMlKem.Poly.Serialize.Decode1.byteDecodeRaw_lt_two_pow 11 (by omega) _ j hj)
    have hN := HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNtt16_spec hD.1 hD.2 (Decaps768DecodePure.decodeAndDecompress_size 11 _)
    exact ⟨⟨hN.2.1.1, fun j hj => by have hB : -1664 ≤ ((uP i).getD j 0#16).toInt ∧ ((uP i).getD j 0#16).toInt ≤ 1664 := hN.2.1.2 j hj; omega⟩, hN.2.2⟩
  have hV := HookDischarge.CryptoMlKem.Poly.Compress.decodeAndDecompress_poly16_spec (d := 5) ((ctBs.drop 1408).take 160) (by omega)
    (fun j hj => HookDischarge.CryptoMlKem.Poly.Serialize.Decode1.byteDecodeRaw_lt_two_pow 5 (by omega) _ j hj)
  let fa := #[byteDecodeMod 12 ((skBs.drop 0).take 384), byteDecodeMod 12 ((skBs.drop 384).take 384),
              byteDecodeMod 12 ((skBs.drop 768).take 384), byteDecodeMod 12 ((skBs.drop 1152).take 384)]
  let fb := #[polyNtt (decodeAndDecompress 11 ((ctBs.drop 0).take 352)),
              polyNtt (decodeAndDecompress 11 ((ctBs.drop 352).take 352)),
              polyNtt (decodeAndDecompress 11 ((ctBs.drop 704).take 352)),
              polyNtt (decodeAndDecompress 11 ((ctBs.drop 1056).take 352))]
  have hFa := kdec_arr4_getD
    (byteDecodeMod 12 ((skBs.drop 0).take 384)) (byteDecodeMod 12 ((skBs.drop 384).take 384))
    (byteDecodeMod 12 ((skBs.drop 768).take 384)) (byteDecodeMod 12 ((skBs.drop 1152).take 384)) CryptoGames.MLKEM.zeroPoly
  have hFb := kdec_arr4_getD
    (polyNtt (decodeAndDecompress 11 ((ctBs.drop 0).take 352)))
    (polyNtt (decodeAndDecompress 11 ((ctBs.drop 352).take 352)))
    (polyNtt (decodeAndDecompress 11 ((ctBs.drop 704).take 352)))
    (polyNtt (decodeAndDecompress 11 ((ctBs.drop 1056).take 352))) CryptoGames.MLKEM.zeroPoly
  have hS0 : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (sP 0) (fa.getD 0 CryptoGames.MLKEM.zeroPoly) := by
    rw [hFa.1]; exact (show 384 * (0 : Fin 4).val = 0 from rfl) ▸ (hS 0).2
  have hS1 : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (sP 1) (fa.getD 1 CryptoGames.MLKEM.zeroPoly) := by
    rw [hFa.2.1]; exact (show 384 * (1 : Fin 4).val = 384 from rfl) ▸ (hS 1).2
  have hS2 : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (sP 2) (fa.getD 2 CryptoGames.MLKEM.zeroPoly) := by
    rw [hFa.2.2.1]; exact (show 384 * (2 : Fin 4).val = 768 from rfl) ▸ (hS 2).2
  have hS3 : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (sP 3) (fa.getD 3 CryptoGames.MLKEM.zeroPoly) := by
    rw [hFa.2.2.2]; exact (show 384 * (3 : Fin 4).val = 1152 from rfl) ▸ (hS 3).2
  have hU0 : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (uP 0) (fb.getD 0 CryptoGames.MLKEM.zeroPoly) := by
    rw [hFb.1]; exact (show 352 * (0 : Fin 4).val = 0 from rfl) ▸ (hU 0).2
  have hU1 : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (uP 1) (fb.getD 1 CryptoGames.MLKEM.zeroPoly) := by
    rw [hFb.2.1]; exact (show 352 * (1 : Fin 4).val = 352 from rfl) ▸ (hU 1).2
  have hU2 : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (uP 2) (fb.getD 2 CryptoGames.MLKEM.zeroPoly) := by
    rw [hFb.2.2.1]; exact (show 352 * (2 : Fin 4).val = 704 from rfl) ▸ (hU 2).2
  have hU3 : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (uP 3) (fb.getD 3 CryptoGames.MLKEM.zeroPoly) := by
    rw [hFb.2.2.2]; exact (show 352 * (3 : Fin 4).val = 1056 from rfl) ▸ (hU 3).2
  have hDot := HookDischarge.CryptoMlKem.Poly.NttMul.neonVecDotNtt4_spec
    (fa := fa) (fb := fb)
    (hS 0).1 (hS 1).1 (hS 2).1 (hS 3).1 (hU 0).1 (hU 1).1 (hU 2).1 (hU 3).1
    hS0 hS1 hS2 hS3 hU0 hU1 hU2 hU3
  have hDeser : ∀ i : Fin 4,
      Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt ((skBs.drop (384 * i.val)).take 384)) 16 =
      Ntt1024FwdBase.poly32Bytes (PV (sP i)) := fun i => by
    have hILt := i.isLt
    have hSlLen : 384 ≤ ((skBs.drop (384 * i.val)).take 384).length := by simp [hSkLen]; omega
    have hPair : ∀ c (hc : c < 16), Ntt1024Deser12Base.deser12RawPairAt ((skBs.drop (384 * i.val)).take 384) c =
        (PV (sP i) ⟨2 * c, by omega⟩, PV (sP i) ⟨2 * c + 1, by omega⟩) := fun c hc => by
      have hSzS : (byteDecodeRaw 12 ((skBs.drop (384 * i.val)).take 384)).size = 256 := Decaps768DecodePure.byteDecodeRaw_size 12 _
      refine Prod.ext (HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16 fun j => ?_) (HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16 fun j => ?_)
      · rw [Ntt1024Deser12Base.lane16_deser12RawPairAt_fst _ c hc hSlLen j, HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128, show 8 * (2 * c) + j.val = 16 * c + j.val by omega]
        simp only [sP, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (by rw [hSzS]; omega : 16 * c + j.val < (byteDecodeRaw 12 ((skBs.drop (384 * i.val)).take 384)).size), Option.map_some, Option.getD_some]
      · rw [Ntt1024Deser12Base.lane16_deser12RawPairAt_snd _ c hc hSlLen j, HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128, show 8 * (2 * c + 1) + j.val = 16 * c + (8 + j.val) by omega]
        simp only [sP, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (by rw [hSzS]; omega : 16 * c + (8 + j.val) < (byteDecodeRaw 12 ((skBs.drop (384 * i.val)).take 384)).size), Option.map_some, Option.getD_some]
    have hEqP : ∀ n ≤ 16, Ntt1024Deser12Base.polyPairPrefixBytes (Ntt1024Deser12Base.deser12RawPairAt ((skBs.drop (384 * i.val)).take 384)) n =
        Ntt1024Deser12Base.polyPairPrefixBytes (fun c => (PV (sP i) ⟨(2 * c) % 32, Nat.mod_lt _ (by omega)⟩, PV (sP i) ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by omega)⟩)) n := by
      intro n hn; induction n with
      | zero => rfl
      | succ k ih => simp only [Ntt1024Deser12Base.polyPairPrefixBytes_succ, ih (by omega), hPair k (by omega), Nat.mod_eq_of_lt (by omega : 2 * k < 32), Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 32)]
    rw [hEqP 16 (le_refl _)]; exact kdec_polyPairPrefixBytes_16_eq_poly32Bytes (sP i)
  exact ⟨hDeser, hDot.1.1, hV.1.1, hV.1, hV.2, hDot.1, hDot.2⟩

private theorem kdec_ptsTo_split4_512 (ab0 : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8))
    (h0 : b0.length = 512) (h1 : b1.length = 512) (h2 : b2.length = 512) (h3 : b3.length = 512) :
    ptsTo (ab0 + 4288#64) .full (b0 ++ b1 ++ b2 ++ b3) =
      (ptsTo (ab0 + 4288#64) .full b0 ∗ ptsTo (ab0 + 4800#64) .full b1 ∗
       ptsTo (ab0 + 5312#64) .full b2 ∗ ptsTo (ab0 + 5824#64) .full b3) := by
  have hCat : b0 ++ b1 ++ b2 ++ b3 = b0 ++ (b1 ++ (b2 ++ b3)) := by simp [List.append_assoc]
  rw [hCat]
  rw [ptsTo_append (by simp [h0, h1, h2, h3]), h0]
  rw [ptsTo_append (by simp [h1, h2, h3]), h1]
  rw [ptsTo_append (by simp [h2, h3]), h2]
  simp only [BitVec.add_assoc, show (4288#64 : BitVec 64) + 512#64 = 4800#64 from rfl,
    show (4800#64 : BitVec 64) + 512#64 = 5312#64 from rfl,
    show (5312#64 : BitVec 64) + 512#64 = 5824#64 from rfl]

private theorem kdec_uhat_split4 (ab0 : BitVec 64) (ctBs : List (BitVec 8)) :
    ptsTo (ab0 + 4288#64) .full (kdecUHatPrefixBytes ctBs 4) =
      (ptsTo (ab0 + 4288#64) .full (Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs 0))) ∗
       ptsTo (ab0 + 4800#64) .full (Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs 1))) ∗
       ptsTo (ab0 + 5312#64) .full (Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs 2))) ∗
       ptsTo (ab0 + 5824#64) .full (Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs 3)))) := by
  have hUnf : kdecUHatPrefixBytes ctBs 4 =
      Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs 0)) ++
      Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs 1)) ++
      Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs 2)) ++
      Ntt1024FwdBase.poly32Bytes (PV (kdecUHatPoly ctBs 3)) := by
    dsimp only [kdecUHatPrefixBytes]
    rw [List.nil_append]
  rw [hUnf]
  exact kdec_ptsTo_split4_512 ab0 _ _ _ _
    (Ntt1024FwdBase.poly32Bytes_length _) (Ntt1024FwdBase.poly32Bytes_length _)
    (Ntt1024FwdBase.poly32Bytes_length _) (Ntt1024FwdBase.poly32Bytes_length _)

end

/-- `kyberDecCpaDecMsg` always has length 32 bytes. -/
public theorem kyberDecCpaDecMsg_length (skBs ctBs : List (BitVec 8)) :
    (kyberDecCpaDecMsg skBs ctBs).length = 32 :=
  HookDischarge.CryptoMlKem.MlKemCorrectProofs.compressAndEncode_length 1 _

/-- Top-level CPA-PKE decryption theorem (`b0..b76 → b77`) for `mlkemV5KyberDec_l1`:
    computes `m' = kyberDecCpaDecMsg skBs ctBs` at `ab 0 + 28496#64` (32 B), preserves
    the header pointer/constant spills in `KyberDecCpaDecStack`, and hands off to block `77`
    with `kyberDecB77Args (ab 0) skPtr ctPtr`. -/
public theorem kyberDecV5_cpaDec_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr skPtr ctPtr ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr
     ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr : BitVec 64}
    {dqSk dqCt dqZ : Dfrac} {skBs ctBs : List (BitVec 8)} {F : SepProp}
    (hCalls : KyberDecCpaDecCallsOk envCtx dqCt)
    (hSyms : KyberDecCpaDecSymsOk envCtx ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr
      ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkLen : skBs.length = 3168)
    (hCtBnd : ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hCtLen : ctBs.length = 1568)
    (hNext : ∀ stack m',
      KyberDecCpaDecStack (ab 0) sretPtr skPtr ctPtr skBs ctBs m' stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗
       KyberDecCpaDecRoMem ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr
         ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr dqZ ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 77 (kyberDecB77Args (ab 0) skPtr ctPtr) []) :
    (ptsToUninit (ab 0) 34800 ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗
     KyberDecCpaDecRoMem ro2110Ptr ro2120Ptr ro2130Ptr zetasPtr
       ro2140Ptr ro2150Ptr ro2160Ptr ro2170Ptr dqZ ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 0 [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr] [] := by
  set sP : Fin 4 → Poly16 := fun i => (byteDecodeRaw 12 ((skBs.drop (384 * i.val)).take 384)).map (BitVec.ofNat 16)
  set uP : Fin 4 → Poly16 := fun i => kdecUHatPoly ctBs i.val
  set vP : Poly16 := (decodeAndDecompress 5 ((ctBs.drop 1408).take 160)).map (BitVec.ofNat 16)
  set dot16 : Poly16 := HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
    (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
      (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
        (CryptoGames.MLKEM.neonPolyNttMul16 (sP 0) (uP 0))
        (CryptoGames.MLKEM.neonPolyNttMul16 (sP 1) (uP 1)))
      (CryptoGames.MLKEM.neonPolyNttMul16 (sP 2) (uP 2)))
    (CryptoGames.MLKEM.neonPolyNttMul16 (sP 3) (uP 3))
  have ⟨hDeserS, hDotSz, _, hVB, hVR, hDotB, hDotR⟩ := kdec_cpaDec_msg_eq skBs ctBs hSkLen
  dsimp only [KyberDecCpaDecRoMem]
  have hZetasEq : lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes = Decaps768Defs.zetasAtom.bytes := rfl
  rw [hZetasEq]
  refine kdec_use (kdec_stage1_b0_to_b9 (dqSk := dqSk) hAb hCalls hSyms.sym1 hSkLen
    fun hdr uBuf scr13 vBuf accBuf s3 p1 p2 p3 p4 p5 p6 hHdrS1 hUBuf hScr13 hVBuf hAccBuf hS3 hP1 hP2 hP3 hP4 hP5 hP6 => ?_)
  have hD0 := hDeserS 0; have hD1 := hDeserS 1; have hD2 := hDeserS 2; have hD3 := hDeserS 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Nat.mul_zero, List.drop_zero,
    show (384 : Nat) * 1 = 384 from rfl, show (384 : Nat) * 2 = 768 from rfl, show (384 : Nat) * (3 : Fin 4).val = 1152 from rfl] at hD0 hD1 hD2 hD3
  rw [hD0, hD1, hD2, hD3,
    show ptsTo (ab 0 + 4288#64) .full uBuf = (ptsTo (ab 0 + 4288#64) .full (uBuf.take 512) ∗ ptsTo (ab 0 + 4800#64) .full (uBuf.drop 512)) by
      rw [ptsTo_split_prefix _ uBuf 512 (by omega) (by omega), BitVec.add_assoc]; rfl,
    show ptsTo (ab 0 + 28496#64) .full accBuf = (ptsTo (ab 0 + 28496#64) .full (accBuf.take 32) ∗ ptsTo (ab 0 + 28528#64) .full (accBuf.drop 32)) by
      rw [ptsTo_split_prefix _ accBuf 32 (by omega) (by omega), BitVec.add_assoc]; rfl]
  refine kdec_use (kdec_stage2_b9_to_b33 (dqZ := dqZ) (scr0 := Ntt1024FwdBase.poly32Bytes (PV (sP 3)))
    (u0 := uBuf.take 512) (acc32 := accBuf.take 32) hAb hCtBnd hCtLen hCalls hSyms.sym3 hSyms.sym4 hSyms.sym6 hHdrS1
    (Ntt1024FwdBase.poly32Bytes_length _) hScr13 hS3 (by simp [hUBuf]) (by simp [hAccBuf])
    fun hdr2 u0' acc32' hHdrS2 hU0' hAcc32' => ?_)
  have hJoinU2 : (ptsTo (ab 0 + 4288#64) .full u0' ∗ ptsTo (ab 0 + 4800#64) .full (uBuf.drop 512)) =
      ptsTo (ab 0 + 4288#64) .full (u0' ++ uBuf.drop 512) := by rw [ptsTo_append (by simp [hU0', hUBuf]), hU0', BitVec.add_assoc]; rfl
  have hJoinAcc2 : (ptsTo (ab 0 + 28496#64) .full acc32' ∗ ptsTo (ab 0 + 28528#64) .full (accBuf.drop 32)) =
      ptsTo (ab 0 + 28496#64) .full (acc32' ++ accBuf.drop 32) := by rw [ptsTo_append (by simp [hAcc32', hAccBuf]), hAcc32', BitVec.add_assoc]; rfl
  refine kdec_use (kdec_step_b33 (uBuf := u0' ++ uBuf.drop 512) hAb hCalls hHdrS2 (by simp [hU0', hUBuf]) (kdecUHatPrefixBytes_length ctBs 4) hVBuf
    fun vBuf' hVBuf' => ?_) (by rw [← hJoinU2]; sep_perm)
  set scrU := kdecUHatPrefixBytes ctBs 4
  have hScrULen : scrU.length = 2048 := kdecUHatPrefixBytes_length ctBs 4
  rw [show ptsTo (ab 0 + 14560#64) .full scrU = (ptsTo (ab 0 + 14560#64) .full (scrU.take 32) ∗
      ptsTo (ab 0 + 14592#64) .full ((scrU.drop 32).take 480) ∗ ptsTo (ab 0 + 15072#64) .full (scrU.drop 512)) by
    simpa only [BitVec.add_assoc, show (14560#64 : BitVec 64) + 32#64 = 14592#64 from rfl,
      show (14560#64 : BitVec 64) + 512#64 = 15072#64 from rfl] using
      ptsTo_split_slice (base := ab 0 + 14560#64) (dq := .full) (bs := scrU) (off := 32) (len := 480) (by omega) (by omega)]
  refine kdec_use (kdec_step_b34 (scr32 := scrU.take 32) hAb hCtBnd hCalls hCtLen (by simp [hScrULen]) hVBuf' fun scr32' hScr32' => ?_)
  dsimp only
  have hJoinScr0 : (ptsTo (ab 0 + 14560#64) .full scr32' ∗ ptsTo (ab 0 + 14592#64) .full ((scrU.drop 32).take 480)) =
      ptsTo (ab 0 + 14560#64) .full (scr32' ++ (scrU.drop 32).take 480) := by rw [ptsTo_append (by simp [hScr32', hScrULen]), hScr32', BitVec.add_assoc]; rfl
  have hSplitHdr := kdec_hdr_split_rejoin (ab 0) hdr2 cst16_off2150Atom.bytes cst16_off2140Atom.bytes
    (hdr2.drop 2352) hHdrS2.s1.len (by decide) (by decide) (by simp [hHdrS2.s1.len])
  have hSk384Slice : (hdr2.drop 2176).take 8 = AsmCore.leBytes64 (skPtr + 384#64) := hHdrS2.s1.sk384_eq rfl
  rw [hSplitHdr.1, hSk384Slice, kdec_uhat_split4 (ab 0) ctBs]
  refine kdec_use (kdec_stage3b_b35_to_b45 (dqZ := dqZ) (sP := sP) (uP := uP)
    (spillBs := hdr2.drop 2352) (accBs := acc32' ++ accBuf.drop 32) (scr0 := scr32' ++ (scrU.drop 32).take 480)
    hSyms.sym8 (by simp [hHdrS2.s1.len]) (by simp [hAcc32', hAccBuf]) (by simp [hScr32', hScrULen])
    fun spill1 scr0_1 hSpill1 hScr0_1 => ?_) (by rw [← hJoinAcc2, ← hJoinScr0]; sep_perm)
  dsimp only
  refine kdec_use (kdec_step_b45 hSyms ?_)
  refine kdec_use (kdec_step_b46 (dqZ := dqZ) hDotSz ?_)
  refine kdec_use (kdec_step_b47 (skPtr := skPtr) (old160 := (hdr2.drop 160).take 16) hSyms (by simp [hHdrS2.s1.len]) ?_)
  refine kdec_use (kdec_step_b48 (dqZ := dqZ) (s1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true dot16).1)
    (Decaps768InvNttPure.neonInvNttStage16_size hDotSz (by omega) (by decide)) ?_)
  refine kdec_use (kdec_step_b49_to_b74 (old144 := (hdr2.drop 144).take 16) hCalls hAb hDotSz (by simp [hHdrS2.s1.len]) hSpill1 hScr0_1
    fun spillOut hSpillOut => ?_)
  refine kdec_use (kdec_step_b74 (vPoly := vP) (invW := CryptoGames.MLKEM.neonInvNttMontgomery16 dot16) ?_)
  dsimp only
  set diff16 := Decaps768CpaDecPure.cpaDecDiff16 vP (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16)
  refine kdec_use (kdec_step_b75 (diffBs := Ntt1024FwdBase.poly32Bytes (PV diff16))
    (accBs := Ntt1024FwdBase.poly32Bytes (PV (CryptoGames.MLKEM.neonInvNttMontgomery16 dot16)))
    hCalls hAb hSyms.sym13 hSyms.sym14 (Ntt1024FwdBase.poly32Bytes_length _) (Ntt1024FwdBase.poly32Bytes_length _) ?_)
  refine kdec_use (kdec_step_b76 (diff16 := diff16) (outInit := List.replicate 32 0#8) (List.length_replicate ..) ?_)
  dsimp only
  set m' := ((List.range 16).map (Decaps768CpaDecPure.ser1ChunkAt diff16)).flatten
  have hMDef : m' = kyberDecCpaDecMsg skBs ctBs :=
    kdec_cpaDec_compress1_eq_polySub_k4 hVB hVR hDotB hDotR (HookDischarge.CryptoMlKem.Poly.InvNtt.vecDotNtt_canonical 4 _ _)
  have hMLen : m'.length = 32 := by rw [hMDef]; exact kyberDecCpaDecMsg_length skBs ctBs
  have hRejHdr := kdec_hdr_split_rejoin (ab 0) hdr2 cst16_off2150Atom.bytes cst16_off2140Atom.bytes spillOut hHdrS2.s1.len (by decide) (by decide) hSpillOut
  set hdrOut := hdr2.take 144 ++ cst16_off2150Atom.bytes ++ cst16_off2140Atom.bytes ++
    (hdr2.drop 176).take 2000 ++ (hdr2.drop 2176).take 8 ++ (hdr2.drop 2184).take 168 ++ spillOut
  set scrOut := Ntt1024FwdBase.poly32Bytes (PV diff16) ++ scrU.drop 512
  set accOut := m' ++ (Ntt1024FwdBase.poly32Bytes (PV diff16)).drop 32
  have hJoinScrOut : (ptsTo (ab 0 + 14560#64) .full (Ntt1024FwdBase.poly32Bytes (PV diff16)) ∗
      ptsTo (ab 0 + 15072#64) .full (scrU.drop 512)) = ptsTo (ab 0 + 14560#64) .full scrOut := by
    rw [ptsTo_append (by simp [Ntt1024FwdBase.poly32Bytes_length, hScrULen]), Ntt1024FwdBase.poly32Bytes_length, BitVec.add_assoc]; rfl
  have hJoinAccOut : (ptsTo (ab 0 + 28496#64) .full m' ∗
      ptsTo (ab 0 + 28528#64) .full ((Ntt1024FwdBase.poly32Bytes (PV diff16)).drop 32)) =
      ptsTo (ab 0 + 28496#64) .full accOut := by
    rw [ptsTo_append (by simp [hMLen, Ntt1024FwdBase.poly32Bytes_length]), hMLen, BitVec.add_assoc]; rfl
  have hJoin15 := kdec_stack_join15 (ab 0) hdrOut p1 scrU p2 scrOut p3 (Ntt1024FwdBase.poly32Bytes (PV vP)) p4 accOut p5
    (Ntt1024FwdBase.poly32Bytes (PV (sP 0))) (Ntt1024FwdBase.poly32Bytes (PV (sP 1)))
    (Ntt1024FwdBase.poly32Bytes (PV (sP 2))) (Ntt1024FwdBase.poly32Bytes (PV (sP 3))) p6
    hRejHdr.2.2.1 hP1 hScrULen hP2 (by simp [scrOut, Ntt1024FwdBase.poly32Bytes_length, hScrULen]) hP3
    (Ntt1024FwdBase.poly32Bytes_length _) hP4 (by simp [accOut, hMLen, Ntt1024FwdBase.poly32Bytes_length]) hP5
    (Ntt1024FwdBase.poly32Bytes_length _) (Ntt1024FwdBase.poly32Bytes_length _)
    (Ntt1024FwdBase.poly32Bytes_length _) (Ntt1024FwdBase.poly32Bytes_length _) hP6
  set stack := hdrOut ++ p1 ++ scrU ++ p2 ++ scrOut ++ p3 ++ Ntt1024FwdBase.poly32Bytes (PV vP) ++
    p4 ++ accOut ++ p5 ++ Ntt1024FwdBase.poly32Bytes (PV (sP 0)) ++ Ntt1024FwdBase.poly32Bytes (PV (sP 1)) ++
    Ntt1024FwdBase.poly32Bytes (PV (sP 2)) ++ Ntt1024FwdBase.poly32Bytes (PV (sP 3)) ++ p6
  have hStackInv : KyberDecCpaDecStack (ab 0) sretPtr skPtr ctPtr skBs ctBs m' stack :=
    have hLow := hRejHdr.2.2.2.1; have hMid := hRejHdr.2.2.2.2.2.2; have hSt := hJoin15.2.1
    { len := hJoin15.1
      sretPtr_eq := by rw [hSt 128 8 (by omega), hLow 128 8 (by omega)]; exact hHdrS2.s1.sretPtr_eq
      ctPtr_eq := by rw [hSt 136 8 (by omega), hLow 136 8 (by omega)]; exact hHdrS2.ctPtr_eq
      ro2150_eq := by rw [hSt 144 16 (by omega)]; exact hRejHdr.2.2.2.2.1
      ro2140_eq := by rw [hSt 160 16 (by omega)]; exact hRejHdr.2.2.2.2.2.1
      ptr264_eq := by rw [hSt 264 8 (by omega), hMid 264 8 (by omega) (by omega)]; exact hHdrS2.s1.ptr264_eq
      ro2130_eq := by rw [hSt 384 16 (by omega), hMid 384 16 (by omega) (by omega), (hHdrS2.fwd_consts 384 0x07060706030203020504050401000100#128 (by decide)).2.2]; decide
      ro2120_eq := by rw [hSt 400 16 (by omega), hMid 400 16 (by omega) (by omega), (hHdrS2.fwd_consts 400 0x03020302030203020100010001000100#128 (by decide)).2.2]; decide
      hpkPtr_eq := by rw [hSt 2128 8 (by omega), hMid 2128 8 (by omega) (by omega)]; exact hHdrS2.s1.hpkPtr_eq
      zPtr_eq := by rw [hSt 2160 8 (by omega), hMid 2160 8 (by omega) (by omega)]; exact hHdrS2.s1.zPtr_eq
      sk384Ptr_eq := by rw [hSt 2176 8 (by omega), hMid 2176 8 (by omega) (by omega)]; exact hHdrS2.s1.sk384_eq rfl
      skPtr_eq := by rw [hSt 2192 8 (by omega), hMid 2192 8 (by omega) (by omega)]; exact hHdrS2.s1.skPtr_eq
      ro2110_eq := by rw [hSt 2208 16 (by omega), hMid 2208 16 (by omega) (by omega)]; exact hHdrS2.s1.ro2110_eq rfl
      mPrime_eq := by rw [hJoin15.2.2.1, show accOut.take 32 = m' by rw [← hMLen]; exact List.take_left]
      mPrime_def := hMDef }
  exact kdec_use (hNext stack m' hStackInv)
    (by dsimp only [KyberDecCpaDecRoMem]
        rw [hZetasEq, ← hJoin15.2.2.2, ← hJoinScrOut, ← hJoinAccOut, hRejHdr.2.1,
            kdec_uhat_split4 (ab 0) ctBs, hSk384Slice]; sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5CpaDec
