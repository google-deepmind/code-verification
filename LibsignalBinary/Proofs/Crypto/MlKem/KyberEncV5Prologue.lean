/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberEncDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Phase 1 for `neon::kyber_encapsulate` (`b0..b10` -> `b11`)

Steps `mlkemV5KyberEnc_l1` under `keptAllocaPlan 32992` from entry block `0`
(`args = [sretPtr, pkPtr, randPtr]`) through:
- `b0` ops `0..70`: 8 stack-probe zero stores at `ab 0 + {28896, 24800, 20704, 16608, 12512, 8416,
  4320, 224}`, spilling `sretPtr` (`+8`) and `ab 0 + 29160` (`+232`), packing descriptor
  `(randPtr, 32, randPtr, 32)` at `+12880`, calling `keccak2<136, 0x06>` (`sym 0`, `ccId 1`) to
  compute `m = H(rand)` into `+28896` and `+2608`, and materializing the remaining uninit stack
  slices at `b0` op `71` (`Op.load .w8`);
- `b0` ops `71..139`, `b1`, `b2` ops `0..27`: copying `m = H(rand)` as bytes into `stack[2480..2512)`
  and as zero-extended `u32`s (in compiler spill permutation `kyberEncMWordOffs`) into
  `stack[16..144)`, preparing the `pk` (`1568` B) descriptor at `+12880`, and zeroing
  `+32944..32976`;
- `b2` ops `28..130` + `b3`: calling `keccak2<136, 0x06>` (`sym 0`, `ccId 1`) to compute `H(pk)`
  at `+32944` and `+2608`, copying `H(pk)` to `+2512..2544`, calling `keccak2<72, 0x06>`
  (`sym 1`, `ccId 1`) on `m || H(pk)` (`+2480..2544`) to compute `K_bar || coins = G(m || H(pk))`
  and copying it to `+2544..2608`, calling `memset` (`sym 2`, `ccId 1`) to zero `stack[12880..23120)`
  (`10240` B), zeroing `stack[23120..23152)` (`32` B) and `stack[2608..3120)` (`512` B), and loading
  `cst16_off2540` (`sym 3`);
- `b4..b10`: four 16-iteration NEON 12-bit mod-`3329` deserialization loops unpacking `pk[0..1536)`
  into `t_hat[0..2]` at `stack[21072..22608)` (via three 512-byte `memcpy` calls at `sym 4`, `ccId 1`
  in `b5`, `b7`, `b9`) and `t_hat[3]` in `stack[2608..3120)`, handing off to block `11` with
  `kyberEncB11Args (ab 0) pkPtr` and `KyberEncPhase1Stack`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Prologue
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (leBytes32 leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AsmCore (word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append ptsTo_uninit_of_full
  ptsToUninit ptsToUninit_split bupd_intro)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (sha3_256List sha3_512List)
open CryptoGames.MLKEM (Poly16 byteDecodeMod)
open GeneratedLean.VDec.MlKemV5KyberEncDecomp (mlkemV5KyberEnc_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3b70Vec poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBuf.Matches SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim symBufsMatch_cons_elim symBases symBases_agree
  lookupNat disjointRange isDfracFull symEnvGet stepMlKemPure stepMlKemOps stepMlKemOpsFast
  strictHead strictList keptAllocaPlan
  bufFuncMReaches_of_stepMlKemOps arm64WpFuncM_of_stepMlKemOpsFast
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufReaches_keptAllocaPlan
  wpOps_cons_pure_val_arm64 wpOps_cons_load_materialize_arm64 wpOps_cons_store_uninit_arm64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length
)

/-! ## 1. Public Callee Contracts, `kyberEncB11Args`, & Phase-1 Stack Invariant -/

/-- External `keccak2<136, 0x06>` (`SHA3-256`) contract at `(sym := 0, ccId := 1)` for single-buffer
    hashes (`m = H(rand)` and `H(pk)`), accepting either `ptsToUninit` or initialized `ptsTo`
    outputs via `|==> ptsToUninit`. -/
@[expose] def KyberEncKeccak136_06Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dq : Dfrac) (msgPtr : BitVec 64) (msg : List (BitVec 8)),
    msg.length < 2 ^ 32 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64,
        (ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msg.length) ++
            leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msg.length)) ∗
          ptsTo msgPtr dq msg ∗
          (|==> ptsToUninit out0Ptr 32) ∗
          (|==> ptsToUninit out1Ptr 32)) ⊢
          spec.pre [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 out1Ptr]) ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 out1Ptr] rets ⊢
          ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msg.length) ++
            leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msg.length)) ∗
          ptsTo msgPtr dq msg ∗
          ptsTo out0Ptr .full (sha3_256List msg) ∗
          ptsTo out1Ptr .full (sha3_256List msg) ∗
          ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0]⌝)

/-- External `keccak2<72, 0x06>` (`SHA3-512`) contract at `(sym := 1, ccId := 1)` for 64-byte
    single-buffer hashes (`G(m || H(pk))`) overwriting initialized 64-byte output slices. -/
@[expose] def KyberEncKeccak72_06Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (msgPtr : BitVec 64) (msg oldOut0 oldOut1 : List (BitVec 8)),
    msg.length = 64 → oldOut0.length = 64 → oldOut1.length = 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64,
        (ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
          ptsTo msgPtr .full msg ∗
          ptsTo out0Ptr .full oldOut0 ∗
          ptsTo out1Ptr .full oldOut1) ⊢
          spec.pre [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 out1Ptr]) ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 out1Ptr] rets ⊢
          ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
          ptsTo msgPtr .full msg ∗
          ptsTo out0Ptr .full (sha3_512List msg) ∗
          ptsTo out1Ptr .full (sha3_512List msg) ∗
          ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0]⌝)

/-- External `memset` contract at `(sym := 2, ccId := 1)` for 10240-byte zero-fills. -/
@[expose] def KyberEncMemsetOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 10240 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 10240 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 10240#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 10240#64] rets ⊢
          ptsTo dst .full (List.replicate 10240 0#8) ∗ ⌜rets = [.int .w64 dst]⌝)

/-- External `memcpy` contract at `(sym := 4, ccId := 1)` for 512-byte full-ownership copies. -/
@[expose] def KyberEncMemcpyOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dstBs srcBs : List (BitVec 8)),
    dstBs.length = 512 → srcBs.length = 512 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 4 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + 512 ≤ 2 ^ 64 → src.toNat + 512 ≤ 2 ^ 64 →
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 512#64]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 512#64] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝)

/-- Exact 4 entry arguments `[x20, x22, x24, x29]` passed from `b10` into `b11`. -/
@[expose] def kyberEncB11Args (ab0 pkPtr : BitVec 64) : List Val :=
  [ .int .w64 pkPtr,
    .int .w64 (ab0 + 26816#64),
    .int .w64 (ab0 + 27080#64),
    .int .w64 (ab0 + 33056#64) ]

/-- Compiler spill permutation `(stackOff, mByteIdx)` for the 32 zero-extended `w32` words of
    `m = H(rand)` stored in `stack[16..144)` (consumed in `b256..b260` to form `msgPoly`). -/
@[expose] def kyberEncMWordOffs : List (Nat × Nat) :=
  [ (16, 3),   (20, 0),   (24, 1),   (28, 4),   (32, 5),   (36, 7),   (40, 6),   (44, 2),
    (48, 8),   (52, 9),   (56, 11),  (60, 10),  (64, 12),  (68, 13),  (72, 14),  (76, 15),
    (80, 17),  (84, 16),  (88, 18),  (92, 19),  (96, 21),  (100, 20), (104, 22), (108, 23),
    (112, 25), (116, 24), (120, 26), (124, 29), (128, 27), (132, 30), (136, 28), (140, 31) ]

/-- Complete initialized stack-slice invariant on `alloca 0` (`32992` B at `ab 0`) upon entering
    block `11`, covering all slots consumed by Phases 2–7. -/
structure KyberEncPhase1Stack
    (ab0 sretPtr : BitVec 64) (pk rand stack : List (BitVec 8)) : Prop where
  len : stack.length = 32992
  sretPtr_eq : (stack.drop 8).take 8 = leBytes64 sretPtr
  mWords_eq : ∀ p ∈ kyberEncMWordOffs,
    (stack.drop p.1).take 4 = leBytes32 (((sha3_256List rand).getD p.2 0#8).zeroExtend 32)
  ptr29160_eq : (stack.drop 232).take 8 = leBytes64 (ab0 + 29160#64)
  cst2540_eq : (stack.drop 2464).take 16 = leBytes128 cst3b70Vec
  m_eq : (stack.drop 2480).take 32 = sha3_256List rand
  hPk_copy_eq : (stack.drop 2512).take 32 = sha3_256List pk
  kBar_eq : (stack.drop 2544).take 32 = (sha3_512List (sha3_256List rand ++ sha3_256List pk)).take 32
  coins_eq : (stack.drop 2576).take 32 = (sha3_512List (sha3_256List rand ++ sha3_256List pk)).drop 32
  tHat3_buf_eq : (stack.drop 2608).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((pk.drop 1152).take 384)).map (BitVec.ofNat 16 ·))
  aZero_eq : (stack.drop 12880).take 8192 = List.replicate 8192 0#8
  tHat0_eq : (stack.drop 21072).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((pk.drop 0).take 384)).map (BitVec.ofNat 16 ·))
  tHat1_eq : (stack.drop 21584).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((pk.drop 384).take 384)).map (BitVec.ofNat 16 ·))
  tHat2_eq : (stack.drop 22096).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((pk.drop 768).take 384)).map (BitVec.ofNat 16 ·))
  tHat3_dstZero_eq : (stack.drop 22608).take 512 = List.replicate 512 0#8
  tailZero32_eq : (stack.drop 23120).take 32 = List.replicate 32 0#8
  hPk_eq : (stack.drop 32944).take 32 = sha3_256List pk

/-- `keptAllocaPlan 32992` is valid for `mlkemV5KyberEnc_l1` (`O(1)`, without touching `.blocks`). -/
theorem kyberEncV5_keptPlan_valid :
    checkMem2Reg mlkemV5KyberEnc_l1 (keptAllocaPlan 32992) = true := by
  have hA : mlkemV5KyberEnc_l1.allocas = [{ size := 32992, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

/-! ## 2. Pure Byte-Slice, `wpOps` Prologue, & Single-Buffer `ByteSymBuf` Helpers -/

private theorem val_encodeLE_w8_eq (v : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 v) = [v] := by
  simp [Val.encodeLE, Val.asInt]

private theorem val_encodeLE_w32_eq (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) = leBytes32 v := by
  simp [Val.encodeLE, Val.asInt, Arm64.leBytes32]

private theorem val_encodeLE_w64_eq (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  simp [Val.encodeLE, Arm64.leBytes64]

private theorem val_encodeLE_w128_eq (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  simp [Val.encodeLE, Val.as128, Arm64.leBytes128]

private theorem val_decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  simp [Val.decodeLE]

private theorem drop_take_splice_self {pre mid suf : List (BitVec 8)} :
    ((pre ++ mid ++ suf).drop pre.length).take mid.length = mid := by
  simp [List.append_assoc]

private theorem drop_take_splice_lt {pre mid suf : List (BitVec 8)} {off len : Nat}
    (hLt : off + len ≤ pre.length) :
    ((pre ++ mid ++ suf).drop off).take len = (pre.drop off).take len := by
  rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]

private theorem drop_take_splice_ge {pre mid suf : List (BitVec 8)} {off len : Nat}
    (hGe : pre.length + mid.length ≤ off) :
    ((pre ++ mid ++ suf).drop off).take len = (suf.drop (off - (pre.length + mid.length))).take len := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append, List.length_append]

private theorem slice_concat_eq {bs : List (BitVec 8)} {off len1 len2 : Nat}
    {a b : List (BitVec 8)}
    (h1 : (bs.drop off).take len1 = a) (h2 : (bs.drop (off + len1)).take len2 = b) :
    (bs.drop off).take (len1 + len2) = a ++ b := by
  rw [← List.take_append_drop len1 ((bs.drop off).take (len1 + len2)),
      List.take_take, Nat.min_eq_left (by omega), h1,
      List.drop_take, List.drop_drop, Nat.add_sub_cancel_left, h2]

private theorem slice_eq_of_bytes {bs val : List (BitVec 8)} {off n : Nat}
    (hValLen : val.length = n) (hBsLen : off + n ≤ bs.length)
    (hByte : ∀ i < n, (bs.drop (off + i)).take 1 = [val.getD i 0#8]) :
    (bs.drop off).take n = val := by
  apply List.ext_getElem
  · simp [hValLen]; omega
  · intro i h1 h2
    have hi : i < n := by omega
    have hEq := hByte i hi
    have h0 := congrArg (fun l => l.getD 0 0#8) hEq
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      show 0 < 1 by omega, ↓reduceIte, Nat.add_zero] at h0
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem?_eq_getElem h2, Option.getD_some] at h0
    simpa [List.getElem_take, List.getElem_drop] using h0

private theorem ptsTo_split_sub {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hRange : off + len ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have h1 : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have h2 : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
      rw [← List.drop_drop]; exact (List.take_append_drop len (bs.drop off)).symm
    rw [← h2]; exact (List.take_append_drop off bs).symm
  have hl1 : (bs.take off).length = off := by simp; omega
  have hl2 : ((bs.drop off).take len).length = len := by simp; omega
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hl1]; omega),
      ptsTo_append (by simp; omega),
      hl1, hl2, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_merge_sub {base : BitVec 64} {pre mid suf : List (BitVec 8)}
    {off len : Nat} (hPre : pre.length = off) (hMid : mid.length = len)
    (hBnd : off + len + suf.length ≤ 2 ^ 64) :
    (ptsTo base .full pre ∗
     ptsTo (base + BitVec.ofNat 64 off) .full mid ∗
     ptsTo (base + BitVec.ofNat 64 (off + len)) .full suf) =
      ptsTo base .full (pre ++ mid ++ suf) := by
  rw [List.append_assoc,
      ptsTo_append (by simp [hPre, hMid]; omega),
      ptsTo_append (by simp [hMid]; omega),
      hPre, hMid, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem wpOps_cons_store_bupd_uninit_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre P : SepProp} {addr : BitVec 64} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v)
    (hSplit : Pre ⊢ |==> (ptsToUninit addr w.bytes ∗ P))
    (hK : (P ∗ ptsTo addr .full (Val.encodeLE w v)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have hS := wpOps_cons_store_uninit_arm64 hAddr hVal hK
  refine Entails.trans hSplit ?_
  dsimp only [wpOps, wpOp] at hS ⊢
  rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj] at hS ⊢
  change |==> (ptsToUninit addr w.bytes ∗ P) ⊢ |==> _
  refine Entails.trans (AtomSep.bupd_mono hS) ?_
  change |==> |==> _ ⊢ |==> _
  rw [AtomSep.bupd_trans]
  exact Entails.refl _

private theorem wpOps_cons_call_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {vs : List Val} (spec : V4CallSpec SepProp)
    (hVs : envGetList env argVars = vs)
    (hCall : envCtx.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre vs ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post vs rets) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  dsimp only [wpOps, wpOp]
  rw [hVs]
  change Pre ⊢ ∃ₛ sp : V4CallSpec SepProp, ⌜envCtx.calls sym cc sp⌝ ∗ sp.pre vs ∗
    (∀ₛ rets : List Val, sp.post vs rets -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k)
  refine Entails.trans hPre ?_
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ spec)
  refine AtomSep.pure_sepConj_intro_left hCall ?_
  refine AtomSep.sepConj_mono_right (spec.pre vs) ?_
  refine AtomSep.sepForall_intro fun rets => ?_
  refine AtomSep.sepImp_intro ?_
  exact hCont rets

/-- Convert `wpOps` on remaining unpromoted `ops` into `arm64WpFuncM` on `ops.map .orig`. -/
private theorem wpOps_to_arm64WpFuncM_orig
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {kLow : List Val → SepProp} {tailPost : List Val → SepProp}
    (ops : List Op) (env : List Val) :
    arm64WpFuncM envCtx cfg onExit (fun p => kLow p.1) tailPost
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env [] (fun e r => .ret (e, r))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ops env kLow := by
  have h := evalPromotedOps_sound arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg _) [] Mem2RegPlan.empty (by decide)
    (fun p : List Val × RegEnv => kLow p.1) tailPost kLow (fun e r => .ret (e, r))
    ops [] env [] (by intro v; simp [absEnvGet, AbsPtr.matches]) (by simp [RegEnvWf])
    (fun env' _ _ _ => by
      change (planFieldsRes arm64V4Arch.logic [] Mem2RegPlan.empty ab _ ∗ kLow env') ⊢ kLow env'
      simp only [planFieldsRes, allSlotPartitions, List.zipIdx, List.map, List.foldr,
        arm64V4Arch_logic_emp, AtomSep.emp_sepConj]
      exact Entails.refl _)
  have hProm : promoteOps Mem2RegPlan.empty.fields Mem2RegPlan.empty.retArities [] ops = ops.map .orig := by
    simpa [promoteBlock, entryAbsAt, Mem2RegPlan.empty] using
      promoteBlock_ops_empty Mem2RegPlan.empty 0 { params := [], ops := ops, term := .ret [] } rfl rfl
  rw [hProm] at h
  change (planFieldsRes arm64V4Arch.logic [] Mem2RegPlan.empty ab [] ∗
      arm64WpFuncM envCtx cfg onExit (fun p => kLow p.1) tailPost
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env [] (fun e r => .ret (e, r)))) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ops env kLow at h
  simp only [planFieldsRes, allSlotPartitions, List.zipIdx, List.map, List.foldr,
    arm64V4Arch_logic_emp, AtomSep.emp_sepConj] at h
  exact h

/-- Soundness of `stepMlKemPure` extracted directly from `bufFuncMReaches_of_stepMlKemOps`. -/
private theorem stepMlKemPure_eval_sound
    {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    {p : CorePureOp} {args : List VarId} {senv : List SymVal} {sv : SymVal}
    (hPure : stepMlKemPure symMap allocaMap p (args.map (symEnvGet senv)) = some sv) :
    evalCorePureOp symAddr ab tls p (envGetList (senv.map (SymVal.eval bases)) args) = sv.eval bases := by
  have hStep : stepMlKemOps symMap allocaMap [.pure p args] senv [] = some (sv :: senv, []) := by
    simp [stepMlKemOps, MlKemV5BufSim.stepMlKemOp, hPure]
  have hReach : BufFuncMReaches []
      (evalPromotedOps symAddr ab tls ([.pure p args].map .orig ++ []) (senv.map (SymVal.eval bases)) []
        (fun e _ => .ret e))
      (fun e m' => e = (sv :: senv).map (SymVal.eval bases) ∧ m' = []) arm64BufRawSem :=
    bufFuncMReaches_of_stepMlKemOps (bases := bases) (fun _ _ h => by simp at h) hSym hAlloca
      hStep symBufsMatch_nil (fun m' hM' =>
        BufFuncMReachesAux.ret ⟨rfl, MlKemV5BufSim.symBufsMatch_nil_elim hM'⟩)
  simp only [List.append_nil, List.map_cons, List.map_nil, evalPromotedOps] at hReach
  cases hReach with
  | ret hQ => exact (List.cons.inj hQ.1).1

private def stepKencPure (allocaMap : AllocaId → Option SymVal) (p : CorePureOp)
    (sargs : List SymVal) : Option SymVal :=
  match p, sargs with
  | .bin .or .w64, [.val (.int .w64 k), .ptr i off]
  | .bin .or .w64, [.ptr i off, .val (.int .w64 k)] =>
      if k == 0#64 then some (.ptr i off) else none
  | .zext .w8 .w64, [.val (.int .w8 b)] => some (.val (.int .w64 (b.zeroExtend 64)))
  | .trunc .w64 .w8, [.val (.int .w64 x)] => some (.val (.int .w8 (x.truncate 8)))
  | .trunc .w64 .w32, [.val (.int .w64 x)] => some (.val (.int .w32 (x.truncate 32)))
  | _, _ => stepMlKemPure (fun _ => none) allocaMap p sargs

private theorem stepKencPure_eval_sound
    {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {allocaMap : AllocaId → Option SymVal}
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    {p : CorePureOp} {args : List VarId} {senv : List SymVal} {sv : SymVal}
    (hPure : stepKencPure allocaMap p (args.map (symEnvGet senv)) = some sv) :
    evalCorePureOp symAddr ab tls p (envGetList (senv.map (SymVal.eval bases)) args) = sv.eval bases := by
  have hArgs := MlKemV5BufSim.envGetList_map_symVal bases senv args
  unfold stepKencPure at hPure
  split at hPure
  · rename_i k i off hEq; split at hPure
    · rename_i hk; simp only [Option.some.injEq] at hPure; subst hPure
      have hk0 : k = 0#64 := eq_of_beq hk; subst hk0
      rw [hArgs, hEq]; cases off <;> simp [SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt]
    · simp at hPure
  · rename_i i off k hEq; split at hPure
    · rename_i hk; simp only [Option.some.injEq] at hPure; subst hPure
      have hk0 : k = 0#64 := eq_of_beq hk; subst hk0
      rw [hArgs, hEq]; cases off <;> simp [SymVal.eval, evalCorePureOp, evalBinOp, Val.asInt]
    · simp at hPure
  · rename_i b hEq; simp only [Option.some.injEq] at hPure; subst hPure
    rw [hArgs, hEq]; simp [SymVal.eval, evalCorePureOp, argAt, Val.asInt]
  · rename_i x hEq; simp only [Option.some.injEq] at hPure; subst hPure
    rw [hArgs, hEq]; simp [SymVal.eval, evalCorePureOp, argAt, Val.asInt]
  · rename_i x hEq; simp only [Option.some.injEq] at hPure; subst hPure
    rw [hArgs, hEq]; simp [SymVal.eval, evalCorePureOp, argAt, Val.asInt]
  · exact stepMlKemPure_eval_sound (fun _ _ h => by simp at h) hAlloca hPure

private theorem strictHead_eq {β : Type} (l : List SymVal) (f : List SymVal → β) :
    strictHead l f = f l := by
  cases l with
  | nil => rfl
  | cons h _ => cases h <;> rfl

/-! ### Single-Buffer `ByteLog` Stepper (O(1) per store, ground `BVal`, for `b0[71..139]`, `b1`, `b2[0..27]`) -/

private inductive BVal where
  | sym (sv : SymVal)
  | m8 (i : Nat)
  | m64 (i : Nat)
  | m32 (i : Nat)

private def BVal.eval (bases : Nat → BitVec 64) (ms : Nat → BitVec 8) : BVal → Val
  | .sym sv => sv.eval bases
  | .m8 i => .int .w8 (ms i)
  | .m64 i => .int .w64 ((ms i).zeroExtend 64)
  | .m32 i => .int .w32 ((ms i).zeroExtend 32)

private def bEnvGet (benv : List BVal) (v : VarId) : BVal :=
  benv.getD v (.sym (.val (.int .w64 0#64)))

private def strictBHead {β : Type} (benv : List BVal) (k : List BVal → β) : β :=
  match benv with
  | [] => k []
  | .sym sv :: r => strictHead [sv] fun _ => k (.sym sv :: r)
  | .m8 i :: r => k (.m8 i :: r)
  | .m64 i :: r => k (.m64 i :: r)
  | .m32 i :: r => k (.m32 i :: r)

private theorem strictBHead_eq {β : Type} (benv : List BVal) (k : List BVal → β) :
    strictBHead benv k = k benv := by
  cases benv with
  | nil => rfl
  | cons h _ => cases h <;> simp [strictBHead, strictHead_eq]

private def extractSymVals : List BVal → Option (List SymVal)
  | [] => some []
  | .sym sv :: tl => (extractSymVals tl).map (sv :: ·)
  | _ :: _ => none

private abbrev ByteWrite := Nat × MemW × BVal

private def stepBPure (allocaMap : AllocaId → Option SymVal) (p : CorePureOp)
    (bargs : List BVal) : Option BVal :=
  match p, bargs with
  | .zext .w8 .w64, [.m8 i] => some (.m64 i)
  | .trunc .w64 .w8, [.m64 i] => some (.m8 i)
  | .trunc .w64 .w32, [.m64 i] => some (.m32 i)
  | _, _ => (extractSymVals bargs).bind fun sargs => (stepKencPure allocaMap p sargs).map .sym

private def stepByteOp (allocaMap : AllocaId → Option SymVal)
    (op : Op) (benv : List BVal) (ws : List ByteWrite) : Option (List BVal × List ByteWrite) :=
  match op with
  | .pure p args =>
      (stepBPure allocaMap p (args.map (bEnvGet benv))).map fun bv => (bv :: benv, ws)
  | .load .w8 addrVar =>
      match bEnvGet benv addrVar with
      | .sym (.ptr 0 off) =>
          if Nat.ble 28896 off && Nat.ble (off + 1) 28928 then
            some (.m8 (off - 28896) :: benv, ws)
          else none
      | _ => none
  | .store w addrVar valVar =>
      match bEnvGet benv addrVar with
      | .sym (.ptr 0 off) =>
          if Nat.ble (off + w.bytes) 32992 && disjointRange 28896 32 off w.bytes then
            some (benv, (off, w, bEnvGet benv valVar) :: ws)
          else none
      | _ => none
  | _ => none

private def stepByteOps (allocaMap : AllocaId → Option SymVal) :
    List Op → List BVal → List ByteWrite → Option (List BVal × List ByteWrite)
  | [], benv, ws => some (benv, ws)
  | op :: rest, benv, ws =>
      match stepByteOp allocaMap op benv ws with
      | none => none
      | some (benv', ws') => strictBHead benv' fun benv'' => stepByteOps allocaMap rest benv'' ws'

private def applyByteWrites (bases : Nat → BitVec 64) (ms : Nat → BitVec 8) (bs0 : List (BitVec 8)) :
    List ByteWrite → List (BitVec 8)
  | [] => bs0
  | (off, w, bv) :: tl =>
      AtomSep.Pure.writeSlice (applyByteWrites bases ms bs0 tl) off (Val.encodeLE w (bv.eval bases ms))

private def writesInBounds (len : Nat) (ws : List ByteWrite) : Bool :=
  ws.all fun p => Nat.ble (p.1 + p.2.1.bytes) len

private def writesDisjoint (off len : Nat) (ws : List ByteWrite) : Bool :=
  ws.all fun p => disjointRange off len p.1 p.2.1.bytes

private def lookupByteWrite (off : Nat) (w : MemW) : List ByteWrite → Option BVal
  | [] => none
  | (o, w', bv) :: tl =>
      if Nat.beq o off && Nat.beq w'.bytes w.bytes then some bv
      else if disjointRange off w.bytes o w'.bytes then lookupByteWrite off w tl
      else none

private theorem drop_take_writeSlice_disjoint {bs newBs : List (BitVec 8)} {off1 len1 off2 : Nat}
    (hDisj : disjointRange off1 len1 off2 newBs.length = true)
    (hRange2 : off2 + newBs.length ≤ bs.length) :
    ((AtomSep.Pure.writeSlice bs off2 newBs).drop off1).take len1 = (bs.drop off1).take len1 := by
  simp only [disjointRange, Bool.or_eq_true] at hDisj
  have hWr : AtomSep.Pure.writeSlice bs off2 newBs =
      bs.take off2 ++ newBs ++ bs.drop (off2 + newBs.length) := by
    simp [AtomSep.Pure.writeSlice, List.append_assoc]
  rw [hWr]
  have hPre : (bs.take off2).length = off2 := by simp; omega
  rcases hDisj with hLt | hGe
  · have hLt' := Nat.le_of_ble_eq_true hLt
    rw [drop_take_splice_lt (by omega), List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · have hGe' := Nat.le_of_ble_eq_true hGe
    rw [drop_take_splice_ge (by omega), List.drop_drop, hPre]
    have hEq : off2 + newBs.length + (off1 - (off2 + newBs.length)) = off1 := by omega
    rw [hEq]

private theorem drop_take_writeSlice_self {bs newBs : List (BitVec 8)} {off : Nat}
    (hRange : off + newBs.length ≤ bs.length) :
    ((AtomSep.Pure.writeSlice bs off newBs).drop off).take newBs.length = newBs := by
  have hWr : AtomSep.Pure.writeSlice bs off newBs =
      bs.take off ++ newBs ++ bs.drop (off + newBs.length) := by
    simp [AtomSep.Pure.writeSlice, List.append_assoc]
  rw [hWr]
  have hPre : (bs.take off).length = off := by simp; omega
  have h := drop_take_splice_self (pre := bs.take off) (mid := newBs)
    (suf := bs.drop (off + newBs.length))
  rwa [hPre] at h

private theorem applyByteWrites_length {bases : Nat → BitVec 64} {ms : Nat → BitVec 8}
    {bs0 : List (BitVec 8)} {ws : List ByteWrite} (hBnd : writesInBounds bs0.length ws = true) :
    (applyByteWrites bases ms bs0 ws).length = bs0.length := by
  induction ws with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, w, bv⟩
      simp only [writesInBounds, List.all_cons, Bool.and_eq_true] at hBnd
      have hR := Nat.le_of_ble_eq_true hBnd.1
      have hTl := ih hBnd.2
      simp only [applyByteWrites, AtomSep.Pure.writeSlice, List.length_append, List.length_take,
        List.length_drop, Val.encodeLE_length, hTl]; omega

private theorem applyByteWrites_disjoint_slice {bases : Nat → BitVec 64} {ms : Nat → BitVec 8}
    {bs0 : List (BitVec 8)} {ws : List ByteWrite} {off len : Nat}
    (hBnd : writesInBounds bs0.length ws = true) (hDisj : writesDisjoint off len ws = true) :
    ((applyByteWrites bases ms bs0 ws).drop off).take len = (bs0.drop off).take len := by
  induction ws with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨o, w, bv⟩
      simp only [writesInBounds, writesDisjoint, List.all_cons, Bool.and_eq_true] at hBnd hDisj
      have hR := Nat.le_of_ble_eq_true hBnd.1
      have hTl := applyByteWrites_length (bases := bases) (ms := ms) hBnd.2
      have hEnc := Val.encodeLE_length w (bv.eval bases ms)
      simp only [applyByteWrites]
      rw [drop_take_writeSlice_disjoint (by simpa [hEnc] using hDisj.1) (by omega)]
      exact ih hBnd.2 hDisj.2

private theorem applyByteWrites_lookup_slice {bases : Nat → BitVec 64} {ms : Nat → BitVec 8}
    {bs0 : List (BitVec 8)} {ws : List ByteWrite} {off : Nat} {w : MemW} {bv : BVal}
    (hBnd : writesInBounds bs0.length ws = true) (hLk : lookupByteWrite off w ws = some bv) :
    ((applyByteWrites bases ms bs0 ws).drop off).take w.bytes = Val.encodeLE w (bv.eval bases ms) := by
  induction ws with
  | nil => simp [lookupByteWrite] at hLk
  | cons hd tl ih =>
      rcases hd with ⟨o, w', bv'⟩
      simp only [writesInBounds, List.all_cons, Bool.and_eq_true] at hBnd
      have hR := Nat.le_of_ble_eq_true hBnd.1
      have hTl := applyByteWrites_length (bases := bases) (ms := ms) hBnd.2
      have hEnc := Val.encodeLE_length w' (bv'.eval bases ms)
      simp only [lookupByteWrite] at hLk
      by_cases hHit : (Nat.beq o off && Nat.beq w'.bytes w.bytes) = true
      · simp only [hHit, ↓reduceIte, Option.some.injEq] at hLk; subst hLk
        simp only [Bool.and_eq_true] at hHit
        have ho := Nat.eq_of_beq_eq_true hHit.1; have hw := Nat.eq_of_beq_eq_true hHit.2
        subst ho
        have hW : w' = w := by cases w' <;> cases w <;> simp_all [MemW.bytes]
        subst hW
        simpa [applyByteWrites, hEnc] using
          drop_take_writeSlice_self (bs := applyByteWrites bases ms bs0 tl)
            (newBs := Val.encodeLE w' (bv'.eval bases ms)) (off := o) (by omega)
      · simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hLk
        by_cases hDisj : disjointRange off w.bytes o w'.bytes = true
        · simp only [hDisj, ↓reduceIte] at hLk
          simp only [applyByteWrites]
          rw [drop_take_writeSlice_disjoint (by simpa [hEnc] using hDisj) (by omega)]
          exact ih hBnd.2 hLk
        · simp [hDisj] at hLk

private theorem symVal_ptr_eval_as64 (bases : Nat → BitVec 64) (i off : Nat) :
    ((SymVal.ptr i off).eval bases).as64 = bases i + BitVec.ofNat 64 off := by
  cases off <;> simp [SymVal.eval, Val.as64]

private theorem envGet_map_bVal (bases : Nat → BitVec 64) (ms : Nat → BitVec 8)
    (benv : List BVal) (v : VarId) :
    envGet (benv.map (BVal.eval bases ms)) v = (bEnvGet benv v).eval bases ms := by
  simp only [envGet, bEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases benv[v]? <;> rfl

private theorem envGetList_map_bVal (bases : Nat → BitVec 64) (ms : Nat → BitVec 8)
    (benv : List BVal) (vs : List VarId) :
    envGetList (benv.map (BVal.eval bases ms)) vs =
      (vs.map (bEnvGet benv)).map (BVal.eval bases ms) := by
  induction vs with
  | nil => rfl
  | cons v tl ih =>
      simp only [envGetList, List.map_cons, ih]
      exact congrArg (· :: _) (envGet_map_bVal bases ms benv v)

private theorem extractSymVals_eval (bases : Nat → BitVec 64) (ms : Nat → BitVec 8) :
    ∀ {bs : List BVal} {ss : List SymVal},
      extractSymVals bs = some ss →
      bs.map (BVal.eval bases ms) = ss.map (SymVal.eval bases)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [extractSymVals] at h
  | .sym sv :: tl, ss, h => by
      simp only [extractSymVals, Option.map_eq_some_iff] at h
      rcases h with ⟨ss', hTl, rfl⟩
      simp [BVal.eval, extractSymVals_eval bases ms hTl]
  | .m8 _ :: _, _, h | .m64 _ :: _, _, h | .m32 _ :: _, _, h => by simp [extractSymVals] at h

private theorem stepBPure_eval_sound
    {bases : Nat → BitVec 64} {ms : Nat → BitVec 8}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {allocaMap : AllocaId → Option SymVal}
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    {p : CorePureOp} {args : List VarId} {benv : List BVal} {bv : BVal}
    (hPure : stepBPure allocaMap p (args.map (bEnvGet benv)) = some bv) :
    evalCorePureOp symAddr ab tls p (envGetList (benv.map (BVal.eval bases ms)) args) =
      bv.eval bases ms := by
  rw [envGetList_map_bVal]
  unfold stepBPure at hPure
  split at hPure
  · rename_i i hEq; simp only [Option.some.injEq] at hPure; subst hPure
    rw [hEq]; simp [BVal.eval, evalCorePureOp, argAt, Val.asInt]
  · rename_i i hEq; simp only [Option.some.injEq] at hPure; subst hPure
    rw [hEq]; simp only [List.map_cons, List.map_nil, BVal.eval, evalCorePureOp, argAt, Val.asInt,
      List.getD_cons_zero, ↓reduceDIte]
    congr 1; exact BitVec.eq_of_toNat_eq (by simp)
  · rename_i i hEq; simp only [Option.some.injEq] at hPure; subst hPure
    rw [hEq]; simp only [List.map_cons, List.map_nil, BVal.eval, evalCorePureOp, argAt, Val.asInt,
      List.getD_cons_zero, ↓reduceDIte]
    congr 1; exact BitVec.eq_of_toNat_eq (by simp)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hPure
    rcases hPure with ⟨sargs, hExt, sv, hP, rfl⟩
    rw [extractSymVals_eval bases ms hExt]
    have hArgsId : sargs = (List.range sargs.length).map (symEnvGet sargs) := by
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp [symEnvGet, List.getD_eq_getElem?_getD, h1]
    have hEv := stepKencPure_eval_sound (bases := bases) (symAddr := symAddr) (ab := ab) (tls := tls)
      hAlloca (args := List.range sargs.length) (senv := sargs) (hArgsId ▸ hP)
    rwa [MlKemV5BufSim.envGetList_map_symVal, ← hArgsId] at hEv

private theorem bufFuncMReaches_of_stepByteOps
    {α : Type} {bases : Nat → BitVec 64} {ms : Nat → BitVec 8}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {benv benv' : List BVal} {ws ws' : List ByteWrite} {bs0 : List (BitVec 8)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen0 : bs0.length = 32992)
    (hRo0 : ∀ i < 32, (bs0.drop (28896 + i)).take 1 = [ms i])
    (hBnd0 : writesInBounds 32992 ws = true)
    (hDisj0 : writesDisjoint 28896 32 ws = true)
    (hStep : stepByteOps allocaMap ops benv ws = some (benv', ws'))
    (hCont : writesInBounds 32992 ws' = true → writesDisjoint 28896 32 ws' = true →
      BufFuncMReaches [.init (bases 0) .full (applyByteWrites bases ms bs0 ws')]
        (evalPromotedOps symAddr ab tls rest (benv'.map (BVal.eval bases ms)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (bases 0) .full (applyByteWrites bases ms bs0 ws)]
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (benv.map (BVal.eval bases ms)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing benv ws with
  | nil =>
      simp only [stepByteOps, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩; exact hCont hBnd0 hDisj0
  | cons op tl ih =>
      simp only [stepByteOps] at hStep
      cases hOp : stepByteOp allocaMap op benv ws with
      | none => simp [hOp] at hStep
      | some res =>
          rcases res with ⟨benv1, ws1⟩
          simp only [hOp, strictBHead_eq] at hStep
          cases op with
          | pure p args =>
              simp only [List.map_cons, List.cons_append, evalPromotedOps]
              simp only [stepByteOp, Option.map_eq_some_iff] at hOp
              rcases hOp with ⟨bv, hP, hEq⟩; cases hEq
              rw [stepBPure_eval_sound (symAddr := symAddr) (tls := tls) hAlloca hP]
              exact ih hBnd0 hDisj0 hStep
          | load w addrVar =>
              simp only [List.map_cons, List.cons_append, evalPromotedOps]
              cases w
              · simp only [stepByteOp] at hOp
                cases hAddr : bEnvGet benv addrVar with
                | sym sv =>
                    cases sv with
                    | ptr idx off =>
                        cases idx with
                        | succ _ => simp [hAddr] at hOp
                        | zero =>
                            simp only [hAddr] at hOp; split at hOp
                            · rename_i hCond
                              simp only [Option.some.injEq, Prod.mk.injEq] at hOp
                              rcases hOp with ⟨rfl, rfl⟩
                              simp only [Bool.and_eq_true] at hCond
                              have hGe := Nat.le_of_ble_eq_true hCond.1
                              have hLt := Nat.le_of_ble_eq_true hCond.2
                              have hBndBs0 : writesInBounds bs0.length ws = true := by rw [hLen0]; exact hBnd0
                              have hBsLen : (applyByteWrites bases ms bs0 ws).length = 32992 := by
                                rw [applyByteWrites_length hBndBs0, hLen0]
                              have hSlice : ((applyByteWrites bases ms bs0 ws).drop off).take 1 = [ms (off - 28896)] := by
                                have hD32 := applyByteWrites_disjoint_slice (bases := bases) (ms := ms) hBndBs0 hDisj0
                                have hD1 : ((applyByteWrites bases ms bs0 ws).drop off).take 1 = (bs0.drop off).take 1 := by
                                  have h1 := congrArg (fun l => (l.drop (off - 28896)).take 1) hD32
                                  simp only [List.drop_take, List.drop_drop, List.take_take] at h1
                                  have hAdd : 28896 + (off - 28896) = off := by omega
                                  have hMin : min 1 (32 - (off - 28896)) = 1 := by omega
                                  rw [hAdd, hMin] at h1; exact h1
                                rw [hD1]; have := hRo0 (off - 28896) (by omega)
                                rwa [show 28896 + (off - 28896) = off by omega] at this
                              have hAddrEq : (envGet (benv.map (BVal.eval bases ms)) addrVar).as64 =
                                  bases 0 + BitVec.ofNat 64 off := by
                                rw [envGet_map_bVal, hAddr]; exact symVal_ptr_eval_as64 bases 0 off
                              have hSubOff : (bases 0 + BitVec.ofNat 64 off - bases 0).toNat = off := by
                                rw [show bases 0 + BitVec.ofNat 64 off - bases 0 = BitVec.ofNat 64 off by
                                  rw [BitVec.add_comm, BitVec.add_sub_cancel],
                                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                              rw [hAddrEq]
                              refine BufFuncMReachesAux.load_at (idx := 0)
                                (c := .init (bases 0) .full (applyByteWrites bases ms bs0 ws))
                                (v := .int .w8 (ms (off - 28896))) (by rfl) ?_
                                (by simpa only [List.map_cons, BVal.eval] using ih hBnd0 hDisj0 hStep)
                              dsimp only [BufCell.read]; rw [hSubOff]
                              have hBnd64 : (applyByteWrites bases ms bs0 ws).length ≤ 2 ^ 64 := by omega
                              have hR : off + 1 ≤ (applyByteWrites bases ms bs0 ws).length := by omega
                              simp only [MemW.bytes, hBnd64, hR, and_self, ↓reduceIte, hSlice,
                                val_decodeLE_w8_singleton]
                            · simp at hOp
                    | _ => simp [hAddr] at hOp
                | _ => simp [hAddr] at hOp
              · simp [stepByteOp] at hOp
              · simp [stepByteOp] at hOp
              · simp [stepByteOp] at hOp
              · simp [stepByteOp] at hOp
          | store w addrVar valVar =>
              simp only [List.map_cons, List.cons_append, evalPromotedOps]
              simp only [stepByteOp] at hOp
              cases hAddr : bEnvGet benv addrVar with
              | sym sv =>
                  cases sv with
                  | ptr idx off =>
                      cases idx with
                      | succ _ => simp [hAddr] at hOp
                      | zero =>
                          simp only [hAddr] at hOp; split at hOp
                          · rename_i hCond
                            simp only [Option.some.injEq, Prod.mk.injEq] at hOp
                            rcases hOp with ⟨rfl, rfl⟩
                            simp only [Bool.and_eq_true] at hCond
                            have hR0 := Nat.le_of_ble_eq_true hCond.1
                            have hBndBs0 : writesInBounds bs0.length ws = true := by rw [hLen0]; exact hBnd0
                            have hBsLen : (applyByteWrites bases ms bs0 ws).length = 32992 := by
                              rw [applyByteWrites_length hBndBs0, hLen0]
                            have hBnd1 : writesInBounds 32992 ((off, w, bEnvGet benv valVar) :: ws) = true := by
                              simp only [writesInBounds, List.all_cons, hCond.1, Bool.true_and]; exact hBnd0
                            have hDisj1 : writesDisjoint 28896 32 ((off, w, bEnvGet benv valVar) :: ws) = true := by
                              simp only [writesDisjoint, List.all_cons, hCond.2, Bool.true_and]; exact hDisj0
                            have hWPos : 1 ≤ w.bytes := by cases w <;> decide
                            have hOffLt : off < 2 ^ 64 := by omega
                            have hSubOff : (bases 0 + BitVec.ofNat 64 off - bases 0).toNat = off := by
                              rw [show bases 0 + BitVec.ofNat 64 off - bases 0 = BitVec.ofNat 64 off by
                                rw [BitVec.add_comm, BitVec.add_sub_cancel],
                                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt]
                            have hAddrEq : (envGet (benv.map (BVal.eval bases ms)) addrVar).as64 =
                                bases 0 + BitVec.ofNat 64 off := by
                              rw [envGet_map_bVal, hAddr]; exact symVal_ptr_eval_as64 bases 0 off
                            have hValEq : envGet (benv.map (BVal.eval bases ms)) valVar =
                                (bEnvGet benv valVar).eval bases ms :=
                              envGet_map_bVal bases ms benv valVar
                            rw [hAddrEq, hValEq]
                            refine BufFuncMReachesAux.store_at (idx := 0)
                              (c := .init (bases 0) .full (applyByteWrites bases ms bs0 ws))
                              (cs' := [.init (bases 0) .full (applyByteWrites bases ms bs0 ((off, w, bEnvGet benv valVar) :: ws))])
                              (by rfl) ?_ (by simpa [BufMem.replaceAt] using ih hBnd1 hDisj1 hStep)
                            have hWrEq : updateBytes (applyByteWrites bases ms bs0 ws) off
                                (Val.encodeLE w ((bEnvGet benv valVar).eval bases ms)) =
                                applyByteWrites bases ms bs0 ((off, w, bEnvGet benv valVar) :: ws) := by
                              simp [applyByteWrites, updateBytes, AtomSep.Pure.writeSlice, List.append_assoc]
                            dsimp only [BufCell.write]; rw [hSubOff, hWrEq]
                            have hBnd64 : (applyByteWrites bases ms bs0 ws).length ≤ 2 ^ 64 := by omega
                            have hR : off + w.bytes ≤ (applyByteWrites bases ms bs0 ws).length := by omega
                            simp only [hBnd64, hR, and_self, ↓reduceIte]
                          · simp at hOp
                  | _ => simp [hAddr] at hOp
              | _ => simp [hAddr] at hOp
          | undef _ | assert _ | loadAtm _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _
          | casAtm _ _ _ _ _ _ | loadExcl _ _ _ | storeExcl _ _ _ _ | call _ _ _ | callInd _ _ _
          | syscall _ _ | isaRaw _ _ => simp [stepByteOp] at hOp

private theorem arm64WpFuncM_of_stepByteOps
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {ms : Nat → BitVec 8} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {benv benv' : List BVal} {ws ws' : List ByteWrite} {bs0 : List (BitVec 8)}
    {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen0 : bs0.length = 32992)
    (hRo0 : ∀ i < 32, (bs0.drop (28896 + i)).take 1 = [ms i])
    (hBnd0 : writesInBounds 32992 ws = true)
    (hDisj0 : writesDisjoint 28896 32 ws = true)
    (hStep : stepByteOps allocaMap ops benv ws = some (benv', ws'))
    (hCont : writesInBounds 32992 ws' = true → writesDisjoint 28896 32 ws' = true →
      (ptsTo (bases 0) .full (applyByteWrites bases ms bs0 ws') ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (benv'.map (BVal.eval bases ms)) regs k)) :
    (ptsTo (bases 0) .full (applyByteWrites bases ms bs0 ws) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (benv.map (BVal.eval bases ms)) regs k) := by
  rw [MlKemV5BufSim.evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hReach : BufFuncMReaches [.init (bases 0) .full (applyByteWrites bases ms bs0 ws)]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (benv.map (BVal.eval bases ms)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (benv'.map (BVal.eval bases ms), regs) ∧
        m' = [.init (bases 0) .full (applyByteWrites bases ms bs0 ws')] ∧
        writesInBounds 32992 ws' = true ∧ writesDisjoint 28896 32 ws' = true) arm64BufRawSem :=
    bufFuncMReaches_of_stepByteOps hAlloca hLen0 hRo0 hBnd0 hDisj0 hStep fun hB hD =>
      BufFuncMReachesAux.ret ⟨rfl, rfl, hB, hD⟩
  rw [List.append_nil] at hReach
  have h0 : (ptsTo (bases 0) .full (applyByteWrites bases ms bs0 ws) ∗ F) ⊢
      interpBufMem arm64V4Arch.logic [.init (bases 0) .full (applyByteWrites bases ms bs0 ws)] ∗ F := by
    simp [AtomSep.sepConj_emp]; exact Entails.refl _
  refine Entails.trans h0 ?_
  exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun _ m' ⟨hp, hm', hB, hD⟩ => by
      subst hp; subst hm'
      simpa [arm64WpFuncM, AtomSep.sepConj_emp] using hCont hB hD

/-! ### Contiguous `UninitCell` Prologue Stepper & Materializer (`b0` ops `0..71`) -/

private inductive UninitCell where
  | uninit (off len : Nat)
  | initVal (off : Nat) (w : MemW) (sv : SymVal)
  | init (off : Nat) (bs : List (BitVec 8))

private def UninitCell.off : UninitCell → Nat
  | .uninit o _ | .initVal o _ _ | .init o _ => o
private def UninitCell.len : UninitCell → Nat
  | .uninit _ n => n | .initVal _ w _ => w.bytes | .init _ bs => bs.length

private def interpUninitCell (bases : Nat → BitVec 64) (base : BitVec 64) : UninitCell → SepProp
  | .uninit o n => ptsToUninit (base + BitVec.ofNat 64 o) n
  | .initVal o w sv => ptsTo (base + BitVec.ofNat 64 o) .full (Val.encodeLE w (sv.eval bases))
  | .init o bs => ptsTo (base + BitVec.ofNat 64 o) .full bs

private def interpUninitCells (bases : Nat → BitVec 64) (base : BitVec 64) : List UninitCell → SepProp
  | [] => emp
  | c :: cs => interpUninitCell bases base c ∗ interpUninitCells bases base cs

private def cellsContig (cur : Nat) : List UninitCell → Nat → Bool
  | [], endOff => Nat.beq cur endOff
  | c :: cs, endOff => Nat.beq c.off cur && cellsContig (cur + c.len) cs endOff

private def cellsAllUninit : List UninitCell → Bool
  | [] => true | .uninit _ _ :: cs => cellsAllUninit cs | _ :: _ => false

private theorem cellsContig_le {endOff : Nat} :
    ∀ {cur : Nat} {cs : List UninitCell}, cellsContig cur cs endOff = true → cur ≤ endOff
  | cur, [], h => by simp only [cellsContig] at h; have := Nat.eq_of_beq_eq_true h; omega
  | cur, c :: cs, h => by
      simp only [cellsContig, Bool.and_eq_true] at h
      have := cellsContig_le h.2; omega

private theorem cellsContig_mem_ge {endOff : Nat} :
    ∀ {cur : Nat} {cs : List UninitCell} {c : UninitCell},
      cellsContig cur cs endOff = true → c ∈ cs → cur ≤ c.off
  | _, [], _, _, hm => by simp at hm
  | cur, hd :: tl, c, h, hm => by
      simp only [cellsContig, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hIn
      · have := Nat.eq_of_beq_eq_true h.1; omega
      · have := cellsContig_mem_ge h.2 hIn; omega

private theorem ptsToUninit_to_cells (bases : Nat → BitVec 64) (base : BitVec 64) :
    ∀ (cur endOff : Nat) (cs : List UninitCell),
      cellsContig cur cs endOff = true → cellsAllUninit cs = true → endOff ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 cur) (endOff - cur) ⊢ interpUninitCells bases base cs
  | cur, endOff, [], hC, _, _ => by
      simp only [cellsContig] at hC
      have := Nat.eq_of_beq_eq_true hC; subst this
      simp [interpUninitCells, AtomSep.ptsToUninit_zero]; exact Entails.refl _
  | cur, endOff, .uninit o n :: cs, hC, hU, hBnd => by
      simp only [cellsContig, UninitCell.off, UninitCell.len, Bool.and_eq_true] at hC
      have ho := Nat.eq_of_beq_eq_true hC.1; subst ho
      have hSub := cellsContig_le hC.2
      rw [show endOff - o = n + (endOff - (o + n)) by omega,
          AtomSep.ptsToUninit_split_at base o n (endOff - (o + n)) (by omega)]
      exact AtomSep.sepConj_mono (Entails.refl _)
        (ptsToUninit_to_cells bases base (o + n) endOff cs hC.2 hU hBnd)
  | _, _, .initVal _ _ _ :: _, _, hU, _ | _, _, .init _ _ :: _, _, hU, _ => by
      simp [cellsAllUninit] at hU

private def cellsStore (off : Nat) (w : MemW) (sv : SymVal) :
    List UninitCell → Option (List UninitCell)
  | [] => none
  | .uninit o n :: cs =>
      if Nat.beq o off && Nat.beq n w.bytes then some (.initVal o w sv :: cs)
      else (cellsStore off w sv cs).map (.uninit o n :: ·)
  | .initVal o w0 sv0 :: .uninit o1 n1 :: cs =>
      if Nat.beq o off && Nat.beq w0.bytes 8 && Nat.beq o1 (off + 8) && Nat.beq n1 8 && Nat.beq w.bytes 16 then
        some (.initVal o w sv :: cs)
      else (cellsStore off w sv (.uninit o1 n1 :: cs)).map (.initVal o w0 sv0 :: ·)
  | c :: cs => (cellsStore off w sv cs).map (c :: ·)

private theorem cellsStore_cons_frame {H P Q R R' : SepProp}
    (hIH : R ⊢ |==> (P ∗ (Q -∗ R'))) :
    (H ∗ R) ⊢ |==> (P ∗ (Q -∗ (H ∗ R'))) := by
  refine Entails.trans (AtomSep.sepConj_mono (Entails.refl H) hIH) ?_
  refine Entails.trans (AtomSep.bupd_frame_l H _) ?_
  refine AtomSep.bupd_mono ?_
  rw [AtomSep.sepConj_left_comm]
  refine AtomSep.sepConj_mono (Entails.refl P) ?_
  refine AtomSep.sepImp_intro ?_
  refine Entails.trans (by sep_perm : ((H ∗ (Q -∗ R')) ∗ Q) ⊢ H ∗ ((Q -∗ R') ∗ Q)) ?_
  exact AtomSep.sepConj_mono (Entails.refl H) (AtomSep.sepImp_elim (Entails.refl _))

private theorem cellsStore_sound (bases : Nat → BitVec 64) (base : BitVec 64)
    {off : Nat} {w : MemW} {sv : SymVal} :
    ∀ {cs cs' : List UninitCell},
      cellsStore off w sv cs = some cs' →
      (interpUninitCells bases base cs ⊢ |==> (ptsToUninit (base + BitVec.ofNat 64 off) w.bytes ∗
        (ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w (sv.eval bases)) -∗
          interpUninitCells bases base cs'))) := by
  intro cs
  induction cs with
  | nil => intro cs' h; simp [cellsStore] at h
  | cons c tl ih =>
      intro cs' h
      cases c with
      | uninit o n =>
          simp only [cellsStore] at h
          by_cases hHit : (Nat.beq o off && Nat.beq n w.bytes) = true
          · simp only [hHit, ↓reduceIte, Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true] at hHit
            have ho := Nat.eq_of_beq_eq_true hHit.1; have hn := Nat.eq_of_beq_eq_true hHit.2
            subst ho; subst hn
            refine Entails.trans ?_ (bupd_intro _)
            simp only [interpUninitCells, interpUninitCell]
            refine AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepImp_intro ?_)
            sep_perm
          · simp only [hHit, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
            rcases h with ⟨tl', hTl, rfl⟩
            exact cellsStore_cons_frame (ih hTl)
      | initVal o w0 sv0 =>
          cases tl with
          | nil => simp [cellsStore] at h
          | cons c2 tl2 =>
              cases c2 with
              | uninit o1 n1 =>
                  simp only [cellsStore] at h
                  by_cases hHit : (Nat.beq o off && Nat.beq w0.bytes 8 && Nat.beq o1 (off + 8) && Nat.beq n1 8 && Nat.beq w.bytes 16) = true
                  · simp only [hHit, ↓reduceIte, Option.some.injEq] at h; subst h
                    simp only [Bool.and_eq_true] at hHit
                    have ho := Nat.eq_of_beq_eq_true hHit.1.1.1.1
                    have hw0 := Nat.eq_of_beq_eq_true hHit.1.1.1.2
                    have ho1 := Nat.eq_of_beq_eq_true hHit.1.1.2
                    have hn1 := Nat.eq_of_beq_eq_true hHit.1.2
                    have hw := Nat.eq_of_beq_eq_true hHit.2
                    subst ho; subst ho1; subst hn1
                    simp only [interpUninitCells, interpUninitCell]
                    have hUn0 : ptsTo (base + BitVec.ofNat 64 o) .full (Val.encodeLE w0 (sv0.eval bases)) ⊢
                        |==> ptsToUninit (base + BitVec.ofNat 64 o) 8 := by
                      rw [← hw0, ← Val.encodeLE_length w0 (sv0.eval bases)]
                      exact ptsTo_uninit_of_full (base + BitVec.ofNat 64 o) _
                    refine Entails.trans (AtomSep.sepConj_mono hUn0 (Entails.refl _)) ?_
                    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
                    refine AtomSep.bupd_mono ?_
                    rw [← AtomSep.sepConj_assoc]
                    have hMerge : (ptsToUninit (base + BitVec.ofNat 64 o) 8 ∗
                        ptsToUninit (base + BitVec.ofNat 64 (o + 8)) 8) =
                        ptsToUninit (base + BitVec.ofNat 64 o) w.bytes := by
                      rw [hw, show (16 : Nat) = 8 + 8 from rfl]
                      exact (AtomSep.ptsToUninit_split_at base o 8 8 (by omega)).symm
                    rw [hMerge]
                    refine AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepImp_intro ?_)
                    sep_perm
                  · simp only [hHit, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
                    rcases h with ⟨tl', hTl, rfl⟩
                    exact cellsStore_cons_frame (ih hTl)
              | initVal _ _ _ =>
                  simp only [cellsStore, Option.map_eq_some_iff] at h
                  rcases h with ⟨tl', hTl, rfl⟩
                  exact cellsStore_cons_frame (ih hTl)
              | init o1 b1 =>
                  rw [cellsStore.eq_def] at h
                  simp only [Option.map_eq_some_iff] at h
                  rcases h with ⟨tl', hTl, rfl⟩
                  exact cellsStore_cons_frame (ih hTl)
      | init _ _ =>
          simp only [cellsStore, Option.map_eq_some_iff] at h
          rcases h with ⟨tl', hTl, rfl⟩
          exact cellsStore_cons_frame (ih hTl)

private def stepUninitOp (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (cs : List UninitCell) : Option (List SymVal × List UninitCell) :=
  match op with
  | .pure p args =>
      (stepKencPure allocaMap p (args.map (symEnvGet senv))).map fun sv => (sv :: senv, cs)
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off => (cellsStore off w (symEnvGet senv valVar) cs).map fun cs' => (senv, cs')
      | _ => none
  | _ => none

private def stepUninitOps (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List UninitCell → Option (List SymVal × List UninitCell)
  | [], senv, cs => some (senv, cs)
  | op :: rest, senv, cs =>
      match stepUninitOp allocaMap op senv cs with
      | none => none
      | some (senv', cs') => strictHead senv' fun senv'' => stepUninitOps allocaMap rest senv'' cs'

private theorem wpOps_of_stepUninitOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bases : Nat → BitVec 64} {allocaMap : AllocaId → Option SymVal}
    {ops rest : List Op} {senv senv' : List SymVal} {cs cs' : List UninitCell}
    {F : SepProp} {k : List Val → SepProp}
    (hBase : bases 0 = ab 0)
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepUninitOps allocaMap ops senv cs = some (senv', cs'))
    (hCont : (interpUninitCells bases (ab 0) cs' ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (senv'.map (SymVal.eval bases)) k) :
    (interpUninitCells bases (ab 0) cs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops ++ rest) (senv.map (SymVal.eval bases)) k := by
  induction ops generalizing senv cs with
  | nil =>
      simp only [stepUninitOps, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩; exact hCont
  | cons op tl ih =>
      simp only [stepUninitOps] at hStep
      cases hOp : stepUninitOp allocaMap op senv cs with
      | none => simp [hOp] at hStep
      | some res =>
          rcases res with ⟨senv1, cs1⟩
          simp only [hOp, strictHead_eq] at hStep
          rw [List.cons_append]
          cases op with
          | pure p args =>
              simp only [stepUninitOp, Option.map_eq_some_iff] at hOp
              rcases hOp with ⟨sv, hP, hEq⟩; cases hEq
              have hEv := stepKencPure_eval_sound (symAddr := envCtx.symAddr) (tls := cfg.tlsBase)
                hAlloca hP
              exact wpOps_cons_pure_val_arm64 (sv.eval bases) hEv (by simpa only [List.map_cons] using ih hStep)
          | store w addrVar valVar =>
              simp only [stepUninitOp] at hOp
              cases hAddr : symEnvGet senv addrVar with
              | ptr idx off =>
                  cases idx with
                  | succ _ => simp [hAddr] at hOp
                  | zero =>
                      simp only [hAddr, Option.map_eq_some_iff] at hOp
                      rcases hOp with ⟨cs2, hSt, hEq⟩; cases hEq
                      have hAddrEq : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                          ab 0 + BitVec.ofNat 64 off := by
                        rw [MlKemV5BufSim.envGet_map_symVal, hAddr, symVal_ptr_eval_as64, hBase]
                      have hValEq : envGet (senv.map (SymVal.eval bases)) valVar =
                          (symEnvGet senv valVar).eval bases :=
                        MlKemV5BufSim.envGet_map_symVal bases senv valVar
                      have hCs := cellsStore_sound bases (ab 0) hSt
                      refine wpOps_cons_store_bupd_uninit_arm64
                        (P := (ptsTo (ab 0 + BitVec.ofNat 64 off) .full
                          (Val.encodeLE w ((symEnvGet senv valVar).eval bases)) -∗
                          interpUninitCells bases (ab 0) cs1) ∗ F) hAddrEq hValEq ?_ ?_
                      · refine Entails.trans (AtomSep.sepConj_mono hCs (Entails.refl _)) ?_
                        refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
                        exact AtomSep.bupd_mono (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
                      · refine Entails.trans ?_ (ih hStep)
                        rw [AtomSep.sepConj_assoc, AtomSep.sepConj_comm F, ← AtomSep.sepConj_assoc]
                        exact AtomSep.sepConj_mono (AtomSep.sepImp_elim (Entails.refl _)) (Entails.refl F)
              | _ => simp [hAddr] at hOp
          | undef _ | assert _ | load _ _ | loadAtm _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _
          | casAtm _ _ _ _ _ _ | loadExcl _ _ _ | storeExcl _ _ _ _ | call _ _ _ | callInd _ _ _
          | syscall _ _ | isaRaw _ _ => simp [stepUninitOp] at hOp

private theorem wpOps_load_materialize_cells
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {F : SepProp} (bases : Nat → BitVec 64) (base : BitVec 64) :
    ∀ (cur endOff : Nat) (cs : List UninitCell),
      cellsContig cur cs endOff = true → endOff ≤ 2 ^ 64 →
      (∀ bs : List (BitVec 8),
        bs.length = endOff - cur →
        (∀ o val, UninitCell.init o val ∈ cs → (bs.drop (o - cur)).take val.length = val) →
        (∀ o mw sv, UninitCell.initVal o mw sv ∈ cs →
          (bs.drop (o - cur)).take mw.bytes = Val.encodeLE mw (sv.eval bases)) →
        (ptsTo (base + BitVec.ofNat 64 cur) .full bs ∗ F) ⊢
          wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) →
      (interpUninitCells bases base cs ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k
  | cur, endOff, [], hC, _, hCont => by
      simp only [cellsContig] at hC
      have := Nat.eq_of_beq_eq_true hC; subst this
      simpa [interpUninitCells, AtomSep.ptsTo_nil, AtomSep.emp_sepConj] using
        hCont [] (by simp) (by intro _ _ h; simp at h) (by intro _ _ _ h; simp at h)
  | cur, endOff, .uninit o n :: tl, hC, hBnd, hCont => by
      simp only [cellsContig, UninitCell.off, UninitCell.len, Bool.and_eq_true] at hC
      have ho := Nat.eq_of_beq_eq_true hC.1; subst ho
      have hSub := cellsContig_le hC.2
      simp only [interpUninitCells, interpUninitCell]; rw [AtomSep.sepConj_assoc]
      refine wpOps_cons_load_materialize_arm64 fun bHead hHead => ?_
      rw [AtomSep.sepConj_left_comm]
      refine wpOps_load_materialize_cells bases base (o + n) endOff tl hC.2 hBnd
        fun bTail hTail hMemI hMemV => ?_
      rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo _ _ bTail) _,
          show (ptsTo (base + BitVec.ofNat 64 o) .full bHead ∗ ptsTo (base + BitVec.ofNat 64 (o + n)) .full bTail) =
            ptsTo (base + BitVec.ofNat 64 o) .full (bHead ++ bTail) by
            rw [ptsTo_append (by omega), hHead, BitVec.add_assoc, ← BitVec.ofNat_add]]
      refine hCont (bHead ++ bTail) (by simp [hHead, hTail]; omega) ?_ ?_
      · intro o' val hMem
        rcases List.mem_cons.mp hMem with hEq | hInTl
        · cases hEq
        · have hGe := cellsContig_mem_ge hC.2 hInTl; dsimp only [UninitCell.off] at hGe
          rw [show o' - o = bHead.length + (o' - (o + n)) by omega,
              List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
          exact hMemI o' val hInTl
      · intro o' mw sv hMem
        rcases List.mem_cons.mp hMem with hEq | hInTl
        · cases hEq
        · have hGe := cellsContig_mem_ge hC.2 hInTl; dsimp only [UninitCell.off] at hGe
          rw [show o' - o = bHead.length + (o' - (o + n)) by omega,
              List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
          exact hMemV o' mw sv hInTl
  | cur, endOff, .initVal o mw0 sv0 :: tl, hC, hBnd, hCont => by
      simp only [cellsContig, UninitCell.off, UninitCell.len, Bool.and_eq_true] at hC
      have ho := Nat.eq_of_beq_eq_true hC.1; subst ho
      have hSub := cellsContig_le hC.2
      let val := Val.encodeLE mw0 (sv0.eval bases)
      have hValLen : val.length = mw0.bytes := Val.encodeLE_length mw0 _
      simp only [interpUninitCells, interpUninitCell]
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_left_comm]
      refine wpOps_load_materialize_cells bases base (o + mw0.bytes) endOff tl hC.2 hBnd
        fun bTail hTail hMemI hMemV => ?_
      rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo _ _ bTail) _,
          show (ptsTo (base + BitVec.ofNat 64 o) .full val ∗ ptsTo (base + BitVec.ofNat 64 (o + mw0.bytes)) .full bTail) =
            ptsTo (base + BitVec.ofNat 64 o) .full (val ++ bTail) by
            rw [ptsTo_append (by omega), hValLen, BitVec.add_assoc, ← BitVec.ofNat_add]]
      refine hCont (val ++ bTail) (by simp [hValLen, hTail]; omega) ?_ ?_
      · intro o' val' hMem
        rcases List.mem_cons.mp hMem with hEq | hInTl
        · cases hEq
        · have hGe := cellsContig_mem_ge hC.2 hInTl; dsimp only [UninitCell.off] at hGe
          rw [show o' - o = val.length + (o' - (o + mw0.bytes)) by omega,
              List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
          exact hMemI o' val' hInTl
      · intro o' mw sv hMem
        rcases List.mem_cons.mp hMem with hEq | hInTl
        · cases hEq; simp [hValLen, val]
        · have hGe := cellsContig_mem_ge hC.2 hInTl; dsimp only [UninitCell.off] at hGe
          rw [show o' - o = val.length + (o' - (o + mw0.bytes)) by omega,
              List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
          exact hMemV o' mw sv hInTl
  | cur, endOff, .init o val :: tl, hC, hBnd, hCont => by
      simp only [cellsContig, UninitCell.off, UninitCell.len, Bool.and_eq_true] at hC
      have ho := Nat.eq_of_beq_eq_true hC.1; subst ho
      have hSub := cellsContig_le hC.2
      simp only [interpUninitCells, interpUninitCell]
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_left_comm]
      refine wpOps_load_materialize_cells bases base (o + val.length) endOff tl hC.2 hBnd
        fun bTail hTail hMemI hMemV => ?_
      rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo _ _ bTail) _,
          show (ptsTo (base + BitVec.ofNat 64 o) .full val ∗ ptsTo (base + BitVec.ofNat 64 (o + val.length)) .full bTail) =
            ptsTo (base + BitVec.ofNat 64 o) .full (val ++ bTail) by
            rw [ptsTo_append (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]]
      refine hCont (val ++ bTail) (by simp [hTail]; omega) ?_ ?_
      · intro o' val' hMem
        rcases List.mem_cons.mp hMem with hEq | hInTl
        · cases hEq; simp
        · have hGe := cellsContig_mem_ge hC.2 hInTl; dsimp only [UninitCell.off] at hGe
          rw [show o' - o = val.length + (o' - (o + val.length)) by omega,
              List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
          exact hMemI o' val' hInTl
      · intro o' mw sv hMem
        rcases List.mem_cons.mp hMem with hEq | hInTl
        · cases hEq
        · have hGe := cellsContig_mem_ge hC.2 hInTl; dsimp only [UninitCell.off] at hGe
          rw [show o' - o = val.length + (o' - (o + val.length)) by omega,
              List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
          exact hMemV o' mw sv hInTl

private theorem interpUninitCells_append (bases : Nat → BitVec 64) (base : BitVec 64)
    (xs ys : List UninitCell) :
    interpUninitCells bases base (xs ++ ys) =
      (interpUninitCells bases base xs ∗ interpUninitCells bases base ys) := by
  induction xs with
  | nil => simp [interpUninitCells, AtomSep.emp_sepConj]
  | cons x tl ih => simp [interpUninitCells, ih, AtomSep.sepConj_assoc]

/-! ## 3. Stepping `b0` (Uninit Prologue + `H(rand)` + Materialize) → `b1` → `b2` Op `28` -/

private def kencAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0) | _ => none

private def kencBases (ab0 pkPtr randPtr sretPtr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0 | 1 => pkPtr | 2 => randPtr | _ => sretPtr

private theorem kencAllocaMap_sound (ab : AllocaId → BitVec 64) (pkPtr randPtr sretPtr : BitVec 64) :
    ∀ slot sv, kencAllocaMap slot = some sv →
      sv.eval (kencBases (ab 0) pkPtr randPtr sretPtr) = .int .w64 (ab slot) := by
  intro slot sv h
  cases slot with
  | zero => simp only [kencAllocaMap, Option.some.injEq] at h; subst h; rfl
  | succ _ => simp [kencAllocaMap] at h

private def b0InitCells : List UninitCell :=
  [ .uninit 0 8, .uninit 8 8, .uninit 16 208, .uninit 224 8, .uninit 232 8,
    .uninit 240 2368, .uninit 2608 32, .uninit 2640 1680, .uninit 4320 8,
    .uninit 4328 4088, .uninit 8416 8, .uninit 8424 4088, .uninit 12512 8,
    .uninit 12520 360, .uninit 12880 8, .uninit 12888 8, .uninit 12896 8, .uninit 12904 8,
    .uninit 12912 3696, .uninit 16608 8, .uninit 16616 4088, .uninit 20704 8,
    .uninit 20712 4088, .uninit 24800 8, .uninit 24808 4088, .uninit 28896 8,
    .uninit 28904 8, .uninit 28912 16, .uninit 28928 4064 ]

private def b0CellsPre : List UninitCell :=
  [ .uninit 0 8, .initVal 8 .w64 (.ptr 3 0), .uninit 16 208,
    .initVal 224 .w64 (.val (.int .w64 0#64)),
    .initVal 232 .w64 (.ptr 0 29160), .uninit 240 2368 ]

private def b0CellsMid1 : List UninitCell :=
  [ .uninit 2640 1680, .initVal 4320 .w64 (.val (.int .w64 0#64)), .uninit 4328 4088,
    .initVal 8416 .w64 (.val (.int .w64 0#64)), .uninit 8424 4088,
    .initVal 12512 .w64 (.val (.int .w64 0#64)), .uninit 12520 360 ]

private def b0CellsDesc : List UninitCell :=
  [ .initVal 12880 .w64 (.ptr 2 0), .initVal 12888 .w64 (.val (.int .w64 32#64)),
    .initVal 12896 .w64 (.ptr 2 0), .initVal 12904 .w64 (.val (.int .w64 32#64)) ]

private def b0CellsMid2 : List UninitCell :=
  [ .uninit 12912 3696, .initVal 16608 .w64 (.val (.int .w64 0#64)), .uninit 16616 4088,
    .initVal 20704 .w64 (.val (.int .w64 0#64)), .uninit 20712 4088,
    .initVal 24800 .w64 (.val (.int .w64 0#64)), .uninit 24808 4088 ]

private def b0CellsOut0Init : List UninitCell :=
  [ .initVal 28896 .w128 (.val (.v128 0#128)), .initVal 28912 .w128 (.val (.v128 0#128)) ]

private def b0CellsSuf : List UninitCell := [ .uninit 28928 4064 ]

private def b0PostCallCells (m : List (BitVec 8)) : List UninitCell :=
  b0CellsPre ++ [.init 2608 m] ++ b0CellsMid1 ++ b0CellsDesc ++
    b0CellsMid2 ++ [.init 28896 m] ++ b0CellsSuf

private theorem b0PostCallCells_contig {m : List (BitVec 8)} (hm : m.length = 32) :
    cellsContig 0 (b0PostCallCells m) 32992 = true := by
  simp only [b0PostCallCells, b0CellsPre, b0CellsMid1, b0CellsDesc, b0CellsMid2, b0CellsSuf,
    List.cons_append, List.nil_append, cellsContig, UninitCell.off, UninitCell.len,
    MemW.bytes, hm]
  decide

private abbrev keptPlanFrame (ab : AllocaId → BitVec 64) : SepProp :=
  planFieldsRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab [] ∗
    planPadsRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab

private theorem arm64WpPromotedBlock_kept_enter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {P : SepProp}
    (h : (P ∗ keptPlanFrame ab) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5KyberEnc_l1 ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas ab ∗ tailPost rets))
      (fun o _ => onExit o) blkId args) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
      post tailPost blkId args [] := by
  unfold arm64WpPromotedBlock wpPromotedBlock
  change P ⊢ _ -∗ _ -∗ _ -∗ _
  refine AtomSep.sepImp_intro (AtomSep.pure_sepConj_elim_right fun _ => ?_)
  refine AtomSep.sepImp_intro (AtomSep.sepImp_intro ?_)
  exact Entails.trans (by rw [keptPlanFrame, AtomSep.sepConj_assoc]; exact Entails.refl _) h

private theorem arm64WpPromotedBlock_kept_exit
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
      post tailPost blkId args []) :
    (P ∗ keptPlanFrame ab) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5KyberEnc_l1 ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas ab ∗ tailPost rets))
      (fun o _ => onExit o) blkId args := by
  unfold arm64WpPromotedBlock wpPromotedBlock at h
  change P ⊢ _ -∗ _ -∗ _ -∗ _ at h
  have hWf : RegEnvWf (keptAllocaPlan 32992).fields [] ∧
      AbsEnvMatches ab (entryAbsAt (keptAllocaPlan 32992) blkId).reverse args.reverse :=
    ⟨by simp [RegEnvWf, keptAllocaPlan], fun v => by simp [entryAbsAt, keptAllocaPlan, absEnvGet, AbsPtr.matches]⟩
  have h2 := Entails.trans (AtomSep.pure_sepConj_intro_right hWf h) (AtomSep.sepImp_elim (Entails.refl _))
  have h3 := Entails.trans (AtomSep.sepConj_mono h2 (Entails.refl _)) (AtomSep.sepImp_elim (Entails.refl _))
  have h4 := Entails.trans (AtomSep.sepConj_mono h3 (Entails.refl _)) (AtomSep.sepImp_elim (Entails.refl _))
  exact Entails.trans (by rw [keptPlanFrame, ← AtomSep.sepConj_assoc]; exact Entails.refl _) h4

private abbrev kencBlk (i : Nat) : V4Block :=
  mlkemV5KyberEnc_l1.blocks[i]?.getD { params := [], ops := [], term := .ret [] }

private def b0Senv68 : List SymVal :=
  ((stepUninitOps kencAllocaMap ((kencBlk 0).ops.take 68)
    [.ptr 2 0, .ptr 1 0, .ptr 3 0] b0InitCells).map Prod.fst).getD []

private def b0Senv71 (r0 : BitVec 64) : List SymVal :=
  ((stepUninitOps kencAllocaMap (((kencBlk 0).ops.drop 69).take 2)
    (.val (.int .w64 r0) :: b0Senv68) []).map Prod.fst).getD []

private theorem b0Prefix_eval (r0 : BitVec 64) :
    stepUninitOps kencAllocaMap ((kencBlk 0).ops.take 68)
      [.ptr 2 0, .ptr 1 0, .ptr 3 0] b0InitCells =
      some (b0Senv68,
        b0CellsPre ++ [.uninit 2608 32] ++ b0CellsMid1 ++ b0CellsDesc ++
          b0CellsMid2 ++ b0CellsOut0Init ++ b0CellsSuf) ∧
    [symEnvGet b0Senv68 11, symEnvGet b0Senv68 9, symEnvGet b0Senv68 8] =
      [.ptr 0 12880, .ptr 0 28896, .ptr 0 2608] ∧
    stepUninitOps kencAllocaMap (((kencBlk 0).ops.drop 69).take 2)
      (.val (.int .w64 r0) :: b0Senv68) [] =
      some (b0Senv71 r0, []) :=
  ⟨rfl, rfl, rfl⟩

private def b0b1b2Run (r0 : BitVec 64) :
    Option (List BVal × List ByteWrite × List BVal × List ByteWrite ×
            List BVal × List ByteWrite × List BVal × List ByteWrite ×
            List BVal × List ByteWrite) := do
  let (e0, w0) ← stepByteOps kencAllocaMap ((kencBlk 0).ops.drop 71) ((b0Senv71 r0).map .sym) []
  let e1In := ([36, 34, 27, 13, 21, 28, 5, 87, 93, 85, 78, 66, 67, 113, 52].map (bEnvGet e0)).reverse
  let (e1a, w1a) ← stepByteOps kencAllocaMap ((kencBlk 1).ops.take 90) e1In w0
  let (e1b, w1b) ← stepByteOps kencAllocaMap (((kencBlk 1).ops.drop 90).take 90) e1a w1a
  let (e1c, w1c) ← stepByteOps kencAllocaMap ((kencBlk 1).ops.drop 180) e1b w1b
  let e2In := ([221, 220, 219, 0, 6, 17, 76, 214, 213, 212, 211, 210, 209, 208, 207].map (bEnvGet e1c)).reverse
  let (e2, w2) ← stepByteOps kencAllocaMap ((kencBlk 2).ops.take 28) e2In w1c
  return (e0, w0, e1a, w1a, e1b, w1b, e1c, w1c, e2, w2)

set_option maxRecDepth 2000 in
private theorem b0b1b2_byteStep_ok (r0 : BitVec 64) :
    match b0b1b2Run r0 with
    | none => False
    | some (_, _, _, _, _, _, _, _, e2, w2) =>
        (e2.length,
         [19, 20, 21, 22, 23, 24, 25, 30, 31, 32].map (bEnvGet e2),
         writesDisjoint 8 8 w2, writesDisjoint 232 8 w2,
         lookupByteWrite 12880 .w64 w2, lookupByteWrite 12888 .w64 w2,
         lookupByteWrite 12896 .w64 w2, lookupByteWrite 12904 .w64 w2,
         lookupByteWrite 32944 .w128 w2, lookupByteWrite 32960 .w128 w2,
         (List.range 32).map (fun i => lookupByteWrite (2480 + i) .w8 w2),
         kyberEncMWordOffs.map (fun p => lookupByteWrite p.1 .w32 w2)) =
        (33,
         [.sym (.ptr 0 33056), .sym (.ptr 0 27080), .sym (.ptr 0 2608), .sym (.ptr 0 26816),
          .sym (.ptr 1 384), .sym (.ptr 1 0), .sym (.ptr 1 384),
          .sym (.ptr 0 2608), .sym (.ptr 0 32944), .sym (.ptr 0 12880)],
         true, true,
         some (.sym (.ptr 1 0)), some (.sym (.val (.int .w64 1568#64))),
         some (.sym (.ptr 1 0)), some (.sym (.val (.int .w64 1568#64))),
         some (.sym (.val (.v128 0#128))), some (.sym (.val (.v128 0#128))),
         (List.range 32).map (fun i => some (.m8 i)),
         kyberEncMWordOffs.map (fun p => some (.m32 p.2))) := rfl

private theorem arm64WpPromotedBlock_kept_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {P : SepProp}
    (hBlk : mlkemV5KyberEnc_l1.blocks[blkId]? = some (kencBlk blkId))
    (h : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs =>
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992) post tailPost nb nvs nrs
        | .ret vals _ =>
            |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ post vals))
      (fun vals =>
        |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((kencBlk blkId).ops.map .orig) args.reverse []
        (fun env' regs' => evalPromotedTerm (kencBlk blkId).term env' regs'))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
      post tailPost blkId args [] := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step (fn := mlkemV5KyberEnc_l1)
    (plan := keptAllocaPlan 32992) kyberEncV5_keptPlan_valid)
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberEnc_l1 (keptAllocaPlan 32992) envCtx.symAddr ab cfg.tlsBase
    blkId hBlk args [], promoteBlock_ops_empty (keptAllocaPlan 32992) blkId (kencBlk blkId) rfl rfl]
  exact h

private structure StackAtB2_28
    (ab0 sretPtr pkPtr : BitVec 64) (rand stack : List (BitVec 8)) : Prop where
  len : stack.length = 32992
  sret_eq : (stack.drop 8).take 8 = leBytes64 sretPtr
  mWords_eq : ∀ p ∈ kyberEncMWordOffs,
    (stack.drop p.1).take 4 = leBytes32 (((sha3_256List rand).getD p.2 0#8).zeroExtend 32)
  ptr29160_eq : (stack.drop 232).take 8 = leBytes64 (ab0 + 29160#64)
  m_eq : (stack.drop 2480).take 32 = sha3_256List rand
  pkDesc_eq : (stack.drop 12880).take 32 =
    leBytes64 pkPtr ++ leBytes64 1568#64 ++ leBytes64 pkPtr ++ leBytes64 1568#64
  hPkZero_eq : (stack.drop 32944).take 32 = List.replicate 32 0#8

private def b2Senv28 (dead : Nat → Val) : List SymVal :=
  [ .val (dead 0), .val (dead 1), .val (dead 2), .val (dead 3), .val (dead 4),
    .val (dead 5), .val (dead 6), .val (dead 7), .val (dead 8), .val (dead 9),
    .val (dead 10), .val (dead 11), .val (dead 12), .val (dead 13), .val (dead 14),
    .val (dead 15), .val (dead 16), .val (dead 17), .val (dead 18),
    .ptr 0 33056, .ptr 0 27080, .ptr 0 2608, .ptr 0 26816, .ptr 1 384, .ptr 1 0, .ptr 1 384,
    .val (dead 26), .val (dead 27), .val (dead 28), .val (dead 29),
    .ptr 0 2608, .ptr 0 32944, .ptr 0 12880 ]

private theorem b2Env28_eq {bases : Nat → BitVec 64} {env : List Val}
    (hLen : env.length = 33)
    (hLive : [19, 20, 21, 22, 23, 24, 25, 30, 31, 32].map (envGet env) =
      ([.ptr 0 33056, .ptr 0 27080, .ptr 0 2608, .ptr 0 26816, .ptr 1 384,
        .ptr 1 0, .ptr 1 384, .ptr 0 2608, .ptr 0 32944, .ptr 0 12880].map (SymVal.eval bases))) :
    env = (b2Senv28 (envGet env)).map (SymVal.eval bases) := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hLive
  rcases hLive with ⟨h19, h20, h21, h22, h23, h24, h25, h30, h31, h32, _⟩
  refine List.ext_getElem (by simp [b2Senv28, hLen]) fun i hi1 hi2 => ?_
  have hGet : env[i] = envGet env i := by simp [envGet, List.getD_eq_getElem?_getD, hi1]
  rw [hGet]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | 26 | 27 | 28 | 29 => rfl
  | 19 => exact h19 | 20 => exact h20 | 21 => exact h21 | 22 => exact h22
  | 23 => exact h23 | 24 => exact h24 | 25 => exact h25
  | 30 => exact h30 | 31 => exact h31 | 32 => exact h32
  | n + 33 => omega

private theorem step_b0_to_b2_28
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr pkPtr randPtr : BitVec 64} {dqRand : Dfrac} {rand : List (BitVec 8)} {F : SepProp}
    (hRandLen : rand.length = 32)
    (hKeccak136 : KyberEncKeccak136_06Ok envCtx)
    (hCont : ∀ (stack2 : List (BitVec 8)) (dead : Nat → Val),
      StackAtB2_28 (ab 0) sretPtr pkPtr rand stack2 →
      (ptsTo (ab 0) .full stack2 ∗ ptsTo randPtr dqRand rand ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit
          (fun out => match out with
            | .jump nb nvs nrs =>
                arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
                  post tailPost nb nvs nrs
            | .ret vals _ =>
                |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ post vals))
          (fun vals =>
            |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ tailPost vals))
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((kencBlk 2).ops.drop 28).map .orig)
            ((b2Senv28 dead).map (SymVal.eval (kencBases (ab 0) pkPtr randPtr sretPtr))) []
            (fun env' regs' => evalPromotedTerm (kencBlk 2).term env' regs'))) :
    (ptsToUninit (ab 0) 32992 ∗ ptsTo randPtr dqRand rand ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 0 [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 randPtr] [] := by
  let bases := kencBases (ab 0) pkPtr randPtr sretPtr
  have hAlloca := kencAllocaMap_sound ab pkPtr randPtr sretPtr
  refine arm64WpPromotedBlock_kept_enter ?_
  have hBlk0 : mlkemV5KyberEnc_l1.blocks[0]? = some (kencBlk 0) := rfl
  refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg mlkemV5KyberEnc_l1 ab
    (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas ab ∗ post rets))
    (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas ab ∗ tailPost rets))
    (fun o _ => onExit o) 0 [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 randPtr])
  simp only [wpBlockStep, hBlk0, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj, AtomSep.emp_sepConj]
  have hB0Split : (kencBlk 0).ops = (kencBlk 0).ops.take 68 ++
      (.call 0 1 [11, 9, 8] :: (((kencBlk 0).ops.drop 69).take 2 ++ (kencBlk 0).ops.drop 71)) := rfl
  rw [hB0Split]
  have hInitEnv : [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 randPtr].reverse =
      ([.ptr 2 0, .ptr 1 0, .ptr 3 0] : List SymVal).map (SymVal.eval bases) := rfl
  rw [hInitEnv]
  have hUnSplit : ptsToUninit (ab 0) 32992 ⊢ interpUninitCells bases (ab 0) b0InitCells := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.sub_zero] using
      ptsToUninit_to_cells bases (ab 0) 0 32992 b0InitCells (by decide) (by decide) (by decide)
  refine Entails.trans (by sep_perm :
    ((ptsToUninit (ab 0) 32992 ∗ ptsTo randPtr dqRand rand ∗ F) ∗ keptPlanFrame ab) ⊢
      ptsToUninit (ab 0) 32992 ∗ (ptsTo randPtr dqRand rand ∗ F ∗ keptPlanFrame ab)) ?_
  refine Entails.trans (AtomSep.sepConj_mono hUnSplit (Entails.refl _)) ?_
  refine wpOps_of_stepUninitOps (ab := ab) (bases := bases) (allocaMap := kencAllocaMap) rfl hAlloca
    (b0Prefix_eval 0#64).1 ?_
  -- Op 68: keccak2_136_06(ab0+12880, ab0+28896, ab0+2608) over `rand` (32 B)
  have hArgs68 : envGetList (b0Senv68.map (SymVal.eval bases)) [11, 9, 8] =
      [.int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 2608#64)] := by
    rw [MlKemV5BufSim.envGetList_map_symVal,
        show [11, 9, 8].map (symEnvGet b0Senv68) =
          [symEnvGet b0Senv68 11, symEnvGet b0Senv68 9, symEnvGet b0Senv68 8] from rfl,
        (b0Prefix_eval 0#64).2.1]
    rfl
  let m := sha3_256List rand
  have hmLen : m.length = 32 :=
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_256List_length rand
  have hDescEq : interpUninitCells bases (ab 0) b0CellsDesc =
      ptsTo (ab 0 + 12880#64) .full (leBytes64 randPtr ++ leBytes64 32#64 ++ leBytes64 randPtr ++ leBytes64 32#64) := by
    simp only [b0CellsDesc, interpUninitCells, interpUninitCell, SymVal.eval, bases, kencBases,
      val_encodeLE_w64_eq, AtomSep.sepConj_emp]
    have h1 := ptsTo_append (addr := ab 0 + 12880#64) (dq := .full) (bs1 := leBytes64 randPtr)
      (bs2 := leBytes64 32#64) (by simp)
    have h2 := ptsTo_append (addr := ab 0 + 12880#64) (dq := .full)
      (bs1 := leBytes64 randPtr ++ leBytes64 32#64) (bs2 := leBytes64 randPtr) (by simp)
    have h3 := ptsTo_append (addr := ab 0 + 12880#64) (dq := .full)
      (bs1 := leBytes64 randPtr ++ leBytes64 32#64 ++ leBytes64 randPtr) (bs2 := leBytes64 32#64) (by simp)
    simp only [AtomSep.Pure.leBytes64_length, List.length_append, BitVec.add_assoc] at h1 h2 h3
    rw [h3, h2, h1]; simp only [AtomSep.sepConj_assoc]; rfl
  have hOut0Bupd : interpUninitCells bases (ab 0) b0CellsOut0Init ⊢ |==> ptsToUninit (ab 0 + 28896#64) 32 := by
    simp only [b0CellsOut0Init, interpUninitCells, interpUninitCell, SymVal.eval,
      val_encodeLE_w128_eq, AtomSep.sepConj_emp]
    have hu1 : ptsTo (ab 0 + 28896#64) .full (leBytes128 0#128) ⊢ |==> ptsToUninit (ab 0 + 28896#64) 16 := by
      simpa using ptsTo_uninit_of_full (ab 0 + 28896#64) (leBytes128 0#128)
    have hu2 : ptsTo (ab 0 + 28912#64) .full (leBytes128 0#128) ⊢ |==> ptsToUninit (ab 0 + 28912#64) 16 := by
      simpa using ptsTo_uninit_of_full (ab 0 + 28912#64) (leBytes128 0#128)
    refine Entails.trans (AtomSep.sepConj_mono hu1 hu2) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)) ?_
    rw [AtomSep.bupd_trans]
    refine AtomSep.bupd_mono ?_
    have hM := (AtomSep.ptsToUninit_split_at (ab 0) 28896 16 16 (by omega)).symm
    simpa using Entails.of_eq hM
  obtain ⟨spec68, hSpecCall68, hSpecPre68, hSpecPost68⟩ := hKeccak136 dqRand randPtr rand (by omega)
  refine wpOps_cons_call_arm64 spec68 hArgs68 hSpecCall68
    (F := interpUninitCells bases (ab 0) b0CellsPre ∗ interpUninitCells bases (ab 0) b0CellsMid1 ∗
          interpUninitCells bases (ab 0) b0CellsMid2 ∗ interpUninitCells bases (ab 0) b0CellsSuf ∗
          F ∗ keptPlanFrame ab) ?_ fun rets => ?_
  · simp only [interpUninitCells_append, interpUninitCells, interpUninitCell, AtomSep.sepConj_emp]
    rw [hDescEq]
    refine Entails.trans (Q :=
      (ptsTo (ab 0 + 12880#64) .full (leBytes64 randPtr ++ leBytes64 32#64 ++ leBytes64 randPtr ++ leBytes64 32#64) ∗
        ptsTo randPtr dqRand rand ∗
        interpUninitCells bases (ab 0) b0CellsOut0Init ∗
        ptsToUninit (ab 0 + 2608#64) 32) ∗
      (interpUninitCells bases (ab 0) b0CellsPre ∗ interpUninitCells bases (ab 0) b0CellsMid1 ∗
        interpUninitCells bases (ab 0) b0CellsMid2 ∗ interpUninitCells bases (ab 0) b0CellsSuf ∗
        F ∗ keptPlanFrame ab)) (by sep_perm) ?_
    refine AtomSep.sepConj_mono ?_ (Entails.refl _)
    refine Entails.trans ?_ (hSpecPre68 (ab 0 + 12880#64) (ab 0 + 28896#64) (ab 0 + 2608#64))
    rw [hRandLen]
    exact AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono (Entails.refl _)
      (AtomSep.sepConj_mono hOut0Bupd (bupd_intro _)))
  · refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _)
      (hSpecPost68 (ab 0 + 12880#64) (ab 0 + 28896#64) (ab 0 + 2608#64) rets)) ?_
    rw [hRandLen]
    refine Entails.trans (by sep_perm :
      ((interpUninitCells bases (ab 0) b0CellsPre ∗ interpUninitCells bases (ab 0) b0CellsMid1 ∗
          interpUninitCells bases (ab 0) b0CellsMid2 ∗ interpUninitCells bases (ab 0) b0CellsSuf ∗
          F ∗ keptPlanFrame ab) ∗
        (ptsTo (ab 0 + 12880#64) .full (leBytes64 randPtr ++ leBytes64 32#64 ++ leBytes64 randPtr ++ leBytes64 32#64) ∗
          ptsTo randPtr dqRand rand ∗ ptsTo (ab 0 + 28896#64) .full m ∗ ptsTo (ab 0 + 2608#64) .full m ∗
          ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0]⌝)) ⊢
      ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0]⌝ ∗
        (ptsTo (ab 0 + 12880#64) .full (leBytes64 randPtr ++ leBytes64 32#64 ++ leBytes64 randPtr ++ leBytes64 32#64) ∗
          ptsTo randPtr dqRand rand ∗ ptsTo (ab 0 + 28896#64) .full m ∗ ptsTo (ab 0 + 2608#64) .full m ∗
          interpUninitCells bases (ab 0) b0CellsPre ∗ interpUninitCells bases (ab 0) b0CellsMid1 ∗
          interpUninitCells bases (ab 0) b0CellsMid2 ∗ interpUninitCells bases (ab 0) b0CellsSuf ∗
          F ∗ keptPlanFrame ab)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨r0, hRets⟩ => ?_
    subst hRets
    have hPostCells : (ptsTo (ab 0 + 12880#64) .full (leBytes64 randPtr ++ leBytes64 32#64 ++ leBytes64 randPtr ++ leBytes64 32#64) ∗
        ptsTo randPtr dqRand rand ∗ ptsTo (ab 0 + 28896#64) .full m ∗ ptsTo (ab 0 + 2608#64) .full m ∗
        interpUninitCells bases (ab 0) b0CellsPre ∗ interpUninitCells bases (ab 0) b0CellsMid1 ∗
        interpUninitCells bases (ab 0) b0CellsMid2 ∗ interpUninitCells bases (ab 0) b0CellsSuf ∗
        F ∗ keptPlanFrame ab) ⊢
        (interpUninitCells bases (ab 0) [] ∗
          (interpUninitCells bases (ab 0) (b0PostCallCells m) ∗ ptsTo randPtr dqRand rand ∗ F ∗ keptPlanFrame ab)) := by
      simp only [b0PostCallCells, interpUninitCells_append, interpUninitCells, interpUninitCell,
        AtomSep.sepConj_emp, AtomSep.emp_sepConj]
      rw [hDescEq]; sep_perm
    refine Entails.trans hPostCells ?_
    have hEnv69 : [Val.int W.w64 r0].reverse ++ b0Senv68.map (SymVal.eval bases) =
        (.val (.int .w64 r0) :: b0Senv68).map (SymVal.eval bases) := rfl
    rw [hEnv69]
    refine wpOps_of_stepUninitOps (ab := ab) (bases := bases) (allocaMap := kencAllocaMap) rfl hAlloca
      (b0Prefix_eval r0).2.2 ?_
    simp only [interpUninitCells, AtomSep.emp_sepConj]
    have hB0Drop71 : (kencBlk 0).ops.drop 71 = .load .w8 0 :: (kencBlk 0).ops.drop 72 := rfl
    rw [hB0Drop71]
    refine wpOps_load_materialize_cells bases (ab 0) 0 32992 (b0PostCallCells m)
      (b0PostCallCells_contig hmLen) (by decide) fun stack0 hLen0 hMemI hMemV => ?_
    rw [← hB0Drop71]
    simp only [BitVec.add_zero, Nat.sub_zero] at hLen0 hMemI hMemV ⊢
    have hSret0 : (stack0.drop 8).take 8 = leBytes64 sretPtr := by
      have h := hMemV 8 .w64 (.ptr 3 0) (by simp [b0PostCallCells, b0CellsPre])
      simpa [MemW.bytes, SymVal.eval, bases, kencBases, val_encodeLE_w64_eq] using h
    have hPtr29160_0 : (stack0.drop 232).take 8 = leBytes64 (ab 0 + 29160#64) := by
      have h := hMemV 232 .w64 (.ptr 0 29160) (by simp [b0PostCallCells, b0CellsPre])
      simpa [MemW.bytes, SymVal.eval, bases, kencBases, val_encodeLE_w64_eq] using h
    have hM0 : (stack0.drop 28896).take 32 = m := by
      have h := hMemI 28896 m (by simp [b0PostCallCells])
      simpa [hmLen] using h
    let ms : Nat → BitVec 8 := fun i => m.getD i 0#8
    have hRo0 : ∀ i < 32, (stack0.drop (28896 + i)).take 1 = [ms i] := by
      intro i hi
      have h1 := congrArg (fun l => (l.drop i).take 1) hM0
      simp only [List.drop_take, List.drop_drop, List.take_take] at h1
      rw [show min 1 (32 - i) = 1 by omega] at h1
      rw [h1]
      have hlt : i < m.length := by omega
      simp [ms, List.getD_eq_getElem?_getD, hlt, List.take_one_drop_eq_of_lt_length]
    refine Entails.trans ?_ (wpOps_to_arm64WpFuncM_orig (tailPost := fun _ => emp) _ _)
    have hRunOk := b0b1b2_byteStep_ok r0
    cases hRun : b0b1b2Run r0 with
    | none => rw [hRun] at hRunOk; exact False.elim hRunOk
    | some tup =>
        rcases tup with ⟨e0, w0, e1a, w1a, e1b, w1b, e1c, w1c, e2, w2⟩
        rw [hRun] at hRunOk
        unfold b0b1b2Run at hRun
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRun
        rcases hRun with ⟨⟨e0', w0'⟩, hS0, ⟨e1a', w1a'⟩, hS1a, ⟨e1b', w1b'⟩, hS1b,
          ⟨e1c', w1c'⟩, hS1c, ⟨e2', w2'⟩, hS2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hEnv71 : (b0Senv71 r0).map (SymVal.eval bases) =
            ((b0Senv71 r0).map BVal.sym).map (BVal.eval bases ms) := by
          simp [List.map_map, Function.comp, BVal.eval]
        rw [hEnv71]
        have hDrop71Nil : ((kencBlk 0).ops.drop 71).map PromotedOp.orig =
            ((kencBlk 0).ops.drop 71).map PromotedOp.orig ++ [] := by simp
        rw [hDrop71Nil]
        refine arm64WpFuncM_of_stepByteOps (bases := bases) (ms := ms) (bs0 := stack0)
          (ws := []) hAlloca hLen0 hRo0 rfl rfl hS0 fun hB0 hD0 => ?_
        simp only [evalPromotedOps, arm64WpFuncM, wpFuncM]
        have hTerm0 : (kencBlk 0).term =
            .br 1 [36, 34, 27, 13, 21, 28, 5, 87, 93, 85, 78, 66, 67, 113, 52] := rfl
        rw [hTerm0]; simp only [wpTerm, envGetList_map_bVal]
        refine Entails.trans (by sep_perm :
          (ptsTo (ab 0) .full (applyByteWrites bases ms stack0 w0') ∗
            ptsTo randPtr dqRand rand ∗ F ∗ keptPlanFrame ab) ⊢
          (ptsTo (ab 0) .full (applyByteWrites bases ms stack0 w0') ∗
            ptsTo randPtr dqRand rand ∗ F) ∗ keptPlanFrame ab) ?_
        refine arm64WpPromotedBlock_kept_exit ?_
        -- Block 1
        refine arm64WpPromotedBlock_kept_step (blkId := 1) rfl ?_
        have hB1Ops : (kencBlk 1).ops =
            (kencBlk 1).ops.take 90 ++
            (((kencBlk 1).ops.drop 90).take 90 ++ (kencBlk 1).ops.drop 180) := by
          rw [show (kencBlk 1).ops.drop 180 = ((kencBlk 1).ops.drop 90).drop 90 by rw [List.drop_drop],
              List.take_append_drop, List.take_append_drop]
        have hB1Split : (kencBlk 1).ops.map PromotedOp.orig =
            ((kencBlk 1).ops.take 90).map .orig ++
            ((((kencBlk 1).ops.drop 90).take 90).map .orig ++
              (((kencBlk 1).ops.drop 180).map .orig ++ [])) := by
          rw [List.append_nil, ← List.map_append, ← List.map_append, ← hB1Ops]
        rw [hB1Split, ← List.map_reverse]
        refine arm64WpFuncM_of_stepByteOps (bases := bases) (ms := ms) (bs0 := stack0)
          hAlloca hLen0 hRo0 hB0 hD0 hS1a fun hB1a hD1a => ?_
        refine arm64WpFuncM_of_stepByteOps (bases := bases) (ms := ms) (bs0 := stack0)
          hAlloca hLen0 hRo0 hB1a hD1a hS1b fun hB1b hD1b => ?_
        refine arm64WpFuncM_of_stepByteOps (bases := bases) (ms := ms) (bs0 := stack0)
          hAlloca hLen0 hRo0 hB1b hD1b hS1c fun hB1c hD1c => ?_
        simp only [evalPromotedOps]
        have hTerm1 : (kencBlk 1).term =
            .br 2 [221, 220, 219, 0, 6, 17, 76, 214, 213, 212, 211, 210, 209, 208, 207] := rfl
        rw [hTerm1]
        simp only [evalPromotedTerm, envGetList_map_bVal, arm64WpFuncM, wpFuncM]
        -- Block 2 ops 0..27
        refine arm64WpPromotedBlock_kept_step (blkId := 2) rfl ?_
        have hB2Split : (kencBlk 2).ops.map PromotedOp.orig =
            ((kencBlk 2).ops.take 28).map .orig ++ ((kencBlk 2).ops.drop 28).map .orig := by
          rw [← List.map_append, List.take_append_drop]
        rw [hB2Split, ← List.map_reverse]
        refine arm64WpFuncM_of_stepByteOps (bases := bases) (ms := ms) (bs0 := stack0)
          hAlloca hLen0 hRo0 hB1c hD1c hS2 fun hB2 _ => ?_
        -- Extract StackAtB2_28 and b2Env28_eq from hRunOk
        simp only [Prod.mk.injEq] at hRunOk
        rcases hRunOk with ⟨hE2Len, hE2Live, hDisj8, hDisj232, hLk12880, hLk12888,
          hLk12896, hLk12904, hLk32944, hLk32960, hLkM, hLkW⟩
        let stack2 := applyByteWrites bases ms stack0 w2'
        have hBndS0 : writesInBounds stack0.length w2' = true := by rw [hLen0]; exact hB2
        have hLen2 : stack2.length = 32992 := by
          rw [applyByteWrites_length hBndS0, hLen0]
        have hStack2 : StackAtB2_28 (ab 0) sretPtr pkPtr rand stack2 :=
          { len := hLen2
            sret_eq := by
              rw [applyByteWrites_disjoint_slice hBndS0 hDisj8]; exact hSret0
            ptr29160_eq := by
              rw [applyByteWrites_disjoint_slice hBndS0 hDisj232]; exact hPtr29160_0
            m_eq := by
              refine slice_eq_of_bytes hmLen (by omega) fun i hi => ?_
              have hLkI : lookupByteWrite (2480 + i) .w8 w2' = some (.m8 i) := by
                have hAt := congrArg (fun l => l[i]?) hLkM
                simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
                  Option.some.injEq] at hAt
                exact hAt
              have hSl := applyByteWrites_lookup_slice (bases := bases) (ms := ms) hBndS0 hLkI
              simpa [stack2, MemW.bytes, BVal.eval, val_encodeLE_w8_eq, ms] using hSl
            mWords_eq := by
              intro p hp
              obtain ⟨k, hk, hGet⟩ := List.getElem_of_mem hp
              have hLkP : lookupByteWrite p.1 .w32 w2' = some (.m32 p.2) := by
                have hAt := congrArg (fun l => l[k]?) hLkW
                simp only [List.getElem?_map, List.getElem?_eq_getElem hk, hGet,
                  Option.map_some, Option.some.injEq] at hAt
                exact hAt
              have hSl := applyByteWrites_lookup_slice (bases := bases) (ms := ms) hBndS0 hLkP
              simpa [stack2, MemW.bytes, BVal.eval, val_encodeLE_w32_eq, ms, m] using hSl
            pkDesc_eq := by
              have h0 := applyByteWrites_lookup_slice (bases := bases) (ms := ms) hBndS0 hLk12880
              have h1 := applyByteWrites_lookup_slice (bases := bases) (ms := ms) hBndS0 hLk12888
              have h2 := applyByteWrites_lookup_slice (bases := bases) (ms := ms) hBndS0 hLk12896
              have h3 := applyByteWrites_lookup_slice (bases := bases) (ms := ms) hBndS0 hLk12904
              simp only [MemW.bytes, BVal.eval, SymVal.eval, bases, kencBases,
                val_encodeLE_w64_eq] at h0 h1 h2 h3
              have h01 := slice_concat_eq h0 h1
              have h012 := slice_concat_eq h01 h2
              exact slice_concat_eq h012 h3
            hPkZero_eq := by
              have h0 := applyByteWrites_lookup_slice (bases := bases) (ms := ms) hBndS0 hLk32944
              have h1 := applyByteWrites_lookup_slice (bases := bases) (ms := ms) hBndS0 hLk32960
              simp only [MemW.bytes, BVal.eval, SymVal.eval, val_encodeLE_w128_eq] at h0 h1
              have h01 := slice_concat_eq h0 h1
              have hZ : leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 := by decide
              rwa [hZ] at h01 }
        have hEnv2Eq : e2'.map (BVal.eval bases ms) =
            (b2Senv28 (envGet (e2'.map (BVal.eval bases ms)))).map (SymVal.eval bases) := by
          refine b2Env28_eq (by simp [hE2Len]) ?_
          have hL := congrArg (List.map (BVal.eval bases ms)) hE2Live
          simp only [List.map_cons, List.map_nil, BVal.eval] at hL
          simpa only [List.map_cons, List.map_nil, envGet_map_bVal, BVal.eval] using hL
        rw [hEnv2Eq]
        exact hCont stack2 (envGet (e2'.map (BVal.eval bases ms))) hStack2

/-! ## 4. Stepping `b2` Op `28` (`H(pk)`, `G(m || H(pk))`, `memset`) → `b3` → `b4` -/

private theorem ptsTo_merge_writeSlice {base : BitVec 64} {bs mid' : List (BitVec 8)} {off len : Nat}
    (hRange : off + len ≤ bs.length) (hMid : mid'.length = len) (hBnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full mid' ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) =
    ptsTo base .full (AtomSep.Pure.writeSlice bs off mid') := by
  rw [ptsTo_merge_sub (by simp; omega) hMid (by simp; omega)]
  simp [AtomSep.Pure.writeSlice, List.append_assoc, hMid]

private theorem writeSlice_len {bs mid' : List (BitVec 8)} {off : Nat}
    (hRange : off + mid'.length ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off mid').length = bs.length := by
  simp [AtomSep.Pure.writeSlice]; omega

private def chunk16Of (bs : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  (Val.decodeLE .w128 ((bs.drop (16 * k)).take 16)).as128

private theorem encodeLE_w128_chunk16Of {bs : List (BitVec 8)} {k : Nat}
    (hR : 16 * k + 16 ≤ bs.length) :
    Val.encodeLE .w128 (.v128 (chunk16Of bs k)) = (bs.drop (16 * k)).take 16 := by
  have hLen : ((bs.drop (16 * k)).take 16).length = 16 := by simp; omega
  have hDec := Val.encodeLE_decodeLE .w128 (bs := (bs.drop (16 * k)).take 16) (by simpa [MemW.bytes] using hLen)
  have hTy : ∃ v : BitVec 128, Val.decodeLE .w128 ((bs.drop (16 * k)).take 16) = .v128 v := by
    refine ⟨_, rfl⟩
  rcases hTy with ⟨v, hv⟩
  simpa [chunk16Of, hv, Val.as128] using hDec

private theorem stack_sb_matches {ab0 : BitVec 64} {stack : List (BitVec 8)}
    (hLen : stack.length = 32992) :
    SymBuf.Matches { base := ab0, len := 32992, chunk16 := some (chunk16Of stack) }
      (.init ab0 .full stack) := by
  refine ⟨stack, rfl, hLen, by dsimp; omega, fun _ h => by simp at h, fun _ _ h => by simp [lookupNat] at h,
    fun _ _ h => by simp [lookupNat] at h, fun f k hf _ hR => ?_⟩
  simp only [Option.some.injEq] at hf; subst hf; dsimp only at hR
  exact (encodeLE_w128_chunk16Of (by omega)).symm

private theorem lookupNat_none_of_all_disjoint {xs : List (Nat × BitVec 128)} {lo len off : Nat}
    (hAll : xs.all (fun p => disjointRange lo len p.1 16) = true)
    (hIn : lo ≤ off ∧ off + 16 ≤ lo + len) :
    lookupNat xs off = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨o, v⟩
      simp only [List.all_cons, Bool.and_eq_true, disjointRange, Bool.or_eq_true] at hAll
      have hNe : Nat.beq o off = false := by
        cases hEq : Nat.beq o off with
        | false => rfl
        | true =>
            have ho := Nat.eq_of_beq_eq_true hEq; subst ho
            rcases hAll.1 with h1 | h2
            · have := Nat.le_of_ble_eq_true h1; omega
            · have := Nat.le_of_ble_eq_true h2; omega
      simp [lookupNat, hNe, ih hAll.2]

private theorem stack_slice_preserved_of_chunk16 {ab0 : BitVec 64} {stack stack' : List (BitVec 8)}
    {sb' : SymBuf} {lo nChunks : Nat}
    (hLo : lo % 16 = 0) (hLen : stack.length = 32992) (hR : lo + 16 * nChunks ≤ 32992)
    (hChunk : sb'.chunk16 = some (chunk16Of stack))
    (hLen' : sb'.len = 32992)
    (hM' : sb'.Matches (.init ab0 .full stack'))
    (hDisj : sb'.cache16.all (fun p => disjointRange lo (16 * nChunks) p.1 16) = true) :
    (stack'.drop lo).take (16 * nChunks) = (stack.drop lo).take (16 * nChunks) := by
  rcases hM' with ⟨bs', hEq, hBsLen, _, _, _, _, hCh⟩
  injection hEq with _ _ hBsEq; subst hBsEq
  induction nChunks with
  | zero => simp
  | succ n ih =>
      have hPre := ih (by omega) (by
        refine List.all_eq_true.mpr fun p hp => ?_
        have hP := List.all_eq_true.mp hDisj p hp
        simp only [disjointRange, Bool.or_eq_true] at hP ⊢
        rcases hP with h1 | h2
        · left; exact Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true h1; omega)
        · right; exact h2)
      have hOff : lo + 16 * n = 16 * (lo / 16 + n) := by omega
      have hNone : lookupNat sb'.cache16 (16 * (lo / 16 + n)) = none :=
        lookupNat_none_of_all_disjoint hDisj (by omega)
      have hStep := hCh (chunk16Of stack) (lo / 16 + n) hChunk hNone (by omega)
      rw [encodeLE_w128_chunk16Of (by omega), ← hOff] at hStep
      have hCat' := slice_concat_eq hPre hStep
      have hCat := slice_concat_eq (bs := stack) (off := lo) (len1 := 16 * n) (len2 := 16) rfl rfl
      rw [show 16 * (n + 1) = 16 * n + 16 by omega]
      rw [hCat', hCat]

private theorem subslice_of_slice_eq {bs1 bs2 : List (BitVec 8)} {lo len o l : Nat}
    (hEq : (bs1.drop lo).take len = (bs2.drop lo).take len) (hLo : lo ≤ o) (hHi : o + l ≤ lo + len) :
    (bs1.drop o).take l = (bs2.drop o).take l := by
  have h1 := congrArg (fun xs => (xs.drop (o - lo)).take l) hEq
  simp only [List.drop_take, List.drop_drop, List.take_take] at h1
  rw [show lo + (o - lo) = o by omega, show min l (len - (o - lo)) = l by omega] at h1
  exact h1

private theorem stack_slice_from_cache16 {ab0 : BitVec 64} {stack' : List (BitVec 8)}
    {sb' : SymBuf} {off : Nat} {v : BitVec 128}
    (hM' : sb'.Matches (.init ab0 .full stack')) (hLk : lookupNat sb'.cache16 off = some v) :
    (stack'.drop off).take 16 = leBytes128 v := by
  rcases hM' with ⟨bs', hEq, _, _, _, hC16, _, _⟩
  injection hEq with _ _ hBsEq; subst hBsEq
  simpa [val_encodeLE_w128_eq] using (hC16 off v hLk).2.2

private def stepPureStoreOp (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (ws : List ByteWrite) : Option (List SymVal × List ByteWrite) :=
  match op with
  | .pure p args =>
      (stepKencPure allocaMap p (args.map (symEnvGet senv))).map fun sv => (sv :: senv, ws)
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) 32992 then
            some (senv, (off, w, .sym (symEnvGet senv valVar)) :: ws)
          else none
      | _ => none
  | _ => none

private def stepPureStoreOps (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List ByteWrite → Option (List SymVal × List ByteWrite)
  | [], senv, ws => some (senv, ws)
  | op :: rest, senv, ws =>
      match stepPureStoreOp allocaMap op senv ws with
      | none => none
      | some (senv', ws') => strictHead senv' fun senv'' => stepPureStoreOps allocaMap rest senv'' ws'

private theorem bufFuncMReaches_of_stepPureStoreOps
    {α : Type} {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {ws ws' : List ByteWrite} {bs0 : List (BitVec 8)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen0 : bs0.length = 32992)
    (hBnd0 : writesInBounds 32992 ws = true)
    (hStep : stepPureStoreOps allocaMap ops senv ws = some (senv', ws'))
    (hCont : writesInBounds 32992 ws' = true →
      BufFuncMReaches [.init (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws')]
        (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws)]
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing senv ws with
  | nil =>
      simp only [stepPureStoreOps, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩; exact hCont hBnd0
  | cons op tl ih =>
      simp only [stepPureStoreOps] at hStep
      cases hOp : stepPureStoreOp allocaMap op senv ws with
      | none => simp [hOp] at hStep
      | some res =>
          rcases res with ⟨senv1, ws1⟩
          simp only [hOp, strictHead_eq] at hStep
          cases op with
          | pure p args =>
              simp only [List.map_cons, List.cons_append, evalPromotedOps]
              simp only [stepPureStoreOp, Option.map_eq_some_iff] at hOp
              rcases hOp with ⟨sv, hP, hEq⟩; cases hEq
              rw [stepKencPure_eval_sound (symAddr := symAddr) (tls := tls) hAlloca hP]
              exact ih hBnd0 hStep
          | store w addrVar valVar =>
              simp only [List.map_cons, List.cons_append, evalPromotedOps]
              simp only [stepPureStoreOp] at hOp
              cases hAddr : symEnvGet senv addrVar with
              | ptr idx off =>
                  cases idx with
                  | succ _ => simp [hAddr] at hOp
                  | zero =>
                      simp only [hAddr] at hOp; split at hOp
                      · rename_i hCond
                        simp only [Option.some.injEq, Prod.mk.injEq] at hOp
                        rcases hOp with ⟨rfl, rfl⟩
                        have hR0 := Nat.le_of_ble_eq_true hCond
                        have hBndBs0 : writesInBounds bs0.length ws = true := by rw [hLen0]; exact hBnd0
                        have hBsLen : (applyByteWrites bases (fun _ => 0#8) bs0 ws).length = 32992 := by
                          rw [applyByteWrites_length hBndBs0, hLen0]
                        have hBnd1 : writesInBounds 32992 ((off, w, .sym (symEnvGet senv valVar)) :: ws) = true := by
                          simp only [writesInBounds, List.all_cons, hCond, Bool.true_and]; exact hBnd0
                        have hWPos : 1 ≤ w.bytes := by cases w <;> decide
                        have hOffLt : off < 2 ^ 64 := by omega
                        have hSubOff : (bases 0 + BitVec.ofNat 64 off - bases 0).toNat = off := by
                          rw [show bases 0 + BitVec.ofNat 64 off - bases 0 = BitVec.ofNat 64 off by
                            rw [BitVec.add_comm, BitVec.add_sub_cancel],
                            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt]
                        have hAddrEq : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                            bases 0 + BitVec.ofNat 64 off := by
                          rw [MlKemV5BufSim.envGet_map_symVal, hAddr, symVal_ptr_eval_as64]
                        have hValEq : envGet (senv.map (SymVal.eval bases)) valVar =
                            (symEnvGet senv valVar).eval bases :=
                          MlKemV5BufSim.envGet_map_symVal bases senv valVar
                        rw [hAddrEq, hValEq]
                        refine BufFuncMReachesAux.store_at (idx := 0)
                          (c := .init (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws))
                          (cs' := [.init (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ((off, w, .sym (symEnvGet senv valVar)) :: ws))])
                          (by rfl) ?_ (by simpa [BufMem.replaceAt] using ih hBnd1 hStep)
                        have hWrEq : updateBytes (applyByteWrites bases (fun _ => 0#8) bs0 ws) off
                            (Val.encodeLE w ((symEnvGet senv valVar).eval bases)) =
                            applyByteWrites bases (fun _ => 0#8) bs0 ((off, w, .sym (symEnvGet senv valVar)) :: ws) := by
                          simp [applyByteWrites, BVal.eval, updateBytes, AtomSep.Pure.writeSlice, List.append_assoc]
                        dsimp only [BufCell.write]; rw [hSubOff, hWrEq]
                        have hBnd64 : (applyByteWrites bases (fun _ => 0#8) bs0 ws).length ≤ 2 ^ 64 := by omega
                        have hR : off + w.bytes ≤ (applyByteWrites bases (fun _ => 0#8) bs0 ws).length := by omega
                        simp only [hBnd64, hR, and_self, ↓reduceIte]
                      · simp at hOp
              | _ => simp [hAddr] at hOp
          | undef _ | assert _ | load _ _ | loadAtm _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _
          | casAtm _ _ _ _ _ _ | loadExcl _ _ _ | storeExcl _ _ _ _ | call _ _ _ | callInd _ _ _
          | syscall _ _ | isaRaw _ _ => simp [stepPureStoreOp] at hOp

private theorem arm64WpFuncM_of_stepPureStoreOps
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {ws ws' : List ByteWrite} {bs0 : List (BitVec 8)}
    {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen0 : bs0.length = 32992)
    (hBnd0 : writesInBounds 32992 ws = true)
    (hStep : stepPureStoreOps allocaMap ops senv ws = some (senv', ws'))
    (hCont : writesInBounds 32992 ws' = true →
      (ptsTo (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws') ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  rw [MlKemV5BufSim.evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hReach : BufFuncMReaches [.init (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws)]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧
        m' = [.init (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws')] ∧
        writesInBounds 32992 ws' = true) arm64BufRawSem :=
    bufFuncMReaches_of_stepPureStoreOps hAlloca hLen0 hBnd0 hStep fun hB =>
      BufFuncMReachesAux.ret ⟨rfl, rfl, hB⟩
  rw [List.append_nil] at hReach
  have h0 : (ptsTo (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws) ∗ F) ⊢
      interpBufMem arm64V4Arch.logic [.init (bases 0) .full (applyByteWrites bases (fun _ => 0#8) bs0 ws)] ∗ F := by
    simp [AtomSep.sepConj_emp]; exact Entails.refl _
  refine Entails.trans h0 ?_
  exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun _ m' ⟨hp, hm', hB⟩ => by
      subst hp; subst hm'
      simpa [arm64WpFuncM, AtomSep.sepConj_emp] using hCont hB

private def kencBases4 (ab0 pkPtr ro3Ptr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0 | 1 => pkPtr | 2 => ro3Ptr | _ => 0#64

private def kencSymMap4 : SymId → Option SymVal
  | 3 => some (.ptr 2 0) | _ => none

private theorem kencSymMap4_sound (envCtx : Arm64EnvCtx) (ab0 pkPtr : BitVec 64) :
    ∀ s sv, kencSymMap4 s = some sv →
      sv.eval (kencBases4 ab0 pkPtr (envCtx.symAddr 3)) = .int .w64 (envCtx.symAddr s) := by
  intro s sv h
  match s with
  | 3 => simp only [kencSymMap4, Option.some.injEq] at h; subst h; rfl
  | 0 | 1 | 2 | _ + 4 => simp [kencSymMap4] at h

private theorem kencAllocaMap4_sound (ab : AllocaId → BitVec 64) (pkPtr ro3Ptr : BitVec 64) :
    ∀ slot sv, kencAllocaMap slot = some sv →
      sv.eval (kencBases4 (ab 0) pkPtr ro3Ptr) = .int .w64 (ab slot) := by
  intro slot sv h
  cases slot with
  | zero => simp only [kencAllocaMap, Option.some.injEq] at h; subst h; rfl
  | succ _ => simp [kencAllocaMap] at h

private structure StackAtB4
    (ab0 sretPtr : BitVec 64) (pk rand stack : List (BitVec 8)) : Prop where
  len : stack.length = 32992
  sret_eq : (stack.drop 8).take 8 = leBytes64 sretPtr
  mWords_eq : ∀ p ∈ kyberEncMWordOffs,
    (stack.drop p.1).take 4 = leBytes32 (((sha3_256List rand).getD p.2 0#8).zeroExtend 32)
  ptr29160_eq : (stack.drop 232).take 8 = leBytes64 (ab0 + 29160#64)
  m_eq : (stack.drop 2480).take 32 = sha3_256List rand
  hPk_eq : (stack.drop 2512).take 32 = sha3_256List pk
  kBar_eq : (stack.drop 2544).take 32 = (sha3_512List (sha3_256List rand ++ sha3_256List pk)).take 32
  coins_eq : (stack.drop 2576).take 32 = (sha3_512List (sha3_256List rand ++ sha3_256List pk)).drop 32
  aZero_eq : (stack.drop 12880).take 10240 = List.replicate 10240 0#8
  tailZero_eq : (stack.drop 23120).take 32 = List.replicate 32 0#8
  hPkHi_eq : (stack.drop 32944).take 32 = sha3_256List pk

private def b4EntrySArgs (cst3b70 : BitVec 128) : List SymVal :=
  [ .val (.int .w64 0#64),
    .ptr 1 0,
    .ptr 1 384,
    .ptr 1 0,
    .ptr 1 384,
    .ptr 0 26816,
    .ptr 0 2608,
    .ptr 0 27080,
    .ptr 0 33056,
    .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 ((3329#64).truncate 16))),
    .ptr 0 12880,
    .val (.v128 340261597812727650982291982701393870848#128),
    .val (.v128 cst3b70) ]

private def b3EntrySArgs : List SymVal :=
  [ .val (.int .w64 0#64), .val (.int .w64 3329#64),
    .ptr 1 384, .ptr 1 0, .ptr 1 384,
    .ptr 0 26816, .ptr 0 2608, .ptr 0 27080, .ptr 0 33056,
    .val (.v128 0#128), .ptr 0 12880,
    .val (.v128 340261597812727650982291982701393870848#128),
    .val (.v128 0#128) ]

private def b2Run (ab0 r1 r2 : BitVec 64) (dead : Nat → Val) (fA fD fF : Nat → BitVec 128) := do
  let sbA : SymBuf := { base := ab0, len := 32992, chunk16 := some fA }
  let (e53, bufs53) ← stepMlKemOpsFast (fun _ => none) kencAllocaMap
    (((kencBlk 2).ops.drop 29).take 24) (.val (.int .w64 r1) :: b2Senv28 dead) [sbA]
  let (e69, w69) ← stepPureStoreOps kencAllocaMap (((kencBlk 2).ops.drop 53).take 16) e53 []
  let sbD : SymBuf := { base := ab0, len := 32992, chunk16 := some fD }
  let (e100, bufs100) ← stepMlKemOpsFast (fun _ => none) kencAllocaMap
    (((kencBlk 2).ops.drop 70).take 30) (.val (.int .w64 r2) :: e69) [sbD]
  let sbF : SymBuf := { base := ab0, len := 32992, chunk16 := some fF }
  let (eB2End, bufsB2End) ← stepMlKemOpsFast (fun _ => none) kencAllocaMap
    ((kencBlk 2).ops.drop 101) (.ptr 0 12880 :: e100) [sbF]
  return (e53, bufs53, e69, w69, e100, bufs100, eB2End, bufsB2End)

private theorem b2_eval_ok (ab0 r1 r2 : BitVec 64) (dead : Nat → Val) (fA fD fF : Nat → BitVec 128) :
    match b2Run ab0 r1 r2 dead fA fD fF with
    | none => False
    | some (_, bufs53, e69, w69, e100, bufs100, eB2End, bufsB2End) =>
        (match bufs53 with
          | [sb] =>
              sb.base = ab0 ∧ sb.len = 32992 ∧ sb.dq = .full ∧
              sb.chunk16 = some fA ∧
              lookupNat sb.cache16 2512 = some (fA 2059) ∧
              lookupNat sb.cache16 2528 = some (fA 2060) ∧
              (sb.cache16.all fun p => disjointRange 0 2512 p.1 16) = true ∧
              (sb.cache16.all fun p => disjointRange 32944 32 p.1 16) = true
          | _ => False) ∧
        ([17, 16, 14].map (symEnvGet e69) = [.ptr 0 28896, .ptr 0 2608, .ptr 0 12880]) ∧
        (writesDisjoint 0 2544 w69 = true ∧ writesDisjoint 32944 32 w69 = true ∧
          lookupByteWrite 28896 .w64 w69 = some (.sym (.ptr 0 2480)) ∧
          lookupByteWrite 28904 .w64 w69 = some (.sym (.val (.int .w64 64#64))) ∧
          lookupByteWrite 28912 .w64 w69 = some (.sym (.ptr 0 2480)) ∧
          lookupByteWrite 28920 .w64 w69 = some (.sym (.val (.int .w64 64#64)))) ∧
        (match bufs100 with
          | [sb] =>
              sb.base = ab0 ∧ sb.len = 32992 ∧ sb.dq = .full ∧
              sb.chunk16 = some fD ∧
              lookupNat sb.cache16 2544 = some (fD 163) ∧
              lookupNat sb.cache16 2560 = some (fD 164) ∧
              lookupNat sb.cache16 2576 = some (fD 165) ∧
              lookupNat sb.cache16 2592 = some (fD 166) ∧
              lookupNat sb.cache16 23120 = some 0#128 ∧
              lookupNat sb.cache16 23136 = some 0#128 ∧
              (sb.cache16.all fun p => disjointRange 0 2544 p.1 16) = true ∧
              (sb.cache16.all fun p => disjointRange 32944 32 p.1 16) = true
          | _ => False) ∧
        ([15, 11, 6].map (symEnvGet e100) =
          [.ptr 0 12880, .val (.int .w64 0#64), .val (.int .w64 10240#64)]) ∧
        (match bufsB2End with
          | [sb] =>
              sb.base = ab0 ∧ sb.len = 32992 ∧ sb.dq = .full ∧
              sb.chunk16 = some fF ∧
              (sb.cache16.all fun p => disjointRange 0 2608 p.1 16) = true ∧
              (sb.cache16.all fun p => disjointRange 12880 10272 p.1 16) = true ∧
              (sb.cache16.all fun p => disjointRange 32944 32 p.1 16) = true
          | _ => False) ∧
        ([11, 15, 101, 100, 99, 98, 97, 96, 95, 18, 53, 14, 17].map (symEnvGet eB2End) =
          b3EntrySArgs) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private def b3Run (ab0 pkPtr ro3Ptr : BitVec 64) (dqPk : Dfrac)
    (fG : Nat → BitVec 128) (pk : List (BitVec 8)) (cst3b70 : BitVec 128) := do
  let sbG : SymBuf := { base := ab0, len := 32992, chunk16 := some fG }
  let sbPk : SymBuf := { base := pkPtr, dq := dqPk, len := 1568, constBytes := some pk }
  let sbRo3 : SymBuf := { base := ro3Ptr, dq := .discarded, len := 16, constBytes := some (leBytes128 cst3b70), chunk16 := some (fun _ => cst3b70) }
  let (e20, bufs20) ← stepMlKemOpsFast kencSymMap4 kencAllocaMap
    ((kencBlk 3).ops.take 20) b3EntrySArgs.reverse [sbG, sbPk, sbRo3]
  let (e48, bufs48) ← stepMlKemOpsFast kencSymMap4 kencAllocaMap
    (((kencBlk 3).ops.drop 20).take 28) e20 bufs20
  let e49 : List SymVal := SymVal.ptr 1 0 :: e48
  let (eB3End, bufsB3End) ← stepMlKemOpsFast kencSymMap4 kencAllocaMap
    ((kencBlk 3).ops.drop 49) e49 bufs48
  return (e20, bufs20, e48, bufs48, eB3End, bufsB3End)

private theorem b3_eval_ok (ab0 pkPtr ro3Ptr : BitVec 64) (dqPk : Dfrac)
    (fG : Nat → BitVec 128) (pk : List (BitVec 8)) (cst3b70 : BitVec 128) :
    match b3Run ab0 pkPtr ro3Ptr dqPk fG pk cst3b70 with
    | none => False
    | some (_, _, e48, _, eB3End, bufsB3End) =>
        symEnvGet e48 0 = .val (.int .w64 0#64) ∧
        symEnvGet e48 38 = .ptr 1 0 ∧
        (match bufsB3End with
          | [sb, sb1, sb2] =>
              sb.base = ab0 ∧ sb.len = 32992 ∧ sb.dq = .full ∧
              sb.chunk16 = some fG ∧
              (sb.cache16.all fun p => disjointRange 0 2608 p.1 16) = true ∧
              (sb.cache16.all fun p => disjointRange 12880 10272 p.1 16) = true ∧
              (sb.cache16.all fun p => disjointRange 32944 32 p.1 16) = true ∧
              sb1 = { base := pkPtr, dq := dqPk, len := 1568, constBytes := some pk } ∧
              sb2 = { base := ro3Ptr, dq := .discarded, len := 16, constBytes := some (leBytes128 cst3b70), chunk16 := some (fun _ => cst3b70) }
          | _ => False) ∧
        ([44, 2, 42, 41, 40, 39, 38, 37, 36, 12, 34, 33, 4].map (symEnvGet eB3End) =
          b4EntrySArgs cst3b70) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem writeSlice_take_ge {bs mid : List (BitVec 8)} {off n : Nat}
    (hGe : off + mid.length ≤ n) (hR : n ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off mid).take n = AtomSep.Pure.writeSlice (bs.take n) off mid := by
  have hL1 : (bs.take off).length = off := by simp; omega
  have h1 : (bs.take n).take off = bs.take off := by rw [List.take_take, Nat.min_eq_left (by omega)]
  simp only [AtomSep.Pure.writeSlice, h1, List.append_assoc, List.take_append, hL1,
    List.take_take, Nat.min_eq_right (show off ≤ n by omega),
    List.take_of_length_le (show mid.length ≤ n - off by omega), List.drop_take]
  rw [show n - off - mid.length = n - (off + mid.length) by omega]

private theorem writeSlice_drop_ge {bs mid : List (BitVec 8)} {off n : Nat}
    (hGe : off + mid.length ≤ n) (hR : off + mid.length ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off mid).drop n = bs.drop n := by
  have hL1 : (bs.take off).length = off := by simp; omega
  simp only [AtomSep.Pure.writeSlice, List.drop_append, hL1]
  have h1 : n - off ≥ mid.length := by omega
  have h2 : (bs.take off).drop n = [] := List.drop_eq_nil_of_le (by omega)
  have h3 : mid.drop (n - off) = [] := List.drop_eq_nil_of_le h1
  rw [h2, h3, List.nil_append, List.nil_append, List.drop_drop, List.length_append, hL1]
  congr 1; omega

private theorem ptsTo_split3_write2 {base : BitVec 64} {bs m1 m3 : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 : Nat}
    (h12 : o1 + l1 ≤ o2) (h23 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ bs.length)
    (hM1 : m1.length = l1) (hM3 : m3.length = l3) (hBnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
          ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
          ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗ R) ∧
      (ptsTo (base + BitVec.ofNat 64 o1) .full m1 ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full m3 ∗ R) =
        ptsTo base .full (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs o1 m1) o3 m3) := by
  have hLenPre3 : (bs.take o3).length = o3 := by simp; omega
  have hLenPre2 : ((bs.take o3).take o2).length = o2 := by simp; omega
  have hS3 := ptsTo_split_sub (base := base) (bs := bs) (off := o3) (len := l3) h3 hBnd
  have hS2 := ptsTo_split_sub (base := base) (bs := bs.take o3) (off := o2) (len := l2)
    (by omega) (by omega)
  have hS1 := ptsTo_split_sub (base := base) (bs := (bs.take o3).take o2) (off := o1) (len := l1)
    (by omega) (by omega)
  have hMid2 : (((bs.take o3).drop o2).take l2) = (bs.drop o2).take l2 := by
    simp [List.drop_take, List.take_take, Nat.min_eq_left (by omega : l2 ≤ o3 - o2)]
  have hMid1 : ((((bs.take o3).take o2).drop o1).take l1) = (bs.drop o1).take l1 := by
    rw [List.take_take, Nat.min_eq_left (by omega : o2 ≤ o3)]
    simp [List.drop_take, List.take_take, Nat.min_eq_left (by omega : l1 ≤ o2 - o1)]
  refine ⟨ptsTo base .full (((bs.take o3).take o2).take o1) ∗
    ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full (((bs.take o3).take o2).drop (o1 + l1)) ∗
    ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.take o3).drop (o2 + l2)) ∗
    ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full (bs.drop (o3 + l3)), ?_, ?_⟩
  · rw [hS3, hS2, hS1, hMid1, hMid2]; sep_perm
  · let bs1 := AtomSep.Pure.writeSlice bs o1 m1
    have hBs1Len : bs1.length = bs.length := writeSlice_len (by omega)
    have hBs1Drop3 : bs1.drop (o3 + l3) = bs.drop (o3 + l3) :=
      writeSlice_drop_ge (by omega) (by omega)
    have hBs1Take3 : bs1.take o3 = AtomSep.Pure.writeSlice (bs.take o3) o1 m1 :=
      writeSlice_take_ge (by omega) (by omega)
    have hBs1Take3Take2 : (bs1.take o3).take o2 = AtomSep.Pure.writeSlice ((bs.take o3).take o2) o1 m1 := by
      rw [hBs1Take3]; exact writeSlice_take_ge (by omega) (by omega)
    have hBs1Take3Drop2 : (bs1.take o3).drop (o2 + l2) = (bs.take o3).drop (o2 + l2) := by
      rw [hBs1Take3]; exact writeSlice_drop_ge (by omega) (by omega)
    have hBs1Mid2 : ((bs1.take o3).drop o2).take l2 = (bs.drop o2).take l2 := by
      have hD : disjointRange o2 l2 o1 m1.length = true := by
        simp only [disjointRange, hM1, Bool.or_eq_true]
        right; exact Nat.ble_eq_true_of_le (by omega)
      rw [hBs1Take3, drop_take_writeSlice_disjoint hD (by omega)]
      exact hMid2
    have hM1Merge := ptsTo_merge_writeSlice (base := base) (bs := (bs.take o3).take o2)
      (mid' := m1) (off := o1) (len := l1) (by omega) hM1 (by omega)
    have hM2Merge := ptsTo_merge_sub (base := base) (pre := (bs1.take o3).take o2)
      (mid := ((bs1.take o3).drop o2).take l2) (suf := (bs1.take o3).drop (o2 + l2))
      (off := o2) (len := l2)
      (by rw [hBs1Take3Take2, writeSlice_len (by omega)]; exact hLenPre2)
      (by rw [hBs1Mid2]; simp; omega)
      (by
        have hLPre : ((bs1.take o3).take o2).length = o2 := by
          rw [hBs1Take3Take2, writeSlice_len (by omega)]; exact hLenPre2
        have hLMid : (((bs1.take o3).drop o2).take l2).length = l2 := by
          rw [hBs1Mid2]; simp; omega
        have hLSuf : ((bs1.take o3).drop (o2 + l2)).length = o3 - (o2 + l2) := by
          rw [hBs1Take3Drop2]; simp; omega
        omega)
    have hRejoin2 : (bs1.take o3).take o2 ++ ((bs1.take o3).drop o2).take l2 ++
        (bs1.take o3).drop (o2 + l2) = bs1.take o3 := by
      have hD : (bs1.take o3).drop (o2 + l2) = ((bs1.take o3).drop o2).drop l2 := by
        rw [List.drop_drop, Nat.add_comm]
      rw [List.append_assoc, hD, List.take_append_drop, List.take_append_drop]
    have hM3Merge := ptsTo_merge_writeSlice (base := base) (bs := bs1)
      (mid' := m3) (off := o3) (len := l3) (by omega) hM3 (by omega)
    rw [← hM3Merge, hBs1Drop3, ← hRejoin2, ← hM2Merge, hBs1Take3Drop2, hBs1Mid2,
      hBs1Take3Take2, ← hM1Merge]
    sep_perm

private theorem writeSlice_drop_lt {bs mid : List (BitVec 8)} {off k : Nat}
    (hLe : k ≤ off) (hR : off + mid.length ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off mid).drop k =
      AtomSep.Pure.writeSlice (bs.drop k) (off - k) mid := by
  have hLk : (bs.take off).length = off := by simp; omega
  have h1 : (bs.take off).drop k = (bs.drop k).take (off - k) := by rw [List.drop_take]
  have h2 : (bs.drop k).drop (off - k + mid.length) = bs.drop (off + mid.length) := by
    rw [List.drop_drop]; congr 1; omega
  simp only [AtomSep.Pure.writeSlice, List.append_assoc, List.drop_append, hLk, h1, h2]
  have hZ : k - off = 0 := by omega
  simp [hZ]

private theorem ptsTo_split4_write2 {base : BitVec 64} {bs m2 m3 : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 : Nat}
    (h12 : o1 + l1 ≤ o2) (h23 : o2 + l2 ≤ o3) (h34 : o3 + l3 ≤ o4) (h4 : o4 + l4 ≤ bs.length)
    (hM2 : m2.length = l2) (hM3 : m3.length = l3) (hBnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
          ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
          ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
          ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗ R) ∧
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full m2 ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full m3 ∗
        ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗ R) =
        ptsTo base .full (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs o2 m2) o3 m3) := by
  have hS4 := ptsTo_split_sub (base := base) (bs := bs) (off := o4) (len := l4) h4 hBnd
  have hLen4 : (bs.take o4).length = o4 := by simp; omega
  have hS1 := ptsTo_split_sub (base := base) (bs := bs.take o4) (off := o1) (len := l1)
    (by omega) (by omega)
  have hDrop1Len : ((bs.take o4).drop (o1 + l1)).length = o4 - (o1 + l1) := by simp; omega
  have hMid1 : ((bs.take o4).drop o1).take l1 = (bs.drop o1).take l1 := by
    simp [List.drop_take, List.take_take, Nat.min_eq_left (by omega : l1 ≤ o4 - o1)]
  have hTail := ptsTo_split3_write2 (base := base + BitVec.ofNat 64 (o1 + l1))
    (bs := (bs.take o4).drop (o1 + l1)) (m1 := m2) (m3 := m3)
    (o1 := o2 - (o1 + l1)) (l1 := l2) (o2 := o3 - (o1 + l1)) (l2 := 0) (o3 := o3 - (o1 + l1)) (l3 := l3)
    (by omega) (by omega) (by omega) hM2 hM3 (by omega)
  rcases hTail with ⟨Rt, hT1, hT2⟩
  have hAdd2 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      base + BitVec.ofNat 64 o2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  have hAdd3 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o3 - (o1 + l1)) =
      base + BitVec.ofNat 64 o3 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o1 + l1 + (o3 - (o1 + l1)) = o3 by omega]
  have hSlice2 : (((bs.take o4).drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = (bs.drop o2).take l2 := by
    rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega : l2 ≤ o4 - o2)]
  have hSlice3 : (((bs.take o4).drop (o1 + l1)).drop (o3 - (o1 + l1))).take l3 = (bs.drop o3).take l3 := by
    rw [List.drop_drop, show o1 + l1 + (o3 - (o1 + l1)) = o3 by omega, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega : l3 ≤ o4 - o3)]
  have hEmp0 : ptsTo (base + BitVec.ofNat 64 o3) .full
      ((((bs.take o4).drop (o1 + l1)).drop (o3 - (o1 + l1))).take 0) = emp := by
    simp [AtomSep.ptsTo_nil]
  rw [hAdd2, hAdd3, hSlice2, hSlice3, hEmp0, AtomSep.emp_sepConj] at hT1
  rw [hAdd2, hAdd3, hEmp0, AtomSep.emp_sepConj] at hT2
  refine ⟨ptsTo base .full ((bs.take o4).take o1) ∗
    ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full (bs.drop (o4 + l4)) ∗ Rt, ?_, ?_⟩
  · rw [hS4, hS1, hMid1, hT1]; sep_perm
  · let sufMid := AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice ((bs.take o4).drop (o1 + l1)) (o2 - (o1 + l1)) m2) (o3 - (o1 + l1)) m3
    have hSufLen : sufMid.length = o4 - (o1 + l1) := by
      have h1 : (AtomSep.Pure.writeSlice ((bs.take o4).drop (o1 + l1)) (o2 - (o1 + l1)) m2).length =
          o4 - (o1 + l1) := by
        rw [writeSlice_len (by omega), hDrop1Len]
      rw [show sufMid = AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice ((bs.take o4).drop (o1 + l1)) (o2 - (o1 + l1)) m2) (o3 - (o1 + l1)) m3 from rfl,
        writeSlice_len (by omega), h1]
    have hM1 := ptsTo_merge_sub (base := base)
      (pre := (bs.take o4).take o1) (mid := (bs.drop o1).take l1) (suf := sufMid)
      (off := o1) (len := l1)
      (by simp; omega) (by simp; omega) (by simp [hSufLen]; omega)
    have hM4 := ptsTo_merge_sub (base := base)
      (pre := (bs.take o4).take o1 ++ (bs.drop o1).take l1 ++ sufMid)
      (mid := (bs.drop o4).take l4) (suf := bs.drop (o4 + l4))
      (off := o4) (len := l4)
      (by simp [hSufLen]; omega) (by simp; omega) (by simp; omega)
    have hBsEq : (bs.take o4).take o1 ++ (bs.drop o1).take l1 ++ sufMid ++
        (bs.drop o4).take l4 ++ bs.drop (o4 + l4) =
        AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs o2 m2) o3 m3 := by
      let bs12 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs o2 m2) o3 m3
      have hLen1 : (AtomSep.Pure.writeSlice bs o2 m2).length = bs.length := writeSlice_len (by omega)
      have hTake12 : bs12.take o4 = AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice (bs.take o4) o2 m2) o3 m3 := by
        dsimp only [bs12]
        rw [writeSlice_take_ge (by omega) (by omega), writeSlice_take_ge (by omega) (by omega)]
      have hDrop12 : (bs12.take o4).drop (o1 + l1) = sufMid := by
        rw [hTake12, writeSlice_drop_lt (by omega) (by rw [writeSlice_len (by omega)]; simp; omega),
            writeSlice_drop_lt (by omega) (by simp; omega)]
      have hPre12 : (bs12.take o4).take (o1 + l1) = (bs.take o4).take o1 ++ (bs.drop o1).take l1 := by
        have hEq1 : ((bs12.take o4).drop 0).take (o1 + l1) = ((bs.take o4).drop 0).take (o1 + l1) := by
          rw [hTake12,
              drop_take_writeSlice_disjoint (by simp only [disjointRange, hM3, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
                (by rw [writeSlice_len (by omega)]; simp; omega),
              drop_take_writeSlice_disjoint (by simp only [disjointRange, hM2, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
                (by simp; omega)]
        simp only [List.drop_zero] at hEq1
        rw [hEq1, show (bs.take o4).take (o1 + l1) = ((bs.take o4).take (o1 + l1)).take o1 ++
          ((bs.take o4).take (o1 + l1)).drop o1 from (List.take_append_drop o1 _).symm,
          List.take_take, Nat.min_eq_left (by omega : o1 ≤ o1 + l1),
          List.drop_take, show o1 + l1 - o1 = l1 by omega, hMid1]
      have hDrop4 : bs12.drop o4 = (bs.drop o4).take l4 ++ bs.drop (o4 + l4) := by
        have hD : bs.drop (o4 + l4) = (bs.drop o4).drop l4 := by rw [List.drop_drop, Nat.add_comm]
        rw [hD, List.take_append_drop]
        dsimp only [bs12]
        rw [writeSlice_drop_ge (by omega) (by omega), writeSlice_drop_ge (by omega) (by omega)]
      rw [← hPre12, ← hDrop12, List.take_append_drop, List.append_assoc, ← hDrop4, List.take_append_drop]
    rw [← hBsEq, ← hM4, ← hM1, ← hT2]
    sep_perm

private theorem interpBufMem_arm64_singleton (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init base dq bs] = ptsTo base dq bs := by
  simp [interpBufMem, interpBufCell, AtomSep.sepConj_emp]

private theorem interpBufMem_arm64_triple
    (b1 : BitVec 64) (dq1 : Dfrac) (bs1 : List (BitVec 8))
    (b2 : BitVec 64) (dq2 : Dfrac) (bs2 : List (BitVec 8))
    (b3 : BitVec 64) (dq3 : Dfrac) (bs3 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init b1 dq1 bs1, .init b2 dq2 bs2, .init b3 dq3 bs3] =
      ptsTo b1 dq1 bs1 ∗ ptsTo b2 dq2 bs2 ∗ ptsTo b3 dq3 bs3 := by
  simp [interpBufMem, interpBufCell, AtomSep.sepConj_emp]

private theorem step_b2_28_to_b4
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr pkPtr randPtr : BitVec 64} {dqPk : Dfrac}
    {pk rand stack2 : List (BitVec 8)} {dead : Nat → Val} {F : SepProp}
    (hab : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hPkLen : pk.length = 1568)
    (hStack2 : StackAtB2_28 (ab 0) sretPtr pkPtr rand stack2)
    (hKeccak136 : KyberEncKeccak136_06Ok envCtx)
    (hKeccak72 : KyberEncKeccak72_06Ok envCtx)
    (hMemset : KyberEncMemsetOk envCtx)
    (hCont : ∀ stack4 : List (BitVec 8),
      StackAtB4 (ab 0) sretPtr pk rand stack4 →
      (ptsTo (ab 0) .full stack4 ∗ ptsTo pkPtr dqPk pk ∗
        ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 4
          ((b4EntrySArgs cst3b70Vec).map (SymVal.eval (kencBases4 (ab 0) pkPtr (envCtx.symAddr 3)))) []) :
    (ptsTo (ab 0) .full stack2 ∗ ptsTo pkPtr dqPk pk ∗
      ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit
        (fun out => match out with
          | .jump nb nvs nrs =>
              arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
                post tailPost nb nvs nrs
          | .ret vals _ =>
              |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ post vals))
        (fun vals =>
          |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ tailPost vals))
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((kencBlk 2).ops.drop 28).map .orig)
          ((b2Senv28 dead).map (SymVal.eval (kencBases (ab 0) pkPtr randPtr sretPtr))) []
          (fun env' regs' => evalPromotedTerm (kencBlk 2).term env' regs')) := by
  let bases := kencBases (ab 0) pkPtr randPtr sretPtr
  let bases4 := kencBases4 (ab 0) pkPtr (envCtx.symAddr 3)
  let m := sha3_256List rand
  let hPk := sha3_256List pk
  let kr := sha3_512List (m ++ hPk)
  have hmLen : m.length = 32 := sha3_256List_length rand
  have hPkHashLen : hPk.length = 32 := sha3_256List_length pk
  have hKrLen : kr.length = 64 := sha3_512List_length (m ++ hPk)
  have hAlloca := kencAllocaMap_sound ab pkPtr randPtr sretPtr
  have hAlloca4 := kencAllocaMap4_sound ab pkPtr (envCtx.symAddr 3)
  have hSym4 := kencSymMap4_sound envCtx (ab 0) pkPtr
  -- Step 1: `b2[28]`: call `keccak2_136_06` on `pk` (`1568` B)
  have hB2_28 : (kencBlk 2).ops.drop 28 = .call 0 1 [32, 31, 30] :: (kencBlk 2).ops.drop 29 := rfl
  rw [hB2_28, List.map_cons]
  simp only [evalPromotedOps]
  have hCall28Args : envGetList ((b2Senv28 dead).map (SymVal.eval (kencBases (ab 0) pkPtr randPtr sretPtr))) [32, 31, 30] =
      [.int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 32944#64), .int .w64 (ab 0 + 2608#64)] := rfl
  rw [hCall28Args]
  rcases hKeccak136 dqPk pkPtr pk (by omega) with ⟨spec28, hCall28, hPre28, hPost28⟩
  have hSp28 := ptsTo_split3_write2 (base := ab 0) (bs := stack2) (m1 := hPk) (m3 := hPk)
    (o1 := 2608) (l1 := 32) (o2 := 12880) (l2 := 32) (o3 := 32944) (l3 := 32)
    (by omega) (by omega) (by rw [hStack2.len]; omega) hPkHashLen hPkHashLen (by rw [hStack2.len]; omega)
  rcases hSp28 with ⟨R28, hSplit28, hMerge28⟩
  refine arm64WpFuncM_call spec28 hCall28
    (F := R28 ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ?_ fun rets28 => ?_
  · rw [hSplit28, hStack2.pkDesc_eq]
    refine Entails.trans (by sep_perm :
      ((ptsTo (ab 0 + 2608#64) .full ((stack2.drop 2608).take 32) ∗
          ptsTo (ab 0 + 12880#64) .full (leBytes64 pkPtr ++ leBytes64 1568#64 ++ leBytes64 pkPtr ++ leBytes64 1568#64) ∗
          ptsTo (ab 0 + 32944#64) .full ((stack2.drop 32944).take 32) ∗ R28) ∗
        ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
      (ptsTo (ab 0 + 12880#64) .full (leBytes64 pkPtr ++ leBytes64 1568#64 ++ leBytes64 pkPtr ++ leBytes64 1568#64) ∗
        ptsTo pkPtr dqPk pk ∗
        ptsTo (ab 0 + 32944#64) .full ((stack2.drop 32944).take 32) ∗
        ptsTo (ab 0 + 2608#64) .full ((stack2.drop 2608).take 32)) ∗
      (R28 ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ?_
    refine AtomSep.sepConj_mono ?_ (Entails.refl _)
    refine Entails.trans ?_ (hPre28 (ab 0 + 12880#64) (ab 0 + 32944#64) (ab 0 + 2608#64))
    rw [hPkLen]
    refine AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono (Entails.refl _)
      (AtomSep.sepConj_mono ?_ ?_))
    · have hL : ((stack2.drop 32944).take 32).length = 32 := by simp [hStack2.len]
      simpa [hL] using ptsTo_uninit_of_full (ab 0 + 32944#64) ((stack2.drop 32944).take 32)
    · have hL : ((stack2.drop 2608).take 32).length = 32 := by simp [hStack2.len]
      simpa [hL] using ptsTo_uninit_of_full (ab 0 + 2608#64) ((stack2.drop 2608).take 32)
  · refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _)
      (hPost28 (ab 0 + 12880#64) (ab 0 + 32944#64) (ab 0 + 2608#64) rets28)) ?_
    rw [hPkLen]
    refine Entails.trans (by sep_perm :
      ((R28 ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ∗
        (ptsTo (ab 0 + 12880#64) .full (leBytes64 pkPtr ++ leBytes64 1568#64 ++ leBytes64 pkPtr ++ leBytes64 1568#64) ∗
          ptsTo pkPtr dqPk pk ∗ ptsTo (ab 0 + 32944#64) .full hPk ∗ ptsTo (ab 0 + 2608#64) .full hPk ∗
          ⌜∃ r1 : BitVec 64, rets28 = [.int .w64 r1]⌝)) ⊢
      ⌜∃ r1 : BitVec 64, rets28 = [.int .w64 r1]⌝ ∗
        ((ptsTo (ab 0 + 2608#64) .full hPk ∗
          ptsTo (ab 0 + 12880#64) .full (leBytes64 pkPtr ++ leBytes64 1568#64 ++ leBytes64 pkPtr ++ leBytes64 1568#64) ∗
          ptsTo (ab 0 + 32944#64) .full hPk ∗ R28) ∗
          ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨r1, hRets28⟩ => ?_
    subst hRets28
    rw [← hStack2.pkDesc_eq, hMerge28]
    let stack2a := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice stack2 2608 hPk) 32944 hPk
    have hLen2a1 : (AtomSep.Pure.writeSlice stack2 2608 hPk).length = 32992 := by
      rw [writeSlice_len (by rw [hStack2.len, hPkHashLen]; omega), hStack2.len]
    have hLen2a : stack2a.length = 32992 := by
      rw [writeSlice_len (by rw [hLen2a1, hPkHashLen]; omega), hLen2a1]
    have hPre2a : (stack2a.drop 0).take 2512 = (stack2.drop 0).take 2512 := by
      rw [drop_take_writeSlice_disjoint (by simp [disjointRange, hPkHashLen]) (by omega),
          drop_take_writeSlice_disjoint (by simp [disjointRange, hPkHashLen]) (by rw [hStack2.len]; omega)]
    have hPk2a : (stack2a.drop 32944).take 32 = hPk := by
      simpa [hPkHashLen] using drop_take_writeSlice_self (bs := AtomSep.Pure.writeSlice stack2 2608 hPk)
        (newBs := hPk) (off := 32944) (by rw [hLen2a1, hPkHashLen]; omega)
    -- Step 2: `b2[29..52]` via `stepMlKemOpsFast`, `b2[53..68]` via `stepPureStoreOps`
    have hB2Split1 : (kencBlk 2).ops.drop 29 =
        ((kencBlk 2).ops.drop 29).take 24 ++
        ((((kencBlk 2).ops.drop 53).take 16) ++
          (.call 1 1 [17, 16, 14] ::
            ((((kencBlk 2).ops.drop 70).take 30) ++
              (.call 2 1 [15, 11, 6] :: (kencBlk 2).ops.drop 101)))) := by
      have h1 : (kencBlk 2).ops.drop 53 = ((kencBlk 2).ops.drop 29).drop 24 := by rw [List.drop_drop]
      have h2 : (kencBlk 2).ops.drop 69 = ((kencBlk 2).ops.drop 53).drop 16 := by rw [List.drop_drop]
      have h3 : (kencBlk 2).ops.drop 69 = .call 1 1 [17, 16, 14] :: (kencBlk 2).ops.drop 70 := rfl
      have h4 : (kencBlk 2).ops.drop 100 = ((kencBlk 2).ops.drop 70).drop 30 := by rw [List.drop_drop]
      have h5 : (kencBlk 2).ops.drop 100 = .call 2 1 [15, 11, 6] :: (kencBlk 2).ops.drop 101 := rfl
      rw [← h5, h4, List.take_append_drop, ← h3, h2, List.take_append_drop, h1, List.take_append_drop]
    rw [hB2Split1]
    simp only [List.map_append, List.map_cons]
    have hEnv29 : [Val.int W.w64 r1].reverse ++ (b2Senv28 dead).map (SymVal.eval bases) =
        (.val (.int .w64 r1) :: b2Senv28 dead).map (SymVal.eval bases) := rfl
    rw [hEnv29]
    -- Unpack `b2_eval_ok` once we know `fA`, `fD`, `fF` — actually wait: `fD` and `fF` depend on `stack2d` and `stack2f`!
    -- So we unpack `b2_eval_ok` AFTER each `r2`/`stack2d`/`stack2f` is bound, OR use `chunk16Of stack2a` first and
    -- extract `b2_eval_ok` with dummy `r2 := 0#64`? Wait: `e53` and `e69` do NOT depend on `r2, fD, fF`!
    have hOkA := b2_eval_ok (ab 0) r1 0#64 dead (chunk16Of stack2a) (fun _ => 0#128) (fun _ => 0#128)
    cases hRunA : b2Run (ab 0) r1 0#64 dead (chunk16Of stack2a) (fun _ => 0#128) (fun _ => 0#128) with
    | none => rw [hRunA] at hOkA; exact False.elim hOkA
    | some tupA =>
        rcases tupA with ⟨_, _, _, _, _, _, _, _⟩
        rw [hRunA] at hOkA
        unfold b2Run at hRunA
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRunA
        rcases hRunA with ⟨⟨e53, bufs53⟩, hS53, ⟨e69, w69⟩, hS69, ⟨_, _⟩, _, ⟨_, _⟩, _,
          rfl, rfl, rfl, rfl, _, _, _, _⟩
        rcases hOkA with ⟨hB53, hArgs69, hW69, _, _, _, _⟩
        cases bufs53 with
        | nil => exact False.elim hB53
        | cons sb53 tl53 =>
            cases tl53 with
            | cons _ _ => exact False.elim hB53
            | nil =>
                rcases hB53 with ⟨h53Base, h53Len, h53Dq, h53Ch, h53_2512, h53_2528, h53DisjLo, h53DisjHi⟩
                have hWrap2a : (ptsTo (ab 0) .full stack2a ∗ ptsTo pkPtr dqPk pk ∗
                    ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
                    interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2a] ∗
                      (ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) := by
                  simp [AtomSep.sepConj_emp]; sep_perm
                refine Entails.trans hWrap2a ?_
                refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases)
                  (hBases := fun i sb hi => by
                    cases i with
                    | zero => simp at hi; subst hi; rfl
                    | succ _ => simp at hi)
                  (hSym := fun _ _ h => by cases h) hAlloca hS53
                  (symBufsMatch_cons (stack_sb_matches hLen2a) symBufsMatch_nil) fun m53 hM53 => ?_
                rcases symBufsMatch_cons_elim hM53 with ⟨c53, m53', rfl, hMc53, hM53Nil⟩
                rw [symBufsMatch_nil_elim hM53Nil]
                rcases hMc53 with ⟨stack2b, hC53Eq, hLen2b, hBnd2b, hCb2b, hC16_2b, hC8_2b, hCh2b⟩
                have hMc53' : sb53.Matches (.init (ab 0) .full stack2b) :=
                  ⟨stack2b, by rw [h53Base, h53Dq], hLen2b, hBnd2b, hCb2b, hC16_2b, hC8_2b, hCh2b⟩
                rw [h53Len] at hLen2b
                rw [hC53Eq, h53Base, h53Dq]
                rw [interpBufMem_arm64_singleton]
                have hPre2b : (stack2b.drop 0).take 2512 = (stack2.drop 0).take 2512 := by
                  have h := stack_slice_preserved_of_chunk16 (nChunks := 157) (by omega) hLen2a
                    (by omega) h53Ch h53Len hMc53' h53DisjLo
                  simpa using h.trans hPre2a
                have hPkHi2b : (stack2b.drop 32944).take 32 = hPk := by
                  have h := stack_slice_preserved_of_chunk16 (nChunks := 2) (by omega) hLen2a
                    (by omega) h53Ch h53Len hMc53' h53DisjHi
                  simpa using h.trans hPk2a
                have hPkLo2b : (stack2b.drop 2512).take 32 = hPk := by
                  have h0 := stack_slice_from_cache16 hMc53' h53_2512
                  have h1 := stack_slice_from_cache16 hMc53' h53_2528
                  rw [← val_encodeLE_w128_eq, encodeLE_w128_chunk16Of (by omega)] at h0 h1
                  have hCat := slice_concat_eq h0 h1
                  have hCatA := slice_concat_eq (bs := stack2a) (off := 32944) (len1 := 16) (len2 := 16) rfl rfl
                  simpa using hCat.trans (hCatA.symm.trans hPk2a)
                -- Step 3: `b2[53..68]` via `stepPureStoreOps`
                have hStack2bNil : stack2b = applyByteWrites bases (fun _ => 0#8) stack2b [] := rfl
                rw [hStack2bNil]
                refine arm64WpFuncM_of_stepPureStoreOps (bases := bases) (bs0 := stack2b) (ws := [])
                  hAlloca hLen2b rfl hS69 fun hB69 => ?_
                let stack2c := applyByteWrites bases (fun _ => 0#8) stack2b w69
                have hB69' : writesInBounds stack2b.length w69 = true := by rw [hLen2b]; exact hB69
                have hLen2c : stack2c.length = 32992 := by
                  rw [applyByteWrites_length hB69', hLen2b]
                have hPre2c : (stack2c.drop 0).take 2544 = (stack2b.drop 0).take 2544 :=
                  applyByteWrites_disjoint_slice hB69' hW69.1
                have hPkHi2c : (stack2c.drop 32944).take 32 = hPk := by
                  rw [applyByteWrites_disjoint_slice hB69' hW69.2.1]; exact hPkHi2b
                have hMHpk2c : (stack2c.drop 2480).take 64 = m ++ hPk := by
                  have hM2b : (stack2b.drop 2480).take 32 = m := by
                    rw [subslice_of_slice_eq hPre2b (by omega) (by omega)]; exact hStack2.m_eq
                  have hMH2b : (stack2b.drop 2480).take 64 = m ++ hPk := slice_concat_eq hM2b hPkLo2b
                  rw [subslice_of_slice_eq hPre2c (by omega) (by omega)]; exact hMH2b
                have hDesc2c : (stack2c.drop 28896).take 32 =
                    leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64 ++
                    leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64 := by
                  have h0 := applyByteWrites_lookup_slice (bases := bases) (ms := fun _ => 0#8) hB69' hW69.2.2.1
                  have h1 := applyByteWrites_lookup_slice (bases := bases) (ms := fun _ => 0#8) hB69' hW69.2.2.2.1
                  have h2 := applyByteWrites_lookup_slice (bases := bases) (ms := fun _ => 0#8) hB69' hW69.2.2.2.2.1
                  have h3 := applyByteWrites_lookup_slice (bases := bases) (ms := fun _ => 0#8) hB69' hW69.2.2.2.2.2
                  simp only [MemW.bytes, BVal.eval, SymVal.eval, bases, kencBases, val_encodeLE_w64_eq] at h0 h1 h2 h3
                  simpa [List.append_assoc] using slice_concat_eq (slice_concat_eq (slice_concat_eq h0 h1) h2) h3
                -- Step 4: `b2[69]`: call `keccak2_72_06` on `m ++ hPk` (`64` B at `ab 0 + 2480`)
                simp only [evalPromotedOps]
                have hCall69Args : envGetList (e69.map (SymVal.eval bases)) [17, 16, 14] =
                    [.int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 2608#64), .int .w64 (ab 0 + 12880#64)] := by
                  rw [MlKemV5BufSim.envGetList_map_symVal, hArgs69]; rfl
                rw [hCall69Args]
                rcases hKeccak72 (ab 0 + 2480#64) (m ++ hPk)
                  ((stack2c.drop 2608).take 64) ((stack2c.drop 12880).take 64)
                  (by simp [hmLen, hPkHashLen]) (by simp [hLen2c]) (by simp [hLen2c]) with
                  ⟨spec69, hCall69, hPre69, hPost69⟩
                have hSp69 := ptsTo_split4_write2 (base := ab 0) (bs := stack2c) (m2 := kr) (m3 := kr)
                  (o1 := 2480) (l1 := 64) (o2 := 2608) (l2 := 64) (o3 := 12880) (l3 := 64) (o4 := 28896) (l4 := 32)
                  (by omega) (by omega) (by omega) (by rw [hLen2c]; omega) hKrLen hKrLen (by rw [hLen2c]; omega)
                rcases hSp69 with ⟨R69, hSplit69, hMerge69⟩
                refine arm64WpFuncM_call spec69 hCall69
                  (F := R69 ∗ ptsTo pkPtr dqPk pk ∗
                    ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ?_ fun rets69 => ?_
                · change (ptsTo (ab 0) .full stack2c ∗ _) ⊢ _
                  rw [hSplit69, hMHpk2c, hDesc2c]
                  refine Entails.trans (by sep_perm :
                    ((ptsTo (ab 0 + 2480#64) .full (m ++ hPk) ∗
                        ptsTo (ab 0 + 2608#64) .full ((stack2c.drop 2608).take 64) ∗
                        ptsTo (ab 0 + 12880#64) .full ((stack2c.drop 12880).take 64) ∗
                        ptsTo (ab 0 + 28896#64) .full (leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64 ++
                          leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64) ∗ R69) ∗
                      (ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ⊢
                    (ptsTo (ab 0 + 28896#64) .full (leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64 ++
                          leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64) ∗
                      ptsTo (ab 0 + 2480#64) .full (m ++ hPk) ∗
                      ptsTo (ab 0 + 2608#64) .full ((stack2c.drop 2608).take 64) ∗
                      ptsTo (ab 0 + 12880#64) .full ((stack2c.drop 12880).take 64)) ∗
                    (R69 ∗ ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ?_
                  exact AtomSep.sepConj_mono (hPre69 (ab 0 + 28896#64) (ab 0 + 2608#64) (ab 0 + 12880#64)) (Entails.refl _)
                · refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _)
                    (hPost69 (ab 0 + 28896#64) (ab 0 + 2608#64) (ab 0 + 12880#64) rets69)) ?_
                  refine Entails.trans (by sep_perm :
                    ((R69 ∗ ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ∗
                      (ptsTo (ab 0 + 28896#64) .full (leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64 ++
                            leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64) ∗
                        ptsTo (ab 0 + 2480#64) .full (m ++ hPk) ∗
                        ptsTo (ab 0 + 2608#64) .full kr ∗ ptsTo (ab 0 + 12880#64) .full kr ∗
                        ⌜∃ r2 : BitVec 64, rets69 = [.int .w64 r2]⌝)) ⊢
                    ⌜∃ r2 : BitVec 64, rets69 = [.int .w64 r2]⌝ ∗
                      ((ptsTo (ab 0 + 2480#64) .full (m ++ hPk) ∗
                        ptsTo (ab 0 + 2608#64) .full kr ∗ ptsTo (ab 0 + 12880#64) .full kr ∗
                        ptsTo (ab 0 + 28896#64) .full (leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64 ++
                            leBytes64 (ab 0 + 2480#64) ++ leBytes64 64#64) ∗ R69) ∗
                        ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ?_
                  refine AtomSep.pure_sepConj_elim_left fun ⟨r2, hRets69⟩ => ?_
                  subst hRets69
                  rw [← hMHpk2c, ← hDesc2c, hMerge69]
                  let stack2d := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice stack2c 2608 kr) 12880 kr
                  have hLen2d1 : (AtomSep.Pure.writeSlice stack2c 2608 kr).length = 32992 := by
                    rw [writeSlice_len (by rw [hLen2c, hKrLen]; omega), hLen2c]
                  have hLen2d : stack2d.length = 32992 := by
                    rw [writeSlice_len (by rw [hLen2d1, hKrLen]; omega), hLen2d1]
                  have hPre2d : (stack2d.drop 0).take 2544 = (stack2b.drop 0).take 2544 := by
                    rw [drop_take_writeSlice_disjoint (by simp [disjointRange, hKrLen]) (by omega),
                        drop_take_writeSlice_disjoint (by simp [disjointRange, hKrLen]) (by omega)]
                    exact hPre2c
                  have hPkHi2d : (stack2d.drop 32944).take 32 = hPk := by
                    rw [drop_take_writeSlice_disjoint (by simp [disjointRange, hKrLen]) (by omega),
                        drop_take_writeSlice_disjoint (by simp [disjointRange, hKrLen]) (by omega)]
                    exact hPkHi2c
                  have hKr2d : (stack2d.drop 2608).take 64 = kr := by
                    rw [drop_take_writeSlice_disjoint (by simp [disjointRange, hKrLen]) (by omega)]
                    simpa [hKrLen] using drop_take_writeSlice_self (bs := stack2c) (newBs := kr) (off := 2608)
                      (by rw [hLen2c, hKrLen]; omega)
                  -- Step 5: `b2[70..99]` via `stepMlKemOpsFast`
                  have hEnv70 : [Val.int W.w64 r2].reverse ++ e69.map (SymVal.eval bases) =
                      (.val (.int .w64 r2) :: e69).map (SymVal.eval bases) := rfl
                  rw [hEnv70]
                  have hOkD := b2_eval_ok (ab 0) r1 r2 dead (chunk16Of stack2a) (chunk16Of stack2d) (fun _ => 0#128)
                  cases hRunD : b2Run (ab 0) r1 r2 dead (chunk16Of stack2a) (chunk16Of stack2d) (fun _ => 0#128) with
                  | none => rw [hRunD] at hOkD; exact False.elim hOkD
                  | some tupD =>
                      rcases tupD with ⟨_, _, _, _, _, _, _, _⟩
                      rw [hRunD] at hOkD
                      unfold b2Run at hRunD
                      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRunD
                      rcases hRunD with ⟨⟨e53D, _⟩, hS53D, ⟨e69D, _⟩, hS69D, ⟨e100, bufs100⟩, hS100, ⟨_, _⟩, _,
                        rfl, _, rfl, _, rfl, rfl, _, _⟩
                      rw [hS53] at hS53D; injection hS53D with h53Eq; injection h53Eq with hE53Eq _; subst hE53Eq
                      rw [hS69] at hS69D; injection hS69D with h69Eq; injection h69Eq with hE69Eq _; subst hE69Eq
                      rcases hOkD with ⟨_, _, _, hB100, hArgs100, _, _⟩
                      cases bufs100 with
                      | nil => exact False.elim hB100
                      | cons sb100 tl100 =>
                          cases tl100 with
                          | cons _ _ => exact False.elim hB100
                          | nil =>
                              rcases hB100 with ⟨h100Base, h100Len, h100Dq, h100Ch,
                                h100_2544, h100_2560, h100_2576, h100_2592, h100_23120, h100_23136,
                                h100DisjLo, h100DisjHi⟩
                              have hWrap2d : (ptsTo (ab 0) .full stack2d ∗ ptsTo pkPtr dqPk pk ∗
                                  ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
                                  interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2d] ∗
                                    (ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) := by
                                simp [AtomSep.sepConj_emp]; sep_perm
                              refine Entails.trans hWrap2d ?_
                              refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases)
                                (hBases := fun i sb hi => by
                                  cases i with
                                  | zero => simp at hi; subst hi; rfl
                                  | succ _ => simp at hi)
                                (hSym := fun _ _ h => by cases h) hAlloca hS100
                                (symBufsMatch_cons (stack_sb_matches hLen2d) symBufsMatch_nil) fun m100 hM100 => ?_
                              rcases symBufsMatch_cons_elim hM100 with ⟨c100, m100', rfl, hMc100, hM100Nil⟩
                              rw [symBufsMatch_nil_elim hM100Nil]
                              rcases hMc100 with ⟨stack2e, hC100Eq, hLen2e, hBnd2e, hCb2e, hC16_2e, hC8_2e, hCh2e⟩
                              have hMc100' : sb100.Matches (.init (ab 0) .full stack2e) :=
                                ⟨stack2e, by rw [h100Base, h100Dq], hLen2e, hBnd2e, hCb2e, hC16_2e, hC8_2e, hCh2e⟩
                              rw [h100Len] at hLen2e
                              rw [hC100Eq, h100Base, h100Dq]
                              rw [interpBufMem_arm64_singleton]
                              have hPre2e : (stack2e.drop 0).take 2544 = (stack2b.drop 0).take 2544 := by
                                have h := stack_slice_preserved_of_chunk16 (nChunks := 159) (by omega) hLen2d
                                  (by omega) h100Ch h100Len hMc100' h100DisjLo
                                simpa using h.trans hPre2d
                              have hPkHi2e : (stack2e.drop 32944).take 32 = hPk := by
                                have h := stack_slice_preserved_of_chunk16 (nChunks := 2) (by omega) hLen2d
                                  (by omega) h100Ch h100Len hMc100' h100DisjHi
                                simpa using h.trans hPkHi2d
                              have hKrSlices : (stack2e.drop 2544).take 64 = kr := by
                                have h0 := stack_slice_from_cache16 hMc100' h100_2544
                                have h1 := stack_slice_from_cache16 hMc100' h100_2560
                                have h2 := stack_slice_from_cache16 hMc100' h100_2576
                                have h3 := stack_slice_from_cache16 hMc100' h100_2592
                                rw [← val_encodeLE_w128_eq, encodeLE_w128_chunk16Of (by omega)] at h0 h1 h2 h3
                                have hCat := slice_concat_eq (slice_concat_eq (slice_concat_eq h0 h1) h2) h3
                                have hCatD := slice_concat_eq
                                  (slice_concat_eq (slice_concat_eq (bs := stack2d) (off := 2608) (len1 := 16) (len2 := 16) rfl rfl)
                                    (len2 := 16) rfl) (len2 := 16) rfl
                                simpa [List.append_assoc] using hCat.trans (hCatD.symm.trans hKr2d)
                              have hTailZero2e : (stack2e.drop 23120).take 32 = List.replicate 32 0#8 := by
                                have h0 := stack_slice_from_cache16 hMc100' h100_23120
                                have h1 := stack_slice_from_cache16 hMc100' h100_23136
                                have hCat := slice_concat_eq h0 h1
                                simpa [show leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 by decide] using hCat
                              -- Step 6: `b2[100]`: call `memset(ab 0 + 12880, 0, 10240)`
                              simp only [evalPromotedOps]
                              have hCall100Args : envGetList (e100.map (SymVal.eval bases)) [15, 11, 6] =
                                  [.int .w64 (ab 0 + 12880#64), .int .w64 0#64, .int .w64 10240#64] := by
                                rw [MlKemV5BufSim.envGetList_map_symVal, hArgs100]; rfl
                              rw [hCall100Args]
                              rcases hMemset ((stack2e.drop 12880).take 10240)
                                (by simp [hLen2e]) with ⟨spec100, hCall100, hPre100, hPost100⟩
                              have hSp100 := ptsTo_split_sub (base := ab 0) (bs := stack2e)
                                (off := 12880) (len := 10240) (by omega) (by omega)
                              refine arm64WpFuncM_call spec100 hCall100
                                (F := ptsTo (ab 0) .full (stack2e.take 12880) ∗
                                  ptsTo (ab 0 + 23120#64) .full (stack2e.drop 23120) ∗
                                  ptsTo pkPtr dqPk pk ∗
                                  ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ?_ fun rets100 => ?_
                              · rw [hSp100]
                                refine Entails.trans (by sep_perm :
                                  ((ptsTo (ab 0) .full (stack2e.take 12880) ∗
                                      ptsTo (ab 0 + 12880#64) .full ((stack2e.drop 12880).take 10240) ∗
                                      ptsTo (ab 0 + 23120#64) .full (stack2e.drop 23120)) ∗
                                    (ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ⊢
                                  ptsTo (ab 0 + 12880#64) .full ((stack2e.drop 12880).take 10240) ∗
                                  (ptsTo (ab 0) .full (stack2e.take 12880) ∗
                                    ptsTo (ab 0 + 23120#64) .full (stack2e.drop 23120) ∗
                                    ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ?_
                                refine AtomSep.sepConj_mono (hPre100 (ab 0 + 12880#64) ?_) (Entails.refl _)
                                have hNoWrap : (ab 0 + 12880#64).toNat = (ab 0).toNat + 12880 := by
                                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                                omega
                              · refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _)
                                  (hPost100 (ab 0 + 12880#64) rets100)) ?_
                                refine Entails.trans (by sep_perm :
                                  ((ptsTo (ab 0) .full (stack2e.take 12880) ∗
                                      ptsTo (ab 0 + 23120#64) .full (stack2e.drop 23120) ∗
                                      ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ∗
                                    (ptsTo (ab 0 + 12880#64) .full (List.replicate 10240 0#8) ∗
                                      ⌜rets100 = [.int .w64 (ab 0 + 12880#64)]⌝)) ⊢
                                  ⌜rets100 = [.int .w64 (ab 0 + 12880#64)]⌝ ∗
                                    ((ptsTo (ab 0) .full (stack2e.take 12880) ∗
                                      ptsTo (ab 0 + 12880#64) .full (List.replicate 10240 0#8) ∗
                                      ptsTo (ab 0 + 23120#64) .full (stack2e.drop 23120)) ∗
                                      ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ?_
                                refine AtomSep.pure_sepConj_elim_left fun hRets100 => ?_
                                subst hRets100
                                have hRepLen : (List.replicate 10240 (0#8 : BitVec 8)).length = 10240 := List.length_replicate
                                rw [ptsTo_merge_writeSlice (off := 12880) (len := 10240)
                                  (by omega) hRepLen (by omega)]
                                let stack2f := AtomSep.Pure.writeSlice stack2e 12880 (List.replicate 10240 0#8)
                                have hLen2f : stack2f.length = 32992 := by
                                  rw [writeSlice_len (by rw [hRepLen, hLen2e]; omega), hLen2e]
                                have hPre2f : (stack2f.drop 0).take 2608 = (stack2e.drop 0).take 2608 :=
                                  drop_take_writeSlice_disjoint (by
                                    rw [hRepLen]; simp only [disjointRange, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
                                    (by rw [hRepLen, hLen2e]; omega)
                                have hAZero2f : (stack2f.drop 12880).take 10240 = List.replicate 10240 0#8 := by
                                  have h := drop_take_writeSlice_self (bs := stack2e)
                                    (newBs := List.replicate 10240 0#8) (off := 12880) (by rw [hRepLen, hLen2e]; omega)
                                  rwa [hRepLen] at h
                                have hTailZero2f : (stack2f.drop 23120).take 32 = List.replicate 32 0#8 := by
                                  rw [drop_take_writeSlice_disjoint (by
                                    rw [hRepLen]; simp only [disjointRange, Bool.or_eq_true]; right; exact Nat.ble_eq_true_of_le (by omega))
                                    (by rw [hRepLen, hLen2e]; omega)]
                                  exact hTailZero2e
                                have hPkHi2f : (stack2f.drop 32944).take 32 = hPk := by
                                  rw [drop_take_writeSlice_disjoint (by
                                    rw [hRepLen]; simp only [disjointRange, Bool.or_eq_true]; right; exact Nat.ble_eq_true_of_le (by omega))
                                    (by rw [hRepLen, hLen2e]; omega)]
                                  exact hPkHi2e
                                -- Step 7: `b2[101..130]` -> `Term.br 3`
                                have hEnv101 : [Val.int W.w64 (ab 0 + 12880#64)].reverse ++ e100.map (SymVal.eval bases) =
                                    (.ptr 0 12880 :: e100).map (SymVal.eval bases) := rfl
                                rw [hEnv101]
                                have hOkF := b2_eval_ok (ab 0) r1 r2 dead (chunk16Of stack2a) (chunk16Of stack2d) (chunk16Of stack2f)
                                cases hRunF : b2Run (ab 0) r1 r2 dead (chunk16Of stack2a) (chunk16Of stack2d) (chunk16Of stack2f) with
                                | none => rw [hRunF] at hOkF; exact False.elim hOkF
                                | some tupF =>
                                    rcases tupF with ⟨_, _, _, _, _, _, _, _⟩
                                    rw [hRunF] at hOkF
                                    unfold b2Run at hRunF
                                    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRunF
                                    rcases hRunF with ⟨⟨e53F, _⟩, hS53F, ⟨e69F, _⟩, hS69F, ⟨e100F, _⟩, hS100F, ⟨eB2End, bufsB2End⟩, hSB2End,
                                      rfl, _, rfl, _, rfl, _, rfl, rfl⟩
                                    rw [hS53] at hS53F; injection hS53F with h1; injection h1 with hE1 _; subst hE1
                                    rw [hS69] at hS69F; injection hS69F with h2; injection h2 with hE2 _; subst hE2
                                    rw [hS100] at hS100F; injection hS100F with h3; injection h3 with hE3 _; subst hE3
                                    rcases hOkF with ⟨_, _, _, _, _, hB2End, hTerm2Args⟩
                                    cases bufsB2End with
                                    | nil => exact False.elim hB2End
                                    | cons sb2End tl2End =>
                                        cases tl2End with
                                        | cons _ _ => exact False.elim hB2End
                                        | nil =>
                                            rcases hB2End with ⟨h2EBase, h2ELen, h2EDq, h2ECh, h2EDisj0, h2EDisjMid, h2EDisjHi⟩
                                            have hDrop101Nil : ((kencBlk 2).ops.drop 101).map PromotedOp.orig =
                                                ((kencBlk 2).ops.drop 101).map PromotedOp.orig ++ [] := by simp
                                            rw [hDrop101Nil]
                                            have hWrap2f : (ptsTo (ab 0) .full stack2f ∗ ptsTo pkPtr dqPk pk ∗
                                                ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
                                                interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2f] ∗
                                                  (ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) := by
                                              simp [AtomSep.sepConj_emp]; sep_perm
                                            refine Entails.trans hWrap2f ?_
                                            refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases)
                                              (hBases := fun i sb hi => by
                                                cases i with
                                                | zero => simp at hi; subst hi; rfl
                                                | succ _ => simp at hi)
                                              (hSym := fun _ _ h => by cases h) hAlloca hSB2End
                                              (symBufsMatch_cons (stack_sb_matches hLen2f) symBufsMatch_nil) fun m2E hM2E => ?_
                                            rcases symBufsMatch_cons_elim hM2E with ⟨c2E, m2E', rfl, hMc2E, hM2ENil⟩
                                            rw [symBufsMatch_nil_elim hM2ENil]
                                            rcases hMc2E with ⟨stack3, hC2EEq, hLen3, hBnd3, hCb3, hC16_3, hC8_3, hCh3⟩
                                            have hMc2E' : sb2End.Matches (.init (ab 0) .full stack3) :=
                                              ⟨stack3, by rw [h2EBase, h2EDq], hLen3, hBnd3, hCb3, hC16_3, hC8_3, hCh3⟩
                                            rw [h2ELen] at hLen3
                                            rw [hC2EEq, h2EBase, h2EDq, interpBufMem_arm64_singleton]
                                            simp only [evalPromotedOps]
                                            have hTerm2 : (kencBlk 2).term =
                                                .br 3 [11, 15, 101, 100, 99, 98, 97, 96, 95, 18, 53, 14, 17] := rfl
                                            rw [hTerm2]
                                            simp only [evalPromotedTerm, MlKemV5BufSim.envGetList_map_symVal,
                                              hTerm2Args, arm64WpFuncM, wpFuncM]
                                            have hB3ArgsEq : b3EntrySArgs.map (SymVal.eval bases) =
                                                b3EntrySArgs.map (SymVal.eval bases4) := rfl
                                            rw [hB3ArgsEq]
                                            -- Step 8: Block 3 (`b3[0..19]`, `b3[20..47]`, `b3[48]`, `b3[49..52]` -> `b4`)
                                            refine arm64WpPromotedBlock_kept_step (blkId := 3) rfl ?_
                                            have hB3Split : (kencBlk 3).ops =
                                                (kencBlk 3).ops.take 20 ++
                                                (((kencBlk 3).ops.drop 20).take 28 ++
                                                  (.pure (.bin .or .w64) [0, 38] :: (kencBlk 3).ops.drop 49)) := by
                                              have h1 : (kencBlk 3).ops.drop 48 = ((kencBlk 3).ops.drop 20).drop 28 := by rw [List.drop_drop]
                                              have h2 : (kencBlk 3).ops.drop 48 = .pure (.bin .or .w64) [0, 38] :: (kencBlk 3).ops.drop 49 := rfl
                                              rw [← h2, h1, List.take_append_drop, List.take_append_drop]
                                            rw [hB3Split]
                                            simp only [List.map_append, List.map_cons, ← List.map_reverse]
                                            have hOk3 := b3_eval_ok (ab 0) pkPtr (envCtx.symAddr 3) dqPk (chunk16Of stack3) pk cst3b70Vec
                                            cases hRun3 : b3Run (ab 0) pkPtr (envCtx.symAddr 3) dqPk (chunk16Of stack3) pk cst3b70Vec with
                                            | none => rw [hRun3] at hOk3; exact False.elim hOk3
                                            | some tup3 =>
                                                rcases tup3 with ⟨_, _, _, _, _, _⟩
                                                rw [hRun3] at hOk3
                                                unfold b3Run at hRun3
                                                simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRun3
                                                rcases hRun3 with ⟨⟨e20, bufs20⟩, hS3_20, ⟨e48, bufs48⟩, hS3_48, ⟨eB3End, bufsB3End⟩, hS3_End,
                                                  rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                rcases hOk3 with ⟨h48_0, h48_38, hB3End, hTerm3Args⟩
                                                have hRo3Match : SymBuf.Matches
                                                    { base := envCtx.symAddr 3, dq := .discarded, len := 16,
                                                      constBytes := some (leBytes128 cst3b70Vec),
                                                      chunk16 := some (fun _ => cst3b70Vec) }
                                                    (.init (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec)) := by
                                                  refine ⟨leBytes128 cst3b70Vec, rfl, by simp, by simp,
                                                    fun _ h => by cases h; rfl,
                                                    fun _ _ h => by simp [lookupNat] at h,
                                                    fun _ _ h => by simp [lookupNat] at h, fun f k hf _ hR => ?_⟩
                                                  simp only [Option.some.injEq] at hf; subst hf; dsimp only at hR
                                                  have hk0 : k = 0 := by omega
                                                  subst hk0; simp [val_encodeLE_w128_eq]
                                                have hPkMatch : SymBuf.Matches
                                                    { base := pkPtr, dq := dqPk, len := 1568, constBytes := some pk }
                                                    (.init pkPtr dqPk pk) := by
                                                  refine ⟨pk, rfl, hPkLen, by dsimp; omega,
                                                    fun _ h => by cases h; rfl,
                                                    fun _ _ h => by simp [lookupNat] at h,
                                                    fun _ _ h => by simp [lookupNat] at h, fun _ _ h => by simp at h⟩
                                                have hWrap3 : (ptsTo (ab 0) .full stack3 ∗ ptsTo pkPtr dqPk pk ∗
                                                    ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
                                                    interpBufMem arm64V4Arch.logic
                                                      [.init (ab 0) .full stack3, .init pkPtr dqPk pk,
                                                       .init (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec)] ∗ F := by
                                                  simp [interpBufMem, interpBufCell, AtomSep.sepConj_emp]; sep_perm
                                                refine Entails.trans hWrap3 ?_
                                                have hBases3 : ∀ i sb, ([{ base := ab 0, len := 32992, chunk16 := some (chunk16Of stack3) },
                                                    { base := pkPtr, dq := dqPk, len := 1568, constBytes := some pk },
                                                    { base := envCtx.symAddr 3, dq := .discarded, len := 16,
                                                      constBytes := some (leBytes128 cst3b70Vec),
                                                      chunk16 := some (fun _ => cst3b70Vec) }] : List SymBuf)[i]? = some sb →
                                                    sb.base = bases4 i := by
                                                  intro i sb hi
                                                  match i with
                                                  | 0 | 1 | 2 => simp at hi; subst hi; rfl
                                                  | _ + 3 => simp at hi
                                                have hBases20 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hS3_20 hBases3
                                                have hBases48 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hS3_48 hBases20
                                                refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases4)
                                                  hBases3 hSym4 hAlloca4 hS3_20
                                                  (symBufsMatch_cons (stack_sb_matches hLen3)
                                                    (symBufsMatch_cons hPkMatch
                                                      (symBufsMatch_cons hRo3Match symBufsMatch_nil))) fun m20 hM20 => ?_
                                                refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases4)
                                                  hBases20 hSym4 hAlloca4 hS3_48 hM20 fun m48 hM48 => ?_
                                                -- Manual 1-op pure step for `b3[48]`: `.bin .or .w64 [0, 38]` -> `0#64 ||| pkPtr = pkPtr`
                                                simp only [evalPromotedOps]
                                                have hOr48 : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.bin .or .w64)
                                                    (envGetList (e48.map (SymVal.eval bases4)) [0, 38]) =
                                                    (SymVal.ptr 1 0).eval bases4 := by
                                                  simp only [envGetList, List.map_cons, List.map_nil,
                                                    MlKemV5BufSim.envGet_map_symVal, h48_0, h48_38,
                                                    SymVal.eval, bases4, kencBases4]
                                                  change Val.int W.w64 (0#64 ||| pkPtr) = Val.int W.w64 pkPtr
                                                  rw [BitVec.zero_or]
                                                rw [hOr48]
                                                have hEnv49 : (SymVal.ptr 1 0).eval bases4 :: e48.map (SymVal.eval bases4) =
                                                    (SymVal.ptr 1 0 :: e48).map (SymVal.eval bases4) := rfl
                                                rw [hEnv49]
                                                have hDrop49Nil : ((kencBlk 3).ops.drop 49).map PromotedOp.orig =
                                                    ((kencBlk 3).ops.drop 49).map PromotedOp.orig ++ [] := by simp
                                                rw [hDrop49Nil]
                                                refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases4)
                                                  hBases48 hSym4 hAlloca4 hS3_End hM48 fun m3End hM3End => ?_
                                                cases bufsB3End with
                                                | nil => exact False.elim hB3End
                                                | cons sb4 tl4a =>
                                                    cases tl4a with
                                                    | nil => exact False.elim hB3End
                                                    | cons sbPk4 tl4b =>
                                                        cases tl4b with
                                                        | nil => exact False.elim hB3End
                                                        | cons sbRo4 tl4c =>
                                                            cases tl4c with
                                                            | cons _ _ => exact False.elim hB3End
                                                            | nil =>
                                                                rcases hB3End with ⟨h4Base, h4Len, h4Dq, h4Ch,
                                                                  h4Disj0, h4DisjMid, h4DisjHi, hSbPk4, hSbRo4⟩
                                                                subst hSbPk4; subst hSbRo4
                                                                rcases symBufsMatch_cons_elim hM3End with ⟨c4, m4a, rfl, hMc4, hM4a⟩
                                                                rcases symBufsMatch_cons_elim hM4a with ⟨cPk4, m4b, rfl, hMcPk4, hM4b⟩
                                                                rcases symBufsMatch_cons_elim hM4b with ⟨cRo4, m4c, rfl, hMcRo4, hM4c⟩
                                                                rw [symBufsMatch_nil_elim hM4c]
                                                                rcases hMc4 with ⟨stack4, hC4Eq, hLen4, hBnd4, hCb4, hC16_4, hC8_4, hCh4⟩
                                                                have hMc4' : sb4.Matches (.init (ab 0) .full stack4) :=
                                                                  ⟨stack4, by rw [h4Base, h4Dq], hLen4, hBnd4, hCb4, hC16_4, hC8_4, hCh4⟩
                                                                rw [h4Len] at hLen4
                                                                rcases hMcPk4 with ⟨pk', hCPkEq, _, _, hPkConst, _, _, _⟩
                                                                have hPkEq' : pk' = pk := hPkConst pk rfl
                                                                rw [hPkEq'] at hCPkEq
                                                                rcases hMcRo4 with ⟨ro', hCRoEq, _, _, hRoConst, _, _, _⟩
                                                                have hRoEq' : ro' = leBytes128 cst3b70Vec := hRoConst _ rfl
                                                                rw [hRoEq'] at hCRoEq
                                                                rw [hC4Eq, h4Base, h4Dq, hCPkEq, hCRoEq, interpBufMem_arm64_triple]
                                                                simp only [evalPromotedOps]
                                                                have hTerm3 : (kencBlk 3).term =
                                                                    .br 4 [44, 2, 42, 41, 40, 39, 38, 37, 36, 12, 34, 33, 4] := rfl
                                                                rw [hTerm3]
                                                                simp only [evalPromotedTerm, MlKemV5BufSim.envGetList_map_symVal,
                                                                  hTerm3Args, arm64WpFuncM, wpFuncM]
                                                                have hPre3 : (stack3.drop 0).take 2608 = (stack2e.drop 0).take 2608 := by
                                                                  have h := stack_slice_preserved_of_chunk16 (nChunks := 163) (by omega) hLen2f
                                                                    (by omega) h2ECh h2ELen hMc2E' h2EDisj0
                                                                  simpa using h.trans hPre2f
                                                                have hMid3 : (stack3.drop 12880).take 10272 = (stack2f.drop 12880).take 10272 := by
                                                                  have h := stack_slice_preserved_of_chunk16 (nChunks := 642) (by omega) hLen2f
                                                                    (by omega) h2ECh h2ELen hMc2E' h2EDisjMid
                                                                  simpa using h
                                                                have hHi3 : (stack3.drop 32944).take 32 = hPk := by
                                                                  have h := stack_slice_preserved_of_chunk16 (nChunks := 2) (by omega) hLen2f
                                                                    (by omega) h2ECh h2ELen hMc2E' h2EDisjHi
                                                                  simpa using h.trans hPkHi2f
                                                                have hPre4 : (stack4.drop 0).take 2608 = (stack2e.drop 0).take 2608 := by
                                                                  have h := stack_slice_preserved_of_chunk16 (nChunks := 163) (by omega) hLen3
                                                                    (by omega) h4Ch h4Len hMc4' h4Disj0
                                                                  simpa using h.trans hPre3
                                                                have hMid4 : (stack4.drop 12880).take 10272 = (stack2f.drop 12880).take 10272 := by
                                                                  have h := stack_slice_preserved_of_chunk16 (nChunks := 642) (by omega) hLen3
                                                                    (by omega) h4Ch h4Len hMc4' h4DisjMid
                                                                  simpa using h.trans hMid3
                                                                have hHi4 : (stack4.drop 32944).take 32 = hPk := by
                                                                  have h := stack_slice_preserved_of_chunk16 (nChunks := 2) (by omega) hLen3
                                                                    (by omega) h4Ch h4Len hMc4' h4DisjHi
                                                                  simpa using h.trans hHi3
                                                                have hPre4_2512 : (stack4.drop 0).take 2512 = (stack2.drop 0).take 2512 := by
                                                                  have h1 := subslice_of_slice_eq hPre4 (o := 0) (l := 2512) (by omega) (by omega)
                                                                  have h2 := subslice_of_slice_eq hPre2e (o := 0) (l := 2512) (by omega) (by omega)
                                                                  exact h1.trans (h2.trans hPre2b)
                                                                have hKr4 : (stack4.drop 2544).take 64 = kr := by
                                                                  rw [subslice_of_slice_eq hPre4 (by omega) (by omega)]; exact hKrSlices
                                                                have hStack4 : StackAtB4 (ab 0) sretPtr pk rand stack4 :=
                                                                  { len := hLen4
                                                                    sret_eq := by
                                                                      rw [subslice_of_slice_eq hPre4_2512 (by omega) (by omega)]; exact hStack2.sret_eq
                                                                    mWords_eq := fun p hp => by
                                                                      have hBndP : p.1 + 4 ≤ 2512 := by
                                                                        simp only [kyberEncMWordOffs, List.mem_cons, List.not_mem_nil, or_false] at hp
                                                                        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                                                                          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                                                                          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                                                                          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
                                                                      rw [subslice_of_slice_eq hPre4_2512 (by omega) hBndP]
                                                                      exact hStack2.mWords_eq p hp
                                                                    ptr29160_eq := by
                                                                      rw [subslice_of_slice_eq hPre4_2512 (by omega) (by omega)]; exact hStack2.ptr29160_eq
                                                                    m_eq := by
                                                                      rw [subslice_of_slice_eq hPre4_2512 (by omega) (by omega)]; exact hStack2.m_eq
                                                                    hPk_eq := by
                                                                      have h1 := subslice_of_slice_eq hPre4 (o := 2512) (l := 32) (by omega) (by omega)
                                                                      have h2 := subslice_of_slice_eq hPre2e (o := 2512) (l := 32) (by omega) (by omega)
                                                                      exact h1.trans (h2.trans hPkLo2b)
                                                                    kBar_eq := by
                                                                      have h := congrArg (List.take 32) hKr4
                                                                      simpa [List.take_take] using h
                                                                    coins_eq := by
                                                                      have h := congrArg (List.drop 32) hKr4
                                                                      simpa [List.drop_take, List.drop_drop] using h
                                                                    aZero_eq := by
                                                                      rw [subslice_of_slice_eq hMid4 (by omega) (by omega)]; exact hAZero2f
                                                                    tailZero_eq := by
                                                                      rw [subslice_of_slice_eq hMid4 (by omega) (by omega)]; exact hTailZero2f
                                                                    hPkHi_eq := hHi4 }
                                                                refine Entails.trans (by sep_perm) (hCont stack4 hStack4)

/-! ## 5. Four-Poly `deserialize_12` Loops (`b4..b10` → `b11`) & `kyberEncV5_phase1_ok` -/

private def kencDeser12ModVec (lo64 : BitVec 64) (hi32 : BitVec 32) : BitVec 128 :=
  let vLoad := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32 (lo64.zeroExtend 128) 2 hi32
  let vTbl := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b vLoad cst3b70Vec
  let vRaw := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshl8h vTbl
      340261597812727650982291982701393870848#128 &&&
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0fff#16
  let vCmp := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmhs8h vRaw
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 ((3329#64).truncate 16))
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
    (vCmp &&& LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16) vRaw

private theorem simdIns32_eq_setSimdLane (lo64 : BitVec 64) (hi32 : BitVec 32) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32 (lo64.zeroExtend 128) 2 hi32 =
      Arm64.setSimdLane (lo64.zeroExtend 128) 32 2 ((hi32.zeroExtend 64).zeroExtend 128) := by
  dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32,
    Arm64.setSimdLane]
  bv_solve

private theorem kencDeser12ModVec_eq_deser12ModVec (lo64 : BitVec 64) (hi32 : BitVec 32) :
    kencDeser12ModVec lo64 hi32 =
      Ntt1024Deser12Base.deser12ModVec (Ntt1024Deser12Base.deser12RawVec lo64 hi32) := by
  have hShift : (340261597812727650982291982701393870848#128 : BitVec 128) =
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.dup4x32 0xfffc0000#32 := by
    decide
  have hQ : ((3329#64 : BitVec 64).truncate 16) = 3329#16 := rfl
  have hCst : cst3b70Vec = 0x0b0a0a09080707060504040302010100#128 := rfl
  dsimp only [kencDeser12ModVec, Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec]
  rw [simdIns32_eq_setSimdLane, hShift, hQ, hCst]

private theorem deser12ModPairAt_eq_polyVec128 {bs : List (BitVec 8)}
    (hbs : bs.length = 384) {c : Nat} (hc : c < 16) :
    let tHat : Poly16 := (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·)
    Ntt1024Deser12Base.deser12ModPairAt bs c =
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 tHat ⟨2 * c, by omega⟩,
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 tHat ⟨2 * c + 1, by omega⟩) := by
  dsimp only [Ntt1024Deser12Base.deser12ModPairAt]
  have hRawSz : (CryptoGames.MLKEM.byteDecodeRaw 12 bs).size = 256 := by
    simp [CryptoGames.MLKEM.byteDecodeRaw]
  refine Prod.ext ?_ ?_
  · dsimp only
    apply LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16
    intro j
    have hRaw := Ntt1024Deser12Base.lane16_deser12RawPairAt_fst bs c hc (by omega) j
    have hLtRaw := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1.byteDecodeRaw_lt_two_pow
      12 (by decide) bs (16 * c + j.val) (by omega)
    have hMod16 : Array.getD (CryptoGames.MLKEM.byteDecodeRaw 12 bs) (16 * c + j.val) 0 % 2 ^ 16 =
        Array.getD (CryptoGames.MLKEM.byteDecodeRaw 12 bs) (16 * c + j.val) 0 :=
      Nat.mod_eq_of_lt (by omega)
    have hLt : (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16
        (Ntt1024Deser12Base.deser12RawPairAt bs c).1 j).toNat < 4096 := by
      rw [hRaw, BitVec.toNat_ofNat, hMod16]; exact hLtRaw
    rw [Ntt1024Deser12Base.lane16_deser12ModVec _ j hLt, hRaw, BitVec.toNat_ofNat, hMod16,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128,
      show 8 * (2 * c) + j.val = 16 * c + j.val by omega]
    simp only [Array.getD_eq_getD_getElem?, byteDecodeMod, Array.getElem?_map,
      Array.getElem?_eq_getElem (show 16 * c + j.val < (CryptoGames.MLKEM.byteDecodeRaw 12 bs).size by omega),
      Option.map_some, Option.getD_some, CryptoGames.MLKEM.mlkemQ]
  · dsimp only
    apply LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16
    intro j
    have hRaw := Ntt1024Deser12Base.lane16_deser12RawPairAt_snd bs c hc (by omega) j
    have hLtRaw := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1.byteDecodeRaw_lt_two_pow
      12 (by decide) bs (16 * c + (8 + j.val)) (by omega)
    have hMod16 : Array.getD (CryptoGames.MLKEM.byteDecodeRaw 12 bs) (16 * c + (8 + j.val)) 0 % 2 ^ 16 =
        Array.getD (CryptoGames.MLKEM.byteDecodeRaw 12 bs) (16 * c + (8 + j.val)) 0 :=
      Nat.mod_eq_of_lt (by omega)
    have hLt : (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16
        (Ntt1024Deser12Base.deser12RawPairAt bs c).2 j).toNat < 4096 := by
      rw [hRaw, BitVec.toNat_ofNat, hMod16]; exact hLtRaw
    rw [Ntt1024Deser12Base.lane16_deser12ModVec _ j hLt, hRaw, BitVec.toNat_ofNat, hMod16,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128,
      show 8 * (2 * c + 1) + j.val = 16 * c + (8 + j.val) by omega]
    simp only [Array.getD_eq_getD_getElem?, byteDecodeMod, Array.getElem?_map,
      Array.getElem?_eq_getElem (show 16 * c + (8 + j.val) < (CryptoGames.MLKEM.byteDecodeRaw 12 bs).size by omega),
      Option.map_some, Option.getD_some, CryptoGames.MLKEM.mlkemQ]

private theorem pairSlotsBytes_eq_of_slices :
    ∀ (n off : Nat) (bs : List (BitVec 8)) (f : Nat → BitVec 128 × BitVec 128),
      (∀ c < n, (bs.drop (off + 32 * c)).take 16 = leBytes128 (f c).1) →
      (∀ c < n, (bs.drop (off + 32 * c + 16)).take 16 = leBytes128 (f c).2) →
      (bs.drop off).take (32 * n) = Encaps2Defs.pairSlotsBytes n f
  | 0, _, _, _, _, _ => by simp [Encaps2Defs.pairSlotsBytes]
  | n + 1, off, bs, f, h1, h2 => by
      dsimp only [Encaps2Defs.pairSlotsBytes]
      have h0a := h1 0 (by omega)
      have h0b := h2 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0a h0b
      have h0 : (bs.drop off).take 32 = leBytes128 (f 0).1 ++ leBytes128 (f 0).2 :=
        slice_concat_eq h0a h0b
      have hRest := pairSlotsBytes_eq_of_slices n (off + 32) bs (fun i => f (i + 1))
        (fun c hc => by
          have := h1 (c + 1) (by omega)
          rwa [show off + 32 * (c + 1) = off + 32 + 32 * c by omega] at this)
        (fun c hc => by
          have := h2 (c + 1) (by omega)
          rwa [show off + 32 * (c + 1) + 16 = off + 32 + 32 * c + 16 by omega] at this)
      have hCat := slice_concat_eq h0 hRest
      simpa [show 32 * (n + 1) = 32 + 32 * n by omega, List.append_assoc] using hCat

private theorem slice512_eq_poly16ToBytes_deser12 {stack ekSlice : List (BitVec 8)}
    (hEk : ekSlice.length = 384)
    (h1 : ∀ c < 16, (stack.drop (2608 + 32 * c)).take 16 = leBytes128 (Ntt1024Deser12Base.deser12ModPairAt ekSlice c).1)
    (h2 : ∀ c < 16, (stack.drop (2608 + 32 * c + 16)).take 16 = leBytes128 (Ntt1024Deser12Base.deser12ModPairAt ekSlice c).2) :
    (stack.drop 2608).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ekSlice).map (BitVec.ofNat 16 ·)) := by
  let tHat : Poly16 := (byteDecodeMod 12 ekSlice).map (BitVec.ofNat 16 ·)
  have hEq := pairSlotsBytes_eq_of_slices 16 2608 stack
    (fun c => (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 tHat ⟨(2 * c) % 32, by omega⟩,
               LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 tHat ⟨(2 * c + 1) % 32, by omega⟩))
    (fun c hc => by
      have h := h1 c hc
      rw [deser12ModPairAt_eq_polyVec128 hEk hc] at h
      simpa [Nat.mod_eq_of_lt (show 2 * c < 32 by omega)] using h)
    (fun c hc => by
      have h := h2 c hc
      rw [deser12ModPairAt_eq_polyVec128 hEk hc] at h
      simpa [Nat.mod_eq_of_lt (show 2 * c + 1 < 32 by omega)] using h)
  simpa [poly16ToBytes] using hEq

private theorem decodeLE_w64_eq_word64OfBytesLE (bs : List (BitVec 8)) :
    Val.decodeLE .w64 bs = .int .w64 (word64OfBytesLE bs 0) := rfl

private theorem decodeLE_w32_eq_word32OfBytesLE (bs : List (BitVec 8)) :
    Val.decodeLE .w32 bs = .int .w32 (word32OfBytesLE bs 0) := rfl

private theorem pk_slice_sub {pk : List (BitVec 8)} {polyOff off len : Nat}
    (hRange : off + len ≤ 384) :
    (pk.drop (polyOff + off)).take len =
      AtomSep.Pure.readSlice ((pk.drop polyOff).take 384) off len := by
  simp only [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (show len ≤ 384 - off by omega)]

private theorem wpFuncM_of_pureIsaSlice
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {P : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hStep : stepMlKemOpsFast (fun _ => none) (fun _ => none) ops senv [] = some (senv', []))
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval (fun _ => 0#64))) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
        (senv.map (SymVal.eval (fun _ => 0#64))) regs k) := by
  have hWrap : P ⊢ interpBufMem arm64V4Arch.logic [] ∗ P := by
    simp [interpBufMem, AtomSep.emp_sepConj]; exact Entails.refl _
  refine Entails.trans hWrap ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := fun _ => 0#64)
    (hBases := fun _ _ h => by simp at h)
    (hSym := fun _ _ h => by cases h)
    (hAlloca := fun _ _ h => by cases h)
    hStep symBufsMatch_nil fun m' hM' => ?_
  rw [symBufsMatch_nil_elim hM']
  simpa [interpBufMem, AtomSep.emp_sepConj] using hCont

private theorem wpFuncM_load_at_buf
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {w : MemW} {addrVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : Val} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hRange : off + w.bytes ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hVal : Val.decodeLE w ((bs.drop off).take w.bytes) = v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (v :: env) regs k)) :
    (ptsTo base dq bs ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.load w addrVar) :: rest) env regs k) := by
  have hSplit : (.orig (.load w addrVar) :: rest) = [.load w addrVar].map .orig ++ rest := rfl
  rw [hSplit, MlKemV5BufSim.evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hWPos : 1 ≤ w.bytes := by cases w <;> decide
  have hOffLt : off < 2 ^ 64 := by omega
  have hSub : (base + BitVec.ofNat 64 off - base).toNat = off := by
    rw [show base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off by
      rw [BitVec.add_comm, BitVec.add_sub_cancel],
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt]
  have hReach : BufFuncMReaches [.init base dq bs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ([.load w addrVar].map .orig) env regs (fun e r => .ret (e, r)))
      (fun p m' => p = (v :: env, regs) ∧ m' = [.init base dq bs]) arm64BufRawSem := by
    simp only [List.map_cons, List.map_nil, evalPromotedOps, hAddr]
    refine BufFuncMReachesAux.load_at (idx := 0) (c := .init base dq bs) (v := v) rfl ?_
      (BufFuncMReachesAux.ret ⟨rfl, rfl⟩)
    dsimp only [BufCell.read]; rw [hSub, hVal]
    simp [hRange, show bs.length ≤ 18446744073709551616 by omega]
  have hWrap : (ptsTo base dq bs ∗ F) ⊢ interpBufMem arm64V4Arch.logic [.init base dq bs] ∗ F := by
    rw [interpBufMem_arm64_singleton]; exact Entails.refl _
  refine Entails.trans hWrap ?_
  exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun _ m' ⟨hp, hm'⟩ => by
      subst hp; subst hm'
      rw [interpBufMem_arm64_singleton]; exact hCont

private theorem wpFuncM_store_at_buf
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {w : MemW} {addrVar valVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : Val} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = v)
    (hRange : off + w.bytes ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (AtomSep.Pure.writeSlice bs off (Val.encodeLE w v)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env regs k)) :
    (ptsTo base .full bs ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.store w addrVar valVar) :: rest) env regs k) := by
  have hSplit : (.orig (.store w addrVar valVar) :: rest) = [.store w addrVar valVar].map .orig ++ rest := rfl
  rw [hSplit, MlKemV5BufSim.evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hWPos : 1 ≤ w.bytes := by cases w <;> decide
  have hOffLt : off < 2 ^ 64 := by omega
  have hSub : (base + BitVec.ofNat 64 off - base).toNat = off := by
    rw [show base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off by
      rw [BitVec.add_comm, BitVec.add_sub_cancel],
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt]
  let bs' := AtomSep.Pure.writeSlice bs off (Val.encodeLE w v)
  have hReach : BufFuncMReaches [.init base .full bs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ([.store w addrVar valVar].map .orig) env regs (fun e r => .ret (e, r)))
      (fun p m' => p = (env, regs) ∧ m' = [.init base .full bs']) arm64BufRawSem := by
    simp only [List.map_cons, List.map_nil, evalPromotedOps, hAddr, hVal]
    refine BufFuncMReachesAux.store_at (idx := 0) (c := .init base .full bs)
      (cs' := [.init base .full bs']) rfl ?_
      (BufFuncMReachesAux.ret ⟨rfl, rfl⟩)
    dsimp only [BufCell.write]; rw [hSub]
    have hUpd : updateBytes bs off (Val.encodeLE w v) = bs' := by
      simp [updateBytes, bs', AtomSep.Pure.writeSlice, List.append_assoc]
    rw [hUpd]; simp [hRange, show bs.length ≤ 18446744073709551616 by omega]
  have hWrap : (ptsTo base .full bs ∗ F) ⊢ interpBufMem arm64V4Arch.logic [.init base .full bs] ∗ F := by
    rw [interpBufMem_arm64_singleton]; exact Entails.refl _
  refine Entails.trans hWrap ?_
  exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun _ m' ⟨hp, hm'⟩ => by
      subst hp; subst hm'
      rw [interpBufMem_arm64_singleton]; exact hCont

private def deserLoopRun (blkId : BlockId) (sargs : List SymVal)
    (lo0 lo1 : BitVec 64) (hi0 hi1 : BitVec 32) := do
  let ops := (kencBlk blkId).ops
  let e1 := SymVal.val (.int .w64 lo0) :: sargs.reverse
  let (e4, _) ← stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops.drop 1).take 3) e1 []
  let e5 := SymVal.val (.int .w64 lo1) :: e4
  let (e12, _) ← stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops.drop 5).take 7) e5 []
  let e13 := SymVal.val (.int .w32 hi0) :: e12
  let (e14, _) ← stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops.drop 13).take 1) e13 []
  let e15 := SymVal.val (.int .w32 hi1) :: e14
  let (e38, _) ← stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops.drop 15).take 23) e15 []
  let (e41, _) ← stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops.drop 39).take 2) e38 []
  let (e43, _) ← stepMlKemOpsFast (fun _ => none) (fun _ => none) (ops.drop 42) e41 []
  return (e4, e12, e14, e38, e41, e43)

private theorem kencBlk_deser_split {blkId : BlockId} {v0 : VarId}
    (h0 : (kencBlk blkId).ops[0]? = some (.load .w64 v0))
    (h4 : (kencBlk blkId).ops[4]? = some (.load .w64 0))
    (h12 : (kencBlk blkId).ops[12]? = some (.load .w32 4))
    (h14 : (kencBlk blkId).ops[14]? = some (.load .w32 4))
    (h38 : (kencBlk blkId).ops[38]? = some (.store .w128 21 1))
    (h41 : (kencBlk blkId).ops[41]? = some (.store .w128 0 2)) :
    (kencBlk blkId).ops =
      .load .w64 v0 ::
        (((kencBlk blkId).ops.drop 1).take 3 ++
          (.load .w64 0 ::
            (((kencBlk blkId).ops.drop 5).take 7 ++
              (.load .w32 4 ::
                (((kencBlk blkId).ops.drop 13).take 1 ++
                  (.load .w32 4 ::
                    (((kencBlk blkId).ops.drop 15).take 23 ++
                      (.store .w128 21 1 ::
                        (((kencBlk blkId).ops.drop 39).take 2 ++
                          (.store .w128 0 2 :: (kencBlk blkId).ops.drop 42)))))))))) := by
  let ops := (kencBlk blkId).ops
  have hDrop : ∀ n op, ops[n]? = some op → ops.drop n = op :: ops.drop (n + 1) := by
    intro n op hn
    have hLt : n < ops.length := by
      cases h : ops[n]? with
      | none => rw [h] at hn; cases hn
      | some _ => exact List.getElem?_eq_some_iff.mp h |>.1
    have hEq : ops[n] = op := by
      have := List.getElem?_eq_getElem hLt; rw [this] at hn; exact Option.some.inj hn
    rw [List.drop_eq_getElem_cons hLt, hEq]
  have hd0 := hDrop 0 _ h0
  have hd4 := hDrop 4 _ h4
  have hd12 := hDrop 12 _ h12
  have hd14 := hDrop 14 _ h14
  have hd38 := hDrop 38 _ h38
  have hd41 := hDrop 41 _ h41
  have hc1 : ops.drop 4 = (ops.drop 1).drop 3 := by rw [List.drop_drop]
  have hc2 : ops.drop 12 = (ops.drop 5).drop 7 := by rw [List.drop_drop]
  have hc3 : ops.drop 14 = (ops.drop 13).drop 1 := by rw [List.drop_drop]
  have hc4 : ops.drop 38 = (ops.drop 15).drop 23 := by rw [List.drop_drop]
  have hc5 : ops.drop 41 = (ops.drop 39).drop 2 := by rw [List.drop_drop]
  change ops = _
  rw [← hd41, hc5, List.take_append_drop, ← hd38, hc4, List.take_append_drop,
      ← hd14, hc3, List.take_append_drop, ← hd12, hc2, List.take_append_drop,
      ← hd4, hc1, List.take_append_drop, ← hd0, List.drop_zero]

private theorem stepMlKemOpsFast_nil_bufs
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {sbufs' : List SymBuf}
    (h : stepMlKemOpsFast symMap allocaMap ops senv [] = some (senv', sbufs')) :
    sbufs' = [] := by
  rw [MlKemV5BufSim.stepMlKemOpsFast_eq] at h
  induction ops generalizing senv with
  | nil => simp [stepMlKemOps] at h; exact h.2
  | cons op rest ih =>
      simp only [stepMlKemOps, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨e1, b1⟩, hOp, hRest⟩
      have hb1 : b1 = [] := by
        cases op <;> simp [MlKemV5BufSim.stepMlKemOp] at hOp
        · rcases hOp with ⟨_, _, _, rfl⟩; rfl
        · split at hOp <;> simp_all
        · split at hOp <;> simp_all
        · split at hOp <;> simp_all
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
          rcases hOp with ⟨_, _, _, _, hEq⟩; cases hEq; rfl
      subst hb1
      exact ih hRest

private theorem step_deser12_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId nextBlk : BlockId} {v0 : VarId} {tArgs eArgs : List VarId}
    {pkPtr : BitVec 64} {dqPk : Dfrac} {pk stack0 : List (BitVec 8)} {F : SepProp}
    {polyOff : Nat}
    {mkLoopArgs : BitVec 64 → BitVec 64 → List SymVal}
    {exitArgs : List Val}
    (hBlk : mlkemV5KyberEnc_l1.blocks[blkId]? = some (kencBlk blkId))
    (hTerm : (kencBlk blkId).term = .condBr 0 blkId tArgs nextBlk eArgs)
    (h0 : (kencBlk blkId).ops[0]? = some (.load .w64 v0))
    (h4 : (kencBlk blkId).ops[4]? = some (.load .w64 0))
    (h12 : (kencBlk blkId).ops[12]? = some (.load .w32 4))
    (h14 : (kencBlk blkId).ops[14]? = some (.load .w32 4))
    (h38 : (kencBlk blkId).ops[38]? = some (.store .w128 21 1))
    (h41 : (kencBlk blkId).ops[41]? = some (.store .w128 0 2))
    (hEval : ∀ (iVal pkCur lo0 lo1 : BitVec 64) (hi0 hi1 : BitVec 32),
      symEnvGet (mkLoopArgs iVal pkCur).reverse v0 = .val (.int .w64 pkCur) ∧
      match deserLoopRun blkId (mkLoopArgs iVal pkCur) lo0 lo1 hi0 hi1 with
      | none => False
      | some (e4, e12, e14, e38, e41, e43) =>
          symEnvGet e4 0 = .val (.int .w64 (pkCur + 12#64)) ∧
          symEnvGet e12 4 = .val (.int .w64 (pkCur + 8#64)) ∧
          symEnvGet e14 4 = .val (.int .w64 (pkCur + 20#64)) ∧
          symEnvGet e38 21 = .val (.int .w64 ((ab 0 + 2608#64) + iVal)) ∧
          symEnvGet e38 1 = .val (.v128 (kencDeser12ModVec lo0 hi0)) ∧
          symEnvGet e41 0 = .val (.int .w64 (((ab 0 + 2608#64) + iVal) + 16#64)) ∧
          symEnvGet e41 2 = .val (.v128 (kencDeser12ModVec lo1 hi1)) ∧
          symEnvGet e43 0 = .val (.bool (!(iVal + 32#64 - 512#64 == 0#64))) ∧
          tArgs.map (symEnvGet e43) = mkLoopArgs (iVal + 32#64) (pkCur + 24#64) ∧
          (eArgs.map (symEnvGet e43)).map (SymVal.eval (fun _ => 0#64)) = exitArgs)
    (hPkLen : pk.length = 1568) (hPolyOff : polyOff + 384 ≤ 1568)
    (hSt0Len : stack0.length = 32992)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 32992 →
      (stack1.drop 0).take 2608 = (stack0.drop 0).take 2608 →
      (stack1.drop 3120).take 29872 = (stack0.drop 3120).take 29872 →
      (stack1.drop 2608).take 512 =
        poly16ToBytes ((byteDecodeMod 12 ((pk.drop polyOff).take 384)).map (BitVec.ofNat 16 ·)) →
      (ptsTo (ab 0) .full stack1 ∗ ptsTo pkPtr dqPk pk ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost nextBlk exitArgs []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo pkPtr dqPk pk ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost blkId
        ((mkLoopArgs 0#64 (pkPtr + BitVec.ofNat 64 polyOff)).map (SymVal.eval (fun _ => 0#64))) [] := by
  let ekSlice := (pk.drop polyOff).take 384
  have hEkLen : ekSlice.length = 384 := by simp [ekSlice, hPkLen]; omega
  have hLoop : ∀ (rem iter : Nat) (stack : List (BitVec 8)),
      rem + iter = 16 → 1 ≤ rem →
      stack.length = 32992 →
      (stack.drop 0).take 2608 = (stack0.drop 0).take 2608 →
      (stack.drop 3120).take 29872 = (stack0.drop 3120).take 29872 →
      (∀ c < iter, (stack.drop (2608 + 32 * c)).take 16 =
        leBytes128 (Ntt1024Deser12Base.deser12ModPairAt ekSlice c).1) →
      (∀ c < iter, (stack.drop (2608 + 32 * c + 16)).take 16 =
        leBytes128 (Ntt1024Deser12Base.deser12ModPairAt ekSlice c).2) →
      (ptsTo (ab 0) .full stack ∗ ptsTo pkPtr dqPk pk ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost blkId
          ((mkLoopArgs (BitVec.ofNat 64 (32 * iter)) (pkPtr + BitVec.ofNat 64 (polyOff + 24 * iter))).map
            (SymVal.eval (fun _ => 0#64))) [] := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ r ih =>
        intro iter stack hSum _ hStLen hPre hSuf hDone1 hDone2
        refine arm64WpPromotedBlock_kept_step hBlk ?_
        rw [kencBlk_deser_split h0 h4 h12 h14 h38 h41]
        simp only [List.map_cons, List.map_append, ← List.map_reverse]
        let iVal := BitVec.ofNat 64 (32 * iter)
        let pkCur := pkPtr + BitVec.ofNat 64 (polyOff + 24 * iter)
        let lo0 := word64OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * iter) 8) 0
        let lo1 := word64OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * iter + 12) 8) 0
        let hi0 := word32OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * iter + 8) 4) 0
        let hi1 := word32OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * iter + 20) 4) 0
        have hEv := hEval iVal pkCur lo0 lo1 hi0 hi1
        rcases hEv with ⟨hV0, hRunOk⟩
        cases hRun : deserLoopRun blkId (mkLoopArgs iVal pkCur) lo0 lo1 hi0 hi1 with
        | none => rw [hRun] at hRunOk; exact False.elim hRunOk
        | some tup =>
            rcases tup with ⟨_, _, _, _, _, _⟩
            rw [hRun] at hRunOk
            unfold deserLoopRun at hRun
            simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRun
            rcases hRun with ⟨⟨e4, b4_⟩, hS4, ⟨e12, b12_⟩, hS12, ⟨e14, b14_⟩, hS14,
              ⟨e38, b38_⟩, hS38, ⟨e41, b41_⟩, hS41, ⟨e43, b43_⟩, hS43,
              rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hb4 := stepMlKemOpsFast_nil_bufs hS4; subst hb4
            have hb12 := stepMlKemOpsFast_nil_bufs hS12; subst hb12
            have hb14 := stepMlKemOpsFast_nil_bufs hS14; subst hb14
            have hb38 := stepMlKemOpsFast_nil_bufs hS38; subst hb38
            have hb41 := stepMlKemOpsFast_nil_bufs hS41; subst hb41
            have hb43 := stepMlKemOpsFast_nil_bufs hS43; subst hb43
            rcases hRunOk with ⟨hE4_0, hE12_4, hE14_4, hE38_21, hE38_1, hE41_0, hE41_2,
              hCond43, hTArgs43, hEArgs43⟩
            -- Load 0 (`pk + polyOff + 24*iter`, `.w64`)
            refine Entails.trans (by sep_perm :
              (ptsTo (ab 0) .full stack ∗ ptsTo pkPtr dqPk pk ∗ F) ⊢
              ptsTo pkPtr dqPk pk ∗ (ptsTo (ab 0) .full stack ∗ F)) ?_
            refine wpFuncM_load_at_buf (off := polyOff + 24 * iter) (v := .int .w64 lo0)
              (by rw [MlKemV5BufSim.envGet_map_symVal, hV0]; rfl)
              (by rw [hPkLen]; simp [MemW.bytes]; omega) (by rw [hPkLen]; omega)
              (by dsimp only [MemW.bytes]; rw [pk_slice_sub (by omega), decodeLE_w64_eq_word64OfBytesLE]) ?_
            -- Pure/ISA slice 1..3
            change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _
              ((.val (.int .w64 lo0) :: (mkLoopArgs iVal pkCur).reverse).map (SymVal.eval (fun _ => 0#64))) _ _)
            refine wpFuncM_of_pureIsaSlice hS4 ?_
            -- Load 4 (`pk + polyOff + 24*iter + 12`, `.w64`)
            refine wpFuncM_load_at_buf (off := polyOff + 24 * iter + 12) (v := .int .w64 lo1)
              (by
                rw [MlKemV5BufSim.envGet_map_symVal, hE4_0]
                dsimp only [SymVal.eval, Val.as64, pkCur]
                rw [BitVec.add_assoc, ← BitVec.ofNat_add])
              (by rw [hPkLen]; simp [MemW.bytes]; omega) (by rw [hPkLen]; omega)
              (by dsimp only [MemW.bytes]
                  rw [show polyOff + 24 * iter + 12 = polyOff + (24 * iter + 12) by omega,
                      pk_slice_sub (by omega), decodeLE_w64_eq_word64OfBytesLE]) ?_
            -- Pure/ISA slice 5..11
            change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _
              ((.val (.int .w64 lo1) :: e4).map (SymVal.eval (fun _ => 0#64))) _ _)
            refine wpFuncM_of_pureIsaSlice hS12 ?_
            -- Load 12 (`pk + polyOff + 24*iter + 8`, `.w32`)
            refine wpFuncM_load_at_buf (off := polyOff + 24 * iter + 8) (v := .int .w32 hi0)
              (by
                rw [MlKemV5BufSim.envGet_map_symVal, hE12_4]
                dsimp only [SymVal.eval, Val.as64, pkCur]
                rw [BitVec.add_assoc, ← BitVec.ofNat_add])
              (by rw [hPkLen]; simp [MemW.bytes]; omega) (by rw [hPkLen]; omega)
              (by dsimp only [MemW.bytes]
                  rw [show polyOff + 24 * iter + 8 = polyOff + (24 * iter + 8) by omega,
                      pk_slice_sub (by omega), decodeLE_w32_eq_word32OfBytesLE]) ?_
            -- Pure/ISA slice 13..13
            change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _
              ((.val (.int .w32 hi0) :: e12).map (SymVal.eval (fun _ => 0#64))) _ _)
            refine wpFuncM_of_pureIsaSlice hS14 ?_
            -- Load 14 (`pk + polyOff + 24*iter + 20`, `.w32`)
            refine wpFuncM_load_at_buf (off := polyOff + 24 * iter + 20) (v := .int .w32 hi1)
              (by
                rw [MlKemV5BufSim.envGet_map_symVal, hE14_4]
                dsimp only [SymVal.eval, Val.as64, pkCur]
                rw [BitVec.add_assoc, ← BitVec.ofNat_add])
              (by rw [hPkLen]; simp [MemW.bytes]; omega) (by rw [hPkLen]; omega)
              (by dsimp only [MemW.bytes]
                  rw [show polyOff + 24 * iter + 20 = polyOff + (24 * iter + 20) by omega,
                      pk_slice_sub (by omega), decodeLE_w32_eq_word32OfBytesLE]) ?_
            -- Pure/ISA slice 15..37
            change _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _
              ((.val (.int .w32 hi1) :: e14).map (SymVal.eval (fun _ => 0#64))) _ _)
            refine wpFuncM_of_pureIsaSlice hS38 ?_
            -- Swap stack to front for Stores 38 and 41
            refine Entails.trans (by sep_perm :
              (ptsTo pkPtr dqPk pk ∗ (ptsTo (ab 0) .full stack ∗ F)) ⊢
              ptsTo (ab 0) .full stack ∗ (ptsTo pkPtr dqPk pk ∗ F)) ?_
            let v0Vec := (Ntt1024Deser12Base.deser12ModPairAt ekSlice iter).1
            let v1Vec := (Ntt1024Deser12Base.deser12ModPairAt ekSlice iter).2
            have hv0Eq : kencDeser12ModVec lo0 hi0 = v0Vec := kencDeser12ModVec_eq_deser12ModVec lo0 hi0
            have hv1Eq : kencDeser12ModVec lo1 hi1 = v1Vec := kencDeser12ModVec_eq_deser12ModVec lo1 hi1
            -- Store 38 (`ab 0 + 2608 + 32*iter`, `.w128`, `v0Vec`)
            refine wpFuncM_store_at_buf (off := 2608 + 32 * iter) (v := .v128 v0Vec)
              (by
                rw [MlKemV5BufSim.envGet_map_symVal, hE38_21]
                dsimp only [SymVal.eval, Val.as64, iVal]
                rw [BitVec.add_assoc, ← BitVec.ofNat_add])
              (by rw [MlKemV5BufSim.envGet_map_symVal, hE38_1, hv0Eq]; rfl)
              (by rw [hStLen]; simp [MemW.bytes]; omega) (by rw [hStLen]; omega) ?_
            -- Pure slice 39..40
            refine wpFuncM_of_pureIsaSlice hS41 ?_
            -- Store 41 (`ab 0 + 2608 + 32*iter + 16`, `.w128`, `v1Vec`)
            let stackA := AtomSep.Pure.writeSlice stack (2608 + 32 * iter) (Val.encodeLE .w128 (.v128 v0Vec))
            have hStALen : stackA.length = 32992 := by
              rw [writeSlice_len (by rw [Val.encodeLE_length, hStLen]; simp [MemW.bytes]; omega), hStLen]
            refine wpFuncM_store_at_buf (off := 2608 + 32 * iter + 16) (v := .v128 v1Vec)
              (by
                rw [MlKemV5BufSim.envGet_map_symVal, hE41_0]
                dsimp only [SymVal.eval, Val.as64, iVal]
                rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc])
              (by rw [MlKemV5BufSim.envGet_map_symVal, hE41_2, hv1Eq]; rfl)
              (by rw [hStALen]; simp [MemW.bytes]; omega) (by rw [hStALen]; omega) ?_
            -- Pure slice 42..42 (`boolNot`)
            have hDrop42Nil : ((kencBlk blkId).ops.drop 42).map PromotedOp.orig =
                ((kencBlk blkId).ops.drop 42).map PromotedOp.orig ++ [] := by simp
            rw [hDrop42Nil]
            refine wpFuncM_of_pureIsaSlice hS43 ?_
            -- Terminator `condBr 0 blkId tArgs nextBlk eArgs`
            let stackB := AtomSep.Pure.writeSlice stackA (2608 + 32 * iter + 16) (Val.encodeLE .w128 (.v128 v1Vec))
            have hStBLen : stackB.length = 32992 := by
              rw [writeSlice_len (by rw [Val.encodeLE_length, hStALen]; simp [MemW.bytes]; omega), hStALen]
            have hPreB : (stackB.drop 0).take 2608 = (stack0.drop 0).take 2608 := by
              rw [drop_take_writeSlice_disjoint (by
                    rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                    left; exact Nat.ble_eq_true_of_le (by omega))
                    (by rw [Val.encodeLE_length, hStALen]; simp [MemW.bytes]; omega),
                  drop_take_writeSlice_disjoint (by
                    rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                    left; exact Nat.ble_eq_true_of_le (by omega))
                    (by rw [Val.encodeLE_length, hStLen]; simp [MemW.bytes]; omega)]
              exact hPre
            have hSufB : (stackB.drop 3120).take 29872 = (stack0.drop 3120).take 29872 := by
              rw [drop_take_writeSlice_disjoint (by
                    rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                    right; exact Nat.ble_eq_true_of_le (by omega))
                    (by rw [Val.encodeLE_length, hStALen]; simp [MemW.bytes]; omega),
                  drop_take_writeSlice_disjoint (by
                    rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                    right; exact Nat.ble_eq_true_of_le (by omega))
                    (by rw [Val.encodeLE_length, hStLen]; simp [MemW.bytes]; omega)]
              exact hSuf
            have hDone1B : ∀ c < iter + 1, (stackB.drop (2608 + 32 * c)).take 16 =
                leBytes128 (Ntt1024Deser12Base.deser12ModPairAt ekSlice c).1 := by
              intro c hc
              by_cases hEq : c = iter
              · subst hEq
                rw [drop_take_writeSlice_disjoint (by
                      rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                      left; exact Nat.ble_eq_true_of_le (by omega))
                      (by rw [Val.encodeLE_length, hStALen]; simp [MemW.bytes]; omega)]
                simpa [stackA, v0Vec, Val.encodeLE_length, MemW.bytes, val_encodeLE_w128_eq] using
                  drop_take_writeSlice_self (bs := stack) (newBs := Val.encodeLE .w128 (.v128 v0Vec))
                    (off := 2608 + 32 * c) (by rw [Val.encodeLE_length, hStLen]; simp [MemW.bytes]; omega)
              · rw [drop_take_writeSlice_disjoint (by
                      rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                      left; exact Nat.ble_eq_true_of_le (by omega))
                      (by rw [Val.encodeLE_length, hStALen]; simp [MemW.bytes]; omega),
                    drop_take_writeSlice_disjoint (by
                      rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                      left; exact Nat.ble_eq_true_of_le (by omega))
                      (by rw [Val.encodeLE_length, hStLen]; simp [MemW.bytes]; omega)]
                exact hDone1 c (by omega)
            have hDone2B : ∀ c < iter + 1, (stackB.drop (2608 + 32 * c + 16)).take 16 =
                leBytes128 (Ntt1024Deser12Base.deser12ModPairAt ekSlice c).2 := by
              intro c hc
              by_cases hEq : c = iter
              · subst hEq
                simpa [stackB, v1Vec, Val.encodeLE_length, MemW.bytes, val_encodeLE_w128_eq] using
                  drop_take_writeSlice_self (bs := stackA) (newBs := Val.encodeLE .w128 (.v128 v1Vec))
                    (off := 2608 + 32 * c + 16) (by rw [Val.encodeLE_length, hStALen]; simp [MemW.bytes]; omega)
              · rw [drop_take_writeSlice_disjoint (by
                      rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                      left; exact Nat.ble_eq_true_of_le (by omega))
                      (by rw [Val.encodeLE_length, hStALen]; simp [MemW.bytes]; omega),
                    drop_take_writeSlice_disjoint (by
                      rw [Val.encodeLE_length]; simp only [disjointRange, MemW.bytes, Bool.or_eq_true]
                      left; exact Nat.ble_eq_true_of_le (by omega))
                      (by rw [Val.encodeLE_length, hStLen]; simp [MemW.bytes]; omega)]
                exact hDone2 c (by omega)
            simp only [evalPromotedOps]
            rw [hTerm]
            simp only [evalPromotedTerm, MlKemV5BufSim.envGet_map_symVal, hCond43, SymVal.eval, Val.asBool]
            cases r with
            | zero =>
                have hIter15 : iter = 15 := by omega
                have hCondFalse : (!(iVal + 32#64 - 512#64 == 0#64)) = false := by
                  simp [iVal, hIter15]
                simp only [hCondFalse, Bool.false_eq_true, ↓reduceIte, MlKemV5BufSim.envGetList_map_symVal,
                  hEArgs43, arm64WpFuncM, wpFuncM]
                have hSlice512 : (stackB.drop 2608).take 512 =
                    poly16ToBytes ((byteDecodeMod 12 ekSlice).map (BitVec.ofNat 16 ·)) :=
                  slice512_eq_poly16ToBytes_deser12 hEkLen
                    (fun c hc => hDone1B c (by omega)) (fun c hc => hDone2B c (by omega))
                exact hCont stackB hStBLen hPreB hSufB hSlice512
            | succ r' =>
                have hCondTrue : (!(iVal + 32#64 - 512#64 == 0#64)) = true := by
                  have hNe : (iVal + 32#64 - 512#64).toNat ≠ (0#64 : BitVec 64).toNat := by
                    dsimp only [iVal]
                    have h1 : (BitVec.ofNat 64 (32 * iter) + 32#64).toNat = 32 * (iter + 1) := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
                    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat]
                    simp; omega
                  cases hEq : (iVal + 32#64 - 512#64 == 0#64) with
                  | false => rfl
                  | true =>
                      have := eq_of_beq hEq
                      exact absurd (congrArg BitVec.toNat this) hNe
                simp only [hCondTrue, ↓reduceIte, MlKemV5BufSim.envGetList_map_symVal,
                  hTArgs43, arm64WpFuncM, wpFuncM]
                have hIValNext : iVal + 32#64 = BitVec.ofNat 64 (32 * (iter + 1)) := by
                  dsimp only [iVal]; rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
                have hPkCurNext : pkCur + 24#64 = pkPtr + BitVec.ofNat 64 (polyOff + 24 * (iter + 1)) := by
                  dsimp only [pkCur]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                  exact congrArg (pkPtr + BitVec.ofNat 64 ·) (by omega)
                rw [hIValNext, hPkCurNext]
                exact ih (iter + 1) stackB (by omega) (by omega) hStBLen hPreB hSufB hDone1B hDone2B
  simpa using hLoop 16 0 stack0 rfl (by omega) hSt0Len rfl rfl (fun _ hc => by omega) (fun _ hc => by omega)

/-! ### 5.1 Loop & Transition Block Symbolic Evaluation Lemmas (`b4..b10`) -/

private def b4LoopArgs (ab0 pkPtr : BitVec 64) (iVal pkCur : BitVec 64) : List SymVal :=
  [ .val (.int .w64 iVal),
    .val (.int .w64 pkCur),
    .val (.int .w64 (pkPtr + 384#64)),
    .val (.int .w64 pkPtr),
    .val (.int .w64 (pkPtr + 384#64)),
    .val (.int .w64 (ab0 + 26816#64)),
    .val (.int .w64 (ab0 + 2608#64)),
    .val (.int .w64 (ab0 + 27080#64)),
    .val (.int .w64 (ab0 + 33056#64)),
    .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 ((3329#64).truncate 16))),
    .val (.int .w64 (ab0 + 12880#64)),
    .val (.v128 340261597812727650982291982701393870848#128),
    .val (.v128 cst3b70Vec) ]

private def b5EntrySArgs : List SymVal :=
  [ .ptr 1 384, .ptr 1 0, .ptr 1 384, .ptr 0 26816, .ptr 0 27080, .ptr 0 33056,
    .ptr 0 12880, .val (.v128 cst3b70Vec) ]

private def b6LoopArgs (ab0 pkPtr : BitVec 64) (iVal pkCur : BitVec 64) : List SymVal :=
  [ .val (.int .w64 iVal),
    .val (.int .w64 (pkPtr + 384#64)),
    .val (.int .w64 pkPtr),
    .val (.int .w64 pkCur),
    .val (.int .w64 (ab0 + 26816#64)),
    .val (.int .w64 (pkPtr + 768#64)),
    .val (.int .w64 (ab0 + 27080#64)),
    .val (.int .w64 (ab0 + 33056#64)),
    .val (.v128 340261597812727650982291982701393870848#128),
    .val (.int .w64 (ab0 + 2608#64)),
    .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 ((3329#64).truncate 16))),
    .val (.v128 cst3b70Vec) ]

private def b7EntrySArgs : List SymVal :=
  [ .ptr 1 384, .ptr 1 0, .ptr 0 26816, .ptr 1 768, .ptr 0 27080, .ptr 0 33056 ]

private def b8LoopArgs (ab0 pkPtr : BitVec 64) (iVal pkCur : BitVec 64) : List SymVal :=
  [ .val (.int .w64 iVal),
    .val (.int .w64 (pkPtr + 1152#64)),
    .val (.int .w64 pkPtr),
    .val (.int .w64 (ab0 + 2608#64)),
    .val (.int .w64 (ab0 + 26816#64)),
    .val (.int .w64 pkCur),
    .val (.int .w64 (ab0 + 27080#64)),
    .val (.int .w64 (ab0 + 33056#64)),
    .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 ((3329#64).truncate 16))),
    .val (.v128 340261597812727650982291982701393870848#128),
    .val (.v128 cst3b70Vec) ]

private def b9EntrySArgs : List SymVal :=
  [ .ptr 1 1152, .ptr 1 0, .ptr 0 26816, .ptr 0 27080, .ptr 0 33056 ]

private def b10LoopArgs (ab0 pkPtr : BitVec 64) (iVal pkCur : BitVec 64) : List SymVal :=
  [ .val (.int .w64 iVal),
    .val (.int .w64 pkCur),
    .val (.int .w64 pkPtr),
    .val (.int .w64 (ab0 + 2608#64)),
    .val (.int .w64 (ab0 + 26816#64)),
    .val (.int .w64 (ab0 + 27080#64)),
    .val (.int .w64 (ab0 + 33056#64)),
    .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 ((3329#64).truncate 16))),
    .val (.v128 340261597812727650982291982701393870848#128),
    .val (.v128 cst3b70Vec) ]

private theorem b4_deser_ok (ab0 pkPtr ro3Ptr iVal pkCur lo0 lo1 : BitVec 64) (hi0 hi1 : BitVec 32) :
    symEnvGet (b4LoopArgs ab0 pkPtr iVal pkCur).reverse 11 = .val (.int .w64 pkCur) ∧
    match deserLoopRun 4 (b4LoopArgs ab0 pkPtr iVal pkCur) lo0 lo1 hi0 hi1 with
    | none => False
    | some (e4, e12, e14, e38, e41, e43) =>
        symEnvGet e4 0 = .val (.int .w64 (pkCur + 12#64)) ∧
        symEnvGet e12 4 = .val (.int .w64 (pkCur + 8#64)) ∧
        symEnvGet e14 4 = .val (.int .w64 (pkCur + 20#64)) ∧
        symEnvGet e38 21 = .val (.int .w64 ((ab0 + 2608#64) + iVal)) ∧
        symEnvGet e38 1 = .val (.v128 (kencDeser12ModVec lo0 hi0)) ∧
        symEnvGet e41 0 = .val (.int .w64 (((ab0 + 2608#64) + iVal) + 16#64)) ∧
        symEnvGet e41 2 = .val (.v128 (kencDeser12ModVec lo1 hi1)) ∧
        symEnvGet e43 0 = .val (.bool (!(iVal + 32#64 - 512#64 == 0#64))) ∧
        [22, 29, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet e43) =
          b4LoopArgs ab0 pkPtr (iVal + 32#64) (pkCur + 24#64) ∧
        ([51, 50, 49, 48, 46, 45, 43, 41].map (symEnvGet e43)).map (SymVal.eval (fun _ => 0#64)) =
          b5EntrySArgs.map (SymVal.eval (kencBases4 ab0 pkPtr ro3Ptr)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b6_deser_ok (ab0 pkPtr ro3Ptr iVal pkCur lo0 lo1 : BitVec 64) (hi0 hi1 : BitVec 32) :
    symEnvGet (b6LoopArgs ab0 pkPtr iVal pkCur).reverse 8 = .val (.int .w64 pkCur) ∧
    match deserLoopRun 6 (b6LoopArgs ab0 pkPtr iVal pkCur) lo0 lo1 hi0 hi1 with
    | none => False
    | some (e4, e12, e14, e38, e41, e43) =>
        symEnvGet e4 0 = .val (.int .w64 (pkCur + 12#64)) ∧
        symEnvGet e12 4 = .val (.int .w64 (pkCur + 8#64)) ∧
        symEnvGet e14 4 = .val (.int .w64 (pkCur + 20#64)) ∧
        symEnvGet e38 21 = .val (.int .w64 ((ab0 + 2608#64) + iVal)) ∧
        symEnvGet e38 1 = .val (.v128 (kencDeser12ModVec lo0 hi0)) ∧
        symEnvGet e41 0 = .val (.int .w64 (((ab0 + 2608#64) + iVal) + 16#64)) ∧
        symEnvGet e41 2 = .val (.v128 (kencDeser12ModVec lo1 hi1)) ∧
        symEnvGet e43 0 = .val (.bool (!(iVal + 32#64 - 512#64 == 0#64))) ∧
        [22, 51, 50, 29, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet e43) =
          b6LoopArgs ab0 pkPtr (iVal + 32#64) (pkCur + 24#64) ∧
        ([51, 50, 48, 47, 46, 45].map (symEnvGet e43)).map (SymVal.eval (fun _ => 0#64)) =
          b7EntrySArgs.map (SymVal.eval (kencBases4 ab0 pkPtr ro3Ptr)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b8_deser_ok (ab0 pkPtr ro3Ptr iVal pkCur lo0 lo1 : BitVec 64) (hi0 hi1 : BitVec 32) :
    symEnvGet (b8LoopArgs ab0 pkPtr iVal pkCur).reverse 5 = .val (.int .w64 pkCur) ∧
    match deserLoopRun 8 (b8LoopArgs ab0 pkPtr iVal pkCur) lo0 lo1 hi0 hi1 with
    | none => False
    | some (e4, e12, e14, e38, e41, e43) =>
        symEnvGet e4 0 = .val (.int .w64 (pkCur + 12#64)) ∧
        symEnvGet e12 4 = .val (.int .w64 (pkCur + 8#64)) ∧
        symEnvGet e14 4 = .val (.int .w64 (pkCur + 20#64)) ∧
        symEnvGet e38 21 = .val (.int .w64 ((ab0 + 2608#64) + iVal)) ∧
        symEnvGet e38 1 = .val (.v128 (kencDeser12ModVec lo0 hi0)) ∧
        symEnvGet e41 0 = .val (.int .w64 (((ab0 + 2608#64) + iVal) + 16#64)) ∧
        symEnvGet e41 2 = .val (.v128 (kencDeser12ModVec lo1 hi1)) ∧
        symEnvGet e43 0 = .val (.bool (!(iVal + 32#64 - 512#64 == 0#64))) ∧
        [22, 50, 49, 48, 47, 29, 45, 44, 43, 42, 41].map (symEnvGet e43) =
          b8LoopArgs ab0 pkPtr (iVal + 32#64) (pkCur + 24#64) ∧
        ([50, 49, 47, 45, 44].map (symEnvGet e43)).map (SymVal.eval (fun _ => 0#64)) =
          b9EntrySArgs.map (SymVal.eval (kencBases4 ab0 pkPtr ro3Ptr)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b10_deser_ok (ab0 pkPtr iVal pkCur lo0 lo1 : BitVec 64) (hi0 hi1 : BitVec 32) :
    symEnvGet (b10LoopArgs ab0 pkPtr iVal pkCur).reverse 8 = .val (.int .w64 pkCur) ∧
    match deserLoopRun 10 (b10LoopArgs ab0 pkPtr iVal pkCur) lo0 lo1 hi0 hi1 with
    | none => False
    | some (e4, e12, e14, e38, e41, e43) =>
        symEnvGet e4 0 = .val (.int .w64 (pkCur + 12#64)) ∧
        symEnvGet e12 4 = .val (.int .w64 (pkCur + 8#64)) ∧
        symEnvGet e14 4 = .val (.int .w64 (pkCur + 20#64)) ∧
        symEnvGet e38 21 = .val (.int .w64 ((ab0 + 2608#64) + iVal)) ∧
        symEnvGet e38 1 = .val (.v128 (kencDeser12ModVec lo0 hi0)) ∧
        symEnvGet e41 0 = .val (.int .w64 (((ab0 + 2608#64) + iVal) + 16#64)) ∧
        symEnvGet e41 2 = .val (.v128 (kencDeser12ModVec lo1 hi1)) ∧
        symEnvGet e43 0 = .val (.bool (!(iVal + 32#64 - 512#64 == 0#64))) ∧
        [22, 29, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet e43) =
          b10LoopArgs ab0 pkPtr (iVal + 32#64) (pkCur + 24#64) ∧
        ([48, 46, 45, 44].map (symEnvGet e43)).map (SymVal.eval (fun _ => 0#64)) =
          kyberEncB11Args ab0 pkPtr := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 5.2 Transition Blocks `b5`, `b7`, `b9` (`memcpy` 512 B + Zero Scratch) -/

private theorem step_stack_memcpy512
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stack : List (BitVec 8)} {dstOff : Nat} {F : SepProp}
    {k : List Val → FuncM α}
    (hMemcpy : KyberEncMemcpyOk envCtx)
    (hab : ab0.toNat + 32992 ≤ 2 ^ 64)
    (hLen : stack.length = 32992)
    (hLo : 3120 ≤ dstOff) (hHi : dstOff + 512 ≤ 32992)
    (hCont : (ptsTo ab0 .full (AtomSep.Pure.writeSlice stack dstOff ((stack.drop 2608).take 512)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo ab0 .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 4 1 [.int .w64 (ab0 + BitVec.ofNat 64 dstOff), .int .w64 (ab0 + 2608#64), .int .w64 512#64] k) := by
  have hSrcLen : ((stack.drop 2608).take 512).length = 512 := by simp [hLen]
  have hDstLen : ((stack.drop dstOff).take 512).length = 512 := by simp [hLen]; omega
  rcases hMemcpy ((stack.drop dstOff).take 512) ((stack.drop 2608).take 512) hDstLen hSrcLen with
    ⟨spec, hCall, hPre, hPost⟩
  have hS2 := ptsTo_split_sub (base := ab0) (bs := stack) (off := dstOff) (len := 512)
    (by omega) (by omega)
  have hS1 := ptsTo_split_sub (base := ab0) (bs := stack.take dstOff) (off := 2608) (len := 512)
    (by rw [List.length_take, hLen]; omega) (by rw [List.length_take, hLen]; omega)
  have hMid1 : ((stack.take dstOff).drop 2608).take 512 = (stack.drop 2608).take 512 := by
    simp [List.drop_take, List.take_take, Nat.min_eq_left (by omega : 512 ≤ dstOff - 2608)]
  refine arm64WpFuncM_call spec hCall
    (F := ptsTo ab0 .full ((stack.take dstOff).take 2608) ∗
      ptsTo (ab0 + 3120#64) .full ((stack.take dstOff).drop 3120) ∗
      ptsTo (ab0 + BitVec.ofNat 64 (dstOff + 512)) .full (stack.drop (dstOff + 512)) ∗ F) ?_ fun rets => ?_
  · rw [hS2, hS1, hMid1]
    refine Entails.trans (by sep_perm :
      (((ptsTo ab0 .full ((stack.take dstOff).take 2608) ∗
          ptsTo (ab0 + 2608#64) .full ((stack.drop 2608).take 512) ∗
          ptsTo (ab0 + 3120#64) .full ((stack.take dstOff).drop 3120)) ∗
        ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full ((stack.drop dstOff).take 512) ∗
        ptsTo (ab0 + BitVec.ofNat 64 (dstOff + 512)) .full (stack.drop (dstOff + 512))) ∗ F) ⊢
      (ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full ((stack.drop dstOff).take 512) ∗
        ptsTo (ab0 + 2608#64) .full ((stack.drop 2608).take 512)) ∗
      (ptsTo ab0 .full ((stack.take dstOff).take 2608) ∗
        ptsTo (ab0 + 3120#64) .full ((stack.take dstOff).drop 3120) ∗
        ptsTo (ab0 + BitVec.ofNat 64 (dstOff + 512)) .full (stack.drop (dstOff + 512)) ∗ F)) ?_
    refine AtomSep.sepConj_mono (hPre (ab0 + BitVec.ofNat 64 dstOff) (ab0 + 2608#64) ?_ ?_) (Entails.refl _)
    · have : (ab0 + BitVec.ofNat 64 dstOff).toNat = ab0.toNat + dstOff := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      omega
    · have : (ab0 + 2608#64).toNat = ab0.toNat + 2608 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      omega
  · refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _)
      (hPost (ab0 + BitVec.ofNat 64 dstOff) (ab0 + 2608#64) rets)) ?_
    refine Entails.trans (by sep_perm :
      ((ptsTo ab0 .full ((stack.take dstOff).take 2608) ∗
          ptsTo (ab0 + 3120#64) .full ((stack.take dstOff).drop 3120) ∗
          ptsTo (ab0 + BitVec.ofNat 64 (dstOff + 512)) .full (stack.drop (dstOff + 512)) ∗ F) ∗
        (ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full ((stack.drop 2608).take 512) ∗
          ptsTo (ab0 + 2608#64) .full ((stack.drop 2608).take 512) ∗
          ⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝)) ⊢
      ⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝ ∗
        (((ptsTo ab0 .full ((stack.take dstOff).take 2608) ∗
            ptsTo (ab0 + 2608#64) .full ((stack.drop 2608).take 512) ∗
            ptsTo (ab0 + 3120#64) .full ((stack.take dstOff).drop 3120)) ∗
          ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full ((stack.drop 2608).take 512) ∗
          ptsTo (ab0 + BitVec.ofNat 64 (dstOff + 512)) .full (stack.drop (dstOff + 512))) ∗ F)) ?_
    refine AtomSep.pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    have hRejoin : (ptsTo ab0 .full ((stack.take dstOff).take 2608) ∗
        ptsTo (ab0 + 2608#64) .full ((stack.drop 2608).take 512) ∗
        ptsTo (ab0 + 3120#64) .full ((stack.take dstOff).drop 3120)) =
        ptsTo ab0 .full (stack.take dstOff) := by
      rw [← hMid1, ← hS1]
    rw [hRejoin, ptsTo_merge_writeSlice (off := dstOff) (len := 512) (by omega) hSrcLen (by omega)]
    exact hCont

private def b5Run (ab0 : BitVec 64) (fPost : Nat → BitVec 128) := do
  let (e8, w8) ← stepPureStoreOps kencAllocaMap ((kencBlk 5).ops.take 8) b5EntrySArgs.reverse []
  let sbPost : SymBuf := { base := ab0, len := 32992, chunk16 := some fPost }
  let (e21, _) ← stepMlKemOpsFast (fun _ => none) kencAllocaMap
    (((kencBlk 5).ops.drop 9).take 12) (.ptr 0 21072 :: e8) [sbPost]
  let (eEnd, wEnd) ← stepPureStoreOps kencAllocaMap ((kencBlk 5).ops.drop 21) e21 []
  return (e8, w8, e21, eEnd, wEnd)

private theorem b5_eval_ok (ab0 pkPtr ro3Ptr : BitVec 64) (fPost : Nat → BitVec 128)
    (hCst : fPost 154 = cst3b70Vec) :
    match b5Run ab0 fPost with
    | none => False
    | some (e8, w8, _, eEnd, wEnd) =>
        writesDisjoint 0 2464 w8 = true ∧
        writesDisjoint 2480 30512 w8 = true ∧
        lookupByteWrite 2464 .w128 w8 = some (.sym (.val (.v128 cst3b70Vec))) ∧
        [5, 4, 2].map (symEnvGet e8) = [.ptr 0 21072, .ptr 0 2608, .val (.int .w64 512#64)] ∧
        writesDisjoint 0 2608 wEnd = true ∧
        writesDisjoint 3120 29872 wEnd = true ∧
        ([34, 59, 58, 57, 56, 32, 55, 54, 40, 46, 39, 37].map (symEnvGet eEnd)).map
          (SymVal.eval (kencBases4 ab0 pkPtr ro3Ptr)) =
          (b6LoopArgs ab0 pkPtr 0#64 (pkPtr + 384#64)).map (SymVal.eval (fun _ => 0#64)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change [_, _, _, _, _, _, _, _, _, _, _, Val.v128 (fPost 154)] = _
  rw [hCst]; rfl

private def b7Run (ab0 : BitVec 64) (fPost : Nat → BitVec 128) := do
  let (e10, w10) ← stepPureStoreOps kencAllocaMap ((kencBlk 7).ops.take 10) b7EntrySArgs.reverse []
  let sbPost : SymBuf := { base := ab0, len := 32992, chunk16 := some fPost }
  let (e23, _) ← stepMlKemOpsFast (fun _ => none) kencAllocaMap
    (((kencBlk 7).ops.drop 11).take 12) (.ptr 0 21584 :: e10) [sbPost]
  let (eEnd, wEnd) ← stepPureStoreOps kencAllocaMap ((kencBlk 7).ops.drop 23) e23 []
  return (e10, w10, e23, eEnd, wEnd)

private theorem b7_eval_ok (ab0 pkPtr ro3Ptr : BitVec 64) (fPost : Nat → BitVec 128)
    (hCst : fPost 154 = cst3b70Vec) :
    match b7Run ab0 fPost with
    | none => False
    | some (e10, w10, _, eEnd, wEnd) =>
        w10 = [] ∧
        [0, 6, 2].map (symEnvGet e10) = [.ptr 0 21584, .ptr 0 2608, .val (.int .w64 512#64)] ∧
        writesDisjoint 0 2608 wEnd = true ∧
        writesDisjoint 3120 29872 wEnd = true ∧
        ([34, 32, 59, 46, 58, 57, 56, 55, 39, 40, 37].map (symEnvGet eEnd)).map
          (SymVal.eval (kencBases4 ab0 pkPtr ro3Ptr)) =
          (b8LoopArgs ab0 pkPtr 0#64 (pkPtr + 768#64)).map (SymVal.eval (fun _ => 0#64)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change [_, _, _, _, _, _, _, _, _, _, Val.v128 (fPost 154)] = _
  rw [hCst]; rfl

private def b9Run (ab0 : BitVec 64) (fPost : Nat → BitVec 128) := do
  let (e10, w10) ← stepPureStoreOps kencAllocaMap ((kencBlk 9).ops.take 10) b9EntrySArgs.reverse []
  let sbPost : SymBuf := { base := ab0, len := 32992, chunk16 := some fPost }
  let (e21, _) ← stepMlKemOpsFast (fun _ => none) kencAllocaMap
    (((kencBlk 9).ops.drop 11).take 10) (.ptr 0 22096 :: e10) [sbPost]
  let (eEnd, wEnd) ← stepPureStoreOps kencAllocaMap ((kencBlk 9).ops.drop 21) e21 []
  return (e10, w10, e21, eEnd, wEnd)

private theorem b9_eval_ok (ab0 pkPtr ro3Ptr : BitVec 64) (fPost : Nat → BitVec 128)
    (hCst : fPost 154 = cst3b70Vec) :
    match b9Run ab0 fPost with
    | none => False
    | some (e10, w10, _, eEnd, wEnd) =>
        w10 = [] ∧
        [0, 6, 2].map (symEnvGet e10) = [.ptr 0 22096, .ptr 0 2608, .val (.int .w64 512#64)] ∧
        writesDisjoint 0 2608 wEnd = true ∧
        writesDisjoint 3120 29872 wEnd = true ∧
        ([32, 57, 56, 44, 55, 54, 53, 37, 38, 35].map (symEnvGet eEnd)).map
          (SymVal.eval (kencBases4 ab0 pkPtr ro3Ptr)) =
          (b10LoopArgs ab0 pkPtr 0#64 (pkPtr + 1152#64)).map (SymVal.eval (fun _ => 0#64)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change [_, _, _, _, _, _, _, _, _, Val.v128 (fPost 154)] = _
  rw [hCst]; rfl

private theorem chunk16Of_eq_of_slice16 {stack : List (BitVec 8)} {k : Nat} {v : BitVec 128}
    (hSlice : (stack.drop (16 * k)).take 16 = leBytes128 v) :
    chunk16Of stack k = v := by
  dsimp only [chunk16Of]
  rw [hSlice, ← val_encodeLE_w128_eq]
  have h := Val.decodeLE_encodeLE .w128 (v := .v128 v) rfl
  rw [h]

private theorem stepMlKemOpsFast_noStore_bufs
    {ops : List Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    (hAll : ops.all (fun | .store _ _ _ => false | _ => true) = true)
    (hSt : stepMlKemOpsFast (fun _ => none) kencAllocaMap ops senv sbufs = some (senv', sbufs')) :
    sbufs' = sbufs := by
  rw [MlKemV5BufSim.stepMlKemOpsFast_eq] at hSt
  induction ops generalizing senv with
  | nil => simp [stepMlKemOps] at hSt; exact hSt.2.symm
  | cons op tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      simp only [stepMlKemOps, Option.bind_eq_some_iff] at hSt
      rcases hSt with ⟨⟨e1, b1⟩, hOp, hTl⟩
      have hb1 : b1 = sbufs := by
        cases op <;> simp [MlKemV5BufSim.stepMlKemOp] at hAll hOp
        · rcases hOp with ⟨_, _, _, rfl⟩; rfl
        · split at hOp <;> simp_all
        · split at hOp
          · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
            rcases hOp with ⟨_, _, _, _, hEq⟩; cases hEq; rfl
          · simp at hOp
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
          rcases hOp with ⟨_, _, _, _, hEq⟩; cases hEq; rfl
      rw [hb1] at hTl
      exact ih hAll.2 hTl

private theorem stack_eq_of_chunk16_matches {ab0 : BitVec 64} {stackB stackC : List (BitVec 8)}
    (hLenB : stackB.length = 32992)
    (hMc : SymBuf.Matches { base := ab0, len := 32992, chunk16 := some (chunk16Of stackB) } (.init ab0 .full stackC)) :
    stackC = stackB := by
  rcases hMc with ⟨bs', hEq, hLenC, _, _, _, _, hChC⟩
  injection hEq with _ _ hBsEq; subst hBsEq
  have hLenC' : stackC.length = 32992 := hLenC
  have hSlices : ∀ n ≤ 2062, (stackC.drop 0).take (16 * n) = (stackB.drop 0).take (16 * n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hPre := ih (by omega)
        have hK := hChC (chunk16Of stackB) k rfl rfl (by dsimp; omega)
        rw [encodeLE_w128_chunk16Of (by omega)] at hK
        have hCat1 := slice_concat_eq (bs := stackC) (off := 0) (len1 := 16 * k) (len2 := 16) rfl rfl
        have hCat2 := slice_concat_eq (bs := stackB) (off := 0) (len1 := 16 * k) (len2 := 16) rfl rfl
        rw [show 16 * (k + 1) = 16 * k + 16 by omega, hCat1, hCat2, hPre, Nat.zero_add, hK]
  have hFull := hSlices 2062 (by omega)
  simp only [List.drop_zero] at hFull
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hFull
  exact hFull

private theorem step_b5_to_b6
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {pkPtr : BitVec 64} {stack5 : List (BitVec 8)} {F : SepProp}
    (hMemcpy : KyberEncMemcpyOk envCtx)
    (hab : (ab 0).toNat + 32992 ≤ 2 ^ 64) (hLen5 : stack5.length = 32992)
    (hCont : ∀ stack6 : List (BitVec 8),
      stack6.length = 32992 →
      (stack6.drop 0).take 2464 = (stack5.drop 0).take 2464 →
      (stack6.drop 2464).take 16 = leBytes128 cst3b70Vec →
      (stack6.drop 2480).take 128 = (stack5.drop 2480).take 128 →
      (stack6.drop 12880).take 8192 = (stack5.drop 12880).take 8192 →
      (stack6.drop 21072).take 512 = (stack5.drop 2608).take 512 →
      (stack6.drop 21584).take 11408 = (stack5.drop 21584).take 11408 →
      (ptsTo (ab 0) .full stack6 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 6
          ((b6LoopArgs (ab 0) pkPtr 0#64 (pkPtr + 384#64)).map (SymVal.eval (fun _ => 0#64))) []) :
    (ptsTo (ab 0) .full stack5 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 5
        (b5EntrySArgs.map (SymVal.eval (kencBases4 (ab 0) pkPtr (envCtx.symAddr 3)))) [] := by
  let bases4 := kencBases4 (ab 0) pkPtr (envCtx.symAddr 3)
  have hAlloca4 := kencAllocaMap4_sound ab pkPtr (envCtx.symAddr 3)
  refine arm64WpPromotedBlock_kept_step (blkId := 5) rfl ?_
  have hB5Split : (kencBlk 5).ops =
      (kencBlk 5).ops.take 8 ++
      (.call 4 1 [5, 4, 2] :: (((kencBlk 5).ops.drop 9).take 12 ++ (kencBlk 5).ops.drop 21)) := by
    have h1 : (kencBlk 5).ops.drop 8 = .call 4 1 [5, 4, 2] :: (kencBlk 5).ops.drop 9 := rfl
    have h2 : (kencBlk 5).ops.drop 21 = ((kencBlk 5).ops.drop 9).drop 12 := by rw [List.drop_drop]
    rw [h2, List.take_append_drop, ← h1, List.take_append_drop]
  rw [hB5Split]
  simp only [List.map_append, List.map_cons, ← List.map_reverse]
  have hOk0 := b5_eval_ok (ab 0) pkPtr (envCtx.symAddr 3) (fun _ => cst3b70Vec) rfl
  cases hRun0 : b5Run (ab 0) (fun _ => cst3b70Vec) with
  | none => rw [hRun0] at hOk0; exact False.elim hOk0
  | some tup0 =>
      rcases tup0 with ⟨_, _, _, _, _⟩
      rw [hRun0] at hOk0
      unfold b5Run at hRun0
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRun0
      rcases hRun0 with ⟨⟨e8, w8⟩, hS8, ⟨_, _⟩, _, ⟨_, _⟩, _, rfl, rfl, _, _, _⟩
      rcases hOk0 with ⟨hW8DisjLo, hW8DisjHi, hW8Cst, hArgs8, _, _, _⟩
      have hSt5Nil : stack5 = applyByteWrites bases4 (fun _ => 0#8) stack5 [] := rfl
      rw [hSt5Nil]
      refine arm64WpFuncM_of_stepPureStoreOps (bases := bases4) (bs0 := stack5) (ws := [])
        hAlloca4 hLen5 rfl hS8 fun hB8 => ?_
      let stack5a := applyByteWrites bases4 (fun _ => 0#8) stack5 w8
      have hB8' : writesInBounds stack5.length w8 = true := by rw [hLen5]; exact hB8
      have hLen5a : stack5a.length = 32992 := by rw [applyByteWrites_length hB8', hLen5]
      have hLo5a : (stack5a.drop 0).take 2464 = (stack5.drop 0).take 2464 :=
        applyByteWrites_disjoint_slice hB8' hW8DisjLo
      have hHi5a : (stack5a.drop 2480).take 30512 = (stack5.drop 2480).take 30512 :=
        applyByteWrites_disjoint_slice hB8' hW8DisjHi
      have hCst5a : (stack5a.drop 2464).take 16 = leBytes128 cst3b70Vec := by
        have h := applyByteWrites_lookup_slice (bases := bases4) (ms := fun _ => 0#8) hB8' hW8Cst
        simpa [MemW.bytes, BVal.eval, SymVal.eval, val_encodeLE_w128_eq] using h
      simp only [evalPromotedOps]
      have hCall8Args : envGetList (e8.map (SymVal.eval bases4)) [5, 4, 2] =
          [.int .w64 (ab 0 + BitVec.ofNat 64 21072), .int .w64 (ab 0 + 2608#64), .int .w64 512#64] := by
        rw [MlKemV5BufSim.envGetList_map_symVal, hArgs8]; rfl
      rw [hCall8Args]
      change (ptsTo (ab 0) .full stack5a ∗ F) ⊢ _
      refine step_stack_memcpy512 (dstOff := 21072) hMemcpy hab hLen5a (by omega) (by omega) ?_
      let stack5b := AtomSep.Pure.writeSlice stack5a 21072 ((stack5a.drop 2608).take 512)
      have hSrcLen5a : ((stack5a.drop 2608).take 512).length = 512 := by simp [hLen5a]
      have hLen5b : stack5b.length = 32992 := by
        rw [writeSlice_len (by omega), hLen5a]
      have hCst5b : (stack5b.drop 2464).take 16 = leBytes128 cst3b70Vec := by
        rw [drop_take_writeSlice_disjoint (by
          rw [hSrcLen5a]; simp only [disjointRange, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
          (by omega)]
        exact hCst5a
      have hCh5b : chunk16Of stack5b 154 = cst3b70Vec :=
        chunk16Of_eq_of_slice16 (by simpa using hCst5b)
      have hOkB := b5_eval_ok (ab 0) pkPtr (envCtx.symAddr 3) (chunk16Of stack5b) hCh5b
      cases hRunB : b5Run (ab 0) (chunk16Of stack5b) with
      | none => rw [hRunB] at hOkB; exact False.elim hOkB
      | some tupB =>
          rcases tupB with ⟨_, _, _, _, _⟩
          rw [hRunB] at hOkB
          unfold b5Run at hRunB
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRunB
          rcases hRunB with ⟨⟨e8', _⟩, hS8', ⟨e21, bufs21⟩, hS21, ⟨eEnd, wEnd⟩, hSEnd,
            rfl, _, rfl, rfl, rfl⟩
          rw [hS8] at hS8'; injection hS8' with h1; injection h1 with hE8Eq _; subst hE8Eq
          rcases hOkB with ⟨_, _, _, _, hDisjLo, hDisjHi, hTerm5Args⟩
          have hEnv9 : [Val.int W.w64 (ab 0 + BitVec.ofNat 64 21072)].reverse ++ e8.map (SymVal.eval bases4) =
              (.ptr 0 21072 :: e8).map (SymVal.eval bases4) := rfl
          rw [hEnv9]
          have hWrap5b : (ptsTo (ab 0) .full stack5b ∗ F) ⊢
              interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack5b] ∗ F := by
            rw [interpBufMem_arm64_singleton]; exact Entails.refl _
          refine Entails.trans hWrap5b ?_
          refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases4)
            (hBases := fun i sb hi => by cases i with | zero => simp at hi; subst hi; rfl | succ _ => simp at hi)
            (hSym := fun _ _ h => by cases h) hAlloca4 hS21
            (symBufsMatch_cons (stack_sb_matches hLen5b) symBufsMatch_nil) fun m21 hM21 => ?_
          have hNoStore21 := stepMlKemOpsFast_noStore_bufs (by decide) hS21
          subst hNoStore21
          rcases symBufsMatch_cons_elim hM21 with ⟨c21, m21', rfl, hMc21, hM21Nil⟩
          rw [symBufsMatch_nil_elim hM21Nil]
          rcases hMc21 with ⟨stack5c, hC21Eq, hLen5c, hBnd5c, hCb5c, hC16_5c, hC8_5c, hCh5c⟩
          have h5cEq : stack5c = stack5b := stack_eq_of_chunk16_matches hLen5b
            ⟨stack5c, rfl, hLen5c, hBnd5c, hCb5c, hC16_5c, hC8_5c, hCh5c⟩
          rw [hC21Eq, h5cEq, interpBufMem_arm64_singleton]
          have hDrop21Nil : ((kencBlk 5).ops.drop 21).map PromotedOp.orig =
              ((kencBlk 5).ops.drop 21).map PromotedOp.orig ++ [] := by simp
          rw [hDrop21Nil]
          have hSt5bNil : stack5b = applyByteWrites bases4 (fun _ => 0#8) stack5b [] := rfl
          rw [hSt5bNil]
          refine arm64WpFuncM_of_stepPureStoreOps (bases := bases4) (bs0 := stack5b) (ws := [])
            hAlloca4 hLen5b rfl hSEnd fun hBEnd => ?_
          let stack6 := applyByteWrites bases4 (fun _ => 0#8) stack5b wEnd
          have hBEnd' : writesInBounds stack5b.length wEnd = true := by rw [hLen5b]; exact hBEnd
          have hLen6 : stack6.length = 32992 := by rw [applyByteWrites_length hBEnd', hLen5b]
          have hPre6 : (stack6.drop 0).take 2608 = (stack5b.drop 0).take 2608 :=
            applyByteWrites_disjoint_slice hBEnd' hDisjLo
          have hSuf6 : (stack6.drop 3120).take 29872 = (stack5b.drop 3120).take 29872 :=
            applyByteWrites_disjoint_slice hBEnd' hDisjHi
          simp only [evalPromotedOps]
          have hTerm5 : (kencBlk 5).term = .br 6 [34, 59, 58, 57, 56, 32, 55, 54, 40, 46, 39, 37] := rfl
          rw [hTerm5]
          simp only [evalPromotedTerm, MlKemV5BufSim.envGetList_map_symVal, arm64WpFuncM, wpFuncM]
          dsimp only [bases4]
          rw [hTerm5Args]
          change (ptsTo (ab 0) .full stack6 ∗ F) ⊢ _
          refine hCont stack6 hLen6 ?_ ?_ ?_ ?_ ?_ ?_
          · rw [subslice_of_slice_eq hPre6 (by omega) (by omega),
                drop_take_writeSlice_disjoint (by
                  rw [hSrcLen5a]; simp only [disjointRange, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
                  (by omega)]
            exact hLo5a
          · rw [subslice_of_slice_eq hPre6 (by omega) (by omega)]; exact hCst5b
          · rw [subslice_of_slice_eq hPre6 (by omega) (by omega),
                drop_take_writeSlice_disjoint (by
                  rw [hSrcLen5a]; simp only [disjointRange, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
                  (by omega)]
            exact subslice_of_slice_eq hHi5a (by omega) (by omega)
          · rw [subslice_of_slice_eq hSuf6 (by omega) (by omega),
                drop_take_writeSlice_disjoint (by
                  rw [hSrcLen5a]; simp only [disjointRange, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
                  (by omega)]
            exact subslice_of_slice_eq hHi5a (by omega) (by omega)
          · rw [subslice_of_slice_eq hSuf6 (by omega) (by omega)]
            have hSelf := drop_take_writeSlice_self (bs := stack5a)
              (newBs := (stack5a.drop 2608).take 512) (off := 21072) (by omega)
            rw [hSrcLen5a] at hSelf
            exact hSelf.trans (subslice_of_slice_eq hHi5a (by omega) (by omega))
          · rw [subslice_of_slice_eq hSuf6 (by omega) (by omega),
                drop_take_writeSlice_disjoint (by
                  rw [hSrcLen5a]; simp only [disjointRange, Bool.or_eq_true]; right; exact Nat.ble_eq_true_of_le (by omega))
                  (by omega)]
            exact subslice_of_slice_eq hHi5a (by omega) (by omega)

private theorem step_b7_or_b9_memcpy_zero
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId nextBlk : BlockId} {nMid dstOff : Nat} {tArgs : List VarId}
    {pkPtr : BitVec 64} {stackIn : List (BitVec 8)} {F : SepProp}
    {entrySArgs : List SymVal} {nextArgs : List Val}
    (hBlk : mlkemV5KyberEnc_l1.blocks[blkId]? = some (kencBlk blkId))
    (hTerm : (kencBlk blkId).term = .br nextBlk tArgs)
    (hCallOp : (kencBlk blkId).ops.drop 10 = .call 4 1 [0, 6, 2] :: (kencBlk blkId).ops.drop 11)
    (hNoStore : (((kencBlk blkId).ops.drop 11).take nMid).all (fun | .store _ _ _ => false | _ => true) = true)
    (hEval : ∀ fPost : Nat → BitVec 128, fPost 154 = cst3b70Vec →
      match (do
        let (e10, w10) ← stepPureStoreOps kencAllocaMap ((kencBlk blkId).ops.take 10) entrySArgs.reverse []
        let sbPost : SymBuf := { base := ab 0, len := 32992, chunk16 := some fPost }
        let (eMid, _) ← stepMlKemOpsFast (fun _ => none) kencAllocaMap
          (((kencBlk blkId).ops.drop 11).take nMid) (.ptr 0 dstOff :: e10) [sbPost]
        let (eEnd, wEnd) ← stepPureStoreOps kencAllocaMap ((kencBlk blkId).ops.drop (11 + nMid)) eMid []
        return (e10, w10, eMid, eEnd, wEnd)) with
      | none => False
      | some (e10, w10, _, eEnd, wEnd) =>
          w10 = [] ∧
          [0, 6, 2].map (symEnvGet e10) = [.ptr 0 dstOff, .ptr 0 2608, .val (.int .w64 512#64)] ∧
          writesDisjoint 0 2608 wEnd = true ∧
          writesDisjoint 3120 29872 wEnd = true ∧
          (tArgs.map (symEnvGet eEnd)).map (SymVal.eval (kencBases4 (ab 0) pkPtr (envCtx.symAddr 3))) = nextArgs)
    (hMemcpy : KyberEncMemcpyOk envCtx)
    (hab : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hLenIn : stackIn.length = 32992)
    (hLo : 3120 ≤ dstOff) (hHi : dstOff + 512 ≤ 32992)
    (hCstIn : (stackIn.drop 2464).take 16 = leBytes128 cst3b70Vec)
    (hCont : ∀ stackOut : List (BitVec 8),
      stackOut.length = 32992 →
      (stackOut.drop 0).take 2608 = (stackIn.drop 0).take 2608 →
      (stackOut.drop 3120).take (dstOff - 3120) = (stackIn.drop 3120).take (dstOff - 3120) →
      (stackOut.drop dstOff).take 512 = (stackIn.drop 2608).take 512 →
      (stackOut.drop (dstOff + 512)).take (32992 - (dstOff + 512)) =
        (stackIn.drop (dstOff + 512)).take (32992 - (dstOff + 512)) →
      (ptsTo (ab 0) .full stackOut ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost nextBlk nextArgs []) :
    (ptsTo (ab 0) .full stackIn ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost blkId
        (entrySArgs.map (SymVal.eval (kencBases4 (ab 0) pkPtr (envCtx.symAddr 3)))) [] := by
  let bases4 := kencBases4 (ab 0) pkPtr (envCtx.symAddr 3)
  have hAlloca4 := kencAllocaMap4_sound ab pkPtr (envCtx.symAddr 3)
  refine arm64WpPromotedBlock_kept_step hBlk ?_
  have hSplit : (kencBlk blkId).ops =
      (kencBlk blkId).ops.take 10 ++
      (.call 4 1 [0, 6, 2] :: (((kencBlk blkId).ops.drop 11).take nMid ++ (kencBlk blkId).ops.drop (11 + nMid))) := by
    have h2 : (kencBlk blkId).ops.drop (11 + nMid) = ((kencBlk blkId).ops.drop 11).drop nMid := by
      rw [List.drop_drop, Nat.add_comm]
    rw [h2, List.take_append_drop, ← hCallOp, List.take_append_drop]
  rw [hSplit]
  simp only [List.map_append, List.map_cons, ← List.map_reverse]
  let stackB := AtomSep.Pure.writeSlice stackIn dstOff ((stackIn.drop 2608).take 512)
  have hSrcLen : ((stackIn.drop 2608).take 512).length = 512 := by simp [hLenIn]
  have hLenB : stackB.length = 32992 := by rw [writeSlice_len (by omega), hLenIn]
  have hCstB : (stackB.drop 2464).take 16 = leBytes128 cst3b70Vec := by
    rw [drop_take_writeSlice_disjoint (by
      rw [hSrcLen]; simp only [disjointRange, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
      (by omega)]
    exact hCstIn
  have hChB : chunk16Of stackB 154 = cst3b70Vec := chunk16Of_eq_of_slice16 (by simpa using hCstB)
  have hOk := hEval (chunk16Of stackB) hChB
  cases hRun : (do
      let (e10, w10) ← stepPureStoreOps kencAllocaMap ((kencBlk blkId).ops.take 10) entrySArgs.reverse []
      let sbPost : SymBuf := { base := ab 0, len := 32992, chunk16 := some (chunk16Of stackB) }
      let (eMid, _) ← stepMlKemOpsFast (fun _ => none) kencAllocaMap
        (((kencBlk blkId).ops.drop 11).take nMid) (.ptr 0 dstOff :: e10) [sbPost]
      let (eEnd, wEnd) ← stepPureStoreOps kencAllocaMap ((kencBlk blkId).ops.drop (11 + nMid)) eMid []
      return (e10, w10, eMid, eEnd, wEnd)) with
  | none => rw [hRun] at hOk; exact False.elim hOk
  | some tup =>
      rcases tup with ⟨_, _, _, _, _⟩
      rw [hRun] at hOk
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hRun
      rcases hRun with ⟨⟨e10, w10⟩, hS10, ⟨eMid, bufsMid⟩, hSMid, ⟨eEnd, wEnd⟩, hSEnd,
        rfl, rfl, rfl, rfl, rfl⟩
      rcases hOk with ⟨hW10Nil, hArgs10, hDisjLo, hDisjHi, hTermArgs⟩
      subst hW10Nil
      have hStNil : stackIn = applyByteWrites bases4 (fun _ => 0#8) stackIn [] := rfl
      rw [hStNil]
      refine arm64WpFuncM_of_stepPureStoreOps (bases := bases4) (bs0 := stackIn) (ws := [])
        hAlloca4 hLenIn rfl hS10 fun _ => ?_
      simp only [evalPromotedOps]
      have hCallArgs : envGetList (e10.map (SymVal.eval bases4)) [0, 6, 2] =
          [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + 2608#64), .int .w64 512#64] := by
        rw [MlKemV5BufSim.envGetList_map_symVal, hArgs10]
        cases dstOff with
        | zero => omega
        | succ _ => rfl
      rw [hCallArgs]
      change (ptsTo (ab 0) .full stackIn ∗ F) ⊢ _
      refine step_stack_memcpy512 (dstOff := dstOff) hMemcpy hab hLenIn hLo hHi ?_
      have hEnv11 : [Val.int W.w64 (ab 0 + BitVec.ofNat 64 dstOff)].reverse ++ e10.map (SymVal.eval bases4) =
          (.ptr 0 dstOff :: e10).map (SymVal.eval bases4) := by
        cases dstOff with | zero => omega | succ _ => rfl
      rw [hEnv11]
      have hWrapB : (ptsTo (ab 0) .full stackB ∗ F) ⊢
          interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackB] ∗ F := by
        rw [interpBufMem_arm64_singleton]; exact Entails.refl _
      refine Entails.trans hWrapB ?_
      refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases4)
        (hBases := fun i sb hi => by cases i with | zero => simp at hi; subst hi; rfl | succ _ => simp at hi)
        (hSym := fun _ _ h => by cases h) hAlloca4 hSMid
        (symBufsMatch_cons (stack_sb_matches hLenB) symBufsMatch_nil) fun mMid hMMid => ?_
      have hBufsMidEq := stepMlKemOpsFast_noStore_bufs hNoStore hSMid
      subst hBufsMidEq
      rcases symBufsMatch_cons_elim hMMid with ⟨cMid, mMid', rfl, hMcMid, hMMidNil⟩
      rw [symBufsMatch_nil_elim hMMidNil]
      rcases hMcMid with ⟨stackC, hCMidEq, hLenC, hBndC, hCbC, hC16C, hC8C, hChC⟩
      have hCEq : stackC = stackB := stack_eq_of_chunk16_matches hLenB
        ⟨stackC, rfl, hLenC, hBndC, hCbC, hC16C, hC8C, hChC⟩
      rw [hCMidEq, hCEq, interpBufMem_arm64_singleton]
      have hDropNil : ((kencBlk blkId).ops.drop (11 + nMid)).map PromotedOp.orig =
          ((kencBlk blkId).ops.drop (11 + nMid)).map PromotedOp.orig ++ [] := by simp
      rw [hDropNil]
      have hStBNil : stackB = applyByteWrites bases4 (fun _ => 0#8) stackB [] := rfl
      rw [hStBNil]
      refine arm64WpFuncM_of_stepPureStoreOps (bases := bases4) (bs0 := stackB) (ws := [])
        hAlloca4 hLenB rfl hSEnd fun hBEnd => ?_
      let stackOut := applyByteWrites bases4 (fun _ => 0#8) stackB wEnd
      have hBEnd' : writesInBounds stackB.length wEnd = true := by rw [hLenB]; exact hBEnd
      have hLenOut : stackOut.length = 32992 := by rw [applyByteWrites_length hBEnd', hLenB]
      have hPreOut : (stackOut.drop 0).take 2608 = (stackB.drop 0).take 2608 :=
        applyByteWrites_disjoint_slice hBEnd' hDisjLo
      have hSufOut : (stackOut.drop 3120).take 29872 = (stackB.drop 3120).take 29872 :=
        applyByteWrites_disjoint_slice hBEnd' hDisjHi
      simp only [evalPromotedOps]
      rw [hTerm]
      simp only [evalPromotedTerm, MlKemV5BufSim.envGetList_map_symVal, arm64WpFuncM, wpFuncM]
      dsimp only [bases4]
      rw [hTermArgs]
      change (ptsTo (ab 0) .full stackOut ∗ F) ⊢ _
      refine hCont stackOut hLenOut ?_ ?_ ?_ ?_
      · rw [hPreOut, drop_take_writeSlice_disjoint (by
          rw [hSrcLen]; simp only [disjointRange, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
          (by omega)]
      · rw [subslice_of_slice_eq hSufOut (by omega) (by omega),
            drop_take_writeSlice_disjoint (by
              rw [hSrcLen]; simp only [disjointRange, Bool.or_eq_true]; left; exact Nat.ble_eq_true_of_le (by omega))
              (by omega)]
      · rw [subslice_of_slice_eq hSufOut (by omega) (by omega)]
        simpa [hSrcLen] using drop_take_writeSlice_self (bs := stackIn)
          (newBs := (stackIn.drop 2608).take 512) (off := dstOff) (by omega)
      · rw [subslice_of_slice_eq hSufOut (by omega) (by omega),
            drop_take_writeSlice_disjoint (by
              rw [hSrcLen]; simp only [disjointRange, Bool.or_eq_true]; right; exact Nat.ble_eq_true_of_le (by omega))
              (by omega)]

/-! ### 5.3 Top-Level Phase 1 Theorem (`kyberEncV5_phase1_ok`) -/

/-- Phase 1 (`b0..b10` → `b11`) of `neon::kyber_encapsulate` (`mlkemV5KyberEnc_l1`) under
    `keptAllocaPlan 32992`: runs stack probing, `m = H(rand)`, `H(pk)`, `(K_bar, coins) =
    G(m || H(pk))`, `memset` zero-initialization of `A^T` and `t_hat[0..3]`, and all four
    16-iteration NEON 12-bit mod-`3329` deserialization loops for `pk_t[0..3]`, handing off to
    block `11` with `kyberEncB11Args (ab 0) pkPtr` and `KyberEncPhase1Stack`. -/
theorem kyberEncV5_phase1_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr pkPtr randPtr : BitVec 64} {dqPk dqRand : Dfrac}
    {pk rand : List (BitVec 8)} {F : SepProp}
    (hab : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hPkLen : pk.length = 1568)
    (hRandLen : rand.length = 32)
    (hKeccak136 : KyberEncKeccak136_06Ok envCtx)
    (hKeccak72 : KyberEncKeccak72_06Ok envCtx)
    (hMemset : KyberEncMemsetOk envCtx)
    (hMemcpy : KyberEncMemcpyOk envCtx)
    (hCont : ∀ stack11 : List (BitVec 8),
      KyberEncPhase1Stack (ab 0) sretPtr pk rand stack11 →
      (ptsTo (ab 0) .full stack11 ∗ ptsTo pkPtr dqPk pk ∗ ptsTo randPtr dqRand rand ∗
        ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 11 (kyberEncB11Args (ab 0) pkPtr) []) :
    (ptsToUninit (ab 0) 32992 ∗ ptsTo pkPtr dqPk pk ∗ ptsTo randPtr dqRand rand ∗
      ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 0 [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 randPtr] [] := by
  refine Entails.trans (by sep_perm :
    (ptsToUninit (ab 0) 32992 ∗ ptsTo pkPtr dqPk pk ∗ ptsTo randPtr dqRand rand ∗
      ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
    ptsToUninit (ab 0) 32992 ∗ ptsTo randPtr dqRand rand ∗
      (ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ?_
  refine step_b0_to_b2_28 hRandLen hKeccak136 fun stack2 dead hStack2 => ?_
  refine Entails.trans (by sep_perm :
    (ptsTo (ab 0) .full stack2 ∗ ptsTo randPtr dqRand rand ∗
      (ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ F)) ⊢
    ptsTo (ab 0) .full stack2 ∗ ptsTo pkPtr dqPk pk ∗
      ptsTo (envCtx.symAddr 3) .discarded (leBytes128 cst3b70Vec) ∗ (ptsTo randPtr dqRand rand ∗ F)) ?_
  refine step_b2_28_to_b4 hab hPkLen hStack2 hKeccak136 hKeccak72 hMemset fun stack4 hStack4 => ?_
  -- Block 4 (`t_hat[0]`, `pk[0..384)` -> `stack[2608..3120)`)
  have hB4Args : (b4EntrySArgs cst3b70Vec).map (SymVal.eval (kencBases4 (ab 0) pkPtr (envCtx.symAddr 3))) =
      (b4LoopArgs (ab 0) pkPtr 0#64 (pkPtr + BitVec.ofNat 64 0)).map (SymVal.eval (fun _ => 0#64)) := by
    simp [b4EntrySArgs, b4LoopArgs, SymVal.eval, kencBases4]
  rw [hB4Args]
  refine step_deser12_loop (blkId := 4) (nextBlk := 5) (v0 := 11) (polyOff := 0)
    (mkLoopArgs := b4LoopArgs (ab 0) pkPtr)
    (exitArgs := b5EntrySArgs.map (SymVal.eval (kencBases4 (ab 0) pkPtr (envCtx.symAddr 3))))
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun iVal pkCur lo0 lo1 hi0 hi1 => b4_deser_ok (ab 0) pkPtr (envCtx.symAddr 3) iVal pkCur lo0 lo1 hi0 hi1)
    hPkLen (by omega) hStack4.len fun stack5 hLen5 hPre5 hSuf5 hT0_5 => ?_
  -- Block 5 (`cst2540 -> +2464`, `memcpy` `t_hat[0] -> +21072`, zero `2608..3120` -> `b6`)
  refine step_b5_to_b6 hMemcpy hab hLen5 fun stack6 hLen6 hLo6 hCst6 hMidLo6 hAZero6 hT0_6 hRest6 => ?_
  -- Block 6 (`t_hat[1]`, `pk[384..768)` -> `stack[2608..3120)`)
  refine step_deser12_loop (blkId := 6) (nextBlk := 7) (v0 := 8) (polyOff := 384)
    (mkLoopArgs := b6LoopArgs (ab 0) pkPtr)
    (exitArgs := b7EntrySArgs.map (SymVal.eval (kencBases4 (ab 0) pkPtr (envCtx.symAddr 3))))
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun iVal pkCur lo0 lo1 hi0 hi1 => b6_deser_ok (ab 0) pkPtr (envCtx.symAddr 3) iVal pkCur lo0 lo1 hi0 hi1)
    hPkLen (by omega) hLen6 fun stack7 hLen7 hPre7 hSuf7 hT1_7 => ?_
  -- Block 7 (`memcpy` `t_hat[1] -> +21584`, zero `2608..3120` -> `b8`)
  have hCst7 : (stack7.drop 2464).take 16 = leBytes128 cst3b70Vec :=
    (subslice_of_slice_eq hPre7 (by omega) (by omega)).trans hCst6
  refine step_b7_or_b9_memcpy_zero (blkId := 7) (nextBlk := 8) (nMid := 12) (dstOff := 21584)
    (entrySArgs := b7EntrySArgs)
    (nextArgs := (b8LoopArgs (ab 0) pkPtr 0#64 (pkPtr + 768#64)).map (SymVal.eval (fun _ => 0#64)))
    rfl rfl rfl (by decide)
    (fun fPost hCst => b7_eval_ok (ab 0) pkPtr (envCtx.symAddr 3) fPost hCst)
    hMemcpy hab hLen7 (by omega) (by omega) hCst7 fun stack8 hLen8 hPre8 hMidA8 hT1_8 hRest8 => ?_
  -- Block 8 (`t_hat[2]`, `pk[768..1152)` -> `stack[2608..3120)`)
  refine step_deser12_loop (blkId := 8) (nextBlk := 9) (v0 := 5) (polyOff := 768)
    (mkLoopArgs := b8LoopArgs (ab 0) pkPtr)
    (exitArgs := b9EntrySArgs.map (SymVal.eval (kencBases4 (ab 0) pkPtr (envCtx.symAddr 3))))
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun iVal pkCur lo0 lo1 hi0 hi1 => b8_deser_ok (ab 0) pkPtr (envCtx.symAddr 3) iVal pkCur lo0 lo1 hi0 hi1)
    hPkLen (by omega) hLen8 fun stack9 hLen9 hPre9 hSuf9 hT2_9 => ?_
  -- Block 9 (`memcpy` `t_hat[2] -> +22096`, zero `2608..3120` -> `b10`)
  have hCst9 : (stack9.drop 2464).take 16 = leBytes128 cst3b70Vec :=
    (subslice_of_slice_eq hPre9 (by omega) (by omega)).trans
      ((subslice_of_slice_eq hPre8 (by omega) (by omega)).trans hCst7)
  refine step_b7_or_b9_memcpy_zero (blkId := 9) (nextBlk := 10) (nMid := 10) (dstOff := 22096)
    (entrySArgs := b9EntrySArgs)
    (nextArgs := (b10LoopArgs (ab 0) pkPtr 0#64 (pkPtr + 1152#64)).map (SymVal.eval (fun _ => 0#64)))
    rfl rfl rfl (by decide)
    (fun fPost hCst => b9_eval_ok (ab 0) pkPtr (envCtx.symAddr 3) fPost hCst)
    hMemcpy hab hLen9 (by omega) (by omega) hCst9 fun stack10 hLen10 hPre10 hMidA10 hT2_10 hRest10 => ?_
  -- Block 10 (`t_hat[3]`, `pk[1152..1536)` -> `stack[2608..3120)` -> `b11`)
  refine step_deser12_loop (blkId := 10) (nextBlk := 11) (v0 := 8) (polyOff := 1152)
    (mkLoopArgs := b10LoopArgs (ab 0) pkPtr)
    (exitArgs := kyberEncB11Args (ab 0) pkPtr)
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun iVal pkCur lo0 lo1 hi0 hi1 => b10_deser_ok (ab 0) pkPtr iVal pkCur lo0 lo1 hi0 hi1)
    hPkLen (by omega) hLen10 fun stack11 hLen11 hPre11 hSuf11 hT3_11 => ?_
  -- Assemble `KyberEncPhase1Stack`
  have hPre11_6 : (stack11.drop 0).take 2608 = (stack6.drop 0).take 2608 :=
    hPre11.trans (hPre10.trans (hPre9.trans (hPre8.trans hPre7)))
  have hLo11_4 : (stack11.drop 0).take 2464 = (stack4.drop 0).take 2464 :=
    (subslice_of_slice_eq hPre11_6 (by omega) (by omega)).trans
      (hLo6.trans (subslice_of_slice_eq hPre5 (by omega) (by omega)))
  have hMidLo11_4 : (stack11.drop 2480).take 128 = (stack4.drop 2480).take 128 :=
    (subslice_of_slice_eq hPre11_6 (by omega) (by omega)).trans
      (hMidLo6.trans (subslice_of_slice_eq hPre5 (by omega) (by omega)))
  have hSuf11_10 : (stack11.drop 3120).take 29872 = (stack10.drop 3120).take 29872 := hSuf11
  have h12880_21584 : (stack11.drop 12880).take 8704 = (stack6.drop 12880).take 8704 := by
    have h1 := subslice_of_slice_eq hSuf11_10 (o := 12880) (l := 8704) (by omega) (by omega)
    have h2 := subslice_of_slice_eq hMidA10 (o := 12880) (l := 8704) (by omega) (by omega)
    have h3 := subslice_of_slice_eq hSuf9 (o := 12880) (l := 8704) (by omega) (by omega)
    have h4 := subslice_of_slice_eq hMidA8 (o := 12880) (l := 8704) (by omega) (by omega)
    have h5 := subslice_of_slice_eq hSuf7 (o := 12880) (l := 8704) (by omega) (by omega)
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have h22608_end : (stack11.drop 22608).take 10384 = (stack4.drop 22608).take 10384 := by
    have h1 := subslice_of_slice_eq hSuf11_10 (o := 22608) (l := 10384) (by omega) (by omega)
    have h2 := hRest10
    have h3 := subslice_of_slice_eq hSuf9 (o := 22608) (l := 10384) (by omega) (by omega)
    have h4 := subslice_of_slice_eq hRest8 (o := 22608) (l := 10384) (by omega) (by omega)
    have h5 := subslice_of_slice_eq hSuf7 (o := 22608) (l := 10384) (by omega) (by omega)
    have h6 := subslice_of_slice_eq hRest6 (o := 22608) (l := 10384) (by omega) (by omega)
    have h7 := subslice_of_slice_eq hSuf5 (o := 22608) (l := 10384) (by omega) (by omega)
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
  have hStack11 : KyberEncPhase1Stack (ab 0) sretPtr pk rand stack11 :=
    { len := hLen11
      sretPtr_eq := by
        rw [subslice_of_slice_eq hLo11_4 (by omega) (by omega)]; exact hStack4.sret_eq
      mWords_eq := fun p hp => by
        have hBndP : p.1 + 4 ≤ 2464 := by
          simp only [kyberEncMWordOffs, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [subslice_of_slice_eq hLo11_4 (by omega) hBndP]
        exact hStack4.mWords_eq p hp
      ptr29160_eq := by
        rw [subslice_of_slice_eq hLo11_4 (by omega) (by omega)]; exact hStack4.ptr29160_eq
      cst2540_eq := (subslice_of_slice_eq hPre11_6 (by omega) (by omega)).trans hCst6
      m_eq := by
        rw [subslice_of_slice_eq hMidLo11_4 (by omega) (by omega)]; exact hStack4.m_eq
      hPk_copy_eq := by
        rw [subslice_of_slice_eq hMidLo11_4 (by omega) (by omega)]; exact hStack4.hPk_eq
      kBar_eq := by
        rw [subslice_of_slice_eq hMidLo11_4 (by omega) (by omega)]; exact hStack4.kBar_eq
      coins_eq := by
        rw [subslice_of_slice_eq hMidLo11_4 (by omega) (by omega)]; exact hStack4.coins_eq
      tHat3_buf_eq := hT3_11
      aZero_eq := by
        have h1 := subslice_of_slice_eq h12880_21584 (o := 12880) (l := 8192) (by omega) (by omega)
        have h2 := hAZero6
        have h3 := subslice_of_slice_eq hSuf5 (o := 12880) (l := 8192) (by omega) (by omega)
        have h4 := congrArg (List.take 8192) hStack4.aZero_eq
        simp only [List.take_take, Nat.min_eq_left (by omega : 8192 ≤ 10240), List.take_replicate] at h4
        exact h1.trans (h2.trans (h3.trans h4))
      tHat0_eq := by
        have h1 := subslice_of_slice_eq h12880_21584 (o := 21072) (l := 512) (by omega) (by omega)
        exact h1.trans (hT0_6.trans hT0_5)
      tHat1_eq := by
        have h1 := subslice_of_slice_eq hSuf11_10 (o := 21584) (l := 512) (by omega) (by omega)
        have h2 := subslice_of_slice_eq hMidA10 (o := 21584) (l := 512) (by omega) (by omega)
        have h3 := subslice_of_slice_eq hSuf9 (o := 21584) (l := 512) (by omega) (by omega)
        exact h1.trans (h2.trans (h3.trans (hT1_8.trans hT1_7)))
      tHat2_eq := by
        have h1 := subslice_of_slice_eq hSuf11_10 (o := 22096) (l := 512) (by omega) (by omega)
        exact h1.trans (hT2_10.trans hT2_9)
      tHat3_dstZero_eq := by
        have h1 := subslice_of_slice_eq h22608_end (o := 22608) (l := 512) (by omega) (by omega)
        have h2 := congrArg (fun xs => (xs.drop 9728).take 512) hStack4.aZero_eq
        simp only [List.drop_take, List.drop_drop, List.take_take, List.drop_replicate,
          List.take_replicate, show 12880 + 9728 = 22608 by omega,
          show 10240 - 9728 = 512 by omega, Nat.min_self] at h2
        exact h1.trans h2
      tailZero32_eq := by
        rw [subslice_of_slice_eq h22608_end (by omega) (by omega)]; exact hStack4.tailZero_eq
      hPk_eq := by
        rw [subslice_of_slice_eq h22608_end (by omega) (by omega)]; exact hStack4.hPkHi_eq }
  refine Entails.trans (by sep_perm) (hCont stack11 hStack11)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Prologue
