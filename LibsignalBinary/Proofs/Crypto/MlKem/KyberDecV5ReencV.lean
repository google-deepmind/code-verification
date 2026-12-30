/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberDecDecompShards.Meta -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5HashDeser -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2a
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Wave 4C Phase 8 (`b333..b381 → ret`) of `kyber_decapsulate` (ProofLib V5)

Proves the re-encryption `v'`, Compress5/Serialize5 `ct2'`, `H(ct)`, `KDF(kRejPre ‖ H(ct))`,
`KDF(kBar' ‖ H(ct))`, constant-time ciphertext comparison / shared-secret selection, and return
of `neon::kyber_decapsulate` (`GeneratedLean.VDec.MlKemV5KyberDecDecomp.mlkemV5KyberDec_l1`)
under `keptAllocaPlan 34800`:
1. `b333..b338 → b339`: copies `rHat` (`26448..28496` → `14560..16608`), gathers scattered `e2`
   (`1600..2080`, `2096..2112`, `2128..2144` → `33136..33648`), decompresses spilled `m'`
   (`0..128` → `26448..26960`), loads `ctPtr` from `136..144`, and zeroes the dot accumulator.
2. `b339..b346 → b347`: rank-4 NTT dot product `dot = tHat · rHat` (`12480..14528` ×
   `14560..16608` → `28496..29008`).
3. `b347..b375 → b376`: 7-layer NEON InvNTT (`28496..29008`), copying output via `memcpy`
   (`b375`).
4. `b376 → b377`: `v' = InvNTT(tHat · rHat) + e2 + decompress_1(m')` (16-iter loop).
5. `b377..b379 → b380`: Compress5/Serialize5 writing `ct2'` (`160` B) into `26240..26400`.
6. `b380..b381 → ret`: copies `ct' = ct1' ++ ct2'` (`24832..26400` → `30576..32144`), computes
   `H(ct) = SHA3-256(ct)` (`sym 50`), `ssRej = SHAKE-256(kRejPre ‖ H(ct), 32)` (`sym 16`),
   `H(ct)` (`sym 50`), `ssGood = SHAKE-256(kBar' ‖ H(ct), 32)` (`sym 16`), invokes
   `compare_ciphertexts_select_shared_secret_in_constant_time` (`sym 51`, `ccId 4`, `n = 49`)
   writing `if ct == ct' then ssGood else ssRej` (`32` B) to `sretPtr` (from `128..136`),
   reclaims `ptsTo (ab 0) .full _` to `|==> planKeptRes (keptAllocaPlan 34800) ab`, and returns
   `Term.ret []`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencV

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes32 leBytes64 leBytes128 word16OfBytesLE word32OfBytesLE word64OfBytesLE
  word128OfBytesLE)
open AtomSep (Dfrac Entails SepProp emp ptsTo ptsToUninit ptsTo_append)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (sha3_256List shake256List)
open CryptoGames.MLKEM (Poly Poly16 bytesToPoly16 compressAndEncode decodeAndDecompress
  polyAdd polyInvNtt vecDotNtt zeroPoly)
open GeneratedLean.VDec.MlKemV5KyberDecDecomp (mlkemV5KyberDec_l1)
open LibsignalBinary.Generated.Crypto (cst16_off2140Atom cst16_off2150Atom cst16_off2330Atom
  cst8_off130Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (SymVal disjointRange isDfracFull evalMlKemRaw evalMlKemRaw_sound keptAllocaPlan
   evalPromotedOps_append_bind bufReaches_keptAllocaPlan)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
  (poly16ToBytes poly16ToBytes_length bytesToPoly16_poly16ToBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
  (zetaAtom zetaAtom_bytes_len cst16_off2140_word128 cst16_off2150_word128
   cst16_off2330_word128 cst8_off130_word64)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5HashDeser
  (kyberDecMSpillBytes kyberDecKeccak136_1fSingleFullV4Spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
  (PolyBounded16 PolyRepresents)

/-! ## Section 1: Public Interface (Call Specs, Read-Only Bundle, & Entry Arguments) -/

public section

/-- V5 `keccak2<136, 0x06>` (`SHA3-256`) single-buffer specification (`sym 50`, `ccId 1`)
    overwriting initialized 32-byte output slices `old0`, `old1`. -/
@[expose] def kyberDecKeccak136_06SingleFullV4Spec (ccId : CallConvId)
    (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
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

/-- V5 `V4CallSpec` for `compare_ciphertexts_select_shared_secret_in_constant_time`
    (`sym 51`, `ccId 4`, `[x0..x6] → []`), matching
    `ConstantTimeOps.compareCiphertextsSelectSharedSecretSpec`. -/
@[expose] def kyberDecCtSelectV4Spec (ccId : CallConvId) (n : Nat)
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

/-- External callee assumptions needed by Phase 8 (`b333..b381 → ret`):
    `sym 2` = `memcpy` (`ccId 1`), `sym 50` = `keccak2<136, 0x06>` (`ccId 1`),
    `sym 16` = `keccak2<136, 0x1f>` (`ccId 3`, 32-byte KDF), and
    `sym 51` = `compare_ciphertexts_select_shared_secret_in_constant_time` (`ccId 4`, `n = 49`). -/
structure KyberDecReencVCallsOk (envCtx : Arm64EnvCtx) (dqCt : Dfrac) : Prop where
  memcpy_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  keccak136_06_ok : ∀ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 50 1 (kyberDecKeccak136_06SingleFullV4Spec 1 .full dqCt p msg old0 old1)
  keccak136_1f_32_ok : ∀ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 16 3 (kyberDecKeccak136_1fSingleFullV4Spec 3 32 .full .full p msg old0 old1)
  ctSelect_ok : ∀ lhsCt rhsCt lhsSs rhsSs : List (BitVec 8),
    envCtx.calls 51 4 (kyberDecCtSelectV4Spec 4 49 dqCt .full .full .full lhsCt rhsCt lhsSs rhsSs)

/-- Read-only constant memory required during Phase 8 (`b333..b381`):
    `zetaAtom` (`256` B, referenced at `+134`/`+248`/`+124` via `sym 8`/`10`/`12`),
    `cst16_off2330Atom` (`16` B, `sym 48`, `decompress_1` shift mask), and
    `cst8_off130Atom` (`8` B, `sym 49`, `serialize_5` shuffle constant). -/
@[expose] def kyberDecReencVRoSep (envCtx : Arm64EnvCtx) (zetasPtr : BitVec 64)
    (dqZ dq48 dq49 : Dfrac) : SepProp :=
  ptsTo zetasPtr dqZ zetaAtom.bytes ∗
  ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗
  ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes

/-- Exact 2 entry arguments `[x19, x29]` entering block `333`. -/
@[expose] def kyberDecB333Args (ab0 : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 12480#64),
    .int .w64 (ab0 + 34864#64) ]

/-- O(1) validity of `keptAllocaPlan 34800` for `mlkemV5KyberDec_l1`. -/
theorem kyberDecV5_reencV_keptPlan_valid :
    checkMem2Reg mlkemV5KyberDec_l1 (keptAllocaPlan 34800) = true := by
  have hA : mlkemV5KyberDec_l1.allocas = [{ size := 34800, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

end

/-! ## Section 2: Slice Helpers & Region-Preserving Symbolic Buffer Engine (`DecBuf`) -/

private theorem sep_pure_intro {φ : Prop} {P Q : SepProp} (hφ : φ) (hPQ : P ⊢ Q) :
    P ⊢ (⌜φ⌝ ∗ Q) := by
  refine Entails.trans (Q := emp ∗ P) (by sep_perm) ?_
  refine AtomSep.sepConj_mono ?_ hPQ
  exact AtomSep.pure_intro hφ

private def decBlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList mlkemV5KyberDec_l1.blocks

private def decBlk (b : BlockId) : V4Block :=
  (decBlkTree.get? b).getD { params := [], ops := [], term := .unreachable }

private theorem decBlocks_length : mlkemV5KyberDec_l1.blocks.length = 387 := by decide

private theorem decBlk_lookup {b : BlockId} (h : b < 387) :
    mlkemV5KyberDec_l1.blocks[b]? = some (decBlk b) := by
  have hLt : b < mlkemV5KyberDec_l1.blocks.length := by rw [decBlocks_length]; exact h
  simp only [decBlk, decBlkTree, MlKemV5SymEngine.get?_idxTreeOfList,
    List.getElem?_eq_getElem hLt, Option.getD_some]

private def updateSlice (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    List (BitVec 8) :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

private theorem updateSlice_eq_updateBytes (bs : List (BitVec 8)) (off : Nat)
    (patch : List (BitVec 8)) :
    updateBytes bs off patch = updateSlice bs off patch := rfl

private theorem updateSlice_length {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    (updateSlice bs off patch).length = bs.length := by
  simp only [updateSlice, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateSlice_slice_eq {bs patch : List (BitVec 8)} {off n : Nat}
    (hn : patch.length = n) (h : off + n ≤ bs.length) :
    ((updateSlice bs off patch).drop off).take n = patch := by
  simp only [updateSlice, List.append_assoc, List.drop_append]
  have h1 : (bs.take off).length = off := by simp [List.length_take]; omega
  rw [h1, Nat.sub_self, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_zero]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem updateSlice_getElem?_outside {bs patch : List (BitVec 8)} {off i : Nat}
    (h : off + patch.length ≤ bs.length) (hout : i < off ∨ off + patch.length ≤ i) :
    (updateSlice bs off patch)[i]? = bs[i]? := by
  simp only [updateSlice, List.append_assoc]
  have ht : (bs.take off).length = off := by simp [List.length_take]; omega
  rcases hout with hlt | hge
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by omega), ht]
    rw [List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

private theorem updateSlice_getElem?_inside {bs patch : List (BitVec 8)} {off i : Nat}
    (h : off + patch.length ≤ bs.length) (hin : off ≤ i ∧ i < off + patch.length) :
    (updateSlice bs off patch)[i]? = patch[i - off]? := by
  simp only [updateSlice, List.append_assoc]
  have ht : (bs.take off).length = off := by simp [List.length_take]; omega
  rw [List.getElem?_append_right (by omega), ht, List.getElem?_append_left (by omega)]

private theorem slice_eq_of_getElem? {bs1 bs2 : List (BitVec 8)} {off len : Nat}
    (h : ∀ j < len, bs1[off + j]? = bs2[off + j]?) :
    (bs1.drop off).take len = (bs2.drop off).take len := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < len
  · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
        List.getElem?_drop, List.getElem?_drop]
    exact h j hj
  · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
        List.getElem?_eq_none (by simp [List.length_take]; omega)]

private theorem updateSlice_slice_disjoint {bs patch : List (BitVec 8)} {off q n : Nat}
    (h : off + patch.length ≤ bs.length) (hdisj : q + n ≤ off ∨ off + patch.length ≤ q) :
    ((updateSlice bs off patch).drop q).take n = (bs.drop q).take n := by
  apply slice_eq_of_getElem?
  intro j hj
  exact updateSlice_getElem?_outside h (by omega)

private theorem ptsTo_split_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (h : off + len ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      ptsTo base dq (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)) := by
  have hDecomp : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    conv_lhs => rw [← List.take_append_drop off bs]
    congr 1
    conv_lhs => rw [← List.take_append_drop len (bs.drop off)]
    rw [List.drop_drop]
  have hL1 : (bs.take off).length = off := by simp [List.length_take]; omega
  have hL2 : ((bs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  conv_lhs => rw [hDecomp]
  rw [ptsTo_append (by simp [List.length_take, List.length_drop]; omega),
      ptsTo_append (by simp [List.length_take, List.length_drop]; omega), hL1, hL2]
  have hAddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
      base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [hAddr]

private theorem ptsTo_merge_updateSlice (base : BitVec 64) (bs patch : List (BitVec 8))
    (off : Nat) (h : off + patch.length ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
     ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full (bs.drop (off + patch.length))) =
    ptsTo base .full (updateSlice bs off patch) := by
  have hL1 : (bs.take off).length = off := by simp [List.length_take]; omega
  have hAddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 patch.length =
      base + BitVec.ofNat 64 (off + patch.length) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  simp only [updateSlice, List.append_assoc]
  rw [ptsTo_append (by simp [List.length_append, List.length_take, List.length_drop]; omega),
      ptsTo_append (by simp [List.length_drop]; omega), hL1, hAddr]

/-! ### Region-Preserving Symbolic Buffer Engine (`DecBuf`) -/

private def memWBEq : MemW → MemW → Bool
  | .w8, .w8 => true
  | .w16, .w16 => true
  | .w32, .w32 => true
  | .w64, .w64 => true
  | .w128, .w128 => true
  | _, _ => false

private theorem memWBEq_iff {w1 w2 : MemW} : memWBEq w1 w2 = true ↔ w1 = w2 := by
  cases w1 <;> cases w2 <;> decide

private def symValHasMemW : MemW → SymVal → Bool
  | .w8, .val (.int .w8 _) => true
  | .w16, .val (.int .w16 _) => true
  | .w32, .val (.int .w32 _) => true
  | .w64, .val (.int .w64 _) => true
  | .w64, .ptr _ _ => true
  | .w64, .ptrPage _ _ => true
  | .w64, .ptrPageOff _ _ => true
  | .w128, .val (.v128 _) => true
  | _, _ => false

private theorem symValHasMemW_ty {bases : Nat → BitVec 64} {w : MemW} {sv : SymVal}
    (h : symValHasMemW w sv = true) : (sv.eval bases).ty = w.toTy := by
  cases w <;> cases sv with
  | val v => cases v with
    | int iw _ => cases iw <;> simp [symValHasMemW, SymVal.eval, Val.ty, MemW.toTy] at h ⊢
    | v128 _ => simp [symValHasMemW, SymVal.eval, Val.ty, MemW.toTy] at h ⊢
    | bool _ => simp [symValHasMemW] at h
  | ptr i o => cases o <;> simp [symValHasMemW, SymVal.eval, Val.ty, MemW.toTy] at h ⊢
  | ptrPage i o => simp [symValHasMemW, SymVal.eval, Val.ty, MemW.toTy] at h ⊢
  | ptrPageOff i o => simp [symValHasMemW, SymVal.eval, Val.ty, MemW.toTy] at h ⊢

private def isCleanRange (dirty : List (Nat × Nat)) (off len : Nat) : Bool :=
  dirty.all fun (lo, dlen) => disjointRange off len lo dlen

private def lookupCache (cache : List (Nat × MemW × SymVal)) (off : Nat) (w : MemW) :
    Option SymVal :=
  match cache with
  | [] => none
  | (o, w', sv) :: rest =>
      if Nat.beq o off && memWBEq w' w then some sv else lookupCache rest off w

private def lookupChunkRanges (ranges : List (Nat × Nat × (Nat → BitVec 128))) (off : Nat) :
    Option (BitVec 128) :=
  match ranges with
  | [] => none
  | (lo, hi, f) :: rest =>
      if Nat.ble lo off && Nat.ble (off + 16) hi && Nat.beq ((off - lo) % 16) 0 then
        some (f ((off - lo) / 16))
      else lookupChunkRanges rest off

private structure DecBuf where
  base : BitVec 64
  len : Nat
  dq : Dfrac := .full
  writable : Bool := true
  initBs : List (BitVec 8)
  constBytes : Option (List (BitVec 8)) := none
  initReads : List (Nat × MemW × SymVal) := []
  chunkRanges : List (Nat × Nat × (Nat → BitVec 128)) := []
  cache : List (Nat × MemW × SymVal) := []
  dirty : List (Nat × Nat) := []

private def decBases (dbufs : List DecBuf) (i : Nat) : BitVec 64 :=
  match dbufs[i]? with | some db => db.base | none => 0#64

private theorem decBases_agree (dbufs : List DecBuf) :
    ∀ i db, dbufs[i]? = some db → db.base = decBases dbufs i := fun i db h => by
  simp [decBases, h]

private def DecBuf.Matches (db : DecBuf) (bases : Nat → BitVec 64) (cell : BufCell) : Prop :=
  ∃ bs : List (BitVec 8),
    cell = .init db.base db.dq bs ∧
    (db.writable = true → db.dq = .full) ∧
    bs.length = db.len ∧ db.len ≤ 2 ^ 64 ∧
    db.initBs.length = db.len ∧
    (∀ cb, db.constBytes = some cb → bs = cb) ∧
    (∀ idx < db.len, isCleanRange db.dirty idx 1 = true → bs[idx]? = db.initBs[idx]?) ∧
    (∀ o w sv, (o, w, sv) ∈ db.initReads →
      o + w.bytes ≤ db.len ∧ symValHasMemW w sv = true ∧
      (db.initBs.drop o).take w.bytes = Val.encodeLE w (sv.eval bases)) ∧
    (∀ lo hi f, (lo, hi, f) ∈ db.chunkRanges →
      hi ≤ db.len ∧ ∀ off, lo ≤ off → off + 16 ≤ hi → (off - lo) % 16 = 0 →
        (db.initBs.drop off).take 16 = Val.encodeLE .w128 (.v128 (f ((off - lo) / 16)))) ∧
    (∀ o w sv, (o, w, sv) ∈ db.cache →
      o + w.bytes ≤ db.len ∧ symValHasMemW w sv = true ∧
      (bs.drop o).take w.bytes = Val.encodeLE w (sv.eval bases))

private def DecBufsMatch (bases : Nat → BitVec 64) (dbufs : List DecBuf) (m : BufMem) : Prop :=
  m.length = dbufs.length ∧
  ∀ (i : Nat) (db : DecBuf), dbufs[i]? = some db → ∃ c, m[i]? = some c ∧ DecBuf.Matches db bases c

private theorem decBufsMatch_nil {bases : Nat → BitVec 64} : DecBufsMatch bases [] [] :=
  ⟨rfl, fun _ _ h => nomatch h⟩

private theorem decBufsMatch_cons {bases : Nat → BitVec 64} {db : DecBuf} {dbufs : List DecBuf}
    {c : BufCell} {m : BufMem} (hH : db.Matches bases c) (hT : DecBufsMatch bases dbufs m) :
    DecBufsMatch bases (db :: dbufs) (c :: m) := by
  refine ⟨by simp [hT.1], fun i d h => ?_⟩
  cases i with
  | zero => simp at h; subst h; exact ⟨c, rfl, hH⟩
  | succ i' => simpa using hT.2 i' d h

private theorem decBufsMatch_cons_elim {bases : Nat → BitVec 64} {db : DecBuf}
    {dbufs : List DecBuf} {m : BufMem} (h : DecBufsMatch bases (db :: dbufs) m) :
    ∃ c rest, m = c :: rest ∧ db.Matches bases c ∧ DecBufsMatch bases dbufs rest := by
  cases m with
  | nil => simp [DecBufsMatch] at h
  | cons c rest =>
      refine ⟨c, rest, rfl, ?_, ?_⟩
      · obtain ⟨c', hc', hm⟩ := h.2 0 db rfl; simp at hc'; subst hc'; exact hm
      · refine ⟨by simpa using h.1, fun i d hi => ?_⟩
        simpa using h.2 (i + 1) d hi

private theorem decBufsMatch_nil_elim {bases : Nat → BitVec 64} {m : BufMem}
    (h : DecBufsMatch bases [] m) : m = [] := by
  cases m with
  | nil => rfl
  | cons _ _ => simp [DecBufsMatch] at h

private theorem isCleanRange_point {dirty : List (Nat × Nat)} {off len j : Nat}
    (hClean : isCleanRange dirty off len = true) (hj : j < len) :
    isCleanRange dirty (off + j) 1 = true := by
  simp only [isCleanRange, List.all_eq_true] at hClean ⊢
  intro d hd
  have h := hClean d hd
  rcases d with ⟨lo, dlen⟩
  simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at h ⊢
  omega

private theorem decBuf_clean_slice {bases : Nat → BitVec 64} {db : DecBuf} {bs : List (BitVec 8)}
    (hM : db.Matches bases (.init db.base db.dq bs)) {off len : Nat}
    (hRange : off + len ≤ db.len) (hClean : isCleanRange db.dirty off len = true) :
    (bs.drop off).take len = (db.initBs.drop off).take len := by
  obtain ⟨bs', hEq, _, _, _, _, _, hCl, _, _, _⟩ := hM
  cases hEq
  apply slice_eq_of_getElem?
  intro j hj
  exact hCl (off + j) (by omega) (isCleanRange_point hClean hj)

private theorem lookupCache_mem {cache : List (Nat × MemW × SymVal)} {off : Nat} {w : MemW}
    {sv : SymVal} (h : lookupCache cache off w = some sv) : (off, w, sv) ∈ cache := by
  induction cache with
  | nil => simp [lookupCache] at h
  | cons e rest ih =>
      rcases e with ⟨o, w', sv'⟩
      simp only [lookupCache] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Nat.beq_eq, memWBEq_iff] at hc
        obtain ⟨rfl, rfl⟩ := hc
        cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem lookupChunkRanges_spec {ranges : List (Nat × Nat × (Nat → BitVec 128))}
    {off : Nat} {v : BitVec 128} (h : lookupChunkRanges ranges off = some v) :
    ∃ lo hi f, (lo, hi, f) ∈ ranges ∧ lo ≤ off ∧ off + 16 ≤ hi ∧
      (off - lo) % 16 = 0 ∧ v = f ((off - lo) / 16) := by
  induction ranges with
  | nil => simp [lookupChunkRanges] at h
  | cons e rest ih =>
      rcases e with ⟨lo, hi, f⟩
      simp only [lookupChunkRanges] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
        cases h
        exact ⟨lo, hi, f, List.mem_cons_self, hc.1.1, hc.1.2, hc.2, rfl⟩
      · obtain ⟨lo', hi', f', hMem, h1, h2, h3, h4⟩ := ih h
        exact ⟨lo', hi', f', List.mem_cons_of_mem _ hMem, h1, h2, h3, h4⟩

private def decBufLoad (db : DecBuf) (w : MemW) (off : Nat) : Option SymVal :=
  match db with
  | ⟨_, len, _, _, _, constBytes, initReads, chunkRanges, cache, dirty⟩ =>
      if Nat.ble (off + w.bytes) len then
        match lookupCache cache off w with
        | some sv => some sv
        | none =>
            if isCleanRange dirty off w.bytes then
              match constBytes with
              | some cb => some (.val (Val.decodeLE w ((cb.drop off).take w.bytes)))
              | none =>
                  match lookupCache initReads off w with
                  | some sv => some sv
                  | none =>
                      match w with
                      | .w128 => (lookupChunkRanges chunkRanges off).map fun v => .val (.v128 v)
                      | _ => none
            else none
      else none

private def decBufStore (db : DecBuf) (w : MemW) (off : Nat) (sv : SymVal) : Option DecBuf :=
  match db with
  | ⟨base, len, dq, writable, initBs, _, initReads, chunkRanges, cache, dirty⟩ =>
      if writable && Nat.ble (off + w.bytes) len then
        let cFilt := cache.filter fun (o, w', _) => disjointRange o w'.bytes off w.bytes
        let cache' := if symValHasMemW w sv then (off, w, sv) :: cFilt else cFilt
        let dirty' :=
          if dirty.any (fun (lo, dlen) => Nat.ble lo off && Nat.ble (off + w.bytes) (lo + dlen))
          then dirty
          else (off, w.bytes) :: dirty
        some ⟨base, len, dq, writable, initBs, none, initReads, chunkRanges, cache', dirty'⟩
      else none

private theorem decBufLoad_sound {bases : Nat → BitVec 64} {db : DecBuf} {c : BufCell}
    {w : MemW} {off : Nat} {sv : SymVal}
    (hMatch : db.Matches bases c) (hLoad : decBufLoad db w off = some sv) :
    c.read (db.base + BitVec.ofNat 64 off) w = some (sv.eval bases) := by
  rcases db with ⟨base, len, dq, writable, initBs, constBytes, initReads, chunkRanges, cache, dirty⟩
  dsimp only [DecBuf.Matches] at hMatch
  dsimp only at ⊢
  obtain ⟨bs, rfl, _, hLen, hBnd, hInitLen, hConst, hClean, hInitR, hChunkR, hCache⟩ := hMatch
  simp only [decBufLoad] at hLoad
  split at hLoad
  · rename_i hRangeB
    have hRange : off + w.bytes ≤ bs.length := by rw [hLen]; exact Nat.ble_eq.mp hRangeB
    rw [BufCell.read_init_at base dq bs off w (by rw [hLen]; exact hBnd) hRange]
    cases hC : lookupCache cache off w with
    | some sv' =>
        simp only [hC] at hLoad; cases hLoad
        obtain ⟨_, hTy, hSl⟩ := hCache off w sv (lookupCache_mem hC)
        rw [hSl, Val.decodeLE_encodeLE w (symValHasMemW_ty hTy)]
    | none =>
        simp only [hC] at hLoad
        split at hLoad
        · rename_i hCl
          have hSliceEq : (bs.drop off).take w.bytes = (initBs.drop off).take w.bytes := by
            apply slice_eq_of_getElem?
            intro j hj
            exact hClean (off + j) (by omega) (isCleanRange_point hCl hj)
          cases hCB : constBytes with
          | some cb =>
              simp only [hCB] at hLoad; cases hLoad
              have hEq : bs = cb := hConst cb hCB
              subst hEq; rfl
          | none =>
              simp only [hCB] at hLoad
              cases hIR : lookupCache initReads off w with
              | some sv' =>
                  simp only [hIR] at hLoad; cases hLoad
                  obtain ⟨_, hTy, hSl⟩ := hInitR off w sv (lookupCache_mem hIR)
                  rw [hSliceEq, hSl, Val.decodeLE_encodeLE w (symValHasMemW_ty hTy)]
              | none =>
                  simp only [hIR] at hLoad
                  cases w with
                  | w128 =>
                      cases hCR : lookupChunkRanges chunkRanges off with
                      | none => simp [hCR] at hLoad
                      | some v128 =>
                          simp [hCR] at hLoad; subst hLoad
                          obtain ⟨lo, hi, f, hMem, h1, h2, h3, h4⟩ := lookupChunkRanges_spec hCR
                          obtain ⟨_, hF⟩ := hChunkR lo hi f hMem
                          have hSl := hF off h1 h2 h3
                          rw [← h4] at hSl
                          rw [hSliceEq, hSl]
                          have hDec := Val.decodeLE_encodeLE .w128 (v := .v128 v128) rfl
                          simpa [SymVal.eval] using congrArg some hDec
                  | w8 | w16 | w32 | w64 => simp at hLoad
        · simp at hLoad
  · simp at hLoad

private theorem decBufStore_sound {bases : Nat → BitVec 64} {db db' : DecBuf} {c : BufCell}
    {w : MemW} {off : Nat} {sv : SymVal}
    (hMatch : db.Matches bases c) (hStore : decBufStore db w off sv = some db') :
    ∃ c', c.write (db.base + BitVec.ofNat 64 off) w (sv.eval bases) = some [c'] ∧
      db'.Matches bases c' ∧ db'.base = db.base := by
  rcases db with ⟨base, len, dq, writable, initBs, constBytes, initReads, chunkRanges, cache, dirty⟩
  dsimp only [DecBuf.Matches] at hMatch
  dsimp only at ⊢
  obtain ⟨bs, rfl, hWr, hLen, hBnd, hInitLen, hConst, hClean, hInitR, hChunkR, hCache⟩ := hMatch
  simp only [decBufStore] at hStore
  split at hStore
  · rename_i hCond
    simp only [Bool.and_eq_true, Nat.ble_eq] at hCond
    obtain ⟨hWrT, hRange⟩ := hCond
    have hDq : dq = .full := hWr hWrT
    cases hStore
    have hRangeBs : off + w.bytes ≤ bs.length := by omega
    have hW := BufCell.write_init_at base bs off w (sv.eval bases) (by omega) hRangeBs
    rw [updateSlice_eq_updateBytes] at hW
    rw [hDq]
    refine ⟨.init base .full (updateSlice bs off (Val.encodeLE w (sv.eval bases))), hW, ?_, rfl⟩
    have hEncLen : (Val.encodeLE w (sv.eval bases)).length = w.bytes := Val.encodeLE_length w _
    refine ⟨updateSlice bs off (Val.encodeLE w (sv.eval bases)), rfl, (fun _ => rfl), ?_, hBnd, hInitLen,
      (fun _ h => nomatch h), ?_, hInitR, hChunkR, ?_⟩
    · rw [updateSlice_length (by omega)]; exact hLen
    · intro idx hIdx hCl'
      have hClDirty : isCleanRange dirty idx 1 = true ∧
          disjointRange idx 1 off w.bytes = true := by
        by_cases hAny : dirty.any (fun (lo, dlen) => Nat.ble lo off && Nat.ble (off + w.bytes) (lo + dlen)) = true
        · simp only [hAny, ↓reduceIte] at hCl'
          refine ⟨hCl', ?_⟩
          simp only [List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at hAny
          obtain ⟨⟨lo, dlen⟩, hdMem, hd1, hd2⟩ := hAny
          simp only [isCleanRange, List.all_eq_true] at hCl'
          have hdDisj := hCl' (lo, dlen) hdMem
          simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hdDisj ⊢
          omega
        · simp only [hAny, Bool.false_eq_true, ↓reduceIte, isCleanRange, List.all_cons,
            Bool.and_eq_true] at hCl'
          exact ⟨hCl'.2, hCl'.1⟩
      have hOut : idx < off ∨ off + (Val.encodeLE w (sv.eval bases)).length ≤ idx := by
        have hD := hClDirty.2
        simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hD
        omega
      rw [updateSlice_getElem?_outside (by omega) hOut]
      exact hClean idx hIdx hClDirty.1
    · intro o w' sv' hMem
      by_cases hHas : symValHasMemW w sv = true
      · simp only [hHas, ↓reduceIte, List.mem_cons] at hMem
        rcases hMem with hHead | hTail
        · cases hHead
          exact ⟨hRange, hHas, updateSlice_slice_eq hEncLen hRangeBs⟩
        · simp only [List.mem_filter] at hTail
          obtain ⟨hOld, hDisj⟩ := hTail
          obtain ⟨hR, hT, hSl⟩ := hCache o w' sv' hOld
          simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj
          refine ⟨hR, hT, ?_⟩
          rw [updateSlice_slice_disjoint (by omega) (by omega)]
          exact hSl
      · simp only [hHas, Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hMem
        obtain ⟨hOld, hDisj⟩ := hMem
        obtain ⟨hR, hT, hSl⟩ := hCache o w' sv' hOld
        simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj
        refine ⟨hR, hT, ?_⟩
        rw [updateSlice_slice_disjoint (by omega) (by omega)]
        exact hSl
  · simp at hStore

private def decEnvGet (senv : List SymVal) (v : VarId) : SymVal :=
  senv.getD v (.val (.int .w64 0#64))

private def decExtractVals : List SymVal → Option (List Val)
  | [] => some []
  | .val v :: rest => (decExtractVals rest).map (v :: ·)
  | _ :: _ => none

private def decAddPtrInt (sv : SymVal) (delta : Int) : Option SymVal :=
  match sv, delta with
  | .ptr i off, .ofNat k => some (.ptr i (off + k))
  | .ptr i off, .negSucc k =>
      if Nat.ble (k + 1) off then some (.ptr i (off - (k + 1))) else none
  | .val (.int .w64 a), .ofNat 0 => some (.val (.int .w64 a))
  | _, _ => none

private def decAddPtrU64 (i off : Nat) (k : BitVec 64) : SymVal :=
  if Nat.ble 0x8000000000000000 k.toNat then
    let neg := 0x10000000000000000 - k.toNat
    if Nat.ble neg off then .ptr i (off - neg) else .ptr i (off + k.toNat)
  else .ptr i (off + k.toNat)

private def stepDecPure
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (p : CorePureOp) (sargs : List SymVal) : Option SymVal :=
  let evalVals := (decExtractVals sargs).map fun vals =>
    .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals)
  match p with
  | .symAddr s addend => (symMap s).bind (fun sv => decAddPtrInt sv addend)
  | .allocaAddr slot off => (allocaMap slot).bind (fun sv => decAddPtrInt sv off)
  | .tlsBase => none
  | .bin .add .w64 => match sargs with
      | [.ptr i off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr i off] =>
          some (decAddPtrU64 i off k)
      | [.ptrPage i o1, .ptrPageOff j o2] | [.ptrPageOff j o2, .ptrPage i o1] =>
          if Nat.beq i j && Nat.beq o1 o2 then some (.ptr i o1) else none
      | _ => evalVals
  | .bin .and .w64 => match sargs with
      | [.ptr i off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr i off] =>
          if k == 18446744073709547520#64 then some (.ptrPage i off)
          else if k == 4095#64 then some (.ptrPageOff i off)
          else none
      | _ => evalVals
  | .bin .or .w64 => match sargs with
      | [.val (.int .w64 0#64), sv] | [sv, .val (.int .w64 0#64)] =>
          if symValHasMemW .w64 sv then some sv else evalVals
      | _ => evalVals
  | .bin .sub .w64 => match sargs with
      | [.ptr i off, .val (.int .w64 k)] =>
          if Nat.ble k.toNat off then some (.ptr i (off - k.toNat)) else none
      | [.ptr i o1, .ptr j o2] =>
          if Nat.beq i j then some (.val (.int .w64 (BitVec.ofNat 64 o1 - BitVec.ofNat 64 o2)))
          else none
      | _ => evalVals
  | .cmp .eq .w64 => match sargs with
      | [.ptr i o1, .ptr j o2] =>
          if Nat.beq i j then some (.val (.bool (BitVec.ofNat 64 o1 == BitVec.ofNat 64 o2)))
          else none
      | _ => evalVals
  | .cmp .ne .w64 => match sargs with
      | [.ptr i o1, .ptr j o2] =>
          if Nat.beq i j then some (.val (.bool (BitVec.ofNat 64 o1 != BitVec.ofNat 64 o2)))
          else none
      | _ => evalVals
  | _ => evalVals

private def evalDecRaw (id : RawId) (argVars : List VarId) (vals : List Val) : Option (List Val) :=
  if id == 0x0343 then
    match argVars, vals with
    | [v1, v2], [.v128 vn, .v128 _] => if v1 == v2 then some [.v128 vn] else evalMlKemRaw id vals
    | _, _ => evalMlKemRaw id vals
  else evalMlKemRaw id vals

private theorem evalDecRaw_eq_evalMlKemRaw {id : RawId} {argVars : List VarId} {senv : List SymVal}
    {vals outs : List Val}
    (hEx : decExtractVals (argVars.map (decEnvGet senv)) = some vals)
    (hRaw : evalDecRaw id argVars vals = some outs) :
    evalMlKemRaw id vals = some outs := by
  unfold evalDecRaw at hRaw
  split at hRaw
  · rename_i hId
    have hId' : id = 0x0343 := by simpa using hId
    subst hId'
    cases argVars with
    | nil => exact hRaw
    | cons v1 r1 =>
      cases r1 with
      | nil => exact hRaw
      | cons v2 r2 =>
        cases r2 with
        | cons _ _ => exact hRaw
        | nil =>
          cases vals with
          | nil => exact hRaw
          | cons a1 t1 =>
            cases a1 with
            | v128 vn =>
              cases t1 with
              | nil => exact hRaw
              | cons a2 t2 =>
                cases a2 with
                | v128 vm =>
                  cases t2 with
                  | cons _ _ => exact hRaw
                  | nil =>
                    dsimp only at hRaw
                    split at hRaw
                    · rename_i hEqV
                      have hV : v1 = v2 := by simpa using hEqV
                      subst hV
                      simp only [List.map_cons, List.map_nil] at hEx
                      cases h1 : decEnvGet senv v1 with
                      | val x =>
                          rw [h1] at hEx
                          simp only [decExtractVals, Option.map_some, Option.some.injEq,
                            List.cons.injEq, and_true] at hEx
                          have hEqVm : vn = vm := by
                            have h12 := hEx.1.symm.trans hEx.2
                            cases h12; rfl
                          subst hEqVm
                          cases hRaw
                          simp only [evalMlKemRaw, BitVec.or_self]
                      | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ =>
                          rw [h1] at hEx; simp [decExtractVals] at hEx
                    · exact hRaw
                | int _ _ | bool _ => exact hRaw
            | int _ _ | bool _ => exact hRaw
  · exact hRaw

private def stepDecOp
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (dbufs : List DecBuf) :
    Option (List SymVal × List DecBuf) :=
  match op with
  | .pure p argVars =>
      (stepDecPure symMap allocaMap p (argVars.map (decEnvGet senv))).map fun sv =>
        (sv :: senv, dbufs)
  | .assert condVar =>
      match decEnvGet senv condVar with | .val (.bool true) => some (senv, dbufs) | _ => none
  | .isaRaw id argVars =>
      (decExtractVals (argVars.map (decEnvGet senv))).bind fun vals =>
        (evalDecRaw id argVars vals).map fun outs => (outs.reverse.map .val ++ senv, dbufs)
  | .load w addrVar =>
      match decEnvGet senv addrVar with
      | .ptr i off =>
          (dbufs[i]?).bind fun db => (decBufLoad db w off).map fun sv => (sv :: senv, dbufs)
      | _ => none
  | .store w addrVar valVar =>
      match decEnvGet senv addrVar with
      | .ptr i off =>
          (dbufs[i]?).bind fun db =>
            (decBufStore db w off (decEnvGet senv valVar)).map fun db' =>
              (senv, dbufs.set i db')
      | _ => none
  | _ => none

private def strictDecList {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => strictDecList xs fun xs' => k (x :: xs')

private def strictDecBuf {β : Type} (db : DecBuf) (k : DecBuf → β) : β :=
  match db with
  | ⟨base, len, dq, wr, ib, cb, ir, cr, ca, di⟩ =>
      strictDecList ca fun ca' => strictDecList di fun di' =>
        k ⟨base, len, dq, wr, ib, cb, ir, cr, ca', di'⟩

private def strictDecBufs {β : Type} : List DecBuf → (List DecBuf → β) → β
  | [], k => k []
  | db :: rest, k => strictDecBuf db fun db' => strictDecBufs rest fun rest' => k (db' :: rest')

private def strictDecHead {β : Type} (senv : List SymVal) (k : List SymVal → β) : β :=
  match senv with
  | [] => k []
  | .val v :: r => k (.val v :: r)
  | .ptr i o :: r => k (.ptr i o :: r)
  | .ptrPage i o :: r => k (.ptrPage i o :: r)
  | .ptrPageOff i o :: r => k (.ptrPageOff i o :: r)

private def stepDecOpsFast
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List DecBuf → Option (List SymVal × List DecBuf)
  | [], senv, dbufs => some (senv, dbufs)
  | op :: rest, senv, dbufs =>
      match stepDecOp symMap allocaMap op senv dbufs with
      | none => none
      | some (senv', dbufs') =>
          match op with
          | .store _ _ _ => strictDecBufs dbufs' fun dbufs'' =>
              stepDecOpsFast symMap allocaMap rest senv' dbufs''
          | _ => strictDecHead senv' fun senv'' =>
              stepDecOpsFast symMap allocaMap rest senv'' dbufs'

private theorem strictDecList_eq {α β : Type} (xs : List α) (k : List α → β) :
    strictDecList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [strictDecList, ih]

private theorem strictDecBuf_eq {β : Type} (db : DecBuf) (k : DecBuf → β) :
    strictDecBuf db k = k db := by
  cases db; simp [strictDecBuf, strictDecList_eq]

private theorem strictDecBufs_eq {β : Type} (dbufs : List DecBuf) (k : List DecBuf → β) :
    strictDecBufs dbufs k = k dbufs := by
  induction dbufs generalizing k with
  | nil => rfl
  | cons db rest ih => simp [strictDecBufs, strictDecBuf_eq, ih]

private theorem strictDecHead_eq {β : Type} (senv : List SymVal) (k : List SymVal → β) :
    strictDecHead senv k = k senv := by
  cases senv with
  | nil => rfl
  | cons sv _ => cases sv <;> rfl

private theorem stepDecOpsFast_cons
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (rest : List Op) (senv : List SymVal) (dbufs : List DecBuf) :
    stepDecOpsFast symMap allocaMap (op :: rest) senv dbufs =
      (stepDecOp symMap allocaMap op senv dbufs).bind fun (senv', dbufs') =>
        stepDecOpsFast symMap allocaMap rest senv' dbufs' := by
  simp only [stepDecOpsFast]
  cases h : stepDecOp symMap allocaMap op senv dbufs with
  | none => rfl
  | some p =>
      cases op <;> simp [strictDecBufs_eq, strictDecHead_eq]

private theorem stepDecOpsFast_append
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops1 ops2 : List Op) (senv : List SymVal) (dbufs : List DecBuf) :
    stepDecOpsFast symMap allocaMap (ops1 ++ ops2) senv dbufs =
      (stepDecOpsFast symMap allocaMap ops1 senv dbufs).bind fun (e1, b1) =>
        stepDecOpsFast symMap allocaMap ops2 e1 b1 := by
  induction ops1 generalizing senv dbufs with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, stepDecOpsFast_cons]
      cases stepDecOp symMap allocaMap op senv dbufs with
      | none => rfl
      | some p => exact ih p.1 p.2

private theorem decEnvGet_eval (bases : Nat → BitVec 64) (senv : List SymVal) (v : VarId) :
    (decEnvGet senv v).eval bases = envGet (senv.map (SymVal.eval bases)) v := by
  simp only [decEnvGet, envGet, List.getD, List.getElem?_map]
  cases senv[v]? <;> rfl

private theorem decExtractVals_sound (bases : Nat → BitVec 64) (sargs : List SymVal)
    (vals : List Val) (h : decExtractVals sargs = some vals) :
    sargs.map (SymVal.eval bases) = vals := by
  induction sargs generalizing vals with
  | nil => simp [decExtractVals] at h; subst h; rfl
  | cons sv rest ih =>
      cases sv with
      | val v =>
          simp only [decExtractVals, Option.map_eq_some_iff] at h
          obtain ⟨vs, hRest, rfl⟩ := h
          simp [SymVal.eval, ih vs hRest]
      | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => simp [decExtractVals] at h

private theorem symVal_eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off with
  | zero => simp [SymVal.eval]
  | succ _ => rfl

private theorem decAddPtrInt_sound {bases : Nat → BitVec 64} {sv sv' : SymVal} {delta : Int}
    (h : decAddPtrInt sv delta = some sv') :
    ∃ a : BitVec 64, sv.eval bases = .int .w64 a ∧
      sv'.eval bases = .int .w64 (a + BitVec.ofInt 64 delta) := by
  cases sv with
  | ptr i off =>
      cases delta with
      | ofNat k =>
          simp only [decAddPtrInt] at h; cases h
          refine ⟨bases i + BitVec.ofNat 64 off, symVal_eval_ptr bases i off, ?_⟩
          rw [symVal_eval_ptr, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      | negSucc k =>
          simp only [decAddPtrInt] at h
          split at h
          · rename_i hLe
            cases h
            have hLe' : k + 1 ≤ off := Nat.ble_eq.mp hLe
            refine ⟨bases i + BitVec.ofNat 64 off, symVal_eval_ptr bases i off, ?_⟩
            rw [symVal_eval_ptr, BitVec.add_assoc]
            apply congrArg (Val.int .w64)
            apply congrArg (bases i + ·)
            have hNeg : BitVec.ofInt 64 (Int.negSucc k) = -BitVec.ofNat 64 (k + 1) := by
              rw [Int.negSucc_eq]
              have h1 : BitVec.ofInt 64 (-(↑(k + 1) : Int)) = -(BitVec.ofInt 64 (↑(k + 1) : Int)) :=
                BitVec.ofInt_neg
              have h2 : (↑(k + 1) : Int) = (↑k : Int) + 1 := Int.natCast_succ k
              rw [← h2, h1, BitVec.ofInt_natCast]
            rw [hNeg, ← BitVec.sub_eq_add_neg]
            have hSub : BitVec.ofNat 64 off - BitVec.ofNat 64 (k + 1) =
                BitVec.ofNat 64 (off - (k + 1)) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
              omega
            rw [hSub]
          · simp at h
  | val v =>
      cases v with
      | int w a =>
          cases w with
          | w64 =>
              cases delta with
              | ofNat k =>
                  cases k with
                  | zero =>
                      simp only [decAddPtrInt] at h; cases h
                      refine ⟨a, rfl, ?_⟩
                      simp [SymVal.eval]
                  | succ _ => dsimp only [decAddPtrInt] at h; cases h
              | negSucc _ => simp [decAddPtrInt] at h
          | _ => simp [decAddPtrInt] at h
      | _ => simp [decAddPtrInt] at h
  | ptrPage _ _ | ptrPageOff _ _ => simp [decAddPtrInt] at h

private theorem decAddPtrU64_sound (bases : Nat → BitVec 64) (i off : Nat) (k : BitVec 64) :
    (decAddPtrU64 i off k).eval bases = .int .w64 ((bases i + BitVec.ofNat 64 off) + k) := by
  simp only [decAddPtrU64]
  split
  · rename_i hSign
    split
    · rename_i hLe
      rw [symVal_eval_ptr]
      have hNeg : Nat.ble 0x8000000000000000 k.toNat = true := hSign
      have hLe' : 0x10000000000000000 - k.toNat ≤ off := Nat.ble_eq.mp hLe
      have hk : k.toNat < 2 ^ 64 := k.isLt
      have hSub : BitVec.ofNat 64 (off - (0x10000000000000000 - k.toNat)) =
          BitVec.ofNat 64 off + k := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
        have h2 : (2 ^ 64 : Nat) = 0x10000000000000000 := by decide
        rw [h2]
        have : off - (0x10000000000000000 - k.toNat) + 0x10000000000000000 = off + k.toNat := by omega
        omega
      rw [hSub, BitVec.add_assoc]
    · rw [symVal_eval_ptr, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  · rw [symVal_eval_ptr, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

private theorem evalCorePureOp_noEnv {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} (p : CorePureOp) (vals : List Val)
    (h1 : ∀ s a, p ≠ .symAddr s a) (h2 : ∀ s o, p ≠ .allocaAddr s o) (h3 : p ≠ .tlsBase) :
    evalCorePureOp symAddr ab tls p vals =
      evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals := by
  cases p <;> try rfl
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · exact absurd rfl h3

private theorem bitvec64_page_add (x : BitVec 64) :
    (x &&& 18446744073709547520#64) + (x &&& 4095#64) = x := by
  have h1 : ∀ i (hi : i < 64),
      ((18446744073709547520#64)[i]'hi && (4095#64)[i]'hi) = false := by decide
  have h2 : ∀ i (hi : i < 64),
      ((18446744073709547520#64)[i]'hi || (4095#64)[i]'hi) = true := by decide
  have hDisj : (x &&& 18446744073709547520#64) &&& (x &&& 4095#64) = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    have hm := h1 i hi
    cases ha : (18446744073709547520#64)[i]'hi <;> cases hb : (4095#64)[i]'hi <;> simp_all
  have hOr : (x &&& 18446744073709547520#64) ||| (x &&& 4095#64) = x := by
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and]
    have hm := h2 i hi
    cases ha : (18446744073709547520#64)[i]'hi <;> cases hb : (4095#64)[i]'hi <;> simp_all
  have hAdd := BitVec.add_eq_or_of_and_eq_zero (x &&& 18446744073709547520#64) (x &&& 4095#64)
  rw [hAdd hDisj, hOr]

private theorem stepDecPure_sound {bases : Nat → BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    {p : CorePureOp} {sargs : List SymVal} {sv : SymVal}
    (hStep : stepDecPure symMap allocaMap p sargs = some sv) :
    evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval bases)) = sv.eval bases := by
  have hEvalVals : ∀ (h1 : ∀ s a, p ≠ .symAddr s a) (h2 : ∀ s o, p ≠ .allocaAddr s o)
      (h3 : p ≠ .tlsBase),
      ((decExtractVals sargs).map fun vals =>
        SymVal.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals)) = some sv →
      evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval bases)) = sv.eval bases := by
    intro h1 h2 h3 hM
    simp only [Option.map_eq_some_iff] at hM
    obtain ⟨vals, hEx, rfl⟩ := hM
    rw [decExtractVals_sound bases sargs vals hEx, evalCorePureOp_noEnv p vals h1 h2 h3]
    rfl
  cases p with
  | symAddr s addend =>
      simp only [stepDecPure, Option.bind_eq_some_iff] at hStep
      obtain ⟨sv0, hMap, hAdd⟩ := hStep
      obtain ⟨a, ha, hRes⟩ := decAddPtrInt_sound (bases := bases) hAdd
      have hEq := hSym s sv0 hMap
      rw [ha] at hEq; cases hEq
      simp [evalCorePureOp, hRes]
  | allocaAddr slot off =>
      simp only [stepDecPure, Option.bind_eq_some_iff] at hStep
      obtain ⟨sv0, hMap, hAdd⟩ := hStep
      obtain ⟨a, ha, hRes⟩ := decAddPtrInt_sound (bases := bases) hAdd
      have hEq := hAlloca slot sv0 hMap
      rw [ha] at hEq; cases hEq
      simp [evalCorePureOp, hRes]
  | tlsBase => simp [stepDecPure] at hStep
  | bin op w =>
      cases op <;> cases w <;>
        try (exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep)
      · -- add w64
        simp only [stepDecPure] at hStep
        split at hStep
        · cases hStep
          simp only [List.map, symVal_eval_ptr, decAddPtrU64_sound]; rfl
        · cases hStep
          simp only [List.map, symVal_eval_ptr, decAddPtrU64_sound]
          change Val.int .w64 (_ + _) = Val.int .w64 (_ + _); congr 1; exact BitVec.add_comm _ _
        · split at hStep
          · rename_i hc
            simp only [Bool.and_eq_true, Nat.beq_eq] at hc
            obtain ⟨rfl, rfl⟩ := hc; cases hStep
            simp only [List.map, symVal_eval_ptr]
            change Val.int .w64 (((_ &&& 18446744073709547520#64) + (_ &&& 4095#64))) = Val.int .w64 _
            congr 1; exact bitvec64_page_add _
          · simp at hStep
        · split at hStep
          · rename_i hc
            simp only [Bool.and_eq_true, Nat.beq_eq] at hc
            obtain ⟨rfl, rfl⟩ := hc; cases hStep
            simp only [List.map, symVal_eval_ptr]
            change Val.int .w64 (((_ &&& 4095#64) + (_ &&& 18446744073709547520#64))) = Val.int .w64 _
            congr 1; rw [BitVec.add_comm]; exact bitvec64_page_add _
          · simp at hStep
        · exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- sub w64
        simp only [stepDecPure] at hStep
        split at hStep
        · split at hStep
          · rename_i i off k hLe
            cases hStep
            have hLe' : k.toNat ≤ off := Nat.ble_eq.mp hLe
            simp only [List.map, symVal_eval_ptr]
            change Val.int .w64 ((bases i + BitVec.ofNat 64 off) - k) =
              Val.int .w64 (bases i + BitVec.ofNat 64 (off - k.toNat))
            congr 1
            have hk : k = BitVec.ofNat 64 k.toNat := by simp
            have hSub : BitVec.ofNat 64 off - BitVec.ofNat 64 k.toNat =
                BitVec.ofNat 64 (off - k.toNat) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
              have hkLt : k.toNat < 2 ^ 64 := k.isLt
              omega
            conv_lhs => rw [hk]
            rw [← hSub]; bv_omega
          · simp at hStep
        · split at hStep
          · rename_i i o1 j o2 hEq
            have hEq' : i = j := Nat.beq_eq.mp hEq
            subst hEq'; cases hStep
            simp only [List.map, symVal_eval_ptr]
            change Val.int .w64 ((bases i + BitVec.ofNat 64 o1) - (bases i + BitVec.ofNat 64 o2)) =
              Val.int .w64 (BitVec.ofNat 64 o1 - BitVec.ofNat 64 o2)
            congr 1; bv_omega
          · simp at hStep
        · exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- and w64
        simp only [stepDecPure] at hStep
        split at hStep
        · split at hStep
          · rename_i hk; have hk' := beq_iff_eq.mp hk
            cases hStep
            simp only [List.map, symVal_eval_ptr, hk']; rfl
          · split at hStep
            · rename_i hk; have hk' := beq_iff_eq.mp hk
              cases hStep
              simp only [List.map, symVal_eval_ptr, hk']; rfl
            · simp at hStep
        · split at hStep
          · rename_i hk; have hk' := beq_iff_eq.mp hk
            cases hStep
            simp only [List.map, symVal_eval_ptr, hk']
            change Val.int .w64 (_ &&& _) = Val.int .w64 (_ &&& _); congr 1; exact BitVec.and_comm _ _
          · split at hStep
            · rename_i hk; have hk' := beq_iff_eq.mp hk
              cases hStep
              simp only [List.map, symVal_eval_ptr, hk']
              change Val.int .w64 (_ &&& _) = Val.int .w64 (_ &&& _); congr 1; exact BitVec.and_comm _ _
            · simp at hStep
        · exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- or w64
        simp only [stepDecPure] at hStep
        split at hStep
        · split at hStep
          · rename_i hTy
            cases hStep
            have hW := symValHasMemW_ty (bases := bases) hTy
            cases hEv : sv.eval bases with
            | int iw x =>
                rw [hEv] at hW
                cases iw <;> simp [Val.ty, MemW.toTy] at hW
                simp only [List.map, hEv]
                change Val.int .w64 (0#64 ||| x) = Val.int .w64 x; simp
            | v128 _ | bool _ => rw [hEv] at hW; simp [Val.ty, MemW.toTy] at hW
          · exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
        · split at hStep
          · rename_i hTy
            cases hStep
            have hW := symValHasMemW_ty (bases := bases) hTy
            cases hEv : sv.eval bases with
            | int iw x =>
                rw [hEv] at hW
                cases iw <;> simp [Val.ty, MemW.toTy] at hW
                simp only [List.map, hEv]
                change Val.int .w64 (x ||| 0#64) = Val.int .w64 x; simp
            | v128 _ | bool _ => rw [hEv] at hW; simp [Val.ty, MemW.toTy] at hW
          · exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
        · exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
  | cmp op w =>
      cases op <;> cases w <;>
        try (exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep)
      · -- eq w64
        simp only [stepDecPure] at hStep
        split at hStep
        · split at hStep
          · rename_i i o1 j o2 hEq
            have hEq' : i = j := Nat.beq_eq.mp hEq
            subst hEq'; cases hStep
            simp only [List.map, symVal_eval_ptr]
            change Val.bool ((bases i + BitVec.ofNat 64 o1) == (bases i + BitVec.ofNat 64 o2)) =
              Val.bool (BitVec.ofNat 64 o1 == BitVec.ofNat 64 o2)
            congr 1; apply Bool.eq_iff_iff.mpr; simp
          · simp at hStep
        · exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- ne w64
        simp only [stepDecPure] at hStep
        split at hStep
        · split at hStep
          · rename_i i o1 j o2 hEq
            have hEq' : i = j := Nat.beq_eq.mp hEq
            subst hEq'; cases hStep
            simp only [List.map, symVal_eval_ptr]
            change Val.bool ((bases i + BitVec.ofNat 64 o1) != (bases i + BitVec.ofNat 64 o2)) =
              Val.bool (BitVec.ofNat 64 o1 != BitVec.ofNat 64 o2)
            congr 1; apply Bool.eq_iff_iff.mpr; simp
          · simp at hStep
        · exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
  | _ => exact hEvalVals (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep

private theorem stepDecOp_preserves_bases
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {senv senv' : List SymVal} {dbufs dbufs' : List DecBuf}
    {bases : Nat → BitVec 64}
    (hStep : stepDecOp symMap allocaMap op senv dbufs = some (senv', dbufs'))
    (hBases : ∀ i db, dbufs[i]? = some db → db.base = bases i) :
    ∀ i db, dbufs'[i]? = some db → db.base = bases i := by
  cases op with
  | pure _ _ =>
      simp only [stepDecOp, Option.map_eq_some_iff] at hStep
      obtain ⟨_, _, hEq⟩ := hStep; cases hEq; exact hBases
  | assert _ =>
      simp only [stepDecOp] at hStep
      split at hStep <;> cases hStep
      exact hBases
  | isaRaw _ _ =>
      simp only [stepDecOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
      obtain ⟨_, _, _, _, hEq⟩ := hStep; cases hEq; exact hBases
  | load _ addrVar =>
      simp only [stepDecOp] at hStep
      cases hA : decEnvGet senv addrVar with
      | ptr idx off =>
          rw [hA] at hStep
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          obtain ⟨_, _, _, _, hEq⟩ := hStep; cases hEq; exact hBases
      | _ => rw [hA] at hStep; simp at hStep
  | store w addrVar valVar =>
      simp only [stepDecOp] at hStep
      cases hA : decEnvGet senv addrVar with
      | ptr idx off =>
          rw [hA] at hStep
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          obtain ⟨db, hAt, db', hSt, hEq⟩ := hStep
          cases hEq
          have hBaseEq : db'.base = db.base := by
            simp only [decBufStore] at hSt
            split at hSt
            · cases hSt; rfl
            · simp at hSt
          intro i d hi
          by_cases hIdx : i = idx
          · subst hIdx
            have hLen : i < dbufs.length := by
              by_contra hGe; rw [List.getElem?_eq_none (by omega)] at hAt; simp at hAt
            rw [List.getElem?_set_self hLen] at hi
            cases hi; rw [hBaseEq]; exact hBases i db hAt
          · rw [List.getElem?_set_ne (Ne.symm hIdx)] at hi
            exact hBases i d hi
      | _ => rw [hA] at hStep; simp at hStep
  | _ => simp [stepDecOp] at hStep

private theorem stepDecOp_preserves_meta
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {senv senv' : List SymVal} {dbufs dbufs' : List DecBuf}
    (hStep : stepDecOp symMap allocaMap op senv dbufs = some (senv', dbufs'))
    (i : Nat) :
    (dbufs'[i]?).map (fun db => (db.base, db.len, db.dq, db.initBs)) =
      (dbufs[i]?).map (fun db => (db.base, db.len, db.dq, db.initBs)) := by
  cases op with
  | pure p argVars =>
      simp only [stepDecOp, Option.map_eq_some_iff] at hStep
      obtain ⟨_, _, hEq⟩ := hStep; cases hEq; rfl
  | assert condVar =>
      simp only [stepDecOp] at hStep
      split at hStep
      · obtain ⟨rfl, rfl⟩ := hStep; rfl
      · simp at hStep
  | isaRaw id argVars =>
      simp only [stepDecOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
      obtain ⟨_, _, _, _, hEq⟩ := hStep; cases hEq; rfl
  | load w addrVar =>
      simp only [stepDecOp] at hStep
      cases hA : decEnvGet senv addrVar with
      | ptr idx off =>
          rw [hA] at hStep
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          obtain ⟨_, _, _, _, hEq⟩ := hStep; cases hEq; rfl
      | _ => rw [hA] at hStep; simp at hStep
  | store w addrVar valVar =>
      simp only [stepDecOp] at hStep
      cases hA : decEnvGet senv addrVar with
      | ptr idx off =>
          rw [hA] at hStep
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          obtain ⟨db, hAt, db', hSt, hEq⟩ := hStep
          cases hEq
          have hMeta : (db'.base, db'.len, db'.dq, db'.initBs) = (db.base, db.len, db.dq, db.initBs) := by
            rcases db with ⟨base, len, dq, writable, initBs, constBytes, initReads, chunkRanges, cache, dirty⟩
            simp only [decBufStore] at hSt
            split at hSt
            · cases hSt; rfl
            · simp at hSt
          by_cases hIdx : i = idx
          · subst hIdx
            have hLen : i < dbufs.length := by
              by_contra hGe; rw [List.getElem?_eq_none (by omega)] at hAt; simp at hAt
            rw [List.getElem?_set_self hLen, hAt]; simp [hMeta]
          · rw [List.getElem?_set_ne (Ne.symm hIdx)]
      | _ => rw [hA] at hStep; simp at hStep
  | _ => simp [stepDecOp] at hStep

private theorem stepDecOpsFast_preserves_meta
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {dbufs dbufs' : List DecBuf}
    (hStep : stepDecOpsFast symMap allocaMap ops senv dbufs = some (senv', dbufs'))
    (i : Nat) :
    (dbufs'[i]?).map (fun db => (db.base, db.len, db.dq, db.initBs)) =
      (dbufs[i]?).map (fun db => (db.base, db.len, db.dq, db.initBs)) := by
  induction ops generalizing senv dbufs with
  | nil => simp [stepDecOpsFast] at hStep; obtain ⟨_, rfl⟩ := hStep; rfl
  | cons op rest ih =>
      rw [stepDecOpsFast_cons, Option.bind_eq_some_iff] at hStep
      obtain ⟨⟨e1, b1⟩, h1, h2⟩ := hStep
      rw [ih h2, stepDecOp_preserves_meta h1]

private theorem bufFuncMReaches_of_stepDecOp {α : Type}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {op : Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {dbufs dbufs' : List DecBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i db, dbufs[i]? = some db → db.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepDecOp symMap allocaMap op senv dbufs = some (senv', dbufs'))
    (hMatch : DecBufsMatch bases dbufs m)
    (hCont : ∀ m', DecBufsMatch bases dbufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig op :: rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  cases op with
  | pure p argVars =>
      simp only [stepDecOp, Option.map_eq_some_iff] at hStep
      obtain ⟨sv, hP, hEq⟩ := hStep
      cases hEq
      have hArgs : envGetList (senv.map (SymVal.eval bases)) argVars =
          (argVars.map (decEnvGet senv)).map (SymVal.eval bases) := by
        simp only [envGetList, List.map_map]
        apply List.map_congr_left
        intro v _; exact (decEnvGet_eval bases senv v).symm
      have hRes : evalCorePureOp symAddr ab tls p (envGetList (senv.map (SymVal.eval bases)) argVars) =
          sv.eval bases := by
        rw [hArgs]; exact stepDecPure_sound hSym hAlloca hP
      simp only [evalPromotedOps, hRes]
      exact hCont m hMatch
  | assert condVar =>
      simp only [stepDecOp] at hStep
      cases hC : decEnvGet senv condVar with
      | val v =>
          cases v with
          | bool b =>
              cases b with
              | true =>
                  rw [hC] at hStep; cases hStep
                  have hEv : envGet (senv.map (SymVal.eval bases)) condVar = .bool true := by
                    rw [← decEnvGet_eval, hC]; rfl
                  simp only [evalPromotedOps, hEv, Val.asBool]
                  exact BufFuncMReaches.assert rfl (hCont m hMatch)
              | false => rw [hC] at hStep; simp at hStep
          | int _ _ | v128 _ => rw [hC] at hStep; simp at hStep
      | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => rw [hC] at hStep; simp at hStep
  | isaRaw id argVars =>
      simp only [stepDecOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
      obtain ⟨vals, hEx, outs, hRaw, hEq⟩ := hStep
      cases hEq
      have hArgs : envGetList (senv.map (SymVal.eval bases)) argVars = vals := by
        have h1 : envGetList (senv.map (SymVal.eval bases)) argVars =
            (argVars.map (decEnvGet senv)).map (SymVal.eval bases) := by
          simp only [envGetList, List.map_map]
          apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases senv v).symm
        rw [h1]; exact decExtractVals_sound bases _ vals hEx
      obtain ⟨eff, timing, retTys, hTab, hDet⟩ :=
        evalMlKemRaw_sound id vals outs (evalDecRaw_eq_evalMlKemRaw hEx hRaw)
      simp only [evalPromotedOps, hArgs]
      refine BufFuncMReaches.isaRaw_det (eff := eff) (timing := timing) (retTys := retTys)
        (outs := outs) hTab (fun outs' hr => by
          rcases hr with ⟨c, hrc⟩
          exact hDet c outs' hrc) ?_
      have hEnvEq : outs.reverse ++ senv.map (SymVal.eval bases) =
          (outs.reverse.map SymVal.val ++ senv).map (SymVal.eval bases) := by
        simp [List.map_append, List.map_map, Function.comp_def, SymVal.eval]
      rw [hEnvEq]
      exact hCont m hMatch
  | load w addrVar =>
      simp only [stepDecOp] at hStep
      cases hA : decEnvGet senv addrVar with
      | ptr idx off =>
          rw [hA] at hStep
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          obtain ⟨db, hAt, sv, hLd, hEq⟩ := hStep
          cases hEq
          obtain ⟨c, hmAt, hcMatch⟩ := hMatch.2 idx db hAt
          have hAddr : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
              db.base + BitVec.ofNat 64 off := by
            rw [← decEnvGet_eval, hA, symVal_eval_ptr, Val.as64, hBases idx db hAt]
          have hRead := decBufLoad_sound hcMatch hLd
          simp only [evalPromotedOps, hAddr]
          exact BufFuncMReaches.load_at hmAt hRead (hCont m hMatch)
      | _ => rw [hA] at hStep; simp at hStep
  | store w addrVar valVar =>
      simp only [stepDecOp] at hStep
      cases hA : decEnvGet senv addrVar with
      | ptr idx off =>
          rw [hA] at hStep
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          obtain ⟨db, hAt, db', hSt, hEq⟩ := hStep
          cases hEq
          obtain ⟨c, hmAt, hcMatch⟩ := hMatch.2 idx db hAt
          have hAddr : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
              db.base + BitVec.ofNat 64 off := by
            rw [← decEnvGet_eval, hA, symVal_eval_ptr, Val.as64, hBases idx db hAt]
          have hVal : envGet (senv.map (SymVal.eval bases)) valVar =
              (decEnvGet senv valVar).eval bases := (decEnvGet_eval bases senv valVar).symm
          obtain ⟨c', hW, hc'Match, _⟩ := decBufStore_sound hcMatch hSt
          simp only [evalPromotedOps, hAddr, hVal]
          refine BufFuncMReaches.store_at hmAt hW ?_
          have hRepEq : BufMem.replaceAt m idx [c'] = m.set idx c' := by
            simp only [BufMem.replaceAt, List.append_assoc]
            have hIdxLt : idx < m.length := by
              by_contra hGe; rw [List.getElem?_eq_none (by omega)] at hmAt; simp at hmAt
            apply List.ext_getElem?
            intro j
            by_cases hj1 : j < idx
            · rw [List.getElem?_append_left (by simp [List.length_take]; omega),
                  List.getElem?_take_of_lt hj1, List.getElem?_set_ne (by omega)]
            · by_cases hj2 : j = idx
              · subst hj2
                have hT : (m.take j).length = j := by simp [List.length_take]; omega
                rw [List.getElem?_append_right (by omega), hT, Nat.sub_self, List.singleton_append,
                    List.getElem?_cons_zero, List.getElem?_set_self hIdxLt]
              · have hT : (m.take idx).length = idx := by simp [List.length_take]; omega
                have hSub : j - idx = (j - idx - 1) + 1 := by omega
                rw [List.getElem?_append_right (by omega), hT, hSub, List.singleton_append,
                    List.getElem?_cons_succ, List.getElem?_drop, List.getElem?_set_ne (by omega)]
                congr 1; omega
          rw [hRepEq]
          apply hCont (m.set idx c')
          refine ⟨by simp [hMatch.1], fun j dj hj => ?_⟩
          have hLen : idx < dbufs.length := by
            by_contra hGe; rw [List.getElem?_eq_none (by omega)] at hAt; simp at hAt
          have hMLen : idx < m.length := by rw [hMatch.1]; exact hLen
          by_cases hJ : j = idx
          · subst hJ
            rw [List.getElem?_set_self hLen] at hj; cases hj
            exact ⟨c', List.getElem?_set_self hMLen, hc'Match⟩
          · rw [List.getElem?_set_ne (Ne.symm hJ)] at hj
            obtain ⟨cj, hmj, hcj⟩ := hMatch.2 j dj hj
            exact ⟨cj, by rw [List.getElem?_set_ne (Ne.symm hJ)]; exact hmj, hcj⟩
      | _ => rw [hA] at hStep; simp at hStep
  | _ => simp [stepDecOp] at hStep

private theorem bufFuncMReaches_of_stepDecOpsFast {α : Type}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {dbufs dbufs' : List DecBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i db, dbufs[i]? = some db → db.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepDecOpsFast symMap allocaMap ops senv dbufs = some (senv', dbufs'))
    (hMatch : DecBufsMatch bases dbufs m)
    (hCont : ∀ m', DecBufsMatch bases dbufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing senv dbufs m with
  | nil =>
      simp only [stepDecOpsFast] at hStep; cases hStep
      exact hCont m hMatch
  | cons op ops' ih =>
      rw [stepDecOpsFast_cons, Option.bind_eq_some_iff] at hStep
      obtain ⟨⟨senv1, dbufs1⟩, hOp, hRest⟩ := hStep
      simp only [List.map_cons, List.cons_append]
      exact bufFuncMReaches_of_stepDecOp hBases hSym hAlloca hOp hMatch fun m1 hm1 =>
        ih (stepDecOp_preserves_bases hOp hBases) hRest hm1

private theorem bufReaches_br_of_stepDecOpsFast
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block}
    {nextArgs : List VarId} {sargs senv' : List SymVal} {dbufs dbufs' : List DecBuf}
    {rs : RegEnv} {m : BufMem}
    (hBlk : mlkemV5KyberDec_l1.blocks[b]? = some blk)
    (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i db, dbufs[i]? = some db → db.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepDecOpsFast symMap allocaMap blk.ops sargs.reverse dbufs = some (senv', dbufs'))
    (hMatch : DecBufsMatch bases dbufs m)
    (hNext : ∀ m', DecBufsMatch bases dbufs' m' →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk ((nextArgs.map (decEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  have hOps : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
    rw [promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl, List.append_nil]
  refine BufReaches.step_blk_eq hBlk hOps ?_
  rw [← List.map_reverse]
  refine bufFuncMReaches_of_stepDecOpsFast hBases hSym hAlloca hStep hMatch ?_
  intro m' hm'
  simp only [evalPromotedOps, hTerm, evalPromotedTerm]
  have hArgs : envGetList (senv'.map (SymVal.eval bases)) nextArgs =
      (nextArgs.map (decEnvGet senv')).map (SymVal.eval bases) := by
    simp only [envGetList, List.map_map]
    apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases senv' v).symm
  rw [hArgs]
  exact BufFuncMReaches.ret (hNext m' hm')

private theorem bufReaches_condBr_of_stepDecOpsFast
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block}
    {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {sargs senv' : List SymVal} {dbufs dbufs' : List DecBuf}
    {rs : RegEnv} {m : BufMem}
    (hBlk : mlkemV5KyberDec_l1.blocks[b]? = some blk)
    (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i db, dbufs[i]? = some db → db.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepDecOpsFast symMap allocaMap blk.ops sargs.reverse dbufs = some (senv', dbufs'))
    (hCond : (decEnvGet senv' condVar).eval bases = .bool cond)
    (hMatch : DecBufsMatch bases dbufs m)
    (hNext : ∀ m', DecBufsMatch bases dbufs' m' →
      if cond then
        BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          tb ((tArgs.map (decEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          eb ((eArgs.map (decEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  have hOps : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
    rw [promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl, List.append_nil]
  refine BufReaches.step_blk_eq hBlk hOps ?_
  rw [← List.map_reverse]
  refine bufFuncMReaches_of_stepDecOpsFast hBases hSym hAlloca hStep hMatch ?_
  intro m' hm'
  have hCond' : (envGet (senv'.map (SymVal.eval bases)) condVar).asBool = cond := by
    rw [← decEnvGet_eval, hCond]
  have hArgsT : envGetList (senv'.map (SymVal.eval bases)) tArgs =
      (tArgs.map (decEnvGet senv')).map (SymVal.eval bases) := by
    simp only [envGetList, List.map_map]
    apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases senv' v).symm
  have hArgsE : envGetList (senv'.map (SymVal.eval bases)) eArgs =
      (eArgs.map (decEnvGet senv')).map (SymVal.eval bases) := by
    simp only [envGetList, List.map_map]
    apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases senv' v).symm
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, hCond', hArgsT, hArgsE]
  cases cond
  · exact BufFuncMReaches.ret (by simpa using hNext m' hm')
  · exact BufFuncMReaches.ret (by simpa using hNext m' hm')

private theorem arm64WpFuncM_of_stepDecOpsFast {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {dbufs dbufs' : List DecBuf}
    {m : BufMem} {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i db, dbufs[i]? = some db → db.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepDecOpsFast symMap allocaMap ops senv dbufs = some (senv', dbufs'))
    (hMatch : DecBufsMatch bases dbufs m)
    (hCont : ∀ m', DecBufsMatch bases dbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
            (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  refine (wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail _ _).symm ▸ ?_
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (raw := arm64BufRawSem)
    (Q := fun p m' => p.1 = senv'.map (SymVal.eval bases) ∧ p.2 = regs ∧ DecBufsMatch bases dbufs' m') ?_ ?_
  · have hApp : ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] := (List.append_nil _).symm
    rw [hApp]
    exact bufFuncMReaches_of_stepDecOpsFast hBases hSym hAlloca hStep hMatch fun m' hm' =>
      BufFuncMReaches.ret ⟨rfl, rfl, hm'⟩
  · intro p m' ⟨h1, h2, hm'⟩
    rw [h1, h2]
    exact hCont m' hm'

/-! ## Section 3: Helper Lemmas for Multi-Slice Splitting & `b380..b381 → ret` (Phase 8F) -/

private theorem decBuf_cache_slice {bases : Nat → BitVec 64} {db : DecBuf} {bs : List (BitVec 8)}
    (hM : db.Matches bases (.init db.base db.dq bs)) {off : Nat} {w : MemW} {sv : SymVal}
    (hL : lookupCache db.cache off w = some sv) :
    (bs.drop off).take w.bytes = Val.encodeLE w (sv.eval bases) := by
  obtain ⟨bs', hEq, _, _, _, _, _, _, _, _, hCache⟩ := hM
  cases hEq
  exact (hCache off w sv (lookupCache_mem hL)).2.2

private theorem encodeLE_w128_eq_leBytes128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

private theorem encodeLE_w64_eq_leBytes64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl

private theorem encodeLE_w32_eq_leBytes32 (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) = leBytes32 v := rfl

private theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} (hLen : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have h1 : Val.encodeLE .w128 (Val.decodeLE .w128 bs) = bs :=
    Val.encodeLE_decodeLE .w128 hLen
  have h2 : Val.decodeLE .w128 bs = .v128 (word128OfBytesLE bs 0) := by
    simp [Val.decodeLE, word128OfBytesLE]
  rw [h2] at h1
  exact h1

private theorem slice_concat {bs a b : List (BitVec 8)} {off n1 n2 : Nat}
    (h1 : (bs.drop off).take n1 = a) (h2 : (bs.drop (off + n1)).take n2 = b) :
    (bs.drop off).take (n1 + n2) = a ++ b := by
  rw [← h1, ← h2]
  have hL : ((bs.drop off).take (n1 + n2)).take n1 = (bs.drop off).take n1 := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hR : ((bs.drop off).take (n1 + n2)).drop n1 = (bs.drop (off + n1)).take n2 := by
    rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
  rw [← hL, ← hR, List.take_append_drop]

private theorem slice32_eq_of_2x16 {bs : List (BitVec 8)} {off : Nat} {v0 v1 : BitVec 128}
    (h0 : (bs.drop off).take 16 = leBytes128 v0)
    (h1 : (bs.drop (off + 16)).take 16 = leBytes128 v1) :
    (bs.drop off).take 32 = leBytes128 v0 ++ leBytes128 v1 :=
  slice_concat (n1 := 16) (n2 := 16) h0 h1

private theorem slice32_eq_of_4x8 {bs : List (BitVec 8)} {off : Nat} {w0 w1 w2 w3 : BitVec 64}
    (h0 : (bs.drop off).take 8 = leBytes64 w0)
    (h1 : (bs.drop (off + 8)).take 8 = leBytes64 w1)
    (h2 : (bs.drop (off + 16)).take 8 = leBytes64 w2)
    (h3 : (bs.drop (off + 24)).take 8 = leBytes64 w3) :
    (bs.drop off).take 32 = leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 := by
  have h01 : (bs.drop off).take 16 = leBytes64 w0 ++ leBytes64 w1 :=
    slice_concat (n1 := 8) (n2 := 8) h0 h1
  have h23 : (bs.drop (off + 16)).take 16 = leBytes64 w2 ++ leBytes64 w3 :=
    slice_concat (n1 := 8) (n2 := 8) h2 (by simpa [Nat.add_assoc] using h3)
  have hAll := slice_concat (n1 := 16) (n2 := 16) h01 h23
  simpa [List.append_assoc] using hAll

private theorem split32_word128 {bs : List (BitVec 8)} (hLen : bs.length = 32) :
    ∃ v0 v1 : BitVec 128,
      bs.take 16 = leBytes128 v0 ∧
      (bs.drop 16).take 16 = leBytes128 v1 ∧
      leBytes128 v0 ++ leBytes128 v1 = bs := by
  have hLen0 : (bs.take 16).length = 16 := by simp [List.length_take, hLen]
  have hLen1 : ((bs.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop, hLen]
  refine ⟨word128OfBytesLE (bs.take 16) 0, word128OfBytesLE ((bs.drop 16).take 16) 0,
    (leBytes128_word128OfBytesLE hLen0).symm, (leBytes128_word128OfBytesLE hLen1).symm, ?_⟩
  rw [leBytes128_word128OfBytesLE hLen0, leBytes128_word128OfBytesLE hLen1]
  have hDrop : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [hLen])
  rw [hDrop, List.take_append_drop]

private theorem bv64_add_ofNat_eq (base : BitVec 64) {a b c : Nat} (h : a + b = c) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

private theorem ptsTo_split2 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 : Nat) (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)) := by
  rw [ptsTo_split_slice base .full bs o1 l1 (by omega) hbnd]
  have hR := ptsTo_split_slice (base + BitVec.ofNat 64 (o1 + l1)) .full (bs.drop (o1 + l1))
    (o2 - (o1 + l1)) l2 (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)
  have hA1 := bv64_add_ofNat_eq base (a := o1 + l1) (b := o2 - (o1 + l1)) (c := o2) (by omega)
  have hA2 := bv64_add_ofNat_eq base (a := o1 + l1) (b := o2 - (o1 + l1) + l2) (c := o2 + l2) (by omega)
  have hD1 : (bs.drop (o1 + l1)).drop (o2 - (o1 + l1)) = bs.drop o2 := by
    rw [List.drop_drop]; congr 1; omega
  have hD2 : (bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2) = bs.drop (o2 + l2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hA1, hA2, hD1, hD2] at hR
  rw [hR]

private theorem ptsTo_merge2 (base : BitVec 64) (bs p1 p2 : List (BitVec 8))
    (o1 o2 : Nat) (h1 : o1 + p1.length ≤ o2) (h2 : o2 + p2.length ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take o1) ∗
     ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗
     ptsTo (base + BitVec.ofNat 64 (o1 + p1.length)) .full ((bs.drop (o1 + p1.length)).take (o2 - (o1 + p1.length))) ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
     ptsTo (base + BitVec.ofNat 64 (o2 + p2.length)) .full (bs.drop (o2 + p2.length))) =
    ptsTo base .full (updateSlice (updateSlice bs o1 p1) o2 p2) := by
  let bs1 := updateSlice bs o1 p1
  have hLen1 : bs1.length = bs.length := updateSlice_length (by omega)
  have hTake1 : bs1.take o2 =
      bs.take o1 ++ p1 ++ (bs.drop (o1 + p1.length)).take (o2 - (o1 + p1.length)) := by
    have hL : (bs.take o1 ++ p1).length = o1 + p1.length := by
      simp [List.length_append, List.length_take]; omega
    simp only [bs1, updateSlice]
    rw [List.take_append, hL, List.take_of_length_le (by omega)]
  have hDrop1 : bs1.drop (o2 + p2.length) = bs.drop (o2 + p2.length) := by
    have hL : (bs.take o1 ++ p1).length = o1 + p1.length := by
      simp [List.length_append, List.length_take]; omega
    simp only [bs1, updateSlice]
    rw [List.drop_append, hL, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 1; omega
  have hM := ptsTo_merge_updateSlice base bs1 p2 o2 (by omega) (by omega)
  rw [hTake1, hDrop1] at hM
  rw [← hM]
  have hA : ptsTo base .full (bs.take o1 ++ p1 ++ (bs.drop (o1 + p1.length)).take (o2 - (o1 + p1.length))) =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + p1.length)) .full
        ((bs.drop (o1 + p1.length)).take (o2 - (o1 + p1.length))) := by
    rw [List.append_assoc,
        ptsTo_append (by simp [List.length_append, List.length_take, List.length_drop]; omega),
        ptsTo_append (by simp [List.length_take, List.length_drop]; omega)]
    have hT : (bs.take o1).length = o1 := by simp [List.length_take]; omega
    rw [hT, BitVec.add_assoc, BitVec.ofNat_add]
  rw [hA, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]

private theorem ptsTo_split3 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗ R := by
  have hS1 := ptsTo_split2 base bs o1 l1 o2 l2 h1 (by omega) hbnd
  have hS2 := ptsTo_split_slice (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))
    (o3 - (o2 + l2)) l3 (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)
  have hA1 := bv64_add_ofNat_eq base (a := o2 + l2) (b := o3 - (o2 + l2)) (c := o3) (by omega)
  have hD1 : (bs.drop (o2 + l2)).drop (o3 - (o2 + l2)) = bs.drop o3 := by
    rw [List.drop_drop]; congr 1; omega
  rw [hA1, hD1] at hS2
  rw [hS2] at hS1
  refine ⟨ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o3 - (o2 + l2) + l3)) .full
        ((bs.drop (o2 + l2)).drop (o3 - (o2 + l2) + l3)), ?_⟩
  rw [hS1]
  apply Entails.antisymm <;> sep_perm

private theorem ptsTo_split4 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 o4 l4 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ o4) (h4 : o4 + l4 ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
        ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗ R := by
  have hS1 := ptsTo_split2 base bs o1 l1 o2 l2 h1 (by omega) hbnd
  have hS2 := ptsTo_split2 (base + BitVec.ofNat 64 (o2 + l2)) (bs.drop (o2 + l2))
    (o3 - (o2 + l2)) l3 (o4 - (o2 + l2)) l4 (by omega)
    (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)
  have hA3 := bv64_add_ofNat_eq base (a := o2 + l2) (b := o3 - (o2 + l2)) (c := o3) (by omega)
  have hA4 := bv64_add_ofNat_eq base (a := o2 + l2) (b := o4 - (o2 + l2)) (c := o4) (by omega)
  have hD3 : (bs.drop (o2 + l2)).drop (o3 - (o2 + l2)) = bs.drop o3 := by
    rw [List.drop_drop]; congr 1; omega
  have hD4 : (bs.drop (o2 + l2)).drop (o4 - (o2 + l2)) = bs.drop o4 := by
    rw [List.drop_drop]; congr 1; omega
  rw [hA3, hA4, hD3, hD4] at hS2
  rw [hS2] at hS1
  refine ⟨ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o3 - (o2 + l2) + l3)) .full
        (((bs.drop (o2 + l2)).drop (o3 - (o2 + l2) + l3)).take (o4 - (o2 + l2) - (o3 - (o2 + l2) + l3))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o4 - (o2 + l2) + l4)) .full
        ((bs.drop (o2 + l2)).drop (o4 - (o2 + l2) + l4)), ?_⟩
  rw [hS1]
  apply Entails.antisymm <;> sep_perm

private theorem ptsTo_update_disjoint3 (base : BitVec 64) (bs p3 p4 : List (BitVec 8))
    (o1 l1 o2 l2 o3 o4 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + p3.length ≤ o4) (h4 : o4 + p4.length ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take p3.length) ∗
        ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take p4.length) ∗ R ∧
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full p3 ∗
       ptsTo (base + BitVec.ofNat 64 o4) .full p4 ∗ R) =
      ptsTo base .full (updateSlice (updateSlice bs o3 p3) o4 p4) := by
  have hS := ptsTo_split2 base bs o3 p3.length o4 p4.length h3 h4 hbnd
  have hL : ptsTo base .full (bs.take o3) =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.take o3).drop (o2 + l2)) := by
    have hT := ptsTo_split2 base (bs.take o3) o1 l1 o2 l2 h1 (by simp [List.length_take]; omega)
      (by simp [List.length_take]; omega)
    have hT1 : (bs.take o3).take o1 = bs.take o1 := by rw [List.take_take, Nat.min_eq_left (by omega)]
    have hT2 : ((bs.take o3).drop o1).take l1 = (bs.drop o1).take l1 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hT3 : ((bs.take o3).drop (o1 + l1)).take (o2 - (o1 + l1)) =
        (bs.drop (o1 + l1)).take (o2 - (o1 + l1)) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hT4 : ((bs.take o3).drop o2).take l2 = (bs.drop o2).take l2 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hT1, hT2, hT3, hT4] at hT
    exact hT
  have hM := ptsTo_merge2 base bs p3 p4 o3 o4 h3 h4 hbnd
  refine ⟨ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.take o3).drop (o2 + l2)) ∗
      ptsTo (base + BitVec.ofNat 64 (o3 + p3.length)) .full
        ((bs.drop (o3 + p3.length)).take (o4 - (o3 + p3.length))) ∗
      ptsTo (base + BitVec.ofNat 64 (o4 + p4.length)) .full (bs.drop (o4 + p4.length)), ?_, ?_⟩
  · rw [hS, hL]; apply Entails.antisymm <;> sep_perm
  · rw [← hM, hL]; apply Entails.antisymm <;> sep_perm

private theorem ptsTo_update_disjoint2 (base : BitVec 64) (bs p2 p3 : List (BitVec 8))
    (o1 l1 o2 o3 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + p2.length ≤ o3) (h3 : o3 + p3.length ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take p2.length) ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take p3.length) ∗ R ∧
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full p3 ∗ R) =
      ptsTo base .full (updateSlice (updateSlice bs o2 p2) o3 p3) := by
  have hS := ptsTo_split2 base bs o2 p2.length o3 p3.length h2 h3 hbnd
  have hL : ptsTo base .full (bs.take o2) =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.take o2).drop (o1 + l1)) := by
    have hT := ptsTo_split_slice base .full (bs.take o2) o1 l1
      (by simp [List.length_take]; omega) (by simp [List.length_take]; omega)
    have hT1 : (bs.take o2).take o1 = bs.take o1 := by rw [List.take_take, Nat.min_eq_left (by omega)]
    have hT2 : ((bs.take o2).drop o1).take l1 = (bs.drop o1).take l1 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hT1, hT2] at hT
    exact hT
  have hM := ptsTo_merge2 base bs p2 p3 o2 o3 h2 h3 hbnd
  refine ⟨ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.take o2).drop (o1 + l1)) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + p2.length)) .full
        ((bs.drop (o2 + p2.length)).take (o3 - (o2 + p2.length))) ∗
      ptsTo (base + BitVec.ofNat 64 (o3 + p3.length)) .full (bs.drop (o3 + p3.length)), ?_, ?_⟩
  · rw [hS, hL]; apply Entails.antisymm <;> sep_perm
  · rw [← hM, hL]; apply Entails.antisymm <;> sep_perm

private theorem ptsTo_update_disjoint1 (base : BitVec 64) (bs p2 : List (BitVec 8))
    (o1 l1 o2 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + p2.length ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take p2.length) ∗ R ∧
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗ R) =
      ptsTo base .full (updateSlice bs o2 p2) := by
  have hS := ptsTo_split_slice base .full bs o2 p2.length h2 hbnd
  have hL : ptsTo base .full (bs.take o2) =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.take o2).drop (o1 + l1)) := by
    have hT := ptsTo_split_slice base .full (bs.take o2) o1 l1
      (by simp [List.length_take]; omega) (by simp [List.length_take]; omega)
    have hT1 : (bs.take o2).take o1 = bs.take o1 := by rw [List.take_take, Nat.min_eq_left (by omega)]
    have hT2 : ((bs.take o2).drop o1).take l1 = (bs.drop o1).take l1 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hT1, hT2] at hT
    exact hT
  have hM := ptsTo_merge_updateSlice base bs p2 o2 h2 hbnd
  refine ⟨ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.take o2).drop (o1 + l1)) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + p2.length)) .full (bs.drop (o2 + p2.length)), ?_, ?_⟩
  · rw [hS, hL]; apply Entails.antisymm <;> sep_perm
  · rw [← hM, hL]; apply Entails.antisymm <;> sep_perm

private theorem b380_ops_split :
    (decBlk 380).ops =
      (decBlk 380).ops.take 10 ++ [Op.call 2 1 [4, 2, 6]] ++
      ((decBlk 380).ops.drop 11).take 31 ++ [Op.call 50 1 [12, 14, 10]] ++
      ((decBlk 380).ops.drop 43).take 41 ++ [Op.call 16 3 [17, 13, 9, 11, 7]] ++
      ((decBlk 380).ops.drop 85).take 31 ++ [Op.call 50 1 [15, 13, 9]] ++
      (decBlk 380).ops.drop 117 := by decide

private theorem b380_term_eq :
    (decBlk 380).term = .br 381 [1, 0, 54, 102, 5, 2, 52] := by decide

private theorem b381_ops_split :
    (decBlk 381).ops =
      (decBlk 381).ops.take 28 ++ [Op.call 16 3 [17, 15, 11, 13, 7]] ++
      ((decBlk 381).ops.drop 29).take 17 ++ [Op.call 51 4 [12, 4, 2, 10, 0, 8, 6]] := by decide

private theorem b381_term_eq : (decBlk 381).term = .ret [] := by decide

private def b380AllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def b380SymMap : SymId → Option SymVal := fun _ => none

private def b380Seg1 (ab0 ctPtr : BitVec 64) (s0 : List (BitVec 8)) :
    Option (List SymVal × List DecBuf) :=
  stepDecOpsFast b380SymMap b380AllocaMap ((decBlk 380).ops.take 10)
    [.ptr 0 34864, .val (.int .w64 ctPtr)]
    [{ base := ab0, len := 34800, initBs := s0 }]

private def b380Seg2 (ab0 r1 : BitVec 64) (e1 : List SymVal) (s1 : List (BitVec 8))
    (kRej0 kRej1 : BitVec 128) : Option (List SymVal × List DecBuf) :=
  stepDecOpsFast b380SymMap b380AllocaMap (((decBlk 380).ops.drop 11).take 31)
    (.val (.int .w64 r1) :: e1)
    [{ base := ab0, len := 34800, initBs := s1,
       initReads := [(34560, .w128, .val (.v128 kRej0)),
                     (34576, .w128, .val (.v128 kRej1))] }]

private def b380Seg3 (ab0 : BitVec 64) (r2 : Val) (e2 : List SymVal) (s3 : List (BitVec 8))
    (hCt0 hCt1 : BitVec 128) : Option (List SymVal × List DecBuf) :=
  stepDecOpsFast b380SymMap b380AllocaMap (((decBlk 380).ops.drop 43).take 41)
    (.val r2 :: e2)
    [{ base := ab0, len := 34800, initBs := s3,
       initReads := [(34720, .w128, .val (.v128 hCt0)),
                     (34736, .w128, .val (.v128 hCt1))] }]

private def b380Seg4 (ab0 : BitVec 64) (r3 : Val) (e3 : List SymVal) (s5 : List (BitVec 8))
    (kBar0 kBar1 : BitVec 128) : Option (List SymVal × List DecBuf) :=
  stepDecOpsFast b380SymMap b380AllocaMap (((decBlk 380).ops.drop 85).take 31)
    (.val r3 :: e3)
    [{ base := ab0, len := 34800, initBs := s5,
       initReads := [(2624, .w128, .val (.v128 kBar0)),
                     (2640, .w128, .val (.v128 kBar1))] }]

private def b380Seg5 (ab0 : BitVec 64) (r4 : Val) (e4 : List SymVal) (s7 : List (BitVec 8))
    (hCt0 hCt1 : BitVec 128) : Option (List SymVal × List DecBuf) :=
  stepDecOpsFast b380SymMap b380AllocaMap ((decBlk 380).ops.drop 117)
    (.val r4 :: e4)
    [{ base := ab0, len := 34800, initBs := s7,
       initReads := [(34752, .w128, .val (.v128 hCt0)),
                     (34768, .w128, .val (.v128 hCt1))] }]

private def b381Seg1 (ab0 ctPtr : BitVec 64) (s7 : List (BitVec 8))
    (hCt0 hCt1 : BitVec 128) : Option (List SymVal × List DecBuf) :=
  let sargs : List SymVal :=
    [.ptr 0 4096, .ptr 0 32768, .ptr 0 14560, .val (.int .w64 ctPtr),
     .val (.v128 hCt0), .val (.v128 hCt1), .val (.int .w64 64#64)]
  stepDecOpsFast b380SymMap b380AllocaMap ((decBlk 381).ops.take 28)
    sargs.reverse
    [{ base := ab0, len := 34800, initBs := s7 }]

private def b381Seg2 (ab0 sretPtr : BitVec 64) (r5 : Val) (e6 : List SymVal) (s9 : List (BitVec 8)) :
    Option (List SymVal × List DecBuf) :=
  stepDecOpsFast b380SymMap b380AllocaMap (((decBlk 381).ops.drop 29).take 17)
    (.val r5 :: e6)
    [{ base := ab0, len := 34800, initBs := s9,
       initReads := [(128, .w64, .val (.int .w64 sretPtr))] }]

private theorem b380_b381_run_eq (ab0 ctPtr sretPtr r1 : BitVec 64) (r2 r3 r4 r5 : Val)
    (s0 s1 s3 s5 s7 s9 : List (BitVec 8)) (kRej0 kRej1 hCt0 hCt1 kBar0 kBar1 : BitVec 128) :
    (match b380Seg1 ab0 ctPtr s0 with
     | some (e1, [b1]) =>
       match b380Seg2 ab0 r1 e1 s1 kRej0 kRej1 with
       | some (e2, [b2]) =>
         match b380Seg3 ab0 r2 e2 s3 hCt0 hCt1 with
         | some (e3, [b3]) =>
           match b380Seg4 ab0 r3 e3 s5 kBar0 kBar1 with
           | some (e4, [b4]) =>
             match b380Seg5 ab0 r4 e4 s7 hCt0 hCt1 with
             | some (e5, [b5]) =>
               match b381Seg1 ab0 ctPtr s7 hCt0 hCt1 with
               | some (e6, [b6]) =>
                 match b381Seg2 ab0 sretPtr r5 e6 s9 with
                 | some (e7, [b7]) =>
                   some (
                     [4, 2, 6].map (decEnvGet e1), b1.dirty,
                     [12, 14, 10].map (decEnvGet e2),
                     lookupCache b2.cache 14560 .w128, lookupCache b2.cache 14576 .w128,
                     lookupCache b2.cache 4288 .w64, lookupCache b2.cache 4296 .w64,
                     lookupCache b2.cache 4304 .w64, lookupCache b2.cache 4312 .w64,
                     isCleanRange b2.dirty 128 8, isCleanRange b2.dirty 2624 32, isCleanRange b2.dirty 30576 1568,
                     [17, 13, 9, 11, 7].map (decEnvGet e3),
                     lookupCache b3.cache 14592 .w128, lookupCache b3.cache 14608 .w128,
                     lookupCache b3.cache 4288 .w64, lookupCache b3.cache 4296 .w64,
                     lookupCache b3.cache 4304 .w64, lookupCache b3.cache 4312 .w64,
                     isCleanRange b3.dirty 128 8, isCleanRange b3.dirty 2624 32,
                     isCleanRange b3.dirty 14560 32, isCleanRange b3.dirty 30576 1568,
                     [15, 13, 9].map (decEnvGet e4),
                     lookupCache b4.cache 14560 .w128, lookupCache b4.cache 14576 .w128,
                     lookupCache b4.cache 4288 .w64, lookupCache b4.cache 4296 .w64,
                     lookupCache b4.cache 4304 .w64, lookupCache b4.cache 4312 .w64,
                     isCleanRange b4.dirty 128 8, isCleanRange b4.dirty 30576 1568, isCleanRange b4.dirty 34496 32,
                     [1, 0, 54, 102, 5, 2, 52].map (decEnvGet e5), b5.dirty,
                     [17, 15, 11, 13, 7].map (decEnvGet e6),
                     lookupCache b6.cache 14592 .w128, lookupCache b6.cache 14608 .w128,
                     lookupCache b6.cache 4288 .w64, lookupCache b6.cache 4296 .w64,
                     lookupCache b6.cache 4304 .w64, lookupCache b6.cache 4312 .w64,
                     isCleanRange b6.dirty 128 8, isCleanRange b6.dirty 14560 32,
                     isCleanRange b6.dirty 30576 1568, isCleanRange b6.dirty 34496 32,
                     [12, 4, 2, 10, 0, 8, 6].map (decEnvGet e7), b7.dirty)
                 | _ => none
               | _ => none
             | _ => none
           | _ => none
         | _ => none
       | _ => none
     | _ => none) =
    some (
      [.ptr 0 30576, .ptr 0 24832, .val (.int .w64 1568#64)], [],
      [.ptr 0 4288, .ptr 0 34720, .ptr 0 28496],
      some (.val (.v128 kRej0)), some (.val (.v128 kRej1)),
      some (.val (.int .w64 ctPtr)), some (.val (.int .w64 1568#64)),
      some (.val (.int .w64 ctPtr)), some (.val (.int .w64 1568#64)),
      true, true, true,
      [.ptr 0 4288, .ptr 0 34496, .val (.int .w64 32#64), .ptr 0 28496, .val (.int .w64 32#64)],
      some (.val (.v128 hCt0)), some (.val (.v128 hCt1)),
      some (.ptr 0 14560), some (.val (.int .w64 64#64)),
      some (.ptr 0 14560), some (.val (.int .w64 64#64)),
      true, true, true, true,
      [.ptr 0 4288, .ptr 0 34752, .ptr 0 28496],
      some (.val (.v128 kBar0)), some (.val (.v128 kBar1)),
      some (.val (.int .w64 ctPtr)), some (.val (.int .w64 1568#64)),
      some (.val (.int .w64 ctPtr)), some (.val (.int .w64 1568#64)),
      true, true, true,
      [.ptr 0 4096, .ptr 0 32768, .ptr 0 14560, .val (.int .w64 ctPtr),
       .val (.v128 hCt0), .val (.v128 hCt1), .val (.int .w64 64#64)], [],
      [.ptr 0 4288, .ptr 0 34528, .val (.int .w64 32#64), .ptr 0 28496, .val (.int .w64 32#64)],
      some (.val (.v128 hCt0)), some (.val (.v128 hCt1)),
      some (.ptr 0 14560), some (.val (.int .w64 64#64)),
      some (.ptr 0 14560), some (.val (.int .w64 64#64)),
      true, true, true, true,
      [.val (.int .w64 sretPtr), .val (.int .w64 ctPtr), .val (.int .w64 1568#64),
       .ptr 0 30576, .val (.int .w64 1568#64), .ptr 0 34528, .ptr 0 34496], []) := rfl

private theorem interpBufMem_single (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init a dq bs] = (ptsTo a dq bs ∗ emp) := rfl

private theorem sep_pure_elim_r {P Q : SepProp} {φ : Prop} (h : φ → (P ⊢ Q)) :
    (P ∗ ⌜φ⌝) ⊢ Q := by
  refine Entails.trans (Q := ⌜φ⌝ ∗ P) (by sep_perm) ?_
  refine AtomSep.sepImp_elim ?_
  exact AtomSep.pure_elim fun hφ => AtomSep.sepImp_intro (Entails.trans (by sep_perm) (h hφ))

private theorem sep_pure_intro_l {P Q F : SepProp} {φ : Prop} (hφ : φ) (hPQ : P ⊢ (Q ∗ F)) :
    P ⊢ ((⌜φ⌝ ∗ Q) ∗ F) :=
  Entails.trans (sep_pure_intro hφ hPQ) (by sep_perm)

private theorem sep_pure_elim_2 {F A B Q : SepProp} {φ : Prop}
    (h : φ → ((F ∗ (A ∗ B)) ⊢ Q)) : (F ∗ (A ∗ B ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (Q := (F ∗ (A ∗ B)) ∗ ⌜φ⌝) (by sep_perm) (sep_pure_elim_r h)

private theorem sep_pure_elim_4 {F A B C D Q : SepProp} {φ : Prop}
    (h : φ → ((F ∗ (A ∗ B ∗ C ∗ D)) ⊢ Q)) : (F ∗ (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (Q := (F ∗ (A ∗ B ∗ C ∗ D)) ∗ ⌜φ⌝) (by sep_perm) (sep_pure_elim_r h)

private theorem sep_pure_elim_5 {F A B C D E Q : SepProp} {φ : Prop}
    (h : φ → ((F ∗ (A ∗ B ∗ C ∗ D ∗ E)) ⊢ Q)) : (F ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (Q := (F ∗ (A ∗ B ∗ C ∗ D ∗ E)) ∗ ⌜φ⌝) (by sep_perm) (sep_pure_elim_r h)

private theorem planKeptRes_kyberDec_entails (ab : AllocaId → BitVec 64) :
    ptsToUninit (ab 0) 34800 ⊢
      planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas (keptAllocaPlan 34800) ab := by
  have hEq : planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas (keptAllocaPlan 34800) ab =
      ((ptsToUninit (ab 0 + 0#64) 34800 ∗ emp) ∗ emp) := rfl
  rw [hEq, BitVec.add_zero]
  sep_perm

private theorem evalPromotedOps_call_cons (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (sym : SymId) (cc : CallConvId) (argVars : List VarId)
    (rest : List PromotedOp) (env : List Val) (regs : RegEnv)
    (k : List Val → RegEnv → FuncM StepOutcome) :
    evalPromotedOps symAddr ab tls (PromotedOp.orig (Op.call sym cc argVars) :: rest) env regs k =
      .call sym cc (envGetList env argVars) fun rets =>
        evalPromotedOps symAddr ab tls rest (rets.reverse ++ env) regs k := rfl

private theorem envGetList_map_dec (bases : Nat → BitVec 64) (e : List SymVal) (vars : List VarId) :
    envGetList (e.map (SymVal.eval bases)) vars =
      (vars.map (decEnvGet e)).map (SymVal.eval bases) := by
  simp only [envGetList, List.map_map]
  apply List.map_congr_left
  intro v _
  exact (decEnvGet_eval bases e v).symm

private theorem decBuf_eq_init_of_dirty_nil {bases : Nat → BitVec 64} {ab0 : BitVec 64} {dq : Dfrac}
    {db : DecBuf} {bs sInit : List (BitVec 8)}
    (hBase : db.base = ab0) (hDq : db.dq = dq) (hInit : db.initBs = sInit)
    (hM : db.Matches bases (.init ab0 dq bs))
    (hDirty : db.dirty = []) : bs = sInit := by
  have hM' : db.Matches bases (.init db.base db.dq bs) := by rw [hBase, hDq]; exact hM
  obtain ⟨bs', hEq, _, hLen, _, hInitLen, _, hCl, _, _, _⟩ := hM'
  cases hEq
  rw [← hInit]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < db.len
  · exact hCl j hj (by simp [hDirty, isCleanRange])
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem decBuf_matches_init_34800 {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {bs : List (BitVec 8)} {ir : List (Nat × MemW × SymVal)}
    (hLen : bs.length = 34800)
    (hIR : ∀ o w sv, (o, w, sv) ∈ ir →
      o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
      (bs.drop o).take w.bytes = Val.encodeLE w (sv.eval bases)) :
    DecBufsMatch bases [{ base := ab0, len := 34800, initBs := bs, initReads := ir }]
      [.init ab0 .full bs] :=
  decBufsMatch_cons ⟨bs, rfl, (fun _ => rfl), hLen, (by show (34800 : Nat) ≤ 2 ^ 64; decide), hLen,
    (by intro _ h; simp at h), (fun _ _ _ => rfl), hIR,
    (by intro _ _ _ h; simp at h), (by intro _ _ _ h; simp at h)⟩ decBufsMatch_nil

private theorem decBases_single (ab0 : BitVec 64) (bs : List (BitVec 8))
    (ir : List (Nat × MemW × SymVal)) :
    ∀ i db, ([{ base := ab0, len := 34800, initBs := bs, initReads := ir }] : List DecBuf)[i]? = some db →
      db.base = (fun j => match j with | 0 => ab0 | _ => 0#64) i := by
  intro i db h; cases i with
  | zero => simp at h; subst h; rfl
  | succ _ => simp at h

private theorem decBuf_single_elim {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {sInit : List (BitVec 8)} {ir : List (Nat × MemW × SymVal)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {b : DecBuf} {m : BufMem}
    (hStep : stepDecOpsFast symMap allocaMap ops senv
      [{ base := ab0, len := 34800, initBs := sInit, initReads := ir }] = some (senv', [b]))
    (hMatch : DecBufsMatch bases [b] m) :
    ∃ bs : List (BitVec 8),
      m = [.init ab0 .full bs] ∧ bs.length = 34800 ∧
      b.base = ab0 ∧ b.len = 34800 ∧ b.dq = .full ∧ b.initBs = sInit ∧
      b.Matches bases (.init ab0 .full bs) := by
  have hMeta := stepDecOpsFast_preserves_meta hStep 0
  simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMeta
  obtain ⟨hBase, hLen, hDq, hInit⟩ := hMeta
  obtain ⟨c, rest, rfl, hc, hrest⟩ := decBufsMatch_cons_elim hMatch
  have hr := decBufsMatch_nil_elim hrest; subst hr
  obtain ⟨bs, rfl, hWr, hBsLen, hBnd, hInitLen, hC, hCl, hIR, hCR, hCa⟩ := hc
  refine ⟨bs, by rw [hBase, hDq], by rw [hBsLen, hLen], hBase, hLen, hDq, hInit, ?_⟩
  exact ⟨bs, by rw [hBase, hDq], hWr, hBsLen, hBnd, hInitLen, hC, hCl, hIR, hCR, hCa⟩

private theorem decBuf_single_cache_eq {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {b : DecBuf} {bs : List (BitVec 8)} {off : Nat} {w : MemW} {sv : SymVal}
    (hBase : b.base = ab0) (hDq : b.dq = .full)
    (hM : b.Matches bases (.init ab0 .full bs))
    (hLk : lookupCache b.cache off w = some sv) :
    (bs.drop off).take w.bytes = Val.encodeLE w (sv.eval bases) := by
  have hM' : b.Matches bases (.init b.base b.dq bs) := by rw [hBase, hDq]; exact hM
  exact decBuf_cache_slice hM' hLk

private theorem decBuf_single_clean_eq {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {b : DecBuf} {bs sInit : List (BitVec 8)} {off len : Nat}
    (hBase : b.base = ab0) (hLen : b.len = 34800) (hDq : b.dq = .full) (hInit : b.initBs = sInit)
    (hM : b.Matches bases (.init ab0 .full bs))
    (hRange : off + len ≤ 34800) (hCl : isCleanRange b.dirty off len = true) :
    (bs.drop off).take len = (sInit.drop off).take len := by
  have hM' : b.Matches bases (.init b.base b.dq bs) := by rw [hBase, hDq]; exact hM
  have h := decBuf_clean_slice hM' (by omega) hCl
  rw [hInit] at h
  exact h

private theorem step_b380_to_ret
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr ctPtr : BitVec 64} {dqCt : Dfrac}
    {ctBs ct' kBar' kRejPre stack0 : List (BitVec 8)} {rs : RegEnv} {F : SepProp}
    (hCalls : KyberDecReencVCallsOk envCtx dqCt)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCtPtrBnd : ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 34800)
    (hCtLen : ctBs.length = 1568)
    (hCt'Len : ct'.length = 1568)
    (hKBarLen : kBar'.length = 32)
    (hKRejLen : kRejPre.length = 32)
    (hSret : (stack0.drop 128).take 8 = leBytes64 sretPtr)
    (hKBar : (stack0.drop 2624).take 32 = kBar')
    (hCt'In : (stack0.drop 24832).take 1568 = ct')
    (hKRej : (stack0.drop 34560).take 32 = kRejPre)
    (hPost :
      let hCt := sha3_256List ctBs
      let ssGood := shake256List 32 (kBar' ++ hCt)
      let ssRej := shake256List 32 (kRejPre ++ hCt)
      (ptsTo ctPtr dqCt ctBs ∗
       ptsTo sretPtr .full (if ctBs == ct' then ssGood else ssRej) ∗ F) ⊢ post []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 380 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] rs := by
  let hCt := sha3_256List ctBs
  have hHCtLen : hCt.length = 32 :=
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_256List_length ctBs
  let ssRej := shake256List 32 (kRejPre ++ hCt)
  have hSsRejLen : ssRej.length = 32 :=
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.shake256List_length 32 _
  let ssGood := shake256List 32 (kBar' ++ hCt)
  have hSsGoodLen : ssGood.length = 32 :=
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.shake256List_length 32 _
  obtain ⟨kRej0, kRej1, hkRej0, hkRej1, hkRejCat⟩ := split32_word128 hKRejLen
  obtain ⟨hCt0, hCt1, hhCt0, hhCt1, hhCtCat⟩ := split32_word128 hHCtLen
  obtain ⟨kBar0, kBar1, hkBar0, hkBar1, hkBarCat⟩ := split32_word128 hKBarLen
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 | _ => 0#64
  have hSym : ∀ s sv, b380SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) :=
    fun _ _ h => nomatch h
  have hAlloca : ∀ slot sv, b380AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with
    | zero => simp [b380AllocaMap] at h; subst h; rfl
    | succ _ => simp [b380AllocaMap] at h
  have hAb14560 : (ab 0 + 14560#64).toNat + 64 ≤ 2 ^ 64 := by
    have hToNat : (ab 0 + 14560#64).toNat = (ab 0).toNat + 14560 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    omega
  let dVal : Val := .int .w64 0#64
  have hAllEq := fun r1 r2 r3 r4 r5 s1 s3 s5 s7 s9 =>
    b380_b381_run_eq (ab 0) ctPtr sretPtr r1 r2 r3 r4 r5 stack0 s1 s3 s5 s7 s9
      kRej0 kRej1 hCt0 hCt1 kBar0 kBar1
  -- Open block 380
  refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberDecV5_reencV_keptPlan_valid)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 380 (decBlk_lookup (b := 380) (by decide))]
  have hOps380 : (promoteBlock (keptAllocaPlan 34800) 380 (decBlk 380)).ops =
      ((decBlk 380).ops.take 10).map PromotedOp.orig ++
      (PromotedOp.orig (Op.call 2 1 [4, 2, 6]) ::
        ((((decBlk 380).ops.drop 11).take 31).map PromotedOp.orig ++
          (PromotedOp.orig (Op.call 50 1 [12, 14, 10]) ::
            ((((decBlk 380).ops.drop 43).take 41).map PromotedOp.orig ++
              (PromotedOp.orig (Op.call 16 3 [17, 13, 9, 11, 7]) ::
                ((((decBlk 380).ops.drop 85).take 31).map PromotedOp.orig ++
                  (PromotedOp.orig (Op.call 50 1 [15, 13, 9]) ::
                    ((decBlk 380).ops.drop 117).map PromotedOp.orig))))))) := by
    conv_lhs => rw [promoteBlock_ops_empty _ 380 _ rfl rfl, b380_ops_split]
    simp only [List.map_append, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [hOps380]
  -- Segment 1: b380.ops.take 10
  cases hS1 : b380Seg1 (ab 0) ctPtr stack0 with
  | none => have hT := hAllEq 0#64 dVal dVal dVal dVal stack0 stack0 stack0 stack0 stack0; rw [hS1] at hT; simp at hT
  | some p1 => rcases p1 with ⟨e1, db1⟩; cases db1 with
  | nil => have hT := hAllEq 0#64 dVal dVal dVal dVal stack0 stack0 stack0 stack0 stack0; rw [hS1] at hT; simp at hT
  | cons b1 db1' => cases db1' with
  | cons _ _ => have hT := hAllEq 0#64 dVal dVal dVal dVal stack0 stack0 stack0 stack0 stack0; rw [hS1] at hT; simp at hT
  | nil =>
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0] ∗
      (ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F))
    (by rw [interpBufMem_single]; sep_perm) ?_
  have hSargs0 : [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)].reverse =
      ([.ptr 0 34864, .val (.int .w64 ctPtr)] : List SymVal).map (SymVal.eval bases) := rfl
  rw [hSargs0]
  refine arm64WpFuncM_of_stepDecOpsFast (hBases := decBases_single (ab 0) stack0 []) hSym hAlloca hS1
    (decBuf_matches_init_34800 hLen0 (fun _ _ _ h => nomatch h)) ?_
  intro m1 hm1
  obtain ⟨stack0', rfl, _, hBase1, hLenB1, hDq1, hInit1, hM1⟩ := decBuf_single_elim hS1 hm1
  have hSeg1 : [4, 2, 6].map (decEnvGet e1) =
      [.ptr 0 30576, .ptr 0 24832, .val (.int .w64 1568#64)] ∧ b1.dirty = [] := by
    have hT := hAllEq 0#64 dVal dVal dVal dVal stack0 stack0 stack0 stack0 stack0
    rw [hS1] at hT; dsimp only at hT
    split at hT <;> try (simp at hT; done)
    split at hT <;> try (simp at hT; done)
    split at hT <;> try (simp at hT; done)
    split at hT <;> try (simp at hT; done)
    split at hT <;> try (simp at hT; done)
    split at hT <;> try (simp at hT; done)
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    exact ⟨hT.1, hT.2.1⟩
  have hStack0Eq : stack0' = stack0 :=
    decBuf_eq_init_of_dirty_nil hBase1 hDq1 hInit1 hM1 hSeg1.2
  subst stack0'
  -- Call 1: memcpy 1568 B: 24832 -> 30576
  rw [evalPromotedOps_call_cons]
  have hCall1Args : envGetList (e1.map (SymVal.eval bases)) [4, 2, 6] =
      [.int .w64 (ab 0 + 30576#64), .int .w64 (ab 0 + 24832#64), .int .w64 1568#64] := by
    rw [envGetList_map_dec, hSeg1.1]; rfl
  rw [hCall1Args]
  obtain ⟨R1, hSp1, hMg1⟩ := ptsTo_update_disjoint1 (ab 0) stack0 ct' 24832 1568 30576
    (by omega) (by omega) (by omega)
  have hAb30576 : (ab 0 + 30576#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
    have h1 : (ab 0 + 30576#64).toNat = (ab 0).toNat + 30576 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    simp only [BitVec.toNat_ofNat]; omega
  have hAb24832 : (ab 0 + 24832#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
    have h1 : (ab 0 + 24832#64).toNat = (ab 0).toNat + 24832 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    simp only [BitVec.toNat_ofNat]; omega
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full ((stack0.drop 30576).take 1568) ct')
    (hCalls.memcpy_ok _ _) (F := R1 ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) ?_ ?_
  · rw [interpBufMem_single]
    simp only [memcpyFullV4Spec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [hSp1, hCt'In, hCt'Len]
    refine sep_pure_intro_l ⟨by simp [List.length_take, List.length_drop, hLen0],
      by decide, hAb30576, hAb24832⟩ ?_
    sep_perm
  · intro rets1
    simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    refine sep_pure_elim_2 fun hRets1 => ?_
    subst hRets1
    let r1 : BitVec 64 := ab 0 + 30576#64
    let stack1 := updateSlice stack0 30576 ct'
    have hLen1 : stack1.length = 34800 := by
      dsimp only [stack1]; rw [updateSlice_length (by omega), hLen0]
    have hSret1 : (stack1.drop 128).take 8 = leBytes64 sretPtr := by
      rw [updateSlice_slice_disjoint (by omega) (by omega)]; exact hSret
    have hKBar1 : (stack1.drop 2624).take 32 = kBar' := by
      rw [updateSlice_slice_disjoint (by omega) (by omega)]; exact hKBar
    have hCt'1 : (stack1.drop 30576).take 1568 = ct' := updateSlice_slice_eq hCt'Len (by omega)
    have hKRej1 : (stack1.drop 34560).take 32 = kRejPre := by
      rw [updateSlice_slice_disjoint (by omega) (by omega)]; exact hKRej
    -- Segment 2: (b380.ops.drop 11).take 31
    cases hS2 : b380Seg2 (ab 0) r1 e1 stack1 kRej0 kRej1 with
    | none => have hT := hAllEq r1 dVal dVal dVal dVal stack1 stack1 stack1 stack1 stack1; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; simp at hT
    | some p2 => rcases p2 with ⟨e2, db2⟩; cases db2 with
    | nil => have hT := hAllEq r1 dVal dVal dVal dVal stack1 stack1 stack1 stack1 stack1; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; simp at hT
    | cons b2 db2' => cases db2' with
    | cons _ _ => have hT := hAllEq r1 dVal dVal dVal dVal stack1 stack1 stack1 stack1 stack1; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; simp at hT
    | nil =>
    have hStack1Pts : (R1 ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) ∗
        (ptsTo (ab 0 + 30576#64) .full ct' ∗ ptsTo (ab 0 + 24832#64) .full ct') ⊢
        interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack1] ∗
          (ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) := by
      rw [interpBufMem_single]
      rw [hCt'In] at hMg1
      have hM : ptsTo (ab 0) .full stack1 =
          ptsTo (ab 0 + 24832#64) .full ct' ∗ ptsTo (ab 0 + 30576#64) .full ct' ∗ R1 := hMg1.symm
      rw [hM]; sep_perm
    refine Entails.trans hStack1Pts ?_
    have hIR2 : ∀ o w sv, (o, w, sv) ∈
        [(34560, .w128, .val (.v128 kRej0)), (34576, .w128, .val (.v128 kRej1))] →
        o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
        (stack1.drop o).take w.bytes = Val.encodeLE w (sv.eval bases) := by
      intro o w sv hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, rfl, ?_⟩
        have h : (stack1.drop 34560).take 16 = ((stack1.drop 34560).take 32).take 16 := by
          rw [List.take_take]; rfl
        rw [h, hKRej1, hkRej0]; rfl
      · refine ⟨by decide, rfl, ?_⟩
        have h : (stack1.drop 34576).take 16 = (((stack1.drop 34560).take 32).drop 16).take 16 := by
          rw [List.drop_take, List.drop_drop, List.take_take]; rfl
        rw [h, hKRej1, hkRej1]; rfl
    have hEnv2 : (Val.int .w64 r1) :: e1.map (SymVal.eval bases) =
        ((.val (.int .w64 r1) :: e1).map (SymVal.eval bases)) := rfl
    rw [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nil_append, hEnv2]
    refine arm64WpFuncM_of_stepDecOpsFast (hBases := decBases_single (ab 0) stack1 _) hSym hAlloca hS2
      (decBuf_matches_init_34800 hLen1 hIR2) ?_
    intro m2 hm2
    obtain ⟨stack2, rfl, hLen2, hBase2, hLenB2, hDq2, hInit2, hM2⟩ := decBuf_single_elim hS2 hm2
    have hSeg2 :
        [12, 14, 10].map (decEnvGet e2) = [.ptr 0 4288, .ptr 0 34720, .ptr 0 28496] ∧
        lookupCache b2.cache 14560 .w128 = some (.val (.v128 kRej0)) ∧
        lookupCache b2.cache 14576 .w128 = some (.val (.v128 kRej1)) ∧
        lookupCache b2.cache 4288 .w64 = some (.val (.int .w64 ctPtr)) ∧
        lookupCache b2.cache 4296 .w64 = some (.val (.int .w64 1568#64)) ∧
        lookupCache b2.cache 4304 .w64 = some (.val (.int .w64 ctPtr)) ∧
        lookupCache b2.cache 4312 .w64 = some (.val (.int .w64 1568#64)) ∧
        isCleanRange b2.dirty 128 8 = true ∧
        isCleanRange b2.dirty 2624 32 = true ∧
        isCleanRange b2.dirty 30576 1568 = true := by
      have hT := hAllEq r1 dVal dVal dVal dVal stack1 stack1 stack1 stack1 stack1
      rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT
      split at hT <;> try (simp at hT; done)
      split at hT <;> try (simp at hT; done)
      split at hT <;> try (simp at hT; done)
      split at hT <;> try (simp at hT; done)
      split at hT <;> try (simp at hT; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at hT
      rcases hT with ⟨_, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    obtain ⟨hA2, hC2a, hC2b, hD2a, hD2b, hD2c, hD2d, hCl2a, hCl2b, hCl2c⟩ := hSeg2
    have hSret2 : (stack2.drop 128).take 8 = leBytes64 sretPtr := by
      rw [decBuf_single_clean_eq hBase2 hLenB2 hDq2 hInit2 hM2 (by omega) hCl2a]; exact hSret1
    have hKBar2 : (stack2.drop 2624).take 32 = kBar' := by
      rw [decBuf_single_clean_eq hBase2 hLenB2 hDq2 hInit2 hM2 (by omega) hCl2b]; exact hKBar1
    have hCt'2 : (stack2.drop 30576).take 1568 = ct' := by
      rw [decBuf_single_clean_eq hBase2 hLenB2 hDq2 hInit2 hM2 (by omega) hCl2c]; exact hCt'1
    have hKRej2 : (stack2.drop 14560).take 32 = kRejPre := by
      rw [← hkRejCat]
      exact slice32_eq_of_2x16
        (decBuf_single_cache_eq hBase2 hDq2 hM2 hC2a)
        (decBuf_single_cache_eq hBase2 hDq2 hM2 hC2b)
    have hDesc2 : (stack2.drop 4288).take 32 = keccakSlicePairBytes ctPtr ctBs.length ctPtr ctBs.length := by
      rw [hCtLen]; exact slice32_eq_of_4x8
        (decBuf_single_cache_eq hBase2 hDq2 hM2 hD2a)
        (decBuf_single_cache_eq hBase2 hDq2 hM2 hD2b)
        (decBuf_single_cache_eq hBase2 hDq2 hM2 hD2c)
        (decBuf_single_cache_eq hBase2 hDq2 hM2 hD2d)
    -- Call 2: keccak2_136_06: H(ct) -> 34720 & 28496
    rw [evalPromotedOps_call_cons]
    have hCall2Args : envGetList (e2.map (SymVal.eval bases)) [12, 14, 10] =
        [.int .w64 (ab 0 + 4288#64), .int .w64 (ab 0 + 34720#64), .int .w64 (ab 0 + 28496#64)] := by
      rw [envGetList_map_dec, hA2]; rfl
    rw [hCall2Args]
    obtain ⟨R2, hSp2, hMg2⟩ := ptsTo_update_disjoint2 (ab 0) stack2 hCt hCt 4288 32 28496 34720
      (by omega) (by omega) (by omega) (by omega)
    refine arm64WpFuncM_call
      (kyberDecKeccak136_06SingleFullV4Spec 1 .full dqCt ctPtr ctBs
        ((stack2.drop 34720).take 32) ((stack2.drop 28496).take 32))
      (hCalls.keccak136_06_ok _ _ _ _) (F := R2 ∗ ptsToUninit sretPtr 32 ∗ F) ?_ ?_
    · rw [interpBufMem_single]
      simp only [kyberDecKeccak136_06SingleFullV4Spec,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      rw [hSp2, hDesc2, hHCtLen]
      refine sep_pure_intro_l ⟨by omega, by omega,
        by simp [List.length_take, List.length_drop, hLen2],
        by simp [List.length_take, List.length_drop, hLen2]⟩ ?_
      sep_perm
    · intro rets2
      simp only [kyberDecKeccak136_06SingleFullV4Spec, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Val.as64]
      refine sep_pure_elim_4 fun hRets2Len => ?_
      cases rets2 with
      | nil => simp at hRets2Len
      | cons r2 rest2 => cases rest2 with
      | cons _ _ => simp at hRets2Len
      | nil =>
      have hLen2' : (updateSlice stack2 28496 hCt).length = 34800 := by
        rw [updateSlice_length (by omega), hLen2]
      let stack3 := updateSlice (updateSlice stack2 28496 hCt) 34720 hCt
      have hLen3 : stack3.length = 34800 := by
        dsimp only [stack3]; rw [updateSlice_length (by omega), hLen2']
      have hSret3 : (stack3.drop 128).take 8 = leBytes64 sretPtr := by
        rw [updateSlice_slice_disjoint (by omega) (by omega),
          updateSlice_slice_disjoint (by omega) (by omega)]; exact hSret2
      have hKBar3 : (stack3.drop 2624).take 32 = kBar' := by
        rw [updateSlice_slice_disjoint (by omega) (by omega),
          updateSlice_slice_disjoint (by omega) (by omega)]; exact hKBar2
      have hKRej3 : (stack3.drop 14560).take 32 = kRejPre := by
        rw [updateSlice_slice_disjoint (by omega) (by omega),
          updateSlice_slice_disjoint (by omega) (by omega)]; exact hKRej2
      have hCt'3 : (stack3.drop 30576).take 1568 = ct' := by
        rw [updateSlice_slice_disjoint (by omega) (by omega),
          updateSlice_slice_disjoint (by omega) (by omega)]; exact hCt'2
      have hHCt3 : (stack3.drop 34720).take 32 = hCt :=
        updateSlice_slice_eq hHCtLen (by rw [updateSlice_length (by omega)]; omega)
      -- Segment 3: ((b380.ops.drop 43).take 41)
      cases hS3 : b380Seg3 (ab 0) r2 e2 stack3 hCt0 hCt1 with
      | none => have hT := hAllEq r1 r2 dVal dVal dVal stack1 stack3 stack3 stack3 stack3; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; simp at hT
      | some p3 => rcases p3 with ⟨e3, db3⟩; cases db3 with
      | nil => have hT := hAllEq r1 r2 dVal dVal dVal stack1 stack3 stack3 stack3 stack3; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; simp at hT
      | cons b3 db3' => cases db3' with
      | cons _ _ => have hT := hAllEq r1 r2 dVal dVal dVal stack1 stack3 stack3 stack3 stack3; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; simp at hT
      | nil =>
      have hStack3Pts : (R2 ∗ ptsToUninit sretPtr 32 ∗ F) ∗
          (ptsTo (ab 0 + 4288#64) .full (keccakSlicePairBytes ctPtr ctBs.length ctPtr ctBs.length) ∗
           ptsTo ctPtr dqCt ctBs ∗ ptsTo (ab 0 + 34720#64) .full hCt ∗ ptsTo (ab 0 + 28496#64) .full hCt) ⊢
          interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack3] ∗
            (ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) := by
        rw [interpBufMem_single]
        rw [hDesc2] at hMg2
        have hM : ptsTo (ab 0) .full stack3 =
            ptsTo (ab 0 + 4288#64) .full (keccakSlicePairBytes ctPtr ctBs.length ctPtr ctBs.length) ∗
            ptsTo (ab 0 + 28496#64) .full hCt ∗ ptsTo (ab 0 + 34720#64) .full hCt ∗ R2 := hMg2.symm
        rw [hM]; sep_perm
      refine Entails.trans hStack3Pts ?_
      have hIR3 : ∀ o w sv, (o, w, sv) ∈
          [(34720, .w128, .val (.v128 hCt0)), (34736, .w128, .val (.v128 hCt1))] →
          o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
          (stack3.drop o).take w.bytes = Val.encodeLE w (sv.eval bases) := by
        intro o w sv hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, rfl, ?_⟩
          have h : (stack3.drop 34720).take 16 = ((stack3.drop 34720).take 32).take 16 := by
            rw [List.take_take]; rfl
          rw [h, hHCt3, hhCt0]; rfl
        · refine ⟨by decide, rfl, ?_⟩
          have h : (stack3.drop 34736).take 16 = (((stack3.drop 34720).take 32).drop 16).take 16 := by
            rw [List.drop_take, List.drop_drop, List.take_take]; rfl
          rw [h, hHCt3, hhCt1]; rfl
      have hEnv3 : r2 :: e2.map (SymVal.eval bases) = ((.val r2 :: e2).map (SymVal.eval bases)) := rfl
      rw [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nil_append, hEnv3]
      refine arm64WpFuncM_of_stepDecOpsFast (hBases := decBases_single (ab 0) stack3 _) hSym hAlloca hS3
        (decBuf_matches_init_34800 hLen3 hIR3) ?_
      intro m3 hm3
      obtain ⟨stack4, rfl, hLen4, hBase3, hLenB3, hDq3, hInit3, hM3⟩ := decBuf_single_elim hS3 hm3
      have hSeg3 :
          [17, 13, 9, 11, 7].map (decEnvGet e3) =
            [.ptr 0 4288, .ptr 0 34496, .val (.int .w64 32#64), .ptr 0 28496, .val (.int .w64 32#64)] ∧
          lookupCache b3.cache 14592 .w128 = some (.val (.v128 hCt0)) ∧
          lookupCache b3.cache 14608 .w128 = some (.val (.v128 hCt1)) ∧
          lookupCache b3.cache 4288 .w64 = some (.ptr 0 14560) ∧
          lookupCache b3.cache 4296 .w64 = some (.val (.int .w64 64#64)) ∧
          lookupCache b3.cache 4304 .w64 = some (.ptr 0 14560) ∧
          lookupCache b3.cache 4312 .w64 = some (.val (.int .w64 64#64)) ∧
          isCleanRange b3.dirty 128 8 = true ∧
          isCleanRange b3.dirty 2624 32 = true ∧
          isCleanRange b3.dirty 14560 32 = true ∧
          isCleanRange b3.dirty 30576 1568 = true := by
        have hT := hAllEq r1 r2 dVal dVal dVal stack1 stack3 stack3 stack3 stack3
        rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT
        split at hT <;> try (simp at hT; done)
        split at hT <;> try (simp at hT; done)
        split at hT <;> try (simp at hT; done)
        split at hT <;> try (simp at hT; done)
        simp only [Option.some.injEq, Prod.mk.injEq] at hT
        rcases hT with ⟨_, _, _, _, _, _, _, _, _, _, _, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
      obtain ⟨hA3, hC3a, hC3b, hD3a, hD3b, hD3c, hD3d, hCl3a, hCl3b, hCl3c, hCl3d⟩ := hSeg3
      have hSret4 : (stack4.drop 128).take 8 = leBytes64 sretPtr := by
        rw [decBuf_single_clean_eq hBase3 hLenB3 hDq3 hInit3 hM3 (by omega) hCl3a]; exact hSret3
      have hKBar4 : (stack4.drop 2624).take 32 = kBar' := by
        rw [decBuf_single_clean_eq hBase3 hLenB3 hDq3 hInit3 hM3 (by omega) hCl3b]; exact hKBar3
      have hKRej4 : (stack4.drop 14560).take 32 = kRejPre := by
        rw [decBuf_single_clean_eq hBase3 hLenB3 hDq3 hInit3 hM3 (by omega) hCl3c]; exact hKRej3
      have hCt'4 : (stack4.drop 30576).take 1568 = ct' := by
        rw [decBuf_single_clean_eq hBase3 hLenB3 hDq3 hInit3 hM3 (by omega) hCl3d]; exact hCt'3
      have hIn3 : (stack4.drop 14560).take 64 = kRejPre ++ hCt := by
        have hHCt4 : (stack4.drop 14592).take 32 = hCt := by
          rw [← hhCtCat]
          exact slice32_eq_of_2x16
            (decBuf_single_cache_eq hBase3 hDq3 hM3 hC3a)
            (decBuf_single_cache_eq hBase3 hDq3 hM3 hC3b)
        exact slice_concat (n1 := 32) (n2 := 32) hKRej4 hHCt4
      have hDesc3 : (stack4.drop 4288).take 32 =
          keccakSlicePairBytes (ab 0 + 14560#64) (kRejPre ++ hCt).length (ab 0 + 14560#64) (kRejPre ++ hCt).length := by
        have hL64 : (kRejPre ++ hCt).length = 64 := by simp [hKRejLen, hHCtLen]
        rw [hL64]; exact slice32_eq_of_4x8
          (decBuf_single_cache_eq hBase3 hDq3 hM3 hD3a)
          (decBuf_single_cache_eq hBase3 hDq3 hM3 hD3b)
          (decBuf_single_cache_eq hBase3 hDq3 hM3 hD3c)
          (decBuf_single_cache_eq hBase3 hDq3 hM3 hD3d)
      -- Call 3: keccak2_136_1f: ssRej = SHAKE256(kRejPre ++ hCt, 32) -> 34496 & 28496
      rw [evalPromotedOps_call_cons]
      have hCall3Args : envGetList (e3.map (SymVal.eval bases)) [17, 13, 9, 11, 7] =
          [.int .w64 (ab 0 + 4288#64), .int .w64 (ab 0 + 34496#64), .int .w64 32#64,
           .int .w64 (ab 0 + 28496#64), .int .w64 32#64] := by
        rw [envGetList_map_dec, hA3]; rfl
      rw [hCall3Args]
      obtain ⟨R3, hSp3, hMg3⟩ := ptsTo_update_disjoint3 (ab 0) stack4 ssRej ssRej 4288 32 14560 64 28496 34496
        (by omega) (by omega) (by omega) (by omega) (by omega)
      refine arm64WpFuncM_call
        (kyberDecKeccak136_1fSingleFullV4Spec 3 32 .full .full (ab 0 + 14560#64) (kRejPre ++ hCt)
          ((stack4.drop 34496).take 32) ((stack4.drop 28496).take 32))
        (hCalls.keccak136_1f_32_ok _ _ _ _) (F := R3 ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) ?_ ?_
      · rw [interpBufMem_single]
        simp only [kyberDecKeccak136_1fSingleFullV4Spec,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        rw [hSp3, hDesc3, hIn3, hSsRejLen]
        have hL64 : (kRejPre ++ hCt).length = 64 := by simp [hKRejLen, hHCtLen]
        refine sep_pure_intro_l ?_ (by sep_perm)
        simp only [List.length_take, List.length_drop, hLen4, hL64]
        exact ⟨by decide, by decide, by decide, by decide, hAb14560, by decide, by decide⟩
      · intro rets3
        simp only [kyberDecKeccak136_1fSingleFullV4Spec, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Val.as64]
        refine sep_pure_elim_4 fun hRets3Len => ?_
        cases rets3 with
        | nil => simp at hRets3Len
        | cons r3 rest3 => cases rest3 with
        | cons _ _ => simp at hRets3Len
        | nil =>
        have hLen4' : (updateSlice stack4 28496 ssRej).length = 34800 := by
          rw [updateSlice_length (by omega), hLen4]
        let stack5 := updateSlice (updateSlice stack4 28496 ssRej) 34496 ssRej
        have hLen5 : stack5.length = 34800 := by
          dsimp only [stack5]; rw [updateSlice_length (by omega), hLen4']
        have hSret5 : (stack5.drop 128).take 8 = leBytes64 sretPtr := by
          rw [updateSlice_slice_disjoint (by omega) (by omega),
            updateSlice_slice_disjoint (by omega) (by omega)]; exact hSret4
        have hKBar5 : (stack5.drop 2624).take 32 = kBar' := by
          rw [updateSlice_slice_disjoint (by omega) (by omega),
            updateSlice_slice_disjoint (by omega) (by omega)]; exact hKBar4
        have hCt'5 : (stack5.drop 30576).take 1568 = ct' := by
          rw [updateSlice_slice_disjoint (by omega) (by omega),
            updateSlice_slice_disjoint (by omega) (by omega)]; exact hCt'4
        have hSsRej5 : (stack5.drop 34496).take 32 = ssRej :=
          updateSlice_slice_eq hSsRejLen (by rw [updateSlice_length (by omega)]; omega)
        -- Segment 4: ((b380.ops.drop 85).take 31)
        cases hS4 : b380Seg4 (ab 0) r3 e3 stack5 kBar0 kBar1 with
        | none => have hT := hAllEq r1 r2 r3 dVal dVal stack1 stack3 stack5 stack5 stack5; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; simp at hT
        | some p4 => rcases p4 with ⟨e4, db4⟩; cases db4 with
        | nil => have hT := hAllEq r1 r2 r3 dVal dVal stack1 stack3 stack5 stack5 stack5; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; simp at hT
        | cons b4 db4' => cases db4' with
        | cons _ _ => have hT := hAllEq r1 r2 r3 dVal dVal stack1 stack3 stack5 stack5 stack5; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; simp at hT
        | nil =>
        have hStack5Pts : (R3 ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) ∗
            (ptsTo (ab 0 + 4288#64) .full (keccakSlicePairBytes (ab 0 + 14560#64) (kRejPre ++ hCt).length
                (ab 0 + 14560#64) (kRejPre ++ hCt).length) ∗
             ptsTo (ab 0 + 14560#64) .full (kRejPre ++ hCt) ∗
             ptsTo (ab 0 + 34496#64) .full ssRej ∗ ptsTo (ab 0 + 28496#64) .full ssRej) ⊢
            interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack5] ∗
              (ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) := by
          rw [interpBufMem_single]
          rw [hDesc3, hIn3] at hMg3
          have hM : ptsTo (ab 0) .full stack5 =
              ptsTo (ab 0 + 4288#64) .full (keccakSlicePairBytes (ab 0 + 14560#64) (kRejPre ++ hCt).length
                  (ab 0 + 14560#64) (kRejPre ++ hCt).length) ∗
              ptsTo (ab 0 + 14560#64) .full (kRejPre ++ hCt) ∗
              ptsTo (ab 0 + 28496#64) .full ssRej ∗ ptsTo (ab 0 + 34496#64) .full ssRej ∗ R3 := hMg3.symm
          rw [hM]; sep_perm
        refine Entails.trans hStack5Pts ?_
        have hIR4 : ∀ o w sv, (o, w, sv) ∈
            [(2624, .w128, .val (.v128 kBar0)), (2640, .w128, .val (.v128 kBar1))] →
            o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
            (stack5.drop o).take w.bytes = Val.encodeLE w (sv.eval bases) := by
          intro o w sv hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
          rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · refine ⟨by decide, rfl, ?_⟩
            have h : (stack5.drop 2624).take 16 = ((stack5.drop 2624).take 32).take 16 := by
              rw [List.take_take]; rfl
            rw [h, hKBar5, hkBar0]; rfl
          · refine ⟨by decide, rfl, ?_⟩
            have h : (stack5.drop 2640).take 16 = (((stack5.drop 2624).take 32).drop 16).take 16 := by
              rw [List.drop_take, List.drop_drop, List.take_take]; rfl
            rw [h, hKBar5, hkBar1]; rfl
        have hEnv4 : r3 :: e3.map (SymVal.eval bases) = ((.val r3 :: e3).map (SymVal.eval bases)) := rfl
        rw [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nil_append, hEnv4]
        refine arm64WpFuncM_of_stepDecOpsFast (hBases := decBases_single (ab 0) stack5 _) hSym hAlloca hS4
          (decBuf_matches_init_34800 hLen5 hIR4) ?_
        intro m4 hm4
        obtain ⟨stack6, rfl, hLen6, hBase4, hLenB4, hDq4, hInit4, hM4⟩ := decBuf_single_elim hS4 hm4
        have hSeg4 :
            [15, 13, 9].map (decEnvGet e4) = [.ptr 0 4288, .ptr 0 34752, .ptr 0 28496] ∧
            lookupCache b4.cache 14560 .w128 = some (.val (.v128 kBar0)) ∧
            lookupCache b4.cache 14576 .w128 = some (.val (.v128 kBar1)) ∧
            lookupCache b4.cache 4288 .w64 = some (.val (.int .w64 ctPtr)) ∧
            lookupCache b4.cache 4296 .w64 = some (.val (.int .w64 1568#64)) ∧
            lookupCache b4.cache 4304 .w64 = some (.val (.int .w64 ctPtr)) ∧
            lookupCache b4.cache 4312 .w64 = some (.val (.int .w64 1568#64)) ∧
            isCleanRange b4.dirty 128 8 = true ∧
            isCleanRange b4.dirty 30576 1568 = true ∧
            isCleanRange b4.dirty 34496 32 = true := by
          have hT := hAllEq r1 r2 r3 dVal dVal stack1 stack3 stack5 stack5 stack5
          rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT
          split at hT <;> try (simp at hT; done)
          split at hT <;> try (simp at hT; done)
          split at hT <;> try (simp at hT; done)
          simp only [Option.some.injEq, Prod.mk.injEq] at hT
          rcases hT with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
        obtain ⟨hA4, hC4a, hC4b, hD4a, hD4b, hD4c, hD4d, hCl4a, hCl4b, hCl4c⟩ := hSeg4
        have hSret6 : (stack6.drop 128).take 8 = leBytes64 sretPtr := by
          rw [decBuf_single_clean_eq hBase4 hLenB4 hDq4 hInit4 hM4 (by omega) hCl4a]; exact hSret5
        have hCt'6 : (stack6.drop 30576).take 1568 = ct' := by
          rw [decBuf_single_clean_eq hBase4 hLenB4 hDq4 hInit4 hM4 (by omega) hCl4b]; exact hCt'5
        have hSsRej6 : (stack6.drop 34496).take 32 = ssRej := by
          rw [decBuf_single_clean_eq hBase4 hLenB4 hDq4 hInit4 hM4 (by omega) hCl4c]; exact hSsRej5
        have hKBar6 : (stack6.drop 14560).take 32 = kBar' := by
          rw [← hkBarCat]
          exact slice32_eq_of_2x16
            (decBuf_single_cache_eq hBase4 hDq4 hM4 hC4a)
            (decBuf_single_cache_eq hBase4 hDq4 hM4 hC4b)
        have hDesc4 : (stack6.drop 4288).take 32 = keccakSlicePairBytes ctPtr ctBs.length ctPtr ctBs.length := by
          rw [hCtLen]; exact slice32_eq_of_4x8
            (decBuf_single_cache_eq hBase4 hDq4 hM4 hD4a)
            (decBuf_single_cache_eq hBase4 hDq4 hM4 hD4b)
            (decBuf_single_cache_eq hBase4 hDq4 hM4 hD4c)
            (decBuf_single_cache_eq hBase4 hDq4 hM4 hD4d)
        -- Call 4: keccak2_136_06: H(ct) -> 34752 & 28496
        rw [evalPromotedOps_call_cons]
        have hCall4Args : envGetList (e4.map (SymVal.eval bases)) [15, 13, 9] =
            [.int .w64 (ab 0 + 4288#64), .int .w64 (ab 0 + 34752#64), .int .w64 (ab 0 + 28496#64)] := by
          rw [envGetList_map_dec, hA4]; rfl
        rw [hCall4Args]
        obtain ⟨R4, hSp4, hMg4⟩ := ptsTo_update_disjoint2 (ab 0) stack6 hCt hCt 4288 32 28496 34752
          (by omega) (by omega) (by omega) (by omega)
        refine arm64WpFuncM_call
          (kyberDecKeccak136_06SingleFullV4Spec 1 .full dqCt ctPtr ctBs
            ((stack6.drop 34752).take 32) ((stack6.drop 28496).take 32))
          (hCalls.keccak136_06_ok _ _ _ _) (F := R4 ∗ ptsToUninit sretPtr 32 ∗ F) ?_ ?_
        · rw [interpBufMem_single]
          simp only [kyberDecKeccak136_06SingleFullV4Spec,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [hSp4, hDesc4, hHCtLen]
          refine sep_pure_intro_l ⟨by omega, by omega,
            by simp [List.length_take, List.length_drop, hLen6],
            by simp [List.length_take, List.length_drop, hLen6]⟩ ?_
          sep_perm
        · intro rets4
          simp only [kyberDecKeccak136_06SingleFullV4Spec, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, Val.as64]
          refine sep_pure_elim_4 fun hRets4Len => ?_
          cases rets4 with
          | nil => simp at hRets4Len
          | cons r4 rest4 => cases rest4 with
          | cons _ _ => simp at hRets4Len
          | nil =>
          have hLen6' : (updateSlice stack6 28496 hCt).length = 34800 := by
            rw [updateSlice_length (by omega), hLen6]
          let stack7 := updateSlice (updateSlice stack6 28496 hCt) 34752 hCt
          have hLen7 : stack7.length = 34800 := by
            dsimp only [stack7]; rw [updateSlice_length (by omega), hLen6']
          have hSret7 : (stack7.drop 128).take 8 = leBytes64 sretPtr := by
            rw [updateSlice_slice_disjoint (by omega) (by omega),
              updateSlice_slice_disjoint (by omega) (by omega)]; exact hSret6
          have hKBar7 : (stack7.drop 14560).take 32 = kBar' := by
            rw [updateSlice_slice_disjoint (by omega) (by omega),
              updateSlice_slice_disjoint (by omega) (by omega)]; exact hKBar6
          have hCt'7 : (stack7.drop 30576).take 1568 = ct' := by
            rw [updateSlice_slice_disjoint (by omega) (by omega),
              updateSlice_slice_disjoint (by omega) (by omega)]; exact hCt'6
          have hSsRej7 : (stack7.drop 34496).take 32 = ssRej := by
            rw [updateSlice_slice_disjoint (by omega) (by omega),
              updateSlice_slice_disjoint (by omega) (by omega)]; exact hSsRej6
          have hHCt7 : (stack7.drop 34752).take 32 = hCt :=
            updateSlice_slice_eq hHCtLen (by rw [updateSlice_length (by omega)]; omega)
          -- Segment 5: (b380.ops.drop 117) -> br 381
          cases hS5 : b380Seg5 (ab 0) r4 e4 stack7 hCt0 hCt1 with
          | none => have hT := hAllEq r1 r2 r3 r4 dVal stack1 stack3 stack5 stack7 stack7; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; simp at hT
          | some p5 => rcases p5 with ⟨e5, db5⟩; cases db5 with
          | nil => have hT := hAllEq r1 r2 r3 r4 dVal stack1 stack3 stack5 stack7 stack7; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; simp at hT
          | cons b5 db5' => cases db5' with
          | cons _ _ => have hT := hAllEq r1 r2 r3 r4 dVal stack1 stack3 stack5 stack7 stack7; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; simp at hT
          | nil =>
          have hStack7Pts : (R4 ∗ ptsToUninit sretPtr 32 ∗ F) ∗
              (ptsTo (ab 0 + 4288#64) .full (keccakSlicePairBytes ctPtr ctBs.length ctPtr ctBs.length) ∗
               ptsTo ctPtr dqCt ctBs ∗ ptsTo (ab 0 + 34752#64) .full hCt ∗ ptsTo (ab 0 + 28496#64) .full hCt) ⊢
              interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack7] ∗
                (ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) := by
            rw [interpBufMem_single]
            rw [hDesc4] at hMg4
            have hM : ptsTo (ab 0) .full stack7 =
                ptsTo (ab 0 + 4288#64) .full (keccakSlicePairBytes ctPtr ctBs.length ctPtr ctBs.length) ∗
                ptsTo (ab 0 + 28496#64) .full hCt ∗ ptsTo (ab 0 + 34752#64) .full hCt ∗ R4 := hMg4.symm
            rw [hM]; sep_perm
          refine Entails.trans hStack7Pts ?_
          have hIR5 : ∀ o w sv, (o, w, sv) ∈
              [(34752, .w128, .val (.v128 hCt0)), (34768, .w128, .val (.v128 hCt1))] →
              o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
              (stack7.drop o).take w.bytes = Val.encodeLE w (sv.eval bases) := by
            intro o w sv hMem
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
            rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · refine ⟨by decide, rfl, ?_⟩
              have h : (stack7.drop 34752).take 16 = ((stack7.drop 34752).take 32).take 16 := by
                rw [List.take_take]; rfl
              rw [h, hHCt7, hhCt0]; rfl
            · refine ⟨by decide, rfl, ?_⟩
              have h : (stack7.drop 34768).take 16 = (((stack7.drop 34752).take 32).drop 16).take 16 := by
                rw [List.drop_take, List.drop_drop, List.take_take]; rfl
              rw [h, hHCt7, hhCt1]; rfl
          have hEnv5 : r4 :: e4.map (SymVal.eval bases) = ((.val r4 :: e4).map (SymVal.eval bases)) := rfl
          rw [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nil_append, hEnv5]
          have hApp5 : ((decBlk 380).ops.drop 117).map PromotedOp.orig =
              ((decBlk 380).ops.drop 117).map PromotedOp.orig ++ [] := by simp
          rw [hApp5]
          refine arm64WpFuncM_of_stepDecOpsFast (hBases := decBases_single (ab 0) stack7 _) hSym hAlloca hS5
            (decBuf_matches_init_34800 hLen7 hIR5) ?_
          intro m5 hm5
          obtain ⟨stack7', rfl, _, hBase5, hLenB5, hDq5, hInit5, hM5⟩ := decBuf_single_elim hS5 hm5
          have hSeg5 :
              [1, 0, 54, 102, 5, 2, 52].map (decEnvGet e5) =
                [.ptr 0 4096, .ptr 0 32768, .ptr 0 14560, .val (.int .w64 ctPtr),
                 .val (.v128 hCt0), .val (.v128 hCt1), .val (.int .w64 64#64)] ∧
              b5.dirty = [] := by
            have hT := hAllEq r1 r2 r3 r4 dVal stack1 stack3 stack5 stack7 stack7
            rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT
            split at hT <;> try (simp at hT; done)
            split at hT <;> try (simp at hT; done)
            simp only [Option.some.injEq, Prod.mk.injEq] at hT
            rcases hT with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, a1, a2, _⟩
            exact ⟨a1, a2⟩
          have hStack7Eq : stack7' = stack7 :=
            decBuf_eq_init_of_dirty_nil hBase5 hDq5 hInit5 hM5 hSeg5.2
          subst stack7'
          simp only [evalPromotedOps, b380_term_eq, evalPromotedTerm, arm64WpFuncM_ret]
          have hBr381Args : envGetList (e5.map (SymVal.eval bases)) [1, 0, 54, 102, 5, 2, 52] =
              [.int .w64 (ab 0 + 4096#64), .int .w64 (ab 0 + 32768#64), .int .w64 (ab 0 + 14560#64),
               .int .w64 ctPtr, .v128 hCt0, .v128 hCt1, .int .w64 64#64] := by
            rw [envGetList_map_dec, hSeg5.1]; rfl
          rw [hBr381Args]
          -- Open block 381
          refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberDecV5_reencV_keptPlan_valid)
          rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 381 (decBlk_lookup (b := 381) (by decide))]
          have hOps381 : (promoteBlock (keptAllocaPlan 34800) 381 (decBlk 381)).ops =
              ((decBlk 381).ops.take 28).map PromotedOp.orig ++
              (PromotedOp.orig (Op.call 16 3 [17, 15, 11, 13, 7]) ::
                ((((decBlk 381).ops.drop 29).take 17).map PromotedOp.orig ++
                  [PromotedOp.orig (Op.call 51 4 [12, 4, 2, 10, 0, 8, 6])])) := by
            conv_lhs => rw [promoteBlock_ops_empty _ 381 _ rfl rfl, b381_ops_split]
            simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              List.cons_append, List.nil_append]
          rw [hOps381]
          -- Segment 6: b381.ops.take 28
          cases hS6 : b381Seg1 (ab 0) ctPtr stack7 hCt0 hCt1 with
          | none => have hT := hAllEq r1 r2 r3 r4 dVal stack1 stack3 stack5 stack7 stack7; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT; rw [hS6] at hT; simp at hT
          | some p6 => rcases p6 with ⟨e6, db6⟩; cases db6 with
          | nil => have hT := hAllEq r1 r2 r3 r4 dVal stack1 stack3 stack5 stack7 stack7; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT; rw [hS6] at hT; simp at hT
          | cons b6 db6' => cases db6' with
          | cons _ _ => have hT := hAllEq r1 r2 r3 r4 dVal stack1 stack3 stack5 stack7 stack7; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT; rw [hS6] at hT; simp at hT
          | nil =>
          have hSargs381 :
              ([.int .w64 (ab 0 + 4096#64), .int .w64 (ab 0 + 32768#64), .int .w64 (ab 0 + 14560#64),
                .int .w64 ctPtr, .v128 hCt0, .v128 hCt1, .int .w64 64#64] : List Val).reverse =
              ([.ptr 0 4096, .ptr 0 32768, .ptr 0 14560, .val (.int .w64 ctPtr),
                .val (.v128 hCt0), .val (.v128 hCt1), .val (.int .w64 64#64)] : List SymVal).reverse.map
                (SymVal.eval bases) := rfl
          rw [hSargs381]
          refine arm64WpFuncM_of_stepDecOpsFast (hBases := decBases_single (ab 0) stack7 []) hSym hAlloca hS6
            (decBuf_matches_init_34800 hLen7 (fun _ _ _ h => nomatch h)) ?_
          intro m6 hm6
          obtain ⟨stack8, rfl, hLen8, hBase6, hLenB6, hDq6, hInit6, hM6⟩ := decBuf_single_elim hS6 hm6
          have hSeg6 :
              [17, 15, 11, 13, 7].map (decEnvGet e6) =
                [.ptr 0 4288, .ptr 0 34528, .val (.int .w64 32#64), .ptr 0 28496, .val (.int .w64 32#64)] ∧
              lookupCache b6.cache 14592 .w128 = some (.val (.v128 hCt0)) ∧
              lookupCache b6.cache 14608 .w128 = some (.val (.v128 hCt1)) ∧
              lookupCache b6.cache 4288 .w64 = some (.ptr 0 14560) ∧
              lookupCache b6.cache 4296 .w64 = some (.val (.int .w64 64#64)) ∧
              lookupCache b6.cache 4304 .w64 = some (.ptr 0 14560) ∧
              lookupCache b6.cache 4312 .w64 = some (.val (.int .w64 64#64)) ∧
              isCleanRange b6.dirty 128 8 = true ∧
              isCleanRange b6.dirty 14560 32 = true ∧
              isCleanRange b6.dirty 30576 1568 = true ∧
              isCleanRange b6.dirty 34496 32 = true := by
            have hT := hAllEq r1 r2 r3 r4 dVal stack1 stack3 stack5 stack7 stack7
            rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT; rw [hS6] at hT; dsimp only at hT
            split at hT <;> try (simp at hT; done)
            simp only [Option.some.injEq, Prod.mk.injEq] at hT
            rcases hT with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, _, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
          obtain ⟨hA6, hC6a, hC6b, hD6a, hD6b, hD6c, hD6d, hCl6a, hCl6b, hCl6c, hCl6d⟩ := hSeg6
          have hSret8 : (stack8.drop 128).take 8 = leBytes64 sretPtr := by
            rw [decBuf_single_clean_eq hBase6 hLenB6 hDq6 hInit6 hM6 (by omega) hCl6a]; exact hSret7
          have hKBar8 : (stack8.drop 14560).take 32 = kBar' := by
            rw [decBuf_single_clean_eq hBase6 hLenB6 hDq6 hInit6 hM6 (by omega) hCl6b]; exact hKBar7
          have hCt'8 : (stack8.drop 30576).take 1568 = ct' := by
            rw [decBuf_single_clean_eq hBase6 hLenB6 hDq6 hInit6 hM6 (by omega) hCl6c]; exact hCt'7
          have hSsRej8 : (stack8.drop 34496).take 32 = ssRej := by
            rw [decBuf_single_clean_eq hBase6 hLenB6 hDq6 hInit6 hM6 (by omega) hCl6d]; exact hSsRej7
          have hIn6 : (stack8.drop 14560).take 64 = kBar' ++ hCt := by
            have hHCt8 : (stack8.drop 14592).take 32 = hCt := by
              rw [← hhCtCat]
              exact slice32_eq_of_2x16
                (decBuf_single_cache_eq hBase6 hDq6 hM6 hC6a)
                (decBuf_single_cache_eq hBase6 hDq6 hM6 hC6b)
            exact slice_concat (n1 := 32) (n2 := 32) hKBar8 hHCt8
          have hDesc6 : (stack8.drop 4288).take 32 =
              keccakSlicePairBytes (ab 0 + 14560#64) (kBar' ++ hCt).length (ab 0 + 14560#64) (kBar' ++ hCt).length := by
            have hL64 : (kBar' ++ hCt).length = 64 := by simp [hKBarLen, hHCtLen]
            rw [hL64]; exact slice32_eq_of_4x8
              (decBuf_single_cache_eq hBase6 hDq6 hM6 hD6a)
              (decBuf_single_cache_eq hBase6 hDq6 hM6 hD6b)
              (decBuf_single_cache_eq hBase6 hDq6 hM6 hD6c)
              (decBuf_single_cache_eq hBase6 hDq6 hM6 hD6d)
          -- Call 5: keccak2_136_1f: ssGood = SHAKE256(kBar' ++ hCt, 32) -> 34528 & 28496
          rw [evalPromotedOps_call_cons]
          have hCall5Args : envGetList (e6.map (SymVal.eval bases)) [17, 15, 11, 13, 7] =
              [.int .w64 (ab 0 + 4288#64), .int .w64 (ab 0 + 34528#64), .int .w64 32#64,
               .int .w64 (ab 0 + 28496#64), .int .w64 32#64] := by
            rw [envGetList_map_dec, hA6]; rfl
          rw [hCall5Args]
          obtain ⟨R5, hSp5, hMg5⟩ := ptsTo_update_disjoint3 (ab 0) stack8 ssGood ssGood 4288 32 14560 64 28496 34528
            (by omega) (by omega) (by omega) (by omega) (by omega)
          refine arm64WpFuncM_call
            (kyberDecKeccak136_1fSingleFullV4Spec 3 32 .full .full (ab 0 + 14560#64) (kBar' ++ hCt)
              ((stack8.drop 34528).take 32) ((stack8.drop 28496).take 32))
            (hCalls.keccak136_1f_32_ok _ _ _ _) (F := R5 ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) ?_ ?_
          · rw [interpBufMem_single]
            simp only [kyberDecKeccak136_1fSingleFullV4Spec,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            rw [hSp5, hDesc6, hIn6, hSsGoodLen]
            have hL64 : (kBar' ++ hCt).length = 64 := by simp [hKBarLen, hHCtLen]
            refine sep_pure_intro_l ?_ (by sep_perm)
            simp only [List.length_take, List.length_drop, hLen8, hL64]
            exact ⟨by decide, by decide, by decide, by decide, hAb14560, by decide, by decide⟩
          · intro rets5
            simp only [kyberDecKeccak136_1fSingleFullV4Spec, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine sep_pure_elim_4 fun hRets5Len => ?_
            cases rets5 with
            | nil => simp at hRets5Len
            | cons r5 rest5 => cases rest5 with
            | cons _ _ => simp at hRets5Len
            | nil =>
            have hLen8' : (updateSlice stack8 28496 ssGood).length = 34800 := by
              rw [updateSlice_length (by omega), hLen8]
            let stack9 := updateSlice (updateSlice stack8 28496 ssGood) 34528 ssGood
            have hLen9 : stack9.length = 34800 := by
              dsimp only [stack9]; rw [updateSlice_length (by omega), hLen8']
            have hSret9 : (stack9.drop 128).take 8 = leBytes64 sretPtr := by
              rw [updateSlice_slice_disjoint (by omega) (by omega),
                updateSlice_slice_disjoint (by omega) (by omega)]; exact hSret8
            have hCt'9 : (stack9.drop 30576).take 1568 = ct' := by
              rw [updateSlice_slice_disjoint (by omega) (by omega),
                updateSlice_slice_disjoint (by omega) (by omega)]; exact hCt'8
            have hSsRej9 : (stack9.drop 34496).take 32 = ssRej := by
              rw [updateSlice_slice_disjoint (by omega) (by omega),
                updateSlice_slice_disjoint (by omega) (by omega)]; exact hSsRej8
            have hSsGood9 : (stack9.drop 34528).take 32 = ssGood :=
              updateSlice_slice_eq hSsGoodLen (by rw [updateSlice_length (by omega)]; omega)
            -- Segment 7: ((b381.ops.drop 29).take 17) -> Call 6 (ct_compare_select_ss) -> ret []
            cases hS7 : b381Seg2 (ab 0) sretPtr r5 e6 stack9 with
            | none => have hT := hAllEq r1 r2 r3 r4 r5 stack1 stack3 stack5 stack7 stack9; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT; rw [hS6] at hT; dsimp only at hT; rw [hS7] at hT; simp at hT
            | some p7 => rcases p7 with ⟨e7, db7⟩; cases db7 with
            | nil => have hT := hAllEq r1 r2 r3 r4 r5 stack1 stack3 stack5 stack7 stack9; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT; rw [hS6] at hT; dsimp only at hT; rw [hS7] at hT; simp at hT
            | cons b7 db7' => cases db7' with
            | cons _ _ => have hT := hAllEq r1 r2 r3 r4 r5 stack1 stack3 stack5 stack7 stack9; rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT; rw [hS6] at hT; dsimp only at hT; rw [hS7] at hT; simp at hT
            | nil =>
            have hStack9Pts : (R5 ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) ∗
                (ptsTo (ab 0 + 4288#64) .full (keccakSlicePairBytes (ab 0 + 14560#64) (kBar' ++ hCt).length
                    (ab 0 + 14560#64) (kBar' ++ hCt).length) ∗
                 ptsTo (ab 0 + 14560#64) .full (kBar' ++ hCt) ∗
                 ptsTo (ab 0 + 34528#64) .full ssGood ∗ ptsTo (ab 0 + 28496#64) .full ssGood) ⊢
                interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack9] ∗
                  (ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F) := by
              rw [interpBufMem_single]
              rw [hDesc6, hIn6] at hMg5
              have hM : ptsTo (ab 0) .full stack9 =
                  ptsTo (ab 0 + 4288#64) .full (keccakSlicePairBytes (ab 0 + 14560#64) (kBar' ++ hCt).length
                      (ab 0 + 14560#64) (kBar' ++ hCt).length) ∗
                  ptsTo (ab 0 + 14560#64) .full (kBar' ++ hCt) ∗
                  ptsTo (ab 0 + 28496#64) .full ssGood ∗ ptsTo (ab 0 + 34528#64) .full ssGood ∗ R5 := hMg5.symm
              rw [hM]; sep_perm
            refine Entails.trans hStack9Pts ?_
            have hIR7 : ∀ o w sv, (o, w, sv) ∈ [(128, .w64, .val (.int .w64 sretPtr))] →
                o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
                (stack9.drop o).take w.bytes = Val.encodeLE w (sv.eval bases) := by
              intro o w sv hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
              obtain ⟨rfl, rfl, rfl⟩ := hMem
              exact ⟨by decide, rfl, hSret9⟩
            have hEnv7 : r5 :: e6.map (SymVal.eval bases) = ((.val r5 :: e6).map (SymVal.eval bases)) := rfl
            rw [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nil_append, hEnv7]
            refine arm64WpFuncM_of_stepDecOpsFast (hBases := decBases_single (ab 0) stack9 _) hSym hAlloca hS7
              (decBuf_matches_init_34800 hLen9 hIR7) ?_
            intro m7 hm7
            obtain ⟨stack9', rfl, _, hBase7, hLenB7, hDq7, hInit7, hM7⟩ := decBuf_single_elim hS7 hm7
            have hSeg7 :
                [12, 4, 2, 10, 0, 8, 6].map (decEnvGet e7) =
                  [.val (.int .w64 sretPtr), .val (.int .w64 ctPtr), .val (.int .w64 1568#64),
                   .ptr 0 30576, .val (.int .w64 1568#64), .ptr 0 34528, .ptr 0 34496] ∧
                b7.dirty = [] := by
              have hT := hAllEq r1 r2 r3 r4 r5 stack1 stack3 stack5 stack7 stack9
              rw [hS1] at hT; dsimp only at hT; rw [hS2] at hT; dsimp only at hT; rw [hS3] at hT; dsimp only at hT; rw [hS4] at hT; dsimp only at hT; rw [hS5] at hT; dsimp only at hT; rw [hS6] at hT; dsimp only at hT; rw [hS7] at hT; dsimp only at hT
              simp only [Option.some.injEq, Prod.mk.injEq] at hT
              rcases hT with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a1, a2⟩
              exact ⟨a1, a2⟩
            have hStack9Eq : stack9' = stack9 :=
              decBuf_eq_init_of_dirty_nil hBase7 hDq7 hInit7 hM7 hSeg7.2
            subst stack9'
            -- Call 6: compare_ciphertexts_select_shared_secret_in_constant_time (sym 51, ccId 4, n = 49)
            rw [evalPromotedOps_call_cons]
            have hCall6Args : envGetList (e7.map (SymVal.eval bases)) [12, 4, 2, 10, 0, 8, 6] =
                [.int .w64 sretPtr, .int .w64 ctPtr, .int .w64 1568#64,
                 .int .w64 (ab 0 + 30576#64), .int .w64 1568#64,
                 .int .w64 (ab 0 + 34528#64), .int .w64 (ab 0 + 34496#64)] := by
              rw [envGetList_map_dec, hSeg7.1]; rfl
            rw [hCall6Args]
            obtain ⟨R6, hSp6⟩ := ptsTo_split3 (ab 0) stack9 30576 1568 34496 32 34528 32
              (by omega) (by omega) (by omega) (by omega)
            refine arm64WpFuncM_call
              (kyberDecCtSelectV4Spec 4 49 dqCt .full .full .full ctBs ct' ssGood ssRej)
              (hCalls.ctSelect_ok _ _ _ _) (F := R6 ∗ F) ?_ ?_
            · rw [interpBufMem_single]
              simp only [kyberDecCtSelectV4Spec,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              rw [hSp6, hCt'9, hSsRej9, hSsGood9]
              refine sep_pure_intro_l ?_ (by sep_perm)
              exact ⟨by decide, by decide, by omega, by omega, hSsGoodLen, hSsRejLen, by decide, by decide⟩
            · intro rets6
              simp only [kyberDecCtSelectV4Spec, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, Val.as64]
              refine sep_pure_elim_5 fun hRets6 => ?_
              subst hRets6
              simp only [evalPromotedOps, b381_term_eq, evalPromotedTerm, arm64WpFuncM_ret]
              have hMerge9 :
                  (ptsTo (ab 0 + 30576#64) .full ct' ∗ ptsTo (ab 0 + 34496#64) .full ssRej ∗
                   ptsTo (ab 0 + 34528#64) .full ssGood ∗ R6) = ptsTo (ab 0) .full stack9 := by
                rw [hSp6, hCt'9, hSsRej9, hSsGood9]
              refine Entails.trans (Q := ptsTo (ab 0) .full stack9 ∗
                  (ptsTo ctPtr dqCt ctBs ∗
                   ptsTo sretPtr .full (if ctBs == ct' then ssGood else ssRej) ∗ F)) ?_ ?_
              · rw [← hMerge9]; sep_perm
              · have hUninit9 : ptsTo (ab 0) .full stack9 ⊢ |==> ptsToUninit (ab 0) 34800 := by
                  have h := AtomSep.IPM.ptsTo_to_uninit (L := arm64V4Arch.logic) (ab 0) stack9
                  rw [hLen9] at h; exact h
                refine Entails.trans (AtomSep.sepConj_mono hUninit9 hPost) ?_
                refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
                refine AtomSep.bupd_mono ?_
                exact AtomSep.sepConj_mono (planKeptRes_kyberDec_entails ab)
                  (by simp only [envGetList, List.map_nil]; exact Entails.refl _)

/-! ## Section 4: Pure Math & Tier-1 Helpers for `b333..b379` -/

private theorem bufFuncMReaches_pure_to_sym {α : Type}
    {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {p : CorePureOp} {argVars : List VarId} {rest : List PromotedOp}
    {senv : List SymVal} {sv : SymVal} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hEval : evalCorePureOp symAddr ab tls p
        (envGetList (senv.map (SymVal.eval bases)) argVars) = sv.eval bases)
    (hCont : BufFuncMReaches m
        (evalPromotedOps symAddr ab tls rest ((sv :: senv).map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (PromotedOp.orig (.pure p argVars) :: rest)
        (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  simp only [evalPromotedOps, hEval]
  exact hCont

private theorem bufReaches_of_bufReaches_empty
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {b tgt : BlockId} {vs tgtArgs : List Val} {rs : RegEnv} {mIn mOut : BufMem} {F : SepProp}
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
        envCtx.symAddr ab cfg.tlsBase (fun out m' => out = .jump tgt tgtArgs rs ∧ m' = mOut)
        b vs rs mIn arm64BufRawSem)
    (hCont : (interpBufMem arm64V4Arch.logic mOut ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost tgt tgtArgs rs) :
    (interpBufMem arm64V4Arch.logic mIn ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost b vs rs :=
  arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach)
    (fun nb nvs nrs m' ⟨hOut, hM⟩ => by cases hOut; subst hM; exact hCont)
    (fun _ _ _ ⟨hOut, _⟩ => nomatch hOut)

private theorem interpBufMem_pair (a1 a2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init a1 dq1 bs1, .init a2 dq2 bs2] =
      (ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2 ∗ emp) := rfl

private theorem interpBufMem_triple (a1 a2 a3 : BitVec 64) (dq1 dq2 dq3 : Dfrac)
    (bs1 bs2 bs3 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init a1 dq1 bs1, .init a2 dq2 bs2, .init a3 dq3 bs3] =
      (ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2 ∗ ptsTo a3 dq3 bs3 ∗ emp) := rfl

private theorem interpBufMem_quad (a1 a2 a3 a4 : BitVec 64) (dq1 dq2 dq3 dq4 : Dfrac)
    (bs1 bs2 bs3 bs4 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic
        [.init a1 dq1 bs1, .init a2 dq2 bs2, .init a3 dq3 bs3, .init a4 dq4 bs4] =
      (ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2 ∗ ptsTo a3 dq3 bs3 ∗ ptsTo a4 dq4 bs4 ∗ emp) := rfl

/-! ### Phase 8E-2: Compress5 / Serialize5 (`b377..b379 → b380`) -/

private def b377SymMap : SymId → Option SymVal
  | 49 => some (.ptr 0 0)
  | _ => none

private def b377AllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 1 0)
  | _ => none

private def emptySymMap : SymId → Option SymVal := fun _ => none
private def emptyAllocaMap : AllocaId → Option SymVal := fun _ => none

private def b377Run (sym49 ctPtr : BitVec 64) (dq49 : Dfrac) : Option (List SymVal × List DecBuf) :=
  stepDecOpsFast b377SymMap b377AllocaMap (decBlk 377).ops
    [.ptr 1 34864, .val (.int .w64 ctPtr)]
    [{ base := sym49, len := 8, dq := dq49, writable := false, initBs := cst8_off130Atom.bytes,
       constBytes := some cst8_off130Atom.bytes }]

private theorem b377_term_eq :
    (decBlk 377).term = .br 378 [5, 3, 0, 40, 39, 30, 27, 20, 22, 19, 8] := by decide

private theorem b378_ops_split3 :
    (decBlk 378).ops =
      (decBlk 378).ops.take 6 ++ [Op.pure (.bin .add .w64) [14, 16]] ++
      ((decBlk 378).ops.drop 7).take 43 ++ (decBlk 378).ops.drop 50 := by decide

private theorem b378_term_eq :
    (decBlk 378).term = .br 379
      [110, 59, 60, 108, 106, 125, 124, 123, 122, 121, 120, 66, 119, 118, 117, 67,
       0, 10, 101, 44, 1, 5, 9, 21, 62, 69] := by decide

private theorem b379_term_eq :
    (decBlk 379).term = .condBr 0 378 [98, 97, 96, 95, 94, 93, 92, 91, 89, 88, 87] 380 [95, 94] := by
  decide

private theorem b376_term_eq :
    (decBlk 376).term = .condBr 0 376 [1, 27, 39, 70, 69, 46, 67, 66, 65, 64, 63, 62] 377 [70, 69] := by
  decide

private theorem b377_run_eq (sym49 ctPtr : BitVec 64) (dq49 : Dfrac) :
    (match b377Run sym49 ctPtr dq49 with
     | some (e, [b]) => some ([5, 3, 0, 40, 39, 30, 27, 20, 22, 19, 8].map (decEnvGet e), b.dirty, b.base, b.dq, b.initBs)
     | _ => none) =
    some ([
      .val (.int .w64 0#64),
      .ptr 1 32640,
      .ptr 1 24832,
      .val (.int .w64 ctPtr),
      .ptr 1 34864,
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
      .val (.v128 (Ntt768SimdBase.dup4x32 0x001fffe0#32)),
      .val (.v128 (Ntt768SimdBase.dup4x32 1664#32)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x001f#16)),
      .val (.v128 (Ntt768SimdBase.dup4x32 10321340#32)),
      .val (.v128 0x00000000000000000005000300010004#128)
    ], [], sym49, dq49, cst8_off130Atom.bytes) := rfl

private def hwCompress5EvenOut (vn : BitVec 128) : BitVec 128 :=
  let u := HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmltZero8h vn &&&
      HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) vn
  let evenIn := Ntt768SimdBase.simdAdd4s
    (Ntt768SimdBase.simdShl4s u 5 &&& Ntt768SimdBase.dup4x32 0x001fffe0#32)
    (Ntt768SimdBase.dup4x32 1664#32)
  Ntt768SimdBase.simdUshr4s (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh4s evenIn (Ntt768SimdBase.dup4x32 10321340#32)) 4

private def hwCompress5OddOut (vn : BitVec 128) : BitVec 128 :=
  let u := HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmltZero8h vn &&&
      HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) vn
  let oddIn := Ntt768SimdBase.simdAdd4s
    (Ntt768SimdBase.simdUshr4s u 11 &&& Ntt768SimdBase.dup4x32 0xffffffe0#32)
    (Ntt768SimdBase.dup4x32 1664#32)
  Ntt768SimdBase.simdUshr4s (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh4s oddIn (Ntt768SimdBase.dup4x32 10321340#32)) 4

private def hwCompress5Vec (vn : BitVec 128) : BitVec 128 :=
  HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (hwCompress5EvenOut vn) (hwCompress5OddOut vn) &&&
    HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x001f#16

private theorem hwCompress5Vec_eq_neonCompress8h (vn : BitVec 128) :
    hwCompress5Vec vn = HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5 vn := by
  unfold hwCompress5Vec hwCompress5EvenOut hwCompress5OddOut
    HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h
  dsimp only
  have hu : HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmltZero8h vn &&&
        HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) vn =
      HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h vn
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmltZero8h vn &&&
          HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) := by
    apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16; intro j
    rw [HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h,
      HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h, BitVec.add_comm]
  rw [hu]
  set u := HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h vn
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmltZero8h vn &&&
      HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
  have hcMul : Ntt768SimdBase.dup4x32 10321340#32 =
      (HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun _ => 10321340#32) := rfl
  have hand : ∀ (a b : BitVec 128) (k : Fin 4),
      HookDischarge.CryptoMlKem.Poly.Lane16.lane32 (a &&& b) k =
        HookDischarge.CryptoMlKem.Poly.Lane16.lane32 a k &&&
          HookDischarge.CryptoMlKem.Poly.Lane16.lane32 b k := by
    intro a b k; apply BitVec.eq_of_getLsbD_eq; intro q hq
    simp [HookDischarge.CryptoMlKem.Poly.Lane16.lane32, hq]
  have hevenIn : Ntt768SimdBase.simdAdd4s
      (Ntt768SimdBase.simdShl4s u 5 &&& Ntt768SimdBase.dup4x32 0x001fffe0#32)
      (Ntt768SimdBase.dup4x32 1664#32) =
      HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun k =>
        ((HookDischarge.CryptoMlKem.Poly.Lane16.lane32 u k <<< 5) &&& (0x0000ffff#32 <<< 5)) + 1664#32 := by
    apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane32; intro k
    rw [Ntt768SimdBase.lane32_simdAdd4s, hand, Ntt768SimdBase.lane32_simdShl4s,
      Ntt768SimdBase.lane32_dup4x32, Ntt768SimdBase.lane32_dup4x32,
      HookDischarge.CryptoMlKem.Poly.Lane16.lane32_pack4x32]
    rfl
  have hoddIn : Ntt768SimdBase.simdAdd4s
      (Ntt768SimdBase.simdUshr4s u 11 &&& Ntt768SimdBase.dup4x32 0xffffffe0#32)
      (Ntt768SimdBase.dup4x32 1664#32) =
      HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun k =>
        ((HookDischarge.CryptoMlKem.Poly.Lane16.lane32 u k >>> 11) &&& (0x0000ffff#32 <<< 5)) + 1664#32 := by
    apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane32; intro k
    rw [Ntt768SimdBase.lane32_simdAdd4s, hand, Ntt768SimdBase.lane32_simdUshr4s,
      Ntt768SimdBase.lane32_dup4x32, Ntt768SimdBase.lane32_dup4x32,
      HookDischarge.CryptoMlKem.Poly.Lane16.lane32_pack4x32]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h21 : q < 21
    · have hEq : (0xffffffe0#32 : BitVec 32).getLsbD q = (0x0000ffff#32 <<< 5).getLsbD q := by
        revert q; decide
      rw [hEq]
    · have hge : (HookDischarge.CryptoMlKem.Poly.Lane16.lane32 u k).toNat < 2 ^ (11 + q) :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega))
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hge]
  have hSqdm : ∀ x : BitVec 128,
      HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh4s x (Ntt768SimdBase.dup4x32 10321340#32) =
        HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh4s x
          (HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun _ => 10321340#32) := fun _ => rfl
  have hUshr4 : ∀ x : BitVec 128,
      Ntt768SimdBase.simdUshr4s x 4 =
        HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun k =>
          HookDischarge.CryptoMlKem.Poly.Lane16.lane32 x k >>> 4 := by
    intro x; apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane32; intro k
    rw [Ntt768SimdBase.lane32_simdUshr4s, HookDischarge.CryptoMlKem.Poly.Lane16.lane32_pack4x32]
  rw [hevenIn, hoddIn, hSqdm, hSqdm, hUshr4, hUshr4]
  rfl

private def ser5IterSymArgs (off10 : BitVec 64) (outBase ctPtr fp : BitVec 64) : List SymVal :=
  [ .val (.int .w64 off10),
    .ptr 0 16,
    .val (.int .w64 outBase),
    .val (.int .w64 ctPtr),
    .val (.int .w64 fp),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
    .val (.v128 (Ntt768SimdBase.dup4x32 0x001fffe0#32)),
    .val (.v128 (Ntt768SimdBase.dup4x32 1664#32)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x001f#16)),
    .val (.v128 (Ntt768SimdBase.dup4x32 10321340#32)),
    .val (.v128 0x00000000000000000005000300010004#128) ]

private def b378Part1 (off10 inBase outBase outSliceBase ctPtr fp : BitVec 64)
    (inBs outBs : List (BitVec 8)) (vLo vHi : BitVec 128) : Option (List SymVal × List DecBuf) :=
  stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 378).ops.take 6)
    (ser5IterSymArgs off10 outBase ctPtr fp).reverse
    [{ base := inBase, len := 32, writable := false, initBs := inBs,
       initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
     { base := outSliceBase, len := 1418, initBs := outBs }]

private def b378Part2a (e1 : List SymVal) (db1 : List DecBuf) : Option (List SymVal × List DecBuf) :=
  stepDecOpsFast emptySymMap emptyAllocaMap (((decBlk 378).ops.drop 7).take 43) (.ptr 1 0 :: e1) db1

private def b378EnvAt50 (off10 outBase ctPtr fp : BitVec 64)
    (cLo cHi : BitVec 128) (u45 u47 : BitVec 64) (u : Nat → SymVal) : List SymVal :=
  [ .val (.v128 cHi), .val (.v128 cLo), .val (.int .w64 u47), u 3, .val (.int .w64 u45),
    u 5, u 6, u 7, u 8, u 9, u 10, u 11, u 12, u 13, u 14, u 15, u 16, u 17, u 18, u 19,
    u 20, u 21, u 22, u 23, u 24, u 25, u 26, u 27, u 28, u 29, u 30, u 31, u 32, u 33,
    .val (.bool ((off10 + 10#64) - 160#64 == 0#64)),
    u 35, u 36, u 37, u 38,
    .ptr 0 48, u 40, .val (.int .w64 (off10 + 10#64)), u 42, .ptr 1 0,
    u 44, u 45, u 46, u 47, u 48, u 49 ] ++
  (ser5IterSymArgs off10 outBase ctPtr fp).reverse

private theorem b378Part2a_eq_envAt50 (off10 inBase outBase outSliceBase ctPtr fp : BitVec 64)
    (inBs outBs : List (BitVec 8)) (vLo vHi : BitVec 128) :
    ∃ e1 db1 e2a,
      b378Part1 off10 inBase outBase outSliceBase ctPtr fp inBs outBs vLo vHi = some (e1, db1) ∧
      b378Part2a e1 db1 = some (e2a, db1) ∧
      e2a = b378EnvAt50 off10 outBase ctPtr fp
        (hwCompress5Vec vLo) (hwCompress5Vec vHi)
        ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5EvenOut vLo) 4).zeroExtend 64)
        ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5OddOut vHi) 6).zeroExtend 64)
        (decEnvGet e2a) ∧
      db1 = [{ base := inBase, len := 32, writable := false, initBs := inBs,
               initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
             { base := outSliceBase, len := 1418, initBs := outBs }] := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl⟩

private def ser5MidShiftVec (cLo cHi : BitVec 128) : BitVec 128 :=
  let ext := HookDischarge.CryptoMlKem.Poly.SimdOps.simdExt16b cLo cLo 8
  let ins1 := Ntt768SimdBase.simdIns16 ext 2 (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 ext 3)
  let ins2 := Ntt768SimdBase.simdIns16 ins1 3 (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 1)
  Ntt768SimdBase.simdUshl4h ins2 0x00000000000000000005000300010004#128

private def ser5StoreB0 (cLo : BitVec 128) : BitVec 8 :=
  let c0 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 0).zeroExtend 64).truncate 32
  let c1 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 1).zeroExtend 64).truncate 32
  ((((c1 <<< 5).zeroExtend 64).truncate 32 ||| c0).zeroExtend 64).truncate 8

private def ser5StoreB1 (cLo : BitVec 128) : BitVec 8 :=
  let c1 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 1).zeroExtend 64).truncate 32
  let c2 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 2).zeroExtend 64).truncate 32
  let c3 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 3).zeroExtend 64).truncate 32
  let t1 := ((((c2 <<< 10).zeroExtend 64).truncate 32 ||| (c3 <<< 15)).zeroExtend 64).truncate 32
  let t2 := ((t1 ||| ((c1 <<< 5).zeroExtend 64).truncate 32).zeroExtend 64).truncate 32
  ((t2 >>> 8).zeroExtend 64).truncate 8

private def ser5StoreW2 (cLo cHi : BitVec 128) (u45 : BitVec 64) : BitVec 32 :=
  let c3 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 3).zeroExtend 64).truncate 32
  let c6 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 6).zeroExtend 64).truncate 32
  let w0 := ((c3 >>> 1) &&& 15#32).zeroExtend 64
  let w1 := (bvInsertBits 0 1 (((c6 <<< 6).zeroExtend 64).truncate 32)
    (u45.truncate 32 >>> 4)).zeroExtend 64
  let w2 := (c6 >>> 2).zeroExtend 64
  let v0 := HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 0)
  let v1 := Ntt768SimdBase.simdIns16 v0 0 (w0.truncate 16)
  let v2 := Ntt768SimdBase.simdIns16 v1 1 (w1.truncate 16)
  let v3 := Ntt768SimdBase.simdIns16 v2 2 (w2.truncate 16)
  let vor := ((ser5MidShiftVec cLo cHi ||| v3).truncate 64).zeroExtend 128
  let uzp := HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 fun i =>
    if h : i.val < 4 then HookDischarge.CryptoMlKem.Poly.Lane16.lane8 vor ⟨2 * i.val, by omega⟩
    else if h2 : i.val < 8 then
      HookDischarge.CryptoMlKem.Poly.Lane16.lane8 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
        ⟨2 * (i.val - 4), by omega⟩
    else 0#8
  uzp.truncate 32

private def ser5StoreB6 (cLo cHi : BitVec 128) : BitVec 8 :=
  let c2 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 2).zeroExtend 64).truncate 32
  let c3 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 3).zeroExtend 64).truncate 32
  let s3 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (ser5MidShiftVec cLo cHi) 3).zeroExtend 64).truncate 32
  let t1 := ((((c2 <<< 10).zeroExtend 64).truncate 32 ||| (c3 <<< 15)).zeroExtend 64).truncate 32
  let t2 := ((t1 ||| s3).zeroExtend 64).truncate 32
  ((t2 >>> 8).zeroExtend 64).truncate 8

private def ser5StoreB7 (cHi : BitVec 128) : BitVec 8 :=
  let c3 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 3).zeroExtend 64).truncate 32
  let c4 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 4).zeroExtend 64).truncate 32
  ((((c4 <<< 4).zeroExtend 64).truncate 32 ||| (c3 >>> 1)).zeroExtend 64).truncate 8

private def ser5StoreB8 (cHi : BitVec 128) : BitVec 8 :=
  let c4 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 4).zeroExtend 64).truncate 32
  let c5 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 5).zeroExtend 64).truncate 32
  let c6 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 6).zeroExtend 64).truncate 32
  let t1 := ((((c6 <<< 6).zeroExtend 64).truncate 32 ||| (c4 >>> 4)).zeroExtend 64).truncate 32
  ((t1 ||| (c5 <<< 1)).zeroExtend 64).truncate 8

private def ser5StoreB9 (cHi : BitVec 128) (u47 : BitVec 64) : BitVec 8 :=
  let c6 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 6).zeroExtend 64).truncate 32
  ((((u47.truncate 32 <<< 3).zeroExtend 64).truncate 32 ||| (c6 >>> 2)).zeroExtend 64).truncate 8

private def b378Part2bU (off10 outBase ctPtr fp : BitVec 64)
    (cLo cHi : BitVec 128) (u45 u47 : BitVec 64) (u : Nat → SymVal) (db : List DecBuf) :
    Option (List SymVal × List DecBuf) :=
  stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 378).ops.drop 50)
    (b378EnvAt50 off10 outBase ctPtr fp cLo cHi u45 u47 u) db

private def b379Run (e2 : List SymVal) (db2 : List DecBuf) : Option (List SymVal × List DecBuf) :=
  let sargs379 := ([110, 59, 60, 108, 106, 125, 124, 123, 122, 121, 120, 66, 119, 118, 117, 67,
      0, 10, 101, 44, 1, 5, 9, 21, 62, 69].map (decEnvGet e2))
  stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 379).ops sargs379.reverse db2

private theorem b378Part2b_b379_check (off10 inBase outBase outSliceBase ctPtr fp : BitVec 64)
    (inBs outBs : List (BitVec 8)) (vLo vHi cLo cHi : BitVec 128) (u45 u47 : BitVec 64)
    (u : Nat → SymVal) :
    let db1 : List DecBuf :=
      [{ base := inBase, len := 32, writable := false, initBs := inBs,
         initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
       { base := outSliceBase, len := 1418, initBs := outBs }]
    (match b378Part2bU off10 outBase ctPtr fp cLo cHi u45 u47 u db1 with
     | some (e2, db2) =>
       match b379Run e2 db2 with
       | some (e3, [_bIn, bOut]) =>
           some (decEnvGet e3 0,
             [98, 97, 96, 95, 94, 93, 92, 91, 89, 88, 87].map (decEnvGet e3),
             [95, 94].map (decEnvGet e3),
             bOut.dirty,
             lookupCache bOut.cache 1408 .w8,
             lookupCache bOut.cache 1409 .w8,
             lookupCache bOut.cache 1410 .w32,
             lookupCache bOut.cache 1414 .w8,
             lookupCache bOut.cache 1415 .w8,
             lookupCache bOut.cache 1416 .w8,
             lookupCache bOut.cache 1417 .w8)
       | _ => none
     | _ => none) =
    some (
      .val (.bool (!((off10 + 10#64) - 160#64 == 0#64))),
      [ .val (.int .w64 (off10 + 10#64)),
        .ptr 0 48,
        .val (.int .w64 outBase),
        .val (.int .w64 ctPtr),
        .val (.int .w64 fp),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
        .val (.v128 (Ntt768SimdBase.dup4x32 0x001fffe0#32)),
        .val (.v128 (Ntt768SimdBase.dup4x32 1664#32)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x001f#16)),
        .val (.v128 (Ntt768SimdBase.dup4x32 10321340#32)),
        .val (.v128 0x00000000000000000005000300010004#128) ],
      [.val (.int .w64 ctPtr), .val (.int .w64 fp)],
      [(1410, 4), (1417, 1), (1414, 1), (1416, 1), (1409, 1), (1408, 1), (1415, 1)],
      some (.val (.int .w8 (ser5StoreB0 cLo))),
      some (.val (.int .w8 (ser5StoreB1 cLo))),
      some (.val (.int .w32 (ser5StoreW2 cLo cHi u45))),
      some (.val (.int .w8 (ser5StoreB6 cLo cHi))),
      some (.val (.int .w8 (ser5StoreB7 cHi))),
      some (.val (.int .w8 (ser5StoreB8 cHi))),
      some (.val (.int .w8 (ser5StoreB9 cHi u47)))) := rfl

private theorem b376SymArgs_check (invBase mBase e2Base ctPtr fp rem : BitVec 64)
    (invBs mBs e2Bs : List (BitVec 8))
    (vInvLo vInvHi vMLo vMHi vE2Lo vE2Hi : BitVec 128) :
    let sargs : List SymVal :=
      [ .ptr 0 16, .ptr 1 16, .ptr 2 16,
        .val (.int .w64 ctPtr), .val (.int .w64 fp), .val (.int .w64 rem),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
        .val (.int .w64 1441#64), .val (.int .w64 55457#64) ]
    (match stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 376).ops sargs.reverse
        [{ base := invBase, len := 32, initBs := invBs,
           initReads := [(0, .w128, .val (.v128 vInvLo)), (16, .w128, .val (.v128 vInvHi))] },
         { base := mBase, len := 32, writable := false, initBs := mBs,
           initReads := [(0, .w128, .val (.v128 vMLo)), (16, .w128, .val (.v128 vMHi))] },
         { base := e2Base, len := 32, writable := false, initBs := e2Bs,
           initReads := [(0, .w128, .val (.v128 vE2Lo)), (16, .w128, .val (.v128 vE2Hi))] }] with
     | some (e, [bInv, _, _]) =>
         some (lookupCache bInv.cache 0 .w128, lookupCache bInv.cache 16 .w128,
           decEnvGet e 0,
           [1, 27, 39, 70, 69, 46].map (decEnvGet e),
           [70, 69].map (decEnvGet e))
     | _ => none) =
    some (
      some (.val (.v128 (Decaps768CpaDecPure.hwBarrettMla8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
          (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h vE2Lo vMLo)
          (Decaps768ReencVPure.hwMont1441_8h vInvLo))))),
      some (.val (.v128 (Decaps768CpaDecPure.hwBarrettMla8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
          (Decaps768ReencVPure.hwMont1441_8h vInvHi)
          (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h vE2Hi vMHi))))),
      .val (.bool (!((rem - 1#64) == 0#64))),
      [.ptr 0 48, .ptr 1 48, .ptr 2 48, .val (.int .w64 ctPtr), .val (.int .w64 fp),
       .val (.int .w64 (rem - 1#64))],
      [.val (.int .w64 ctPtr), .val (.int .w64 fp)]) := rfl

private theorem pairSlotsBytes_drop_take16 :
    ∀ (n : Nat) (f : Nat → BitVec 128 × BitVec 128) (v : Nat), v < 2 * n →
      ((Encaps2Defs.pairSlotsBytes n f).drop (16 * v)).take 16 =
        leBytes128 (if v % 2 = 0 then (f (v / 2)).1 else (f (v / 2)).2)
  | 0, _, _, hv => by omega
  | n + 1, f, 0, _ => by
      dsimp only [Encaps2Defs.pairSlotsBytes]
      rw [Nat.mul_zero, List.drop_zero, List.append_assoc]
      exact List.take_left' (by simp)
  | n + 1, f, 1, _ => by
      dsimp only [Encaps2Defs.pairSlotsBytes]
      rw [List.append_assoc, show 16 * 1 = (leBytes128 (f 0).1).length by simp,
          List.drop_left, List.take_left' (by simp)]; rfl
  | n + 1, f, v + 2, hv => by
      have hUnf : Encaps2Defs.pairSlotsBytes (n + 1) f =
          (leBytes128 (f 0).1 ++ leBytes128 (f 0).2) ++ Encaps2Defs.pairSlotsBytes n (fun i => f (i + 1)) := by
        simp [Encaps2Defs.pairSlotsBytes]
      have hLen32 : (leBytes128 (f 0).1 ++ leBytes128 (f 0).2).length = 32 := by simp
      rw [hUnf, show 16 * (v + 2) = 32 + 16 * v by omega,
          List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          hLen32, Nat.add_sub_cancel_left]
      have ih := pairSlotsBytes_drop_take16 n (fun i => f (i + 1)) v (by omega)
      rw [ih]
      have hMod : (v + 2) % 2 = v % 2 := by omega
      have hDiv : (v + 2) / 2 = v / 2 + 1 := by omega
      rw [hMod, hDiv]

private theorem poly16ToBytes_drop_take16 (p : Poly16) {k : Nat} (hk : k < 32) :
    ((poly16ToBytes p).drop (16 * k)).take 16 =
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨k, hk⟩) := by
  have h := pairSlotsBytes_drop_take16 16
    (fun c => (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨(2 * c) % 32, by omega⟩,
               HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨(2 * c + 1) % 32, by omega⟩))
    k (by omega)
  have hDef : poly16ToBytes p = Encaps2Defs.pairSlotsBytes 16
      (fun c => (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨(2 * c) % 32, by omega⟩,
                 HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨(2 * c + 1) % 32, by omega⟩)) := rfl
  rw [hDef, h]
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte]
    congr 2; apply Fin.ext; dsimp only; omega
  · simp only [he, ↓reduceIte]
    congr 2; apply Fin.ext; dsimp only; omega

private theorem poly16ToBytes_drop_take32 (p : Poly16) {c : Nat} (hc : c < 16) :
    ((poly16ToBytes p).drop (32 * c)).take 32 =
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨2 * c, by omega⟩) ++
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨2 * c + 1, by omega⟩) := by
  have h0 := poly16ToBytes_drop_take16 p (k := 2 * c) (by omega)
  have h1 := poly16ToBytes_drop_take16 p (k := 2 * c + 1) (by omega)
  rw [show 16 * (2 * c) = 32 * c by omega] at h0
  rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at h1
  exact slice32_eq_of_2x16 h0 h1

private theorem encodeLE_w8_eq (b : BitVec 8) : Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

private theorem decBuf_matches_write2x128 {bases : Nat → BitVec 64} {db : DecBuf}
    {bs' : List (BitVec 8)} {v0 v1 : BitVec 128}
    (hLen : db.len = 32)
    (hM : db.Matches bases (.init db.base db.dq bs'))
    (h0 : lookupCache db.cache 0 .w128 = some (.val (.v128 v0)))
    (h1 : lookupCache db.cache 16 .w128 = some (.val (.v128 v1))) :
    bs' = leBytes128 v0 ++ leBytes128 v1 := by
  have hBsLen : bs'.length = 32 := by
    obtain ⟨_, hEq, _, hL, _⟩ := hM; cases hEq; omega
  have hs0 : (bs'.drop 0).take 16 = leBytes128 v0 := by
    simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using decBuf_cache_slice hM h0
  have hs1 : (bs'.drop 16).take 16 = leBytes128 v1 := by
    simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using decBuf_cache_slice hM h1
  have h32 := slice32_eq_of_2x16 (off := 0) hs0 hs1
  simpa [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hBsLen)] using h32

private theorem decBuf_matches_tail10_eq {bases : Nat → BitVec 64} {db : DecBuf}
    {bs' : List (BitVec 8)} {b0 b1 b6 b7 b8 b9 : BitVec 8} {w2 : BitVec 32}
    (hLen : db.len = 1418)
    (hDirty : db.dirty = [(1410, 4), (1417, 1), (1414, 1), (1416, 1), (1409, 1), (1408, 1), (1415, 1)])
    (hM : db.Matches bases (.init db.base db.dq bs'))
    (h1408 : lookupCache db.cache 1408 .w8 = some (.val (.int .w8 b0)))
    (h1409 : lookupCache db.cache 1409 .w8 = some (.val (.int .w8 b1)))
    (h1410 : lookupCache db.cache 1410 .w32 = some (.val (.int .w32 w2)))
    (h1414 : lookupCache db.cache 1414 .w8 = some (.val (.int .w8 b6)))
    (h1415 : lookupCache db.cache 1415 .w8 = some (.val (.int .w8 b7)))
    (h1416 : lookupCache db.cache 1416 .w8 = some (.val (.int .w8 b8)))
    (h1417 : lookupCache db.cache 1417 .w8 = some (.val (.int .w8 b9))) :
    bs' = db.initBs.take 1408 ++ ([b0, b1] ++ leBytes32 w2 ++ [b6, b7, b8, b9]) := by
  have hBsLen : bs'.length = 1418 := by
    obtain ⟨_, hEq, _, hL, _⟩ := hM; cases hEq; omega
  have hInitLen : db.initBs.length = 1418 := by
    obtain ⟨_, hEq, _, _, _, hIL, _⟩ := hM; cases hEq; omega
  have hClean := hM
  have hPre : bs'.take 1408 = db.initBs.take 1408 := by
    obtain ⟨_, hEq, _, _, _, _, _, hCl, _⟩ := hClean; cases hEq
    apply List.ext_getElem (by simp [List.length_take, hBsLen, hInitLen])
    intro i hi1 hi2
    simp only [List.getElem_take]
    have hi : i < 1408 := by simp [List.length_take, hBsLen] at hi1; omega
    have hClB : isCleanRange db.dirty i 1 = true := by
      rw [hDirty]
      simp only [isCleanRange, disjointRange, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
      omega
    have hEqOpt := hCl i (by omega) hClB
    simp only [List.getElem?_eq_getElem (by omega : i < bs'.length),
      List.getElem?_eq_getElem (by omega : i < db.initBs.length), Option.some.injEq] at hEqOpt
    exact hEqOpt
  have hs0 : (bs'.drop 1408).take 1 = [b0] := by
    simpa [SymVal.eval, encodeLE_w8_eq] using decBuf_cache_slice hM h1408
  have hs1 : (bs'.drop 1409).take 1 = [b1] := by
    simpa [SymVal.eval, encodeLE_w8_eq] using decBuf_cache_slice hM h1409
  have hs2 : (bs'.drop 1410).take 4 = leBytes32 w2 := by
    simpa [SymVal.eval, encodeLE_w32_eq_leBytes32] using decBuf_cache_slice hM h1410
  have hs6 : (bs'.drop 1414).take 1 = [b6] := by
    simpa [SymVal.eval, encodeLE_w8_eq] using decBuf_cache_slice hM h1414
  have hs7 : (bs'.drop 1415).take 1 = [b7] := by
    simpa [SymVal.eval, encodeLE_w8_eq] using decBuf_cache_slice hM h1415
  have hs8 : (bs'.drop 1416).take 1 = [b8] := by
    simpa [SymVal.eval, encodeLE_w8_eq] using decBuf_cache_slice hM h1416
  have hs9 : (bs'.drop 1417).take 1 = [b9] := by
    simpa [SymVal.eval, encodeLE_w8_eq] using decBuf_cache_slice hM h1417
  have h01 := slice_concat (n1 := 1) (n2 := 1) hs0 hs1
  have h02 := slice_concat (n1 := 2) (n2 := 4) h01 hs2
  have h67 := slice_concat (n1 := 1) (n2 := 1) hs6 hs7
  have h89 := slice_concat (n1 := 1) (n2 := 1) hs8 hs9
  have h69 := slice_concat (n1 := 2) (n2 := 2) h67 h89
  have hTail10 := slice_concat (n1 := 6) (n2 := 4) h02 h69
  have hDrop : bs'.drop 1408 = (bs'.drop 1408).take 10 :=
    (List.take_of_length_le (by simp [List.length_drop, hBsLen])).symm
  rw [← List.take_append_drop 1408 bs', hPre, hDrop, hTail10]
  simp []

private theorem lane16_simdExt16b_8_lo (v : BitVec 128) (k : Fin 4) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane16
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdExt16b v v 8) ⟨k.val, by omega⟩ =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 v ⟨k.val + 4, by omega⟩ := by
  have h8 : ∀ (j : Fin 8), HookDischarge.CryptoMlKem.Poly.Lane16.lane8
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdExt16b v v 8) ⟨j.val, by omega⟩ =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane8 v ⟨j.val + 8, by omega⟩ := by
    intro j
    rw [HookDischarge.CryptoMlKem.Poly.SimdOps.simdExt16b, Ntt768SimdPerm.lane8_pack16x8]
    simp only [show j.val + 8 < 16 by omega, ↓reduceDIte]
  apply BitVec.eq_of_getLsbD_eq; intro q hq
  by_cases hq8 : q < 8
  · have hEq := congrArg (fun b => b.getLsbD q) (h8 ⟨2 * k.val, by omega⟩)
    simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16, hq, hq8, BitVec.getLsbD_extractLsb'] at hEq ⊢
    simpa [show 16 * k.val + q = 8 * (2 * k.val) + q by omega,
      show 16 * (k.val + 4) + q = 8 * (2 * k.val + 8) + q by omega] using hEq
  · have hEq := congrArg (fun b => b.getLsbD (q - 8)) (h8 ⟨2 * k.val + 1, by omega⟩)
    simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16, hq, show q - 8 < 8 by omega,
      BitVec.getLsbD_extractLsb'] at hEq ⊢
    simpa [show 16 * k.val + q = 8 * (2 * k.val + 1) + (q - 8) by omega,
      show 16 * (k.val + 4) + q = 8 * (2 * k.val + 1 + 8) + (q - 8) by omega] using hEq

private theorem lane16_ser5MidShiftVec_0 (cLo cHi : BitVec 128) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (ser5MidShiftVec cLo cHi) 0 =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 4 <<< 4 := by
  unfold ser5MidShiftVec
  simp only [Ntt768SimdBase.lane16_simdUshl4h, Ntt768SimdBase.lane16_simdIns16]
  rw [show (0 : Fin 8) = ⟨(0 : Fin 4).val, by omega⟩ from rfl, lane16_simdExt16b_8_lo cLo 0]; rfl

private theorem lane16_ser5MidShiftVec_1 (cLo cHi : BitVec 128) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (ser5MidShiftVec cLo cHi) 1 =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 5 <<< 1 := by
  unfold ser5MidShiftVec
  simp only [Ntt768SimdBase.lane16_simdUshl4h, Ntt768SimdBase.lane16_simdIns16]
  rw [show (1 : Fin 8) = ⟨(1 : Fin 4).val, by omega⟩ from rfl, lane16_simdExt16b_8_lo cLo 1]; rfl

private theorem lane16_ser5MidShiftVec_2 (cLo cHi : BitVec 128) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (ser5MidShiftVec cLo cHi) 2 =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 7 <<< 3 := by
  unfold ser5MidShiftVec
  simp only [Ntt768SimdBase.lane16_simdUshl4h, Ntt768SimdBase.lane16_simdIns16]
  rw [show (3 : Fin 8) = ⟨(3 : Fin 4).val, by omega⟩ from rfl, lane16_simdExt16b_8_lo cLo 3]; rfl

private theorem lane16_ser5MidShiftVec_3 (cLo cHi : BitVec 128) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (ser5MidShiftVec cLo cHi) 3 =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 1 <<< 5 := by
  unfold ser5MidShiftVec
  simp only [Ntt768SimdBase.lane16_simdUshl4h, Ntt768SimdBase.lane16_simdIns16]
  rfl

private theorem ser5StoreW2_bytes (cLo cHi : BitVec 128) (u45 : BitVec 64) :
    let c3 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 3).zeroExtend 64).truncate 32
    let c6 := ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 6).zeroExtend 64).truncate 32
    let w0 := ((c3 >>> 1) &&& 15#32).zeroExtend 64
    let w1 := (bvInsertBits 0 1 (((c6 <<< 6).zeroExtend 64).truncate 32)
      (u45.truncate 32 >>> 4)).zeroExtend 64
    let w2 := (c6 >>> 2).zeroExtend 64
    leBytes32 (ser5StoreW2 cLo cHi u45) =
      [ ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 4 <<< 4) ||| w0.truncate 16).truncate 8,
        ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 5 <<< 1) ||| w1.truncate 16).truncate 8,
        ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 7 <<< 3) ||| w2.truncate 16).truncate 8,
        ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 1 <<< 5) |||
          HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 0).truncate 8 ] := by
  dsimp only [leBytes32, ser5StoreW2]
  have hByte : ∀ (k : Nat) (hk : k < 4) (x : BitVec 128),
      HookDischarge.CryptoMlKem.Poly.Lane16.lane8
        (((x.truncate 64).zeroExtend 128)) ⟨2 * k, by omega⟩ =
        (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 x ⟨k, by omega⟩).truncate 8 := by
    intro k hk x; apply BitVec.eq_of_getLsbD_eq; intro q hq
    rcases k with _ | _ | _ | _ | k <;> try omega
    all_goals
      (rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega) <;>
      simp [HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
        HookDischarge.CryptoMlKem.Poly.Lane16.lane16]
  have hOr16 : ∀ (a b : BitVec 128) (k : Fin 8),
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (a ||| b) k =
        HookDischarge.CryptoMlKem.Poly.Lane16.lane16 a k |||
        HookDischarge.CryptoMlKem.Poly.Lane16.lane16 b k := by
    intro a b k; apply BitVec.eq_of_getLsbD_eq; intro q hq
    simp [HookDischarge.CryptoMlKem.Poly.Lane16.lane16, hq]
  have hPackByte : ∀ (f : Fin 16 → BitVec 8),
      [ (HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 f).truncate 32 |>.truncate 8,
        ((HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 f).truncate 32 >>> 8).truncate 8,
        ((HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 f).truncate 32 >>> 16).truncate 8,
        ((HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 f).truncate 32 >>> 24).truncate 8 ] =
      [f 0, f 1, f 2, f 3] := by
    intro f
    have hAt : ∀ (j : Fin 4),
        ((HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 f).truncate 32 >>> (8 * j.val)).truncate 8 =
        f ⟨j.val, by omega⟩ := by
      intro j; rw [← Ntt768SimdPerm.lane8_pack16x8 f ⟨j.val, by omega⟩]
      apply BitVec.eq_of_getLsbD_eq; intro q hq
      fin_cases j <;> simp [HookDischarge.CryptoMlKem.Poly.Lane16.lane8, hq,
        show q < 32 by omega, show 8 + q < 32 by omega, show 16 + q < 32 by omega,
        show 24 + q < 32 by omega]
    exact List.cons.injEq .. |>.mpr ⟨by simpa using hAt 0,
      List.cons.injEq .. |>.mpr ⟨by simpa using hAt 1,
      List.cons.injEq .. |>.mpr ⟨by simpa using hAt 2,
      List.cons.injEq .. |>.mpr ⟨by simpa using hAt 3, rfl⟩⟩⟩⟩
  have hLe32 : ∀ x : BitVec 32,
      leBytes32 x = [x.truncate 8, (x >>> 8).truncate 8, (x >>> 16).truncate 8, (x >>> 24).truncate 8] := by
    intro x; rfl
  change leBytes32 _ = _
  rw [hLe32, hPackByte]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 16).val = 2 from rfl, show (3 : Fin 16).val = 3 from rfl,
    show (0 : Nat) < 4 by omega, show (1 : Nat) < 4 by omega, show (2 : Nat) < 4 by omega,
    show (3 : Nat) < 4 by omega, ↓reduceDIte]
  rw [hByte 0 (by omega), hByte 1 (by omega), hByte 2 (by omega), hByte 3 (by omega),
    hOr16, hOr16, hOr16, hOr16]
  simp only [show (⟨0, by omega⟩ : Fin 8) = 0 from rfl, show (⟨1, by omega⟩ : Fin 8) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, show (⟨3, by omega⟩ : Fin 8) = 3 from rfl]
  rw [lane16_ser5MidShiftVec_0, lane16_ser5MidShiftVec_1,
    lane16_ser5MidShiftVec_2, lane16_ser5MidShiftVec_3]
  simp only [Ntt768SimdBase.lane16_simdIns16, Fin.val_zero, Fin.val_one,
    show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl, ↓reduceIte]
  have hDup3 : HookDischarge.CryptoMlKem.Poly.Lane16.lane16
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 0)) 3 =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 0 := by
    unfold HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow HookDischarge.CryptoMlKem.Poly.Lane16.lane16
    bv_solve
  rw [hDup3]; rfl

private theorem ser5Stores_eq_neonSerialize5Bytes (cLo cHi : BitVec 128) (u45 u47 : BitVec 64)
    (hcLo : ∀ j : Fin 8, ∀ q, 5 ≤ q → (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo j).getLsbD q = false)
    (hcHi : ∀ j : Fin 8, ∀ q, 5 ≤ q → (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi j).getLsbD q = false)
    (hu45 : u45.getLsbD 4 = (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 4).getLsbD 4)
    (hu47 : ∀ q, q < 5 → u47.getLsbD q = (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 7).getLsbD q) :
    [ser5StoreB0 cLo, ser5StoreB1 cLo] ++ leBytes32 (ser5StoreW2 cLo cHi u45) ++
      [ser5StoreB6 cLo cHi, ser5StoreB7 cHi, ser5StoreB8 cHi, ser5StoreB9 cHi u47] =
      HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize5Bytes cLo cHi := by
  rw [ser5StoreW2_bytes]
  dsimp only [HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize5Bytes,
    HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize5Half, List.cons_append, List.nil_append]
  have hMaskLo : ∀ j : Fin 8, HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo j &&& 0x001f#16 =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo j := by
    intro j; apply BitVec.eq_of_getLsbD_eq; intro q hq
    by_cases h5 : q < 5
    · have h1 : (0x001f#16 : BitVec 16).getLsbD q = true := by revert q; decide
      simp [h1]
    · simp [hcLo j q (by omega)]
  have hMaskHi : ∀ j : Fin 8, HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi j &&& 0x001f#16 =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi j := by
    intro j; apply BitVec.eq_of_getLsbD_eq; intro q hq
    by_cases h5 : q < 5
    · have h1 : (0x001f#16 : BitVec 16).getLsbD q = true := by revert q; decide
      simp [h1]
    · simp [hcHi j q (by omega)]
  simp only [hMaskLo, hMaskHi]
  refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_,
    List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_,
    List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_,
    List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · -- byte 0
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    unfold ser5StoreB0
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, Bool.or_comm]
  · -- byte 1
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    unfold ser5StoreB1
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, Bool.or_comm, Bool.or_assoc]
  · -- byte 2
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    have hcLo' : ∀ (j : Fin 8) (i : Nat) (hi : i < 16), 5 ≤ i →
        (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo j)[i] = false := fun j i hi h5 => by
      rw [← BitVec.getLsbD_eq_getElem hi]; exact hcLo j i h5
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, hcLo', Bool.or_comm]
  · -- byte 3
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    have hcLo' : ∀ (j : Fin 8) (i : Nat) (hi : i < 16), 5 ≤ i →
        (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo j)[i] = false := fun j i hi h5 => by
      rw [← BitVec.getLsbD_eq_getElem hi]; exact hcLo j i h5
    have hu45' : u45[4] = (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cLo 4)[4] := by
      rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]; exact hu45
    have hInsBit : ∀ (a b : BitVec 32) (i : Nat) (hi : i < 8),
        (bvInsertBits 0 1 a b)[i] = if i = 0 then b[0] else a[i] := by
      intro a b i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> try omega
      all_goals simp [bvInsertBits]
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, hInsBit, hu45', hcLo', Bool.or_comm]
  · -- byte 4
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, Bool.or_comm]
  · -- byte 5
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, Bool.or_comm]
  · -- byte 6
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    unfold ser5StoreB6
    rw [lane16_ser5MidShiftVec_3]
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, Bool.or_comm, Bool.or_assoc]
  · -- byte 7
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    unfold ser5StoreB7
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, Bool.or_comm]
  · -- byte 8
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    unfold ser5StoreB8
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, Bool.or_comm, Bool.or_assoc, Bool.or_left_comm]
  · -- byte 9
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    have hu47' : ∀ (i : Nat) (hi : i < 5), u47[i] = (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 cHi 7)[i] := by
      intro i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]; exact hu47 i hi
    unfold ser5StoreB9
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, hu47', Bool.or_comm]

private theorem lane16_and_128 (a b : BitVec 128) (j : Fin 8) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (a &&& b) j =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 a j &&&
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16 b j := by
  apply BitVec.eq_of_getLsbD_eq; intro q hq
  simp [HookDischarge.CryptoMlKem.Poly.Lane16.lane16, hq]

private theorem ser5Stores_hwCompress5_eq (vLo vHi : BitVec 128) :
    [ser5StoreB0 (hwCompress5Vec vLo), ser5StoreB1 (hwCompress5Vec vLo)] ++
      leBytes32 (ser5StoreW2 (hwCompress5Vec vLo) (hwCompress5Vec vHi)
        ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5EvenOut vLo) 4).zeroExtend 64)) ++
      [ser5StoreB6 (hwCompress5Vec vLo) (hwCompress5Vec vHi),
       ser5StoreB7 (hwCompress5Vec vHi),
       ser5StoreB8 (hwCompress5Vec vHi),
       ser5StoreB9 (hwCompress5Vec vHi)
         ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5OddOut vHi) 6).zeroExtend 64)] =
      HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeChunkVec 5
        (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5 vLo)
        (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5 vHi) := by
  have hHi : ∀ (vn : BitVec 128) (j : Fin 8) (q : Nat), 5 ≤ q →
      (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5Vec vn) j).getLsbD q = false := by
    intro vn j q hq
    unfold hwCompress5Vec
    rw [lane16_and_128, HookDischarge.CryptoMlKem.Poly.Lane16.lane16_dup8x16, BitVec.getLsbD_and]
    by_cases h16 : q < 16
    · have h0 : (0x001f#16 : BitVec 16).getLsbD q = false := by revert q; decide
      simp [h0]
    · have hge : (0x001f#16 : BitVec 16).toNat < 2 ^ q :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega))
      have h0 : (0x001f#16 : BitVec 16).getLsbD q = false := by
        rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hge
      simp [h0]
  have hu45 : ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5EvenOut vLo) 4).zeroExtend 64).getLsbD 4 =
      (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5Vec vLo) 4).getLsbD 4 := by
    unfold hwCompress5Vec
    rw [lane16_and_128, HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h,
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16_dup8x16]
    simp
  have hu47 : ∀ q, q < 5 →
      ((HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5OddOut vHi) 6).zeroExtend 64).getLsbD q =
      (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5Vec vHi) 7).getLsbD q := by
    intro q hq
    unfold hwCompress5Vec
    rw [lane16_and_128, HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h,
      HookDischarge.CryptoMlKem.Poly.Lane16.lane16_dup8x16, BitVec.getLsbD_and]
    have h1 : (0x001f#16 : BitVec 16).getLsbD q = true := by revert q; decide
    simp [h1, show q < 64 by omega]
  rw [ser5Stores_eq_neonSerialize5Bytes _ _ _ _ (hHi vLo) (hHi vHi) hu45 hu47,
    hwCompress5Vec_eq_neonCompress8h, hwCompress5Vec_eq_neonCompress8h,
    HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize5Bytes_eq]

private theorem decBlk_getElem? (b : Nat) (hb : b < 387) :
    mlkemV5KyberDec_l1.blocks[b]? = some (decBlk b) :=
  decBlk_lookup hb

private def ser5IterVals (off10 inPtr outBase ctPtr fp : BitVec 64) : List Val :=
  [ .int .w64 off10,
    .int .w64 inPtr,
    .int .w64 outBase,
    .int .w64 ctPtr,
    .int .w64 fp,
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
    .v128 (Ntt768SimdBase.dup4x32 0x001fffe0#32),
    .v128 (Ntt768SimdBase.dup4x32 1664#32),
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x001f#16),
    .v128 (Ntt768SimdBase.dup4x32 10321340#32),
    .v128 0x00000000000000000005000300010004#128 ]

private def ser5Chunk5 (vPoly16 : Poly16) (i : Nat) (hi : i < 16) : List (BitVec 8) :=
  HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeChunkVec 5
    (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5
      (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * i, by omega⟩))
    (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5
      (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * i + 1, by omega⟩))

private theorem ser5Chunk5_length (vPoly16 : Poly16) (i : Nat) (hi : i < 16) :
    (ser5Chunk5 vPoly16 i hi).length = 10 := by
  unfold ser5Chunk5
  rw [← HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize5Bytes_eq]
  rfl

private def ser5DoneBytes (vPoly16 : Poly16) : Nat → List (BitVec 8)
  | 0 => []
  | c + 1 =>
      ser5DoneBytes vPoly16 c ++
        if h : c < 16 then ser5Chunk5 vPoly16 c h else []

private theorem ser5DoneBytes_length (vPoly16 : Poly16) :
    ∀ c, c ≤ 16 → (ser5DoneBytes vPoly16 c).length = 10 * c
  | 0, _ => rfl
  | c + 1, hc => by
      dsimp only [ser5DoneBytes]
      simp only [show c < 16 by omega, ↓reduceDIte, List.length_append,
        ser5DoneBytes_length vPoly16 c (by omega), ser5Chunk5_length]
      omega

private theorem ser5DoneBytes_16_eq_chunkPrefixBytes (vPoly16 : Poly16) :
    ser5DoneBytes vPoly16 16 =
      Ntt1024SerBase.chunkPrefixBytes
        (fun c =>
          HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeChunkVec 5
            (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5
              (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * (c % 16), by omega⟩))
            (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5
              (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * (c % 16) + 1, by omega⟩)))
        16 := by
  have hGo : ∀ n (hn : n ≤ 16),
      ser5DoneBytes vPoly16 n =
        Ntt1024SerBase.chunkPrefixBytes
          (fun c =>
            HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeChunkVec 5
              (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5
                (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * (c % 16), by omega⟩))
              (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5
                (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * (c % 16) + 1, by omega⟩)))
          n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ k ih =>
        dsimp only [ser5DoneBytes, Ntt1024SerBase.chunkPrefixBytes]
        rw [ih (by omega)]
        simp only [show k < 16 by omega, ↓reduceDIte, Nat.mod_eq_of_lt (show k < 16 by omega)]
        rfl
  exact hGo 16 (Nat.le_refl 16)

private theorem b378_b379_one_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {inBase outBase outSliceBase ctPtr fp : BitVec 64}
    {c : Nat} (hc : c < 16)
    (hOutSlice : outBase + BitVec.ofNat 64 (10 * c) = outSliceBase)
    {inBs outBs : List (BitVec 8)} {vLo vHi : BitVec 128}
    (hInLen : inBs.length = 32) (hOutLen : outBs.length = 1418)
    (hIn0 : inBs.take 16 = leBytes128 vLo)
    (hIn1 : (inBs.drop 16).take 16 = leBytes128 vHi) :
    let off10 : BitVec 64 := BitVec.ofNat 64 (10 * c)
    let outBs' : List (BitVec 8) := outBs.take 1408 ++
      HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeChunkVec 5
        (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5 vLo)
        (HookDischarge.CryptoMlKem.Poly.Compress.neonCompress8h 5 vHi)
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        m' = [.init inBase .full inBs, .init outSliceBase .full outBs'] ∧
        (if c + 1 < 16 then
          out = .jump 378 (ser5IterVals (BitVec.ofNat 64 (10 * (c + 1))) (inBase + 48#64) outBase ctPtr fp) rs
        else
          out = .jump 380 [.int .w64 ctPtr, .int .w64 fp] rs))
      378 (ser5IterVals off10 (inBase + 16#64) outBase ctPtr fp) rs
      [.init inBase .full inBs, .init outSliceBase .full outBs] arm64BufRawSem := by
  intro off10 outBs'
  let bases : Nat → BitVec 64 := fun i => if i = 0 then inBase else outSliceBase
  let cLo := hwCompress5Vec vLo
  let cHi := hwCompress5Vec vHi
  let u45 := (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5EvenOut vLo) 4).zeroExtend 64
  let u47 := (HookDischarge.CryptoMlKem.Poly.Lane16.lane16 (hwCompress5OddOut vHi) 6).zeroExtend 64
  obtain ⟨e1, db1, e2a, hP1, hP2a, hE2a, hDb1⟩ :=
    b378Part2a_eq_envAt50 off10 inBase outBase outSliceBase ctPtr fp inBs outBs vLo vHi
  have hBases0 : ∀ i db, db1[i]? = some db → db.base = bases i := by
    rw [hDb1]; intro i db h; rcases i with _ | _ | i <;> simp at h
    · subst h; rfl
    · subst h; rfl
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) :=
    fun _ _ h => nomatch h
  have hAlloca : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
    fun _ _ h => nomatch h
  have hMatch0 : DecBufsMatch bases db1 [.init inBase .full inBs, .init outSliceBase .full outBs] := by
    rw [hDb1]
    refine decBufsMatch_cons ?_ (decBufsMatch_cons ?_ decBufsMatch_nil)
    · refine ⟨inBs, rfl, (fun h => nomatch h), hInLen, by dsimp only; decide, hInLen, (fun _ h => nomatch h),
        (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      intro o w sv hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hIn0⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hIn1⟩
    · refine ⟨outBs, rfl, (fun _ => rfl), hOutLen, by dsimp only; decide, hOutLen, (fun _ h => nomatch h),
        (fun _ _ _ => rfl), (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h),
        (fun _ _ _ h => nomatch h)⟩
  have hArgsEq : ser5IterVals off10 (inBase + 16#64) outBase ctPtr fp =
      (ser5IterSymArgs off10 outBase ctPtr fp).map (SymVal.eval bases) := rfl
  rw [hArgsEq]
  have hBlk378 := decBlk_getElem? 378 (by omega)
  have hOps378 : (promoteBlock Mem2RegPlan.empty 378 (decBlk 378)).ops =
      ((decBlk 378).ops.take 6).map .orig ++
      (.orig (Op.pure (.bin .add .w64) [14, 16]) ::
       ((((decBlk 378).ops.drop 7).take 43).map .orig ++
        (((decBlk 378).ops.drop 50).map .orig ++ []))) := by
    rw [promoteBlock_ops_empty Mem2RegPlan.empty 378 (decBlk 378) rfl rfl]
    conv_lhs => rw [b378_ops_split3]
    simp [List.map_append, List.append_assoc]
  refine BufReaches.step_blk_eq hBlk378 hOps378 ?_
  rw [← List.map_reverse]
  -- Part 1: take 6
  refine bufFuncMReaches_of_stepDecOpsFast (by rw [← hDb1]; exact hBases0) hSym hAlloca hP1
    (by rw [← hDb1]; exact hMatch0) ?_
  intro m1 hm1
  -- Op 6: outBase + off10 = outSliceBase = (.ptr 1 0).eval bases
  have hP1Ev : evalCorePureOp symAddr ab tls (.bin .add .w64)
      (envGetList (e1.map (SymVal.eval bases)) [14, 16]) = (SymVal.ptr 1 0).eval bases := by
    have hE1_14 : decEnvGet e1 14 = .val (.int .w64 outBase) := by
      have h : (match b378Part1 off10 inBase outBase outSliceBase ctPtr fp inBs outBs vLo vHi with
        | some (e, _) => some (decEnvGet e 14, decEnvGet e 16) | none => none) =
        some (.val (.int .w64 outBase), .val (.int .w64 off10)) := rfl
      rw [hP1] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1
    have hE1_16 : decEnvGet e1 16 = .val (.int .w64 off10) := by
      have h : (match b378Part1 off10 inBase outBase outSliceBase ctPtr fp inBs outBs vLo vHi with
        | some (e, _) => some (decEnvGet e 14, decEnvGet e 16) | none => none) =
        some (.val (.int .w64 outBase), .val (.int .w64 off10)) := rfl
      rw [hP1] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2
    simp only [envGetList, List.map_cons, List.map_nil, ← decEnvGet_eval, hE1_14, hE1_16,
      SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, bases,
      List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]
    dsimp only [off10]; rw [hOutSlice]; rfl
  refine bufFuncMReaches_pure_to_sym hP1Ev ?_
  -- Part 2a: (drop 7).take 43
  refine bufFuncMReaches_of_stepDecOpsFast hBases0 hSym hAlloca hP2a hm1 ?_
  intro m2a hm2a
  rw [hE2a]
  -- Part 2b: drop 50 + b379
  subst hDb1
  have hCheck := b378Part2b_b379_check off10 inBase outBase outSliceBase ctPtr fp inBs outBs vLo vHi
    cLo cHi u45 u47 (decEnvGet e2a)
  dsimp only at hCheck
  cases h2b : b378Part2bU off10 outBase ctPtr fp cLo cHi u45 u47 (decEnvGet e2a)
      [{ base := inBase, len := 32, writable := false, initBs := inBs,
         initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
       { base := outSliceBase, len := 1418, initBs := outBs }] with
  | none => rw [h2b] at hCheck; simp at hCheck
  | some p2 =>
    rcases p2 with ⟨e2, db2⟩
    rw [h2b] at hCheck; dsimp only at hCheck
    cases h379 : b379Run e2 db2 with
    | none => rw [h379] at hCheck; simp at hCheck
    | some p3 =>
      rcases p3 with ⟨e3, db3⟩
      rw [h379] at hCheck
      cases db3 with
      | nil => simp at hCheck
      | cons bIn3 db3' =>
      cases db3' with
      | nil => simp at hCheck
      | cons bOut3 db3'' =>
      cases db3'' with
      | cons _ _ => simp at hCheck
      | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
      obtain ⟨hCond3, hTArgs3, hEArgs3, hDirty3, hC1408, hC1409, hC1410, hC1414, hC1415, hC1416, hC1417⟩ := hCheck
      refine bufFuncMReaches_of_stepDecOpsFast hBases0 hSym hAlloca h2b hm2a ?_
      intro m2 hm2
      simp only [evalPromotedOps, b378_term_eq, evalPromotedTerm]
      have hBrArgs : envGetList (e2.map (SymVal.eval bases))
          [110, 59, 60, 108, 106, 125, 124, 123, 122, 121, 120, 66, 119, 118, 117, 67,
           0, 10, 101, 44, 1, 5, 9, 21, 62, 69] =
          ([110, 59, 60, 108, 106, 125, 124, 123, 122, 121, 120, 66, 119, 118, 117, 67,
            0, 10, 101, 44, 1, 5, 9, 21, 62, 69].map (decEnvGet e2)).map (SymVal.eval bases) := by
        simp only [envGetList, List.map_map]
        apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases e2 v).symm
      rw [hBrArgs]
      refine BufFuncMReaches.ret ?_
      have hMeta2 := stepDecOpsFast_preserves_meta h2b
      have hBases2 : ∀ i db, db2[i]? = some db → db.base = bases i := by
        intro i db hdb
        have hm := hMeta2 i; rw [hdb] at hm
        rcases i with _ | _ | i <;> simp at hm
        · exact hm.1
        · exact hm.1
      have hAddOff : off10 + 10#64 = BitVec.ofNat 64 (10 * (c + 1)) := by
        dsimp only [off10]
        rw [show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add,
          show 10 * c + 10 = 10 * (c + 1) by omega]
      have hCondBool : (!((off10 + 10#64) - 160#64 == 0#64)) = decide (c + 1 < 16) := by
        rw [hAddOff]
        by_cases hlt : c + 1 < 16
        · have hNe : (BitVec.ofNat 64 (10 * (c + 1)) - 160#64 == 0#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro hEq
            have hSub : BitVec.ofNat 64 (10 * (c + 1)) = 160#64 := by bv_solve
            have hToNat := congrArg BitVec.toNat hSub
            simp [BitVec.toNat_ofNat] at hToNat; omega
          simp [hlt, hNe]
        · have hEqC : c + 1 = 16 := by omega
          rw [hEqC]; decide
      refine bufReaches_condBr_of_stepDecOpsFast (decBlk_getElem? 379 (by omega)) b379_term_eq
        hBases2 hSym hAlloca h379 (by rw [hCond3, SymVal.eval, hCondBool]) hm2 ?_
      intro m3 hm3
      -- Extract final buffers
      obtain ⟨cIn3, r31, rfl, hMIn3, hm3'⟩ := decBufsMatch_cons_elim hm3
      obtain ⟨cOut3, r32, rfl, hMOut3, hm3''⟩ := decBufsMatch_cons_elim hm3'
      have hNil3 := decBufsMatch_nil_elim hm3''; subst hNil3
      have hMeta3 := stepDecOpsFast_preserves_meta h379
      have hInMeta : bIn3.base = inBase ∧ bIn3.len = 32 ∧ bIn3.dq = .full ∧ bIn3.initBs = inBs := by
        have h1 := hMeta2 0; have h2 := hMeta3 0
        simp only [List.getElem?_cons_zero] at h1 h2
        cases hdb20 : db2[0]? with
        | none => rw [hdb20] at h1; simp at h1
        | some d20 => rw [hdb20] at h1 h2; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1 h2; exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
      have hOutMeta : bOut3.base = outSliceBase ∧ bOut3.len = 1418 ∧ bOut3.dq = .full ∧ bOut3.initBs = outBs := by
        have h1 := hMeta2 1; have h2 := hMeta3 1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h1 h2
        cases hdb21 : db2[1]? with
        | none => rw [hdb21] at h1; simp at h1
        | some d21 => rw [hdb21] at h1 h2; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1 h2; exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
      have hInDirty : bIn3.dirty = [] := by
        have hD : (match b378Part2bU off10 outBase ctPtr fp cLo cHi u45 u47 (decEnvGet e2a)
            [{ base := inBase, len := 32, writable := false, initBs := inBs,
               initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
             { base := outSliceBase, len := 1418, initBs := outBs }] with
          | some (e, db) => match b379Run e db with | some (_, [bI, _]) => some bI.dirty | _ => none
          | _ => none) = some [] := rfl
        rw [h2b] at hD; dsimp only at hD; rw [h379] at hD; exact Option.some.inj hD
      have hMIn3' := hMIn3; obtain ⟨inBs', hInCell, _⟩ := hMIn3'
      subst hInCell
      have hInEq : inBs' = inBs :=
        decBuf_eq_init_of_dirty_nil rfl rfl hInMeta.2.2.2 hMIn3 hInDirty
      have hMOut3' := hMOut3; obtain ⟨outBsFinal, hOutCell, _⟩ := hMOut3'
      subst hOutCell
      have hOutEq : outBsFinal = outBs' := by
        have hTail := decBuf_matches_tail10_eq hOutMeta.2.1 hDirty3
          (by simpa [hOutMeta.1, hOutMeta.2.2.1] using hMOut3)
          hC1408 hC1409 hC1410 hC1414 hC1415 hC1416 hC1417
        rw [hOutMeta.2.2.2] at hTail
        rw [hTail, ser5Stores_hwCompress5_eq]
      rw [hInMeta.1, hInMeta.2.2.1, hInEq, hOutMeta.1, hOutMeta.2.2.1, hOutEq]
      by_cases hlt : c + 1 < 16
      · simp only [decide_eq_true_eq, eq_true hlt, ↓reduceIte, hTArgs3]
        refine BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩
        simp only [↓reduceIte, ser5IterVals, List.map_cons, List.map_nil, SymVal.eval, bases, hAddOff]
      · simp only [decide_eq_true_eq, eq_false hlt, ↓reduceIte, hEArgs3]
        refine BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩
        simp only [List.map_cons, List.map_nil, SymVal.eval]

private theorem ptsTo_split_abc (base : BitVec 64) (a b c : List (BitVec 8))
    (hBnd : a.length + b.length + c.length ≤ 2 ^ 64) :
    ptsTo base .full (a ++ b ++ c) =
      ptsTo base .full a ∗
      ptsTo (base + BitVec.ofNat 64 a.length) .full b ∗
      ptsTo (base + BitVec.ofNat 64 (a.length + b.length)) .full c := by
  have hLen : (a ++ b ++ c).length = a.length + b.length + c.length := by
    simp [List.length_append, Nat.add_assoc]
  have hSp := ptsTo_split_slice base .full (a ++ b ++ c) a.length b.length
    (by rw [hLen]; omega) (by rw [hLen]; omega)
  have h1 : (a ++ b ++ c).take a.length = a := by
    rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have h2 : ((a ++ b ++ c).drop a.length).take b.length = b := by
    rw [List.append_assoc, List.drop_append, List.drop_of_length_le (Nat.le_refl _), List.nil_append,
        Nat.sub_self, List.drop_zero, List.take_append_of_le_length (Nat.le_refl _),
        List.take_of_length_le (Nat.le_refl _)]
  have h3 : (a ++ b ++ c).drop (a.length + b.length) = c := by
    have hAB : (a ++ b).length = a.length + b.length := List.length_append
    rw [← hAB, List.drop_append, List.drop_of_length_le (Nat.le_refl _), List.nil_append,
        Nat.sub_self, List.drop_zero]
  rw [h1, h2, h3] at hSp
  exact hSp

private theorem step_b378_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {vPoly16 : Poly16} {ct1 ct2Old : List (BitVec 8)} {ctPtr : BitVec 64} {F : SepProp}
    (hCt1Len : ct1.length = 1408) (hCt2Len : ct2Old.length = 160)
    (hPost :
      (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
       ptsTo (ab 0 + 24832#64) .full (ct1 ++ ser5DoneBytes vPoly16 16) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          380 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    ∀ (rem c : Nat) (_hSum : c + (rem + 1) = 16),
      (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
       ptsTo (ab 0 + 24832#64) .full (ct1 ++ ser5DoneBytes vPoly16 c ++ ct2Old.drop (10 * c)) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          378 (ser5IterVals (BitVec.ofNat 64 (10 * c)) (ab 0 + BitVec.ofNat 64 (32624 + 32 * c) + 16#64)
            (ab 0 + 24832#64) ctPtr (ab 0 + 34864#64)) (initRegs (keptAllocaPlan 34800)) := by
  intro rem
  induction rem with
  | zero =>
      intro c hSum
      have hc : c < 16 := by omega
      have hPreLen : (ct1 ++ ser5DoneBytes vPoly16 c).length = 1408 + 10 * c := by
        rw [List.length_append, hCt1Len, ser5DoneBytes_length vPoly16 c (by omega)]
      let curCt := ct1 ++ ser5DoneBytes vPoly16 c ++ ct2Old.drop (10 * c)
      have hCurLen : curCt.length = 1568 := by
        dsimp only [curCt]; rw [List.length_append, hPreLen, List.length_drop, hCt2Len]; omega
      let inSlice := ((poly16ToBytes vPoly16).drop (32 * c)).take 32
      let outWin := (curCt.drop (10 * c)).take 1418
      have hInSliceLen : inSlice.length = 32 := by simp [inSlice, List.length_take, List.length_drop]; omega
      have hOutWinLen : outWin.length = 1418 := by
        dsimp only [outWin]; rw [List.length_take, List.length_drop, hCurLen]; omega
      have hIn0 : inSlice.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * c, by omega⟩) := by
        dsimp only [inSlice]
        rw [List.take_take, Nat.min_eq_left (by omega), show 32 * c = 16 * (2 * c) by omega]
        exact poly16ToBytes_drop_take16 vPoly16 (by omega)
      have hIn1 : (inSlice.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * c + 1, by omega⟩) := by
        dsimp only [inSlice]
        rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
          show 32 * c + 16 = 16 * (2 * c + 1) by omega]
        exact poly16ToBytes_drop_take16 vPoly16 (by omega)
      have hSplitIn := ptsTo_split_slice (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) (32 * c) 32
        (by simp; omega) (by simp)
      have hSplitOut := ptsTo_split_slice (ab 0 + 24832#64) .full curCt (10 * c) 1418
        (by omega) (by omega)
      have hInAddr : ab 0 + 32624#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (32624 + 32 * c) :=
        bv64_add_ofNat_eq (ab 0) (by omega)
      have hOutAddr : ab 0 + 24832#64 + BitVec.ofNat 64 (10 * c) = ab 0 + BitVec.ofNat 64 (24832 + 10 * c) :=
        bv64_add_ofNat_eq (ab 0) (by omega)
      let F_in := ptsTo (ab 0 + 32624#64) .full ((poly16ToBytes vPoly16).take (32 * c)) ∗
        ptsTo (ab 0 + 32624#64 + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes vPoly16).drop (32 * c + 32))
      let F_out := ptsTo (ab 0 + 24832#64) .full (curCt.take (10 * c)) ∗
        ptsTo (ab 0 + 24832#64 + BitVec.ofNat 64 (10 * c + 1418)) .full (curCt.drop (10 * c + 1418))
      have hEnter :
          (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
           ptsTo (ab 0 + 24832#64) .full curCt ∗ F) ⊢
          (interpBufMem arm64V4Arch.logic
            [.init (ab 0 + BitVec.ofNat 64 (32624 + 32 * c)) .full inSlice,
             .init (ab 0 + BitVec.ofNat 64 (24832 + 10 * c)) .full outWin] ∗
           (F_in ∗ F_out ∗ F)) := by
        rw [interpBufMem_pair, hSplitIn, hSplitOut, hInAddr, hOutAddr]
        dsimp only [F_in, F_out, inSlice, outWin]
        sep_perm
      refine Entails.trans hEnter ?_
      have hReach := bufReaches_keptAllocaPlan (sz := 34800)
        (b378_b379_one_iter_buf (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
          (rs := initRegs (keptAllocaPlan 34800)) (inBase := ab 0 + BitVec.ofNat 64 (32624 + 32 * c))
          (ctPtr := ctPtr) (fp := ab 0 + 34864#64)
          hc hOutAddr hInSliceLen hOutWinLen hIn0 hIn1)
      refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid hReach ?_
        (fun _ _ _ h => by
          have h2 := h.2
          simp only [show ¬(c + 1 < 16) by omega, ↓reduceIte] at h2
          cases h2)
      intro nb nvs nrs m' ⟨hm', hJump⟩
      subst hm'
      simp only [show ¬(c + 1 < 16) by omega, ↓reduceIte] at hJump
      cases hJump
      have hNewCt :
          curCt.take (10 * c) ++ (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc) ++ curCt.drop (10 * c + 1418) =
          ct1 ++ ser5DoneBytes vPoly16 16 := by
        have hC16 : c + 1 = 16 := by omega
        have hTakePre : curCt.take (10 * c) = (ct1 ++ ser5DoneBytes vPoly16 c).take (10 * c) := by
          dsimp only [curCt]; rw [List.take_append_of_le_length (by omega)]
        have hWinTake : outWin.take 1408 = (ct1 ++ ser5DoneBytes vPoly16 c).drop (10 * c) := by
          dsimp only [outWin, curCt]
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp [List.length_drop, hPreLen]),
            List.take_of_length_le (by simp [List.length_drop, hPreLen])]
        have hDropSuf : curCt.drop (10 * c + 1418) = [] := List.drop_eq_nil_of_le (by omega)
        have hDone16 : ser5DoneBytes vPoly16 16 = ser5DoneBytes vPoly16 c ++ ser5Chunk5 vPoly16 c hc := by
          rw [← hC16]; dsimp only [ser5DoneBytes]; simp [hc]
        rw [hTakePre, hWinTake, hDropSuf, List.append_nil, hDone16,
          ← List.append_assoc, List.take_append_drop, List.append_assoc]
      have hMerge :
          (interpBufMem arm64V4Arch.logic
            [.init (ab 0 + BitVec.ofNat 64 (32624 + 32 * c)) .full inSlice,
             .init (ab 0 + BitVec.ofNat 64 (24832 + 10 * c)) .full (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc)] ∗
           (F_in ∗ F_out ∗ F)) ⊢
          (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
           ptsTo (ab 0 + 24832#64) .full (ct1 ++ ser5DoneBytes vPoly16 16) ∗ F) := by
        rw [interpBufMem_pair]
        have hMIn : ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) =
            ptsTo (ab 0 + BitVec.ofNat 64 (32624 + 32 * c)) .full inSlice ∗ F_in := by
          rw [hSplitIn, hInAddr]; dsimp only [F_in, inSlice]; sep_perm
        have hMOut : ptsTo (ab 0 + 24832#64) .full (ct1 ++ ser5DoneBytes vPoly16 16) =
            ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 10 * c)) .full (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc) ∗ F_out := by
          rw [← hNewCt]
          have hL1 : (curCt.take (10 * c)).length = 10 * c := by simp [List.length_take, hCurLen]; omega
          have hL2 : (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc).length = 1418 := by
            simp [List.length_take, hOutWinLen, ser5Chunk5_length]
          have hSp := ptsTo_split_abc (ab 0 + 24832#64) (curCt.take (10 * c))
            (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc) (curCt.drop (10 * c + 1418))
            (by rw [hL1, hL2, List.length_drop, hCurLen]; omega)
          rw [hL1, hL2] at hSp
          rw [hSp, hOutAddr]; dsimp only [F_out]; sep_perm
        rw [hMIn, hMOut]; sep_perm
      exact Entails.trans hMerge hPost
  | succ rem' ih =>
      intro c hSum
      have hc : c < 16 := by omega
      have hPreLen : (ct1 ++ ser5DoneBytes vPoly16 c).length = 1408 + 10 * c := by
        rw [List.length_append, hCt1Len, ser5DoneBytes_length vPoly16 c (by omega)]
      let curCt := ct1 ++ ser5DoneBytes vPoly16 c ++ ct2Old.drop (10 * c)
      have hCurLen : curCt.length = 1568 := by
        dsimp only [curCt]
        rw [List.length_append, hPreLen, List.length_drop, hCt2Len]; omega
      let inSlice := ((poly16ToBytes vPoly16).drop (32 * c)).take 32
      let outWin := (curCt.drop (10 * c)).take 1418
      have hInSliceLen : inSlice.length = 32 := by simp [inSlice, List.length_take, List.length_drop]; omega
      have hOutWinLen : outWin.length = 1418 := by
        dsimp only [outWin]; rw [List.length_take, List.length_drop, hCurLen]; omega
      have hIn0 : inSlice.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * c, by omega⟩) := by
        dsimp only [inSlice]
        rw [List.take_take, Nat.min_eq_left (by omega), show 32 * c = 16 * (2 * c) by omega]
        exact poly16ToBytes_drop_take16 vPoly16 (by omega)
      have hIn1 : (inSlice.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vPoly16 ⟨2 * c + 1, by omega⟩) := by
        dsimp only [inSlice]
        rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
          show 32 * c + 16 = 16 * (2 * c + 1) by omega]
        exact poly16ToBytes_drop_take16 vPoly16 (by omega)
      have hSplitIn := ptsTo_split_slice (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) (32 * c) 32
        (by simp; omega) (by simp)
      have hSplitOut := ptsTo_split_slice (ab 0 + 24832#64) .full curCt (10 * c) 1418
        (by omega) (by omega)
      have hInAddr : ab 0 + 32624#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (32624 + 32 * c) :=
        bv64_add_ofNat_eq (ab 0) (by omega)
      have hOutAddr : ab 0 + 24832#64 + BitVec.ofNat 64 (10 * c) = ab 0 + BitVec.ofNat 64 (24832 + 10 * c) :=
        bv64_add_ofNat_eq (ab 0) (by omega)
      let F_in := ptsTo (ab 0 + 32624#64) .full ((poly16ToBytes vPoly16).take (32 * c)) ∗
        ptsTo (ab 0 + 32624#64 + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes vPoly16).drop (32 * c + 32))
      let F_out := ptsTo (ab 0 + 24832#64) .full (curCt.take (10 * c)) ∗
        ptsTo (ab 0 + 24832#64 + BitVec.ofNat 64 (10 * c + 1418)) .full (curCt.drop (10 * c + 1418))
      have hEnter :
          (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
           ptsTo (ab 0 + 24832#64) .full curCt ∗ F) ⊢
          (interpBufMem arm64V4Arch.logic
            [.init (ab 0 + BitVec.ofNat 64 (32624 + 32 * c)) .full inSlice,
             .init (ab 0 + BitVec.ofNat 64 (24832 + 10 * c)) .full outWin] ∗
           (F_in ∗ F_out ∗ F)) := by
        rw [interpBufMem_pair, hSplitIn, hSplitOut, hInAddr, hOutAddr]
        dsimp only [F_in, F_out, inSlice, outWin]
        sep_perm
      refine Entails.trans hEnter ?_
      have hReach := bufReaches_keptAllocaPlan (sz := 34800)
        (b378_b379_one_iter_buf (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
          (rs := initRegs (keptAllocaPlan 34800)) (inBase := ab 0 + BitVec.ofNat 64 (32624 + 32 * c))
          (ctPtr := ctPtr) (fp := ab 0 + 34864#64)
          hc hOutAddr hInSliceLen hOutWinLen hIn0 hIn1)
      refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid hReach ?_
        (fun _ _ _ h => by
          have h2 := h.2
          simp only [show c + 1 < 16 by omega, ↓reduceIte] at h2
          cases h2)
      intro nb nvs nrs m' ⟨hm', hJump⟩
      subst hm'
      simp only [show c + 1 < 16 by omega, ↓reduceIte] at hJump
      cases hJump
      have hNewCt :
          curCt.take (10 * c) ++ (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc) ++ curCt.drop (10 * c + 1418) =
          ct1 ++ ser5DoneBytes vPoly16 (c + 1) ++ ct2Old.drop (10 * (c + 1)) := by
        have hTakePre : curCt.take (10 * c) = (ct1 ++ ser5DoneBytes vPoly16 c).take (10 * c) := by
          dsimp only [curCt]; rw [List.take_append_of_le_length (by omega)]
        have hWinTake : outWin.take 1408 = (ct1 ++ ser5DoneBytes vPoly16 c).drop (10 * c) := by
          dsimp only [outWin, curCt]
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp [List.length_drop, hPreLen]),
            List.take_of_length_le (by simp [List.length_drop, hPreLen])]
        have hDropSuf : curCt.drop (10 * c + 1418) = ct2Old.drop (10 * (c + 1)) := by
          dsimp only [curCt]
          rw [List.drop_append, List.drop_of_length_le (by rw [hPreLen]; omega), List.nil_append,
            hPreLen, List.drop_drop]
          congr 1; omega
        rw [hTakePre, hWinTake, hDropSuf]
        have hDoneSucc : ser5DoneBytes vPoly16 (c + 1) = ser5DoneBytes vPoly16 c ++ ser5Chunk5 vPoly16 c hc := by
          dsimp only [ser5DoneBytes]; simp [hc]
        rw [hDoneSucc, ← List.append_assoc, List.take_append_drop]
        simp [List.append_assoc]
      have hMerge :
          (interpBufMem arm64V4Arch.logic
            [.init (ab 0 + BitVec.ofNat 64 (32624 + 32 * c)) .full inSlice,
             .init (ab 0 + BitVec.ofNat 64 (24832 + 10 * c)) .full (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc)] ∗
           (F_in ∗ F_out ∗ F)) ⊢
          (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
           ptsTo (ab 0 + 24832#64) .full (ct1 ++ ser5DoneBytes vPoly16 (c + 1) ++ ct2Old.drop (10 * (c + 1))) ∗ F) := by
        rw [interpBufMem_pair]
        have hMIn : ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) =
            ptsTo (ab 0 + BitVec.ofNat 64 (32624 + 32 * c)) .full inSlice ∗ F_in := by
          rw [hSplitIn, hInAddr]; dsimp only [F_in, inSlice]; sep_perm
        have hMOut : ptsTo (ab 0 + 24832#64) .full
            (ct1 ++ ser5DoneBytes vPoly16 (c + 1) ++ ct2Old.drop (10 * (c + 1))) =
            ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 10 * c)) .full (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc) ∗ F_out := by
          rw [← hNewCt]
          have hL1 : (curCt.take (10 * c)).length = 10 * c := by simp [List.length_take, hCurLen]; omega
          have hL2 : (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc).length = 1418 := by
            simp [List.length_take, hOutWinLen, ser5Chunk5_length]
          have hSp := ptsTo_split_abc (ab 0 + 24832#64) (curCt.take (10 * c))
            (outWin.take 1408 ++ ser5Chunk5 vPoly16 c hc) (curCt.drop (10 * c + 1418))
            (by rw [hL1, hL2, List.length_drop, hCurLen]; omega)
          rw [hL1, hL2] at hSp
          rw [hSp, hOutAddr]; dsimp only [F_out]; sep_perm
        rw [hMIn, hMOut]; sep_perm
      refine Entails.trans hMerge ?_
      have hPtrNext : ab 0 + BitVec.ofNat 64 (32624 + 32 * c) + 48#64 =
          ab 0 + BitVec.ofNat 64 (32624 + 32 * (c + 1)) + 16#64 := by
        rw [bv64_add_ofNat_eq (ab 0) (c := 32624 + 32 * c + 48) rfl,
            bv64_add_ofNat_eq (ab 0) (c := 32624 + 32 * (c + 1) + 16) rfl]
        congr 2
      rw [hPtrNext]
      exact ih (c + 1) (by omega)

private theorem step_b377_to_b380
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {vPoly16 : Poly16} {ct1 ct2Old : List (BitVec 8)} {ctPtr : BitVec 64} {dq49 : Dfrac}
    (hCt1Len : ct1.length = 1408) (hCt2Len : ct2Old.length = 160)
    (F : SepProp)
    (hPost :
      (ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
       ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
       ptsTo (ab 0 + 24832#64) .full (ct1 ++ ser5DoneBytes vPoly16 16) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          380 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
     ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
     ptsTo (ab 0 + 24832#64) .full (ct1 ++ ct2Old) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        377 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800)) := by
  let bases : Nat → BitVec 64 := fun i => if i = 0 then envCtx.symAddr 49 else ab 0
  have hSym : ∀ s sv, b377SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro s sv h
    by_cases h49 : s = 49
    · subst h49; simp [b377SymMap] at h; subst h; rfl
    · simp [b377SymMap] at h
  have hAlloca : ∀ slot sv, b377AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [b377AllocaMap] at h; subst h; rfl | succ _ => simp [b377AllocaMap] at h
  have hEnter :
      (ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
       ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
       ptsTo (ab 0 + 24832#64) .full (ct1 ++ ct2Old) ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes] ∗
       (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
        ptsTo (ab 0 + 24832#64) .full (ct1 ++ ct2Old) ∗ F)) := by
    rw [interpBufMem_single]; sep_perm
  refine Entails.trans hEnter ?_
  let db49 : DecBuf :=
    { base := envCtx.symAddr 49, len := 8, dq := dq49, writable := false,
      initBs := cst8_off130Atom.bytes, constBytes := some cst8_off130Atom.bytes }
  have hCheck := b377_run_eq (envCtx.symAddr 49) ctPtr dq49
  cases hR : b377Run (envCtx.symAddr 49) ctPtr dq49 with
  | none => rw [hR] at hCheck; simp at hCheck
  | some p =>
    rcases p with ⟨e, db'⟩
    cases db' with
    | nil => rw [hR] at hCheck; simp at hCheck
    | cons b0 db'' =>
    cases db'' with
    | cons _ _ => rw [hR] at hCheck; simp at hCheck
    | nil =>
    rw [hR] at hCheck; simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
    obtain ⟨hArgsOut, hDirty0, hBase0, hDq0, hInit0⟩ := hCheck
    have hBases0 : ∀ i db, ([db49])[i]? = some db → db.base = bases i := by
      intro i db h; rcases i with _ | i <;> simp [db49] at h; subst h; rfl
    have hLen49 : cst8_off130Atom.bytes.length = 8 := by decide
    have hM0 : DecBufsMatch bases [db49] [.init (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes] := by
      refine decBufsMatch_cons ?_ decBufsMatch_nil
      exact ⟨cst8_off130Atom.bytes, rfl, (fun h => nomatch h), hLen49, by dsimp only [db49]; decide, hLen49,
        (fun cb h => by cases h; rfl), (fun _ _ _ => rfl),
        (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    have hReach377 : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          out = .jump 378 (ser5IterVals 0#64 (ab 0 + 32640#64) (ab 0 + 24832#64) ctPtr (ab 0 + 34864#64))
            (initRegs (keptAllocaPlan 34800)) ∧
          m' = [.init (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes])
        377 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))
        [.init (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes] arm64BufRawSem := by
      have hArgs377 : [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] =
          ([.val (.int .w64 ctPtr), .ptr 1 34864] : List SymVal).map (SymVal.eval bases) := rfl
      rw [hArgs377]
      refine bufReaches_br_of_stepDecOpsFast (decBlk_getElem? 377 (by omega)) b377_term_eq
        hBases0 hSym hAlloca hR hM0 ?_
      intro m' hm'
      obtain ⟨c0', r0', rfl, hM', hm''⟩ := decBufsMatch_cons_elim hm'
      have hNil' := decBufsMatch_nil_elim hm''; subst hNil'
      have hM'2 := hM'
      obtain ⟨bs', hCell, _⟩ := hM'2
      subst hCell
      have hBsEq : bs' = cst8_off130Atom.bytes :=
        decBuf_eq_init_of_dirty_nil hBase0 hDq0 hInit0 (by simpa [hBase0, hDq0] using hM') hDirty0
      rw [hBase0, hDq0, hBsEq, hArgsOut]
      refine BufReachesAux.done _ _ _ _ ⟨?_, rfl⟩
      simp only [ser5IterVals, List.map_cons, List.map_nil, SymVal.eval, bases]
      rfl
    refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid
      (bufReaches_keptAllocaPlan (sz := 34800) hReach377) ?_ (fun _ _ _ h => by cases h.1)
    intro nb nvs nrs m' ⟨hJ, hm'⟩
    cases hJ; subst hm'
    have hPrep :
        (interpBufMem arm64V4Arch.logic [.init (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes] ∗
         (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
          ptsTo (ab 0 + 24832#64) .full (ct1 ++ ct2Old) ∗ F)) ⊢
        (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vPoly16) ∗
         ptsTo (ab 0 + 24832#64) .full (ct1 ++ ser5DoneBytes vPoly16 0 ++ ct2Old.drop (10 * 0)) ∗
         (ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗ F)) := by
      rw [interpBufMem_single]
      simp only [ser5DoneBytes, List.append_nil, Nat.mul_zero, List.drop_zero]
      sep_perm
    refine Entails.trans hPrep ?_
    have hStartPtr : ab 0 + 32640#64 = ab 0 + BitVec.ofNat 64 (32624 + 32 * 0) + 16#64 :=
      (bv64_add_ofNat_eq (ab 0) (a := 32624) (b := 16) (c := 32640) rfl).symm
    rw [hStartPtr, show (0#64 : BitVec 64) = BitVec.ofNat 64 (10 * 0) from rfl]
    refine step_b378_loop (F := ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗ F)
      hCt1Len hCt2Len ?_ 15 0 rfl
    exact Entails.trans (by sep_perm) hPost

private def b376IterVals (invPtr mPtr e2Ptr ctPtr fp rem : BitVec 64) : List Val :=
  [ .int .w64 invPtr,
    .int .w64 mPtr,
    .int .w64 e2Ptr,
    .int .w64 ctPtr,
    .int .w64 fp,
    .int .w64 rem,
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16),
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16),
    .int .w64 1441#64,
    .int .w64 55457#64 ]

private theorem b376_one_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {invBase mBase e2Base ctPtr fp : BitVec 64}
    {inv16 e2_16 m16 : Poly16} {c rem : Nat} (hc : c < 16) (hSum : c + (rem + 1) = 16)
    {invBs mBs e2Bs : List (BitVec 8)}
    (hInvLen : invBs.length = 32) (hMLen : mBs.length = 32) (hE2Len : e2Bs.length = 32)
    (hInv0 : invBs.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 inv16 ⟨2 * c, by omega⟩))
    (hInv1 : (invBs.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 inv16 ⟨2 * c + 1, by omega⟩))
    (hM0 : mBs.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 m16 ⟨2 * c, by omega⟩))
    (hM1 : (mBs.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 m16 ⟨2 * c + 1, by omega⟩))
    (hE20 : e2Bs.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 e2_16 ⟨2 * c, by omega⟩))
    (hE21 : (e2Bs.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 e2_16 ⟨2 * c + 1, by omega⟩)) :
    let vOut := Decaps768ReencVPure.reencVPoly16 inv16 e2_16 m16
    let invBs' := leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c, by omega⟩) ++
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c + 1, by omega⟩)
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        m' = [.init invBase .full invBs', .init mBase .full mBs, .init e2Base .full e2Bs] ∧
        (if rem ≠ 0 then
          out = .jump 376 (b376IterVals (invBase + 48#64) (mBase + 48#64) (e2Base + 48#64)
            ctPtr fp (BitVec.ofNat 64 rem)) rs
        else
          out = .jump 377 [.int .w64 ctPtr, .int .w64 fp] rs))
      376 (b376IterVals (invBase + 16#64) (mBase + 16#64) (e2Base + 16#64)
        ctPtr fp (BitVec.ofNat 64 (rem + 1))) rs
      [.init invBase .full invBs, .init mBase .full mBs, .init e2Base .full e2Bs] arm64BufRawSem := by
  intro vOut invBs'
  let bases : Nat → BitVec 64 := fun i => if i = 0 then invBase else if i = 1 then mBase else e2Base
  let vInvLo := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 inv16 ⟨2 * c, by omega⟩
  let vInvHi := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 inv16 ⟨2 * c + 1, by omega⟩
  let vMLo := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 m16 ⟨2 * c, by omega⟩
  let vMHi := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 m16 ⟨2 * c + 1, by omega⟩
  let vE2Lo := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 e2_16 ⟨2 * c, by omega⟩
  let vE2Hi := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 e2_16 ⟨2 * c + 1, by omega⟩
  let remBV : BitVec 64 := BitVec.ofNat 64 (rem + 1)
  let sargs : List SymVal :=
    [ .ptr 0 16, .ptr 1 16, .ptr 2 16,
      .val (.int .w64 ctPtr), .val (.int .w64 fp), .val (.int .w64 remBV),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
      .val (.int .w64 1441#64), .val (.int .w64 55457#64) ]
  let db0 : List DecBuf :=
    [{ base := invBase, len := 32, initBs := invBs,
       initReads := [(0, .w128, .val (.v128 vInvLo)), (16, .w128, .val (.v128 vInvHi))] },
     { base := mBase, len := 32, writable := false, initBs := mBs,
       initReads := [(0, .w128, .val (.v128 vMLo)), (16, .w128, .val (.v128 vMHi))] },
     { base := e2Base, len := 32, writable := false, initBs := e2Bs,
       initReads := [(0, .w128, .val (.v128 vE2Lo)), (16, .w128, .val (.v128 vE2Hi))] }]
  have hCheck := b376SymArgs_check invBase mBase e2Base ctPtr fp remBV invBs mBs e2Bs
    vInvLo vInvHi vMLo vMHi vE2Lo vE2Hi
  cases hStep : stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 376).ops sargs.reverse db0 with
  | none => dsimp only [sargs, db0] at hStep; dsimp only at hCheck; rw [hStep] at hCheck; simp at hCheck
  | some p =>
    rcases p with ⟨e, db'⟩
    cases db' with
    | nil => dsimp only [sargs, db0] at hStep; dsimp only at hCheck; rw [hStep] at hCheck; simp at hCheck
    | cons bInv db1 =>
    cases db1 with
    | nil => dsimp only [sargs, db0] at hStep; dsimp only at hCheck; rw [hStep] at hCheck; simp at hCheck
    | cons bM db2 =>
    cases db2 with
    | nil => dsimp only [sargs, db0] at hStep; dsimp only at hCheck; rw [hStep] at hCheck; simp at hCheck
    | cons bE2 db3 =>
    cases db3 with
    | cons _ _ => dsimp only [sargs, db0] at hStep; dsimp only at hCheck; rw [hStep] at hCheck; simp at hCheck
    | nil =>
    dsimp only at hCheck
    rw [show stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 376).ops sargs.reverse db0 =
        some (e, [bInv, bM, bE2]) from hStep] at hCheck
    simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
    obtain ⟨hC0, hC16, hCond, hT6, hE2⟩ := hCheck
    have hBases0 : ∀ i db, db0[i]? = some db → db.base = bases i := by
      intro i db h; rcases i with _ | _ | _ | i <;> simp [db0] at h
      · subst h; rfl
      · subst h; rfl
      · subst h; rfl
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) :=
      fun _ _ h => nomatch h
    have hAlloca : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
      fun _ _ h => nomatch h
    have hMkRead : ∀ (bs : List (BitVec 8)) (v0 v1 : BitVec 128),
        bs.take 16 = leBytes128 v0 → (bs.drop 16).take 16 = leBytes128 v1 →
        ∀ o w sv, (o, w, sv) ∈ [(0, .w128, .val (.v128 v0)), (16, .w128, .val (.v128 v1))] →
        o + w.bytes ≤ 32 ∧ symValHasMemW w sv = true ∧
        (bs.drop o).take w.bytes = Val.encodeLE w (sv.eval bases) := by
      intro bs v0 v1 h0 h1 o w sv hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using h0⟩
      · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using h1⟩
    have hMatch0 : DecBufsMatch bases db0 [.init invBase .full invBs, .init mBase .full mBs, .init e2Base .full e2Bs] := by
      refine decBufsMatch_cons ?_ (decBufsMatch_cons ?_ (decBufsMatch_cons ?_ decBufsMatch_nil))
      · exact ⟨invBs, rfl, (fun _ => rfl), hInvLen, by dsimp only; decide, hInvLen, (fun _ h => nomatch h),
          (fun _ _ _ => rfl), hMkRead invBs vInvLo vInvHi hInv0 hInv1,
          (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      · exact ⟨mBs, rfl, (fun h => nomatch h), hMLen, by dsimp only; decide, hMLen, (fun _ h => nomatch h),
          (fun _ _ _ => rfl), hMkRead mBs vMLo vMHi hM0 hM1,
          (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      · exact ⟨e2Bs, rfl, (fun h => nomatch h), hE2Len, by dsimp only; decide, hE2Len, (fun _ h => nomatch h),
          (fun _ _ _ => rfl), hMkRead e2Bs vE2Lo vE2Hi hE20 hE21,
          (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    have hSubRem : remBV - 1#64 = BitVec.ofNat 64 rem := by
      dsimp only [remBV]
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]
      bv_solve
    have hCondBool : (!((remBV - 1#64) == 0#64)) = decide (rem ≠ 0) := by
      rw [hSubRem]
      by_cases hr : rem = 0
      · subst hr; decide
      · have hNe : (BitVec.ofNat 64 rem == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro hEq; have hTN := congrArg BitVec.toNat hEq
          simp [BitVec.toNat_ofNat] at hTN; omega
        simp [hr, hNe]
    have hArgsEq : b376IterVals (invBase + 16#64) (mBase + 16#64) (e2Base + 16#64) ctPtr fp remBV =
        sargs.map (SymVal.eval bases) := rfl
    rw [hArgsEq]
    refine bufReaches_condBr_of_stepDecOpsFast (decBlk_getElem? 376 (by omega)) b376_term_eq
      hBases0 hSym hAlloca hStep (by rw [hCond, SymVal.eval, hCondBool]) hMatch0 ?_
    intro m' hm'
    obtain ⟨cInv, r1, rfl, hMInv, hm1⟩ := decBufsMatch_cons_elim hm'
    obtain ⟨cM, r2, rfl, hMM, hm2⟩ := decBufsMatch_cons_elim hm1
    obtain ⟨cE2, r3, rfl, hME2, hm3⟩ := decBufsMatch_cons_elim hm2
    have hNil3 := decBufsMatch_nil_elim hm3; subst hNil3
    have hMeta := stepDecOpsFast_preserves_meta hStep
    have hMetaInv : bInv.base = invBase ∧ bInv.len = 32 ∧ bInv.dq = .full ∧ bInv.initBs = invBs := by
      have h := hMeta 0; simp [db0] at h; exact h
    have hMetaM : bM.base = mBase ∧ bM.len = 32 ∧ bM.dq = .full ∧ bM.initBs = mBs := by
      have h := hMeta 1; simp [db0] at h; exact h
    have hMetaE2 : bE2.base = e2Base ∧ bE2.len = 32 ∧ bE2.dq = .full ∧ bE2.initBs = e2Bs := by
      have h := hMeta 2; simp [db0] at h; exact h
    have hDirtyME2 : bM.dirty = [] ∧ bE2.dirty = [] := by
      have hD : (match stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 376).ops sargs.reverse db0 with
        | some (_, [_, b1, b2]) => some (b1.dirty, b2.dirty) | _ => none) = some ([], []) := rfl
      rw [hStep] at hD; simp only [Option.some.injEq, Prod.mk.injEq] at hD; exact hD
    have hMInv2 := hMInv; obtain ⟨invOutBs, hCInv, _⟩ := hMInv2; subst hCInv
    have hMM2 := hMM; obtain ⟨mOutBs, hCM, _⟩ := hMM2; subst hCM
    have hME22 := hME2; obtain ⟨e2OutBs, hCE2, _⟩ := hME22; subst hCE2
    have hMEq : mOutBs = mBs := decBuf_eq_init_of_dirty_nil rfl rfl hMetaM.2.2.2 hMM hDirtyME2.1
    have hE2Eq : e2OutBs = e2Bs := decBuf_eq_init_of_dirty_nil rfl rfl hMetaE2.2.2.2 hME2 hDirtyME2.2
    have hInvEq : invOutBs = invBs' := by
      have hW := decBuf_matches_write2x128 hMetaInv.2.1 hMInv hC0 hC16
      rw [hW]
      dsimp only [vInvLo, vInvHi, vMLo, vMHi, vE2Lo, vE2Hi, invBs', vOut]
      rw [Decaps768ReencVPure.hwReencVAddVecL_eq inv16 e2_16 m16 hc,
        Decaps768ReencVPure.hwReencVAddVecR_eq inv16 e2_16 m16 hc]
    rw [hMetaInv.1, hMetaInv.2.2.1, hInvEq, hMetaM.1, hMetaM.2.2.1, hMEq,
      hMetaE2.1, hMetaE2.2.2.1, hE2Eq]
    have hTFull : [1, 27, 39, 70, 69, 46, 67, 66, 65, 64, 63, 62].map (decEnvGet e) =
        [ .ptr 0 48, .ptr 1 48, .ptr 2 48, .val (.int .w64 ctPtr), .val (.int .w64 fp),
          .val (.int .w64 (remBV - 1#64)),
          .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
          .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
          .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
          .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
          .val (.int .w64 1441#64), .val (.int .w64 55457#64) ] := by
      have hRest : [67, 66, 65, 64, 63, 62].map (decEnvGet e) =
          [ .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
            .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
            .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
            .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
            .val (.int .w64 1441#64), .val (.int .w64 55457#64) ] := by
        have hT : (match stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 376).ops sargs.reverse db0 with
          | some (e', _) => some ([67, 66, 65, 64, 63, 62].map (decEnvGet e')) | _ => none) =
          some [ .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
            .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
            .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
            .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
            .val (.int .w64 1441#64), .val (.int .w64 55457#64) ] := rfl
        rw [hStep] at hT; exact Option.some.inj hT
      have hSplit : [1, 27, 39, 70, 69, 46, 67, 66, 65, 64, 63, 62] =
          [1, 27, 39, 70, 69, 46] ++ [67, 66, 65, 64, 63, 62] := rfl
      rw [hSplit, List.map_append, hT6, hRest]; rfl
    by_cases hr : rem ≠ 0
    · simp only [decide_eq_true_eq, eq_true hr, ↓reduceIte, hTFull]
      refine BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩
      simp only [↓reduceIte, b376IterVals, List.map_cons, List.map_nil, SymVal.eval, bases, hSubRem]
      rfl
    · simp only [decide_eq_true_eq, eq_false hr, ↓reduceIte, hE2]
      refine BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, SymVal.eval]

private theorem take_mul_zero_append_drop_mul_zero (a b : List (BitVec 8)) :
    a.take (32 * 0) ++ b.drop (32 * 0) = b := rfl

private theorem dec_leBytes128_len (v : BitVec 128) : (leBytes128 v).length = 16 := by simp

private theorem dec_sep_focus3_perm (A1 A2 A3 B1 B2 B3 C1 C2 C3 F : SepProp) :
    ((A1 ∗ A2 ∗ A3) ∗ (B1 ∗ B2 ∗ B3) ∗ (C1 ∗ C2 ∗ C3) ∗ F) ⊢
      ((A2 ∗ B2 ∗ C2 ∗ emp) ∗ ((A1 ∗ A3) ∗ (B1 ∗ B3) ∗ (C1 ∗ C3) ∗ F)) := by
  sep_perm

private theorem dec_sep_unfocus3_perm (A1 A2 A3 B1 B2 B3 C1 C2 C3 F : SepProp) :
    ((A2 ∗ B2 ∗ C2 ∗ emp) ∗ ((A1 ∗ A3) ∗ (B1 ∗ B3) ∗ (C1 ∗ C3) ∗ F)) ⊢
      ((A1 ∗ A2 ∗ A3) ∗ (B1 ∗ B2 ∗ B3) ∗ (C1 ∗ C2 ∗ C3) ∗ F) := by
  sep_perm

private theorem step_b376_to_b377_core
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {inv16 e2_16 m16 vOut : Poly16}
    (hvOutEq : vOut = Decaps768ReencVPure.reencVPoly16 inv16 e2_16 m16)
    {ctPtr : BitVec 64} {F : SepProp}
    (hPost :
      (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vOut) ∗
       ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
       ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          377 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes inv16) ∗
     ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
     ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        376 (b376IterVals (ab 0 + 32640#64) (ab 0 + 26464#64) (ab 0 + 33152#64)
          ctPtr (ab 0 + 34864#64) 16#64) (initRegs (keptAllocaPlan 34800)) := by
  have hOneStep : ∀ (rem c : Nat) (hSum : c + (rem + 1) = 16),
      let curInv := (poly16ToBytes vOut).take (32 * c) ++ (poly16ToBytes inv16).drop (32 * c)
      let nextInv := (poly16ToBytes vOut).take (32 * (c + 1)) ++ (poly16ToBytes inv16).drop (32 * (c + 1))
      ((ptsTo (ab 0 + 32624#64) .full nextInv ∗
        ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
        ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) ⊢
        if rem ≠ 0 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
            376 (b376IterVals (ab 0 + BitVec.ofNat 64 (32624 + 32 * (c + 1)) + 16#64)
              (ab 0 + BitVec.ofNat 64 (26448 + 32 * (c + 1)) + 16#64)
              (ab 0 + BitVec.ofNat 64 (33136 + 32 * (c + 1)) + 16#64)
              ctPtr (ab 0 + 34864#64) (BitVec.ofNat 64 rem)) (initRegs (keptAllocaPlan 34800))
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
            377 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) →
      (ptsTo (ab 0 + 32624#64) .full curInv ∗
       ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
       ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          376 (b376IterVals (ab 0 + BitVec.ofNat 64 (32624 + 32 * c) + 16#64)
            (ab 0 + BitVec.ofNat 64 (26448 + 32 * c) + 16#64)
            (ab 0 + BitVec.ofNat 64 (33136 + 32 * c) + 16#64)
            ctPtr (ab 0 + 34864#64) (BitVec.ofNat 64 (rem + 1))) (initRegs (keptAllocaPlan 34800)) := by
    intro rem c hSum curInv nextInv hCont
    have hc : c < 16 := by omega
    have hCurLen : curInv.length = 512 := by
      dsimp only [curInv]
      rw [List.length_append, List.length_take, List.length_drop, poly16ToBytes_length, poly16ToBytes_length]
      omega
    have hInvSlice : (curInv.drop (32 * c)).take 32 = ((poly16ToBytes inv16).drop (32 * c)).take 32 := by
      dsimp only [curInv]
      have hTL : ((poly16ToBytes vOut).take (32 * c)).length = 32 * c := by
        rw [List.length_take, poly16ToBytes_length]; omega
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hTL, Nat.sub_self, List.drop_zero]
    let invSl := (curInv.drop (32 * c)).take 32
    let mSl := ((poly16ToBytes m16).drop (32 * c)).take 32
    let e2Sl := ((poly16ToBytes e2_16).drop (32 * c)).take 32
    have hSlLen : ∀ p : Poly16, (((poly16ToBytes p).drop (32 * c)).take 32).length = 32 := fun p => by
      rw [List.length_take, List.length_drop, poly16ToBytes_length]; omega
    have hSl0 : ∀ p : Poly16, (((poly16ToBytes p).drop (32 * c)).take 32).take 16 =
        leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨2 * c, by omega⟩) := fun p => by
      rw [List.take_take, Nat.min_eq_left (by omega), show 32 * c = 16 * (2 * c) by omega]
      exact poly16ToBytes_drop_take16 p (by omega)
    have hSl1 : ∀ p : Poly16, ((((poly16ToBytes p).drop (32 * c)).take 32).drop 16).take 16 =
        leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨2 * c + 1, by omega⟩) := fun p => by
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
        show 32 * c + 16 = 16 * (2 * c + 1) by omega]
      exact poly16ToBytes_drop_take16 p (by omega)
    have hSpInv := ptsTo_split_slice (ab 0 + 32624#64) .full curInv (32 * c) 32 (by omega) (by omega)
    have hSpM := ptsTo_split_slice (ab 0 + 26448#64) .full (poly16ToBytes m16) (32 * c) 32
      (by rw [poly16ToBytes_length]; omega) (by rw [poly16ToBytes_length]; omega)
    have hSpE2 := ptsTo_split_slice (ab 0 + 33136#64) .full (poly16ToBytes e2_16) (32 * c) 32
      (by rw [poly16ToBytes_length]; omega) (by rw [poly16ToBytes_length]; omega)
    have hAInv := bv64_add_ofNat_eq (ab 0) (a := 32624) (b := 32 * c) (c := 32624 + 32 * c) rfl
    have hAM := bv64_add_ofNat_eq (ab 0) (a := 26448) (b := 32 * c) (c := 26448 + 32 * c) rfl
    have hAE2 := bv64_add_ofNat_eq (ab 0) (a := 33136) (b := 32 * c) (c := 33136 + 32 * c) rfl
    let F_inv := ptsTo (ab 0 + 32624#64) .full (curInv.take (32 * c)) ∗
      ptsTo (ab 0 + 32624#64 + BitVec.ofNat 64 (32 * c + 32)) .full (curInv.drop (32 * c + 32))
    let F_m := ptsTo (ab 0 + 26448#64) .full ((poly16ToBytes m16).take (32 * c)) ∗
      ptsTo (ab 0 + 26448#64 + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes m16).drop (32 * c + 32))
    let F_e2 := ptsTo (ab 0 + 33136#64) .full ((poly16ToBytes e2_16).take (32 * c)) ∗
      ptsTo (ab 0 + 33136#64 + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes e2_16).drop (32 * c + 32))
    have hEnter :
        (ptsTo (ab 0 + 32624#64) .full curInv ∗
         ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
         ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) ⊢
        (interpBufMem arm64V4Arch.logic
          [.init (ab 0 + BitVec.ofNat 64 (32624 + 32 * c)) .full invSl,
           .init (ab 0 + BitVec.ofNat 64 (26448 + 32 * c)) .full mSl,
           .init (ab 0 + BitVec.ofNat 64 (33136 + 32 * c)) .full e2Sl] ∗
         (F_inv ∗ F_m ∗ F_e2 ∗ F)) := by
      rw [interpBufMem_triple, hSpInv, hSpM, hSpE2, hAInv, hAM, hAE2]
      exact dec_sep_focus3_perm _ _ _ _ _ _ _ _ _ _
    refine Entails.trans hEnter ?_
    have hReach := bufReaches_keptAllocaPlan (sz := 34800)
      (b376_one_iter_buf (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
        (rs := initRegs (keptAllocaPlan 34800)) (invBase := ab 0 + BitVec.ofNat 64 (32624 + 32 * c))
        (mBase := ab 0 + BitVec.ofNat 64 (26448 + 32 * c))
        (e2Base := ab 0 + BitVec.ofNat 64 (33136 + 32 * c))
        (ctPtr := ctPtr) (fp := ab 0 + 34864#64) (inv16 := inv16) (e2_16 := e2_16) (m16 := m16)
        (invBs := invSl) (mBs := mSl) (e2Bs := e2Sl)
        hc hSum (by dsimp only [invSl]; rw [hInvSlice]; exact hSlLen inv16) (hSlLen m16) (hSlLen e2_16)
        (by dsimp only [invSl]; rw [hInvSlice]; exact hSl0 inv16)
        (by dsimp only [invSl]; rw [hInvSlice]; exact hSl1 inv16)
        (hSl0 m16) (hSl1 m16) (hSl0 e2_16) (hSl1 e2_16))
    refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid hReach ?_
      (fun _ _ _ h => by have h2 := h.2; split at h2 <;> cases h2)
    intro nb nvs nrs m' ⟨hm', hJump⟩
    subst hm'
    rw [← hvOutEq]
    have hNewInvEq :
        curInv.take (32 * c) ++
          (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c, by omega⟩) ++
           leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c + 1, by omega⟩)) ++
          curInv.drop (32 * c + 32) = nextInv := by
      have hT : curInv.take (32 * c) = (poly16ToBytes vOut).take (32 * c) := by
        dsimp only [curInv]
        rw [List.take_append_of_le_length (by rw [List.length_take, poly16ToBytes_length]; omega),
            List.take_take, Nat.min_self]
      have hD : curInv.drop (32 * c + 32) = (poly16ToBytes inv16).drop (32 * (c + 1)) := by
        dsimp only [curInv]
        have hTL : ((poly16ToBytes vOut).take (32 * c)).length = 32 * c := by
          rw [List.length_take, poly16ToBytes_length]; omega
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hTL, List.drop_drop]
        congr 1; omega
      have hMid : leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c, by omega⟩) ++
          leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c + 1, by omega⟩) =
          ((poly16ToBytes vOut).drop (32 * c)).take 32 := (poly16ToBytes_drop_take32 vOut hc).symm
      have hTakeSucc : (poly16ToBytes vOut).take (32 * c) ++ ((poly16ToBytes vOut).drop (32 * c)).take 32 =
          (poly16ToBytes vOut).take (32 * (c + 1)) := by
        have h := slice_concat (bs := poly16ToBytes vOut) (off := 0) (n1 := 32 * c) (n2 := 32) rfl rfl
        simpa [Nat.mul_add, Nat.mul_one] using h.symm
      rw [hT, hD, hMid, hTakeSucc]
    have hMerge :
        (interpBufMem arm64V4Arch.logic
          [.init (ab 0 + BitVec.ofNat 64 (32624 + 32 * c)) .full
            (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c, by omega⟩) ++
             leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c + 1, by omega⟩)),
           .init (ab 0 + BitVec.ofNat 64 (26448 + 32 * c)) .full mSl,
           .init (ab 0 + BitVec.ofNat 64 (33136 + 32 * c)) .full e2Sl] ∗
         (F_inv ∗ F_m ∗ F_e2 ∗ F)) ⊢
        (ptsTo (ab 0 + 32624#64) .full nextInv ∗
         ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
         ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) := by
      rw [interpBufMem_triple, hSpM, hAM, hSpE2, hAE2, ← hNewInvEq]
      have hL1 : (curInv.take (32 * c)).length = 32 * c := by rw [List.length_take, hCurLen]; omega
      have hL2 : (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c, by omega⟩) ++
          leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c + 1, by omega⟩)).length = 32 := by
        rw [List.length_append, dec_leBytes128_len, dec_leBytes128_len]
      have hSp := ptsTo_split_abc (ab 0 + 32624#64) (curInv.take (32 * c))
        (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c, by omega⟩) ++
         leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 vOut ⟨2 * c + 1, by omega⟩))
        (curInv.drop (32 * c + 32))
        (by rw [hL1, hL2, List.length_drop, hCurLen]; omega)
      rw [hL1, hL2, hAInv] at hSp
      rw [hSp]
      exact dec_sep_unfocus3_perm _ _ _ _ _ _ _ _ _ _
    by_cases hr : rem = 0
    · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte] at hJump hCont
      cases hJump
      exact Entails.trans hMerge hCont
    · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte] at hJump hCont
      cases hJump
      have hP : ∀ baseOff : Nat, ab 0 + BitVec.ofNat 64 (baseOff + 32 * c) + 48#64 =
          ab 0 + BitVec.ofNat 64 (baseOff + 32 * (c + 1)) + 16#64 := fun baseOff => by
        rw [bv64_add_ofNat_eq (ab 0) (c := baseOff + 32 * c + 48) rfl,
            bv64_add_ofNat_eq (ab 0) (c := baseOff + 32 * (c + 1) + 16) rfl]
        congr 2
      rw [hP 32624, hP 26448, hP 33136]
      exact Entails.trans hMerge hCont
  have hLoop : ∀ (rem c : Nat) (hSum : c + (rem + 1) = 16),
      (ptsTo (ab 0 + 32624#64) .full ((poly16ToBytes vOut).take (32 * c) ++ (poly16ToBytes inv16).drop (32 * c)) ∗
       ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
       ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          376 (b376IterVals (ab 0 + BitVec.ofNat 64 (32624 + 32 * c) + 16#64)
            (ab 0 + BitVec.ofNat 64 (26448 + 32 * c) + 16#64)
            (ab 0 + BitVec.ofNat 64 (33136 + 32 * c) + 16#64)
            ctPtr (ab 0 + 34864#64) (BitVec.ofNat 64 (rem + 1))) (initRegs (keptAllocaPlan 34800)) := by
    intro rem
    induction rem with
    | zero =>
        intro c hSum
        refine hOneStep 0 c hSum ?_
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have hC16 : c + 1 = 16 := by omega
        rw [hC16, List.take_of_length_le (by rw [poly16ToBytes_length]),
            List.drop_eq_nil_of_le (by rw [poly16ToBytes_length]), List.append_nil]
        exact hPost
    | succ rem' ih =>
        intro c hSum
        refine hOneStep (rem' + 1) c hSum ?_
        simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, ↓reduceIte]
        exact ih (c + 1) (by omega)
  have h0 := hLoop 15 0 rfl
  rw [take_mul_zero_append_drop_mul_zero,
      show 32624 + 32 * 0 = 32624 from rfl,
      show 26448 + 32 * 0 = 26448 from rfl,
      show 33136 + 32 * 0 = 33136 from rfl,
      show BitVec.ofNat 64 (15 + 1) = 16#64 from rfl] at h0
  rw [bv64_add_ofNat_eq (ab 0) (a := 32624) (b := 16) (c := 32640) rfl,
      bv64_add_ofNat_eq (ab 0) (a := 26448) (b := 16) (c := 26464) rfl,
      bv64_add_ofNat_eq (ab 0) (a := 33136) (b := 16) (c := 33152) rfl] at h0
  exact h0

private theorem step_b376_to_b377
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {inv16 e2_16 m16 : Poly16} {ctPtr : BitVec 64} {F : SepProp}
    (hPost :
      (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes (Decaps768ReencVPure.reencVPoly16 inv16 e2_16 m16)) ∗
       ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
       ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          377 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes inv16) ∗
     ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
     ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2_16) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        376 (b376IterVals (ab 0 + 32640#64) (ab 0 + 26464#64) (ab 0 + 33152#64)
          ctPtr (ab 0 + 34864#64) 16#64) (initRegs (keptAllocaPlan 34800)) :=
  step_b376_to_b377_core rfl hPost

/-! ## Section 5: Phase 8C — InvNTT Layers 1–2 (`b347..b350 → b351`) -/

private theorem cst16_off2140_eq_leBytes128 :
    cst16_off2140Atom.bytes = leBytes128 0x01000100050405040302030207060706#128 := by
  decide

private theorem cst16_off2150_eq_leBytes128 :
    cst16_off2150Atom.bytes = leBytes128 0x01000100010001000302030203020302#128 := by
  decide

private theorem word64OfBytesLE_drop_take {bs : List (BitVec 8)} {k : Nat} (hk : k + 8 ≤ bs.length) :
    word64OfBytesLE ((bs.drop k).take 8) 0 = word64OfBytesLE bs k := by
  have hAt : ∀ j, j < 8 → ((bs.drop k).take 8).getD j 0#8 = bs.getD (k + j) 0#8 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_take, List.getElem_drop]
  simp only [word64OfBytesLE, word32OfBytesLE, Nat.zero_add,
    show (4 : Nat) + 3 = 7 from rfl, show (4 : Nat) + 2 = 6 from rfl, show (4 : Nat) + 1 = 5 from rfl,
    hAt 0 (by omega), hAt 1 (by omega), hAt 2 (by omega), hAt 3 (by omega),
    hAt 4 (by omega), hAt 5 (by omega), hAt 6 (by omega), hAt 7 (by omega),
    Nat.add_zero, Nat.add_assoc]

private theorem word32OfBytesLE_drop_take {bs : List (BitVec 8)} {k : Nat} (hk : k + 4 ≤ bs.length) :
    word32OfBytesLE ((bs.drop k).take 4) 0 = word32OfBytesLE bs k := by
  have hAt : ∀ j, j < 4 → ((bs.drop k).take 4).getD j 0#8 = bs.getD (k + j) 0#8 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_take, List.getElem_drop]
  simp only [word32OfBytesLE, Nat.zero_add, hAt 0 (by omega), hAt 1 (by omega), hAt 2 (by omega),
    hAt 3 (by omega), Nat.add_zero]

private theorem hwZetaTblLayer2_eq_off2140 {c : Nat} (hc : c < 16) :
    HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      ((word64OfBytesLE ((Ntt1024Rodata.zetaAtom.bytes.drop (248 - 8 * c)).take 8) 0).zeroExtend 128)
      0x01000100050405040302030207060706#128 =
    Decaps768InvNttPure.hwZetaTblLayer2 c := by
  rw [word64OfBytesLE_drop_take (by rw [Ntt1024Rodata.zetaAtom_bytes_len]; omega)]
  rw [Ntt1024InvBase.tbl_zetaAtom_layer2 hc, Decaps768InvNttPure.hwZetaTblLayer2_eq hc]
  rfl

private theorem hwZetaTblLayer4_eq_off2150 {c : Nat} (hc : c < 16) :
    HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      ((word32OfBytesLE ((Ntt1024Rodata.zetaAtom.bytes.drop (124 - 4 * c)).take 4) 0).zeroExtend 128)
      0x01000100010001000302030203020302#128 =
    Decaps768InvNttPure.hwZetaTblLayer4 c := by
  rw [word32OfBytesLE_drop_take (by rw [Ntt1024Rodata.zetaAtom_bytes_len]; omega)]
  rw [Ntt1024InvBase.tbl_zetaAtom_layer4 hc, Decaps768InvNttPure.hwZetaTblLayer4_eq hc]
  rfl

private theorem encodeLE_w64_word64OfBytesLE {bs : List (BitVec 8)} (hLen : bs.length = 8) :
    Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bs 0)) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hLen
  simp only [Val.encodeLE, leBytes64, word64OfBytesLE, word32OfBytesLE,
    List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true]
  refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve,
    by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem encodeLE_w32_word32OfBytesLE {bs : List (BitVec 8)} (hLen : bs.length = 4) :
    Val.encodeLE .w32 (.int .w32 (word32OfBytesLE bs 0)) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | rest⟩⟩⟩⟩ <;>
    simp at hLen
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte, leBytes32, word32OfBytesLE,
    List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true]
  refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem bvInsertBits_64_64_eq_simdZip1_2d (a b : BitVec 128) :
    bvInsertBits 64 64 a b =
    Ntt768SimdBase.simdZip1_2d a b := by
  unfold bvInsertBits Ntt768SimdBase.simdZip1_2d
    HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 HookDischarge.CryptoMlKem.Poly.Lane16.lane64
  bv_solve

private def b348IterVals (off zPtr polyBase ctPtr fp : BitVec 64) : List Val :=
  [ .int .w64 off,
    .int .w64 zPtr,
    .int .w64 polyBase,
    .int .w64 ctPtr,
    .int .w64 fp,
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16),
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16),
    .int .w64 20159#64,
    .v128 0x01000100050405040302030207060706#128,
    .int .w64 62209#64,
    .int .w64 3329#64 ]

private def b350IterVals (off zPtr polyBase ctPtr fp : BitVec 64) : List Val :=
  [ .int .w64 off,
    .int .w64 zPtr,
    .int .w64 polyBase,
    .int .w64 ctPtr,
    .int .w64 fp,
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
    .v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
    .v128 0x01000100010001000302030203020302#128 ]

private theorem b347_ops_split :
    (decBlk 347).ops =
      (decBlk 347).ops.take 3 ++ [Op.pure (.allocaAddr 0 160) []] ++ (decBlk 347).ops.drop 4 := rfl

private theorem b347_term_eq :
    (decBlk 347).term = Term.br 348 [9, 8, 6, 18, 17, 16, 15, 4, 12, 2, 0] := rfl

private theorem b348_ops_split :
    (decBlk 348).ops = [Op.pure (.bin .add .w64) [8, 10]] ++ (decBlk 348).ops.drop 1 := rfl

private theorem b348_term_eq :
    (decBlk 348).term = Term.condBr 0 348 [29, 39, 50, 49, 48, 47, 46, 45, 44, 43, 42] 349 [49, 48] := rfl

private theorem b349_ops_split :
    (decBlk 349).ops =
      (decBlk 349).ops.take 4 ++ [Op.pure (.allocaAddr 0 144) []] ++ (decBlk 349).ops.drop 5 := rfl

private theorem b349_term_eq :
    (decBlk 349).term = Term.br 350 [3, 2, 0, 16, 15, 8, 7, 9] := rfl

private theorem b350_ops_split :
    (decBlk 350).ops = [Op.pure (.bin .add .w64) [5, 7]] ++ (decBlk 350).ops.drop 1 := rfl

private theorem b350_term_eq :
    (decBlk 350).term = Term.condBr 0 350 [25, 33, 41, 40, 39, 38, 37, 36] 351 [40, 39] := rfl

private def b347SymMap (s : SymId) : Option SymVal :=
  if s == 10 then some (.ptr 2 0) else none

private def b347AllocaMap (slot : AllocaId) : Option SymVal :=
  if slot == 0 then some (.ptr 1 0) else none

private theorem b347_sym_check (ab0 ctPtr fp : BitVec 64) :
    let db0 : List DecBuf :=
      [{ base := ab0 + 160#64, len := 16, writable := false, initBs := cst16_off2140Atom.bytes,
         initReads := [(0, .w128, .val (.v128 0x01000100050405040302030207060706#128))] }]
    let sargs : List SymVal := [.val (.int .w64 ctPtr), .val (.int .w64 fp)]
    (match stepDecOpsFast b347SymMap b347AllocaMap ((decBlk 347).ops.take 3) sargs.reverse db0 with
     | some (e1, db1) =>
       match stepDecOpsFast b347SymMap b347AllocaMap ((decBlk 347).ops.drop 4) (.ptr 0 0 :: e1) db1 with
       | some (e2, [b0]) =>
           some ([9, 8, 6, 18, 17, 16, 15, 4, 12, 2, 0].map (decEnvGet e2), b0.dirty)
       | _ => none
     | none => none) =
    some (
      [ .val (.int .w64 0#64),
        .ptr 2 0,
        .ptr 1 28496,
        .val (.int .w64 ctPtr),
        .val (.int .w64 fp),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
        .val (.int .w64 20159#64),
        .val (.v128 0x01000100050405040302030207060706#128),
        .val (.int .w64 62209#64),
        .val (.int .w64 3329#64) ],
      []) := rfl

private theorem b348_sym_check (off polySliceBase zSliceBase polyBase ctPtr fp : BitVec 64)
    (dqZ : Dfrac) (polyBs zBs : List (BitVec 8)) (vLo vHi : BitVec 128) (zWord : BitVec 64) :
    let zTbl := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      (zWord.zeroExtend 128) 0x01000100050405040302030207060706#128
    let pair := Decaps768InvNttPure.hwInvNttLayer2Pair vLo vHi zTbl
    let sargs : List SymVal :=
      [ .val (.int .w64 off), .ptr 1 0, .val (.int .w64 polyBase),
        .val (.int .w64 ctPtr), .val (.int .w64 fp),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
        .val (.int .w64 20159#64),
        .val (.v128 0x01000100050405040302030207060706#128),
        .val (.int .w64 62209#64),
        .val (.int .w64 3329#64) ]
    let db0 : List DecBuf :=
      [{ base := polySliceBase, len := 32, initBs := polyBs,
         initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
       { base := zSliceBase, len := 8, dq := dqZ, writable := false, initBs := zBs,
         initReads := [(0, .w64, .val (.int .w64 zWord))] }]
    (match stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 348).ops.drop 1) (.ptr 0 0 :: sargs.reverse) db0 with
     | some (e, [bPoly, bZ]) =>
         some (decEnvGet e 0,
           [29, 39, 50, 49, 48, 47, 46, 45, 44, 43, 42].map (decEnvGet e),
           [49, 48].map (decEnvGet e),
           lookupCache bPoly.cache 0 .w128,
           lookupCache bPoly.cache 16 .w128,
           bZ.dirty)
     | _ => none) =
    some (
      .val (.bool (!((off + 32#64) - 512#64 == 0#64))),
      [ .val (.int .w64 (off + 32#64)),
        .ptr 1 18446744073709551608,
        .val (.int .w64 polyBase),
        .val (.int .w64 ctPtr),
        .val (.int .w64 fp),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
        .val (.int .w64 20159#64),
        .val (.v128 0x01000100050405040302030207060706#128),
        .val (.int .w64 62209#64),
        .val (.int .w64 3329#64) ],
      [.val (.int .w64 ctPtr), .val (.int .w64 fp)],
      some (.val (.v128 pair.1)),
      some (.val (.v128 pair.2)),
      []) := rfl

private def b349SymMap (s : SymId) : Option SymVal :=
  if s == 12 then some (.ptr 2 0) else none

private theorem b349_sym_check (ab0 ctPtr fp : BitVec 64) :
    let db0 : List DecBuf :=
      [{ base := ab0 + 144#64, len := 16, writable := false, initBs := cst16_off2150Atom.bytes,
         initReads := [(0, .w128, .val (.v128 0x01000100010001000302030203020302#128))] }]
    let sargs : List SymVal := [.val (.int .w64 ctPtr), .val (.int .w64 fp)]
    (match stepDecOpsFast b349SymMap b347AllocaMap ((decBlk 349).ops.take 4) sargs.reverse db0 with
     | some (e1, db1) =>
       match stepDecOpsFast b349SymMap b347AllocaMap ((decBlk 349).ops.drop 5) (.ptr 0 0 :: e1) db1 with
       | some (e2, [b0]) =>
           some ([3, 2, 0, 16, 15, 8, 7, 9].map (decEnvGet e2), b0.dirty)
       | _ => none
     | none => none) =
    some (
      [ .val (.int .w64 0#64),
        .ptr 2 0,
        .ptr 1 28496,
        .val (.int .w64 ctPtr),
        .val (.int .w64 fp),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
        .val (.v128 0x01000100010001000302030203020302#128) ],
      []) := rfl

private def hwInvNttLayer4LoRaw (vLo vHi zTbl : BitVec 128) : BitVec 128 :=
  let a := Ntt768SimdBase.simdZip1_2d vLo vHi
  let b := Ntt768SimdBase.simdZip2_2d vLo vHi
  let a' := HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h b a
  let b' := Decaps768InvNttPure.hwMontMulVec8h (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h b a) zTbl
  bvInsertBits 64 64 a' b'

private theorem hwInvNttLayer4LoRaw_eq (vLo vHi zTbl : BitVec 128) :
    hwInvNttLayer4LoRaw vLo vHi zTbl = (Decaps768InvNttPure.hwInvNttLayer4Pair vLo vHi zTbl).1 :=
  bvInsertBits_64_64_eq_simdZip1_2d _ _

private theorem b350_sym_check (off polySliceBase zSliceBase polyBase ctPtr fp : BitVec 64)
    (dqZ : Dfrac) (polyBs zBs : List (BitVec 8)) (vLo vHi : BitVec 128) (zWord : BitVec 32) :
    let zTbl := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      (zWord.zeroExtend 128) 0x01000100010001000302030203020302#128
    let pair := Decaps768InvNttPure.hwInvNttLayer4Pair vLo vHi zTbl
    let sargs : List SymVal :=
      [ .val (.int .w64 off), .ptr 1 0, .val (.int .w64 polyBase),
        .val (.int .w64 ctPtr), .val (.int .w64 fp),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
        .val (.v128 0x01000100010001000302030203020302#128) ]
    let db0 : List DecBuf :=
      [{ base := polySliceBase, len := 32, initBs := polyBs,
         initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
       { base := zSliceBase, len := 4, dq := dqZ, writable := false, initBs := zBs,
         initReads := [(0, .w32, .val (.int .w32 zWord))] }]
    (match stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 350).ops.drop 1) (.ptr 0 0 :: sargs.reverse) db0 with
     | some (e, [bPoly, bZ]) =>
         some (decEnvGet e 0,
           [25, 33, 41, 40, 39, 38, 37, 36].map (decEnvGet e),
           [40, 39].map (decEnvGet e),
           lookupCache bPoly.cache 0 .w128,
           lookupCache bPoly.cache 16 .w128,
           bZ.dirty)
     | _ => none) =
    some (
      .val (.bool (!((off + 32#64) - 512#64 == 0#64))),
      [ .val (.int .w64 (off + 32#64)),
        .ptr 1 18446744073709551612,
        .val (.int .w64 polyBase),
        .val (.int .w64 ctPtr),
        .val (.int .w64 fp),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
        .val (.v128 0x01000100010001000302030203020302#128) ],
      [.val (.int .w64 ctPtr), .val (.int .w64 fp)],
      some (.val (.v128 (hwInvNttLayer4LoRaw vLo vHi zTbl))),
      some (.val (.v128 pair.2)),
      []) := rfl

private theorem step_b347_to_b348
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {ctPtr : BitVec 64} {F : SepProp}
    (hPost :
      (ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          348 (b348IterVals 0#64 (envCtx.symAddr 10) (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64))
          (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        347 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800)) := by
  have hBuf :
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          m' = [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes] ∧
          out = .jump 348 (b348IterVals 0#64 (envCtx.symAddr 10) (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64))
            (initRegs (keptAllocaPlan 34800)))
        347 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))
        [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes] arm64BufRawSem := by
    let bases : Nat → BitVec 64 := fun i =>
      if i = 0 then ab 0 + 160#64 else if i = 1 then ab 0 else envCtx.symAddr 10
    let db0 : List DecBuf :=
      [{ base := ab 0 + 160#64, len := 16, writable := false, initBs := cst16_off2140Atom.bytes,
         initReads := [(0, .w128, .val (.v128 0x01000100050405040302030207060706#128))] }]
    let sargs : List SymVal := [.val (.int .w64 ctPtr), .val (.int .w64 (ab 0 + 34864#64))]
    have hCheck := b347_sym_check (ab 0) ctPtr (ab 0 + 34864#64)
    dsimp only at hCheck
    cases hP1 : stepDecOpsFast b347SymMap b347AllocaMap ((decBlk 347).ops.take 3) sargs.reverse db0 with
    | none => rw [hP1] at hCheck; simp at hCheck
    | some p1 =>
      rcases p1 with ⟨e1, db1⟩
      rw [hP1] at hCheck; dsimp only at hCheck
      cases hP2 : stepDecOpsFast b347SymMap b347AllocaMap ((decBlk 347).ops.drop 4) (.ptr 0 0 :: e1) db1 with
      | none => rw [hP2] at hCheck; simp at hCheck
      | some p2 =>
        rcases p2 with ⟨e2, db2⟩
        rw [hP2] at hCheck
        cases db2 with
        | nil => simp at hCheck
        | cons b0 db2' =>
        cases db2' with
        | cons _ _ => simp at hCheck
        | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
        obtain ⟨hBr, hDirty⟩ := hCheck
        have hBases0 : ∀ i db, db0[i]? = some db → db.base = bases i := by
          intro i db h; cases i <;> simp [db0] at h; subst h; rfl
        have hSym : ∀ s sv, b347SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
          intro s sv h; unfold b347SymMap at h; split at h
          · rename_i hs; simp at hs; subst hs; cases h; rfl
          · simp at h
        have hAlloca : ∀ slot sv, b347AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
          intro slot sv h; unfold b347AllocaMap at h; split at h
          · rename_i hs; simp at hs; subst hs; cases h; rfl
          · simp at h
        have hMatch0 : DecBufsMatch bases db0 [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes] := by
          refine decBufsMatch_cons ?_ decBufsMatch_nil
          refine ⟨cst16_off2140Atom.bytes, rfl, (fun h => nomatch h), by dsimp only; decide,
            by dsimp only; decide, by dsimp only; decide,
            (fun _ h => nomatch h), (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h),
            (fun _ _ _ h => nomatch h)⟩
          intro o w sv hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
          rcases hMem with ⟨rfl, rfl, rfl⟩
          exact ⟨by dsimp only; decide, rfl, by
            simp only [List.drop_zero, SymVal.eval, encodeLE_w128_eq_leBytes128, cst16_off2140_eq_leBytes128]
            rfl⟩
        have hOps : (promoteBlock Mem2RegPlan.empty 347 (decBlk 347)).ops =
            ((decBlk 347).ops.take 3).map .orig ++
            (.orig (Op.pure (.allocaAddr 0 160) []) :: (((decBlk 347).ops.drop 4).map .orig ++ [])) := by
          rw [promoteBlock_ops_empty Mem2RegPlan.empty 347 (decBlk 347) rfl rfl]
          conv_lhs => rw [b347_ops_split]
          simp [List.map_append, List.append_assoc]
        have hArgsEq : [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] = sargs.map (SymVal.eval bases) := rfl
        rw [hArgsEq]
        refine BufReaches.step_blk_eq (decBlk_getElem? 347 (by omega)) hOps ?_
        rw [← List.map_reverse]
        refine bufFuncMReaches_of_stepDecOpsFast hBases0 hSym hAlloca hP1 hMatch0 ?_
        intro m1 hm1
        have hP1Ev : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.allocaAddr 0 160)
            (envGetList (e1.map (SymVal.eval bases)) []) = (SymVal.ptr 0 0).eval bases := rfl
        refine bufFuncMReaches_pure_to_sym hP1Ev ?_
        have hMeta1 := stepDecOpsFast_preserves_meta hP1
        have hBases1 : ∀ i db, db1[i]? = some db → db.base = bases i := by
          intro i db h; have hm := hMeta1 i; rw [h] at hm
          cases i <;> simp [db0] at hm; exact hm.1
        refine bufFuncMReaches_of_stepDecOpsFast hBases1 hSym hAlloca hP2 hm1 ?_
        intro m2 hm2
        simp only [evalPromotedOps, b347_term_eq, evalPromotedTerm]
        have hBrArgs : envGetList (e2.map (SymVal.eval bases)) [9, 8, 6, 18, 17, 16, 15, 4, 12, 2, 0] =
            ([9, 8, 6, 18, 17, 16, 15, 4, 12, 2, 0].map (decEnvGet e2)).map (SymVal.eval bases) := by
          simp only [envGetList, List.map_map]
          apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases e2 v).symm
        rw [hBrArgs, hBr]
        refine BufFuncMReaches.ret ?_
        obtain ⟨c0, r0, rfl, hM0, hm2'⟩ := decBufsMatch_cons_elim hm2
        have hNil := decBufsMatch_nil_elim hm2'; subst hNil
        have hMeta2 := stepDecOpsFast_preserves_meta hP2
        have hB0Meta : b0.base = ab 0 + 160#64 ∧ b0.len = 16 ∧ b0.dq = .full ∧ b0.initBs = cst16_off2140Atom.bytes := by
          have h1 := hMeta1 0; have h2 := hMeta2 0
          simp only [List.getElem?_cons_zero] at h1 h2
          cases hdb10 : db1[0]? with
          | none => rw [hdb10] at h1; simp [db0] at h1
          | some d10 =>
              rw [hdb10] at h1 h2
              simp only [db0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1 h2
              exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
        have hM0' := hM0; obtain ⟨bs0, hC0, _⟩ := hM0'; subst hC0
        have hBs0Eq : bs0 = cst16_off2140Atom.bytes :=
          decBuf_eq_init_of_dirty_nil rfl rfl hB0Meta.2.2.2 hM0 hDirty
        rw [hB0Meta.1, hB0Meta.2.2.1, hBs0Eq]
        refine BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩
        simp only [b348IterVals, List.map_cons, List.map_nil, SymVal.eval, bases]
        rfl
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes] ∗ F)
    (by rw [interpBufMem_single]; sep_perm)
    (arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid (bufReaches_keptAllocaPlan hBuf)
      (fun nb nvs nrs m' ⟨hm', hOut⟩ => by
        subst hm'; cases hOut
        exact Entails.trans (by rw [interpBufMem_single]; sep_perm) hPost)
      (fun _ _ _ ⟨_, hOut⟩ => nomatch hOut))

private theorem b348_one_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {polyBase polySliceBase zSliceBase ctPtr fp : BitVec 64} {dqZ : Dfrac}
    {p0 : Poly16} (hp0 : p0.size = 256) {c : Nat} (hc : c < 16)
    (hPolySlice : polyBase + BitVec.ofNat 64 (32 * c) = polySliceBase)
    {polyBs zBs : List (BitVec 8)}
    (hPolyLen : polyBs.length = 32) (hZBs : zBs = (Ntt1024Rodata.zetaAtom.bytes.drop (248 - 8 * c)).take 8)
    (hP0 : polyBs.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 ⟨2 * c, by omega⟩))
    (hP1 : (polyBs.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 ⟨2 * c + 1, by omega⟩)) :
    let p1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true p0).1
    let polyBs' := leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c, by omega⟩) ++
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c + 1, by omega⟩)
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        m' = [.init polySliceBase .full polyBs', .init zSliceBase dqZ zBs] ∧
        (if c + 1 < 16 then
          out = .jump 348 (b348IterVals (BitVec.ofNat 64 (32 * (c + 1))) (zSliceBase - 8#64) polyBase ctPtr fp) rs
        else
          out = .jump 349 [.int .w64 ctPtr, .int .w64 fp] rs))
      348 (b348IterVals (BitVec.ofNat 64 (32 * c)) zSliceBase polyBase ctPtr fp) rs
      [.init polySliceBase .full polyBs, .init zSliceBase dqZ zBs] arm64BufRawSem := by
  intro p1 polyBs'
  let off : BitVec 64 := BitVec.ofNat 64 (32 * c)
  let bases : Nat → BitVec 64 := fun i => if i = 0 then polySliceBase else zSliceBase
  let vLo := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 ⟨2 * c, by omega⟩
  let vHi := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 ⟨2 * c + 1, by omega⟩
  let zWord := word64OfBytesLE zBs 0
  let sargs : List SymVal :=
    [ .val (.int .w64 off), .ptr 1 0, .val (.int .w64 polyBase),
      .val (.int .w64 ctPtr), .val (.int .w64 fp),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
      .val (.int .w64 20159#64),
      .val (.v128 0x01000100050405040302030207060706#128),
      .val (.int .w64 62209#64),
      .val (.int .w64 3329#64) ]
  let db0 : List DecBuf :=
    [{ base := polySliceBase, len := 32, initBs := polyBs,
       initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
     { base := zSliceBase, len := 8, dq := dqZ, writable := false, initBs := zBs,
       initReads := [(0, .w64, .val (.int .w64 zWord))] }]
  have hZLen : zBs.length = 8 := by
    rw [hZBs, List.length_take, List.length_drop, Ntt1024Rodata.zetaAtom_bytes_len]; omega
  have hCheck := b348_sym_check off polySliceBase zSliceBase polyBase ctPtr fp dqZ polyBs zBs vLo vHi zWord
  dsimp only at hCheck
  cases hStep : stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 348).ops.drop 1) (.ptr 0 0 :: sargs.reverse) db0 with
  | none => rw [hStep] at hCheck; simp at hCheck
  | some pRes =>
    rcases pRes with ⟨e, dbRes⟩
    rw [hStep] at hCheck
    cases dbRes with
    | nil => simp at hCheck
    | cons bPoly dbRes1 =>
    cases dbRes1 with
    | nil => simp at hCheck
    | cons bZ dbRes2 =>
    cases dbRes2 with
    | cons _ _ => simp at hCheck
    | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
    obtain ⟨hCond, hTArgs, hEArgs, hC0, hC16, hDirtyZ⟩ := hCheck
    have hBases0 : ∀ i db, db0[i]? = some db → db.base = bases i := by
      intro i db h; rcases i with _ | _ | i <;> simp [db0] at h
      · subst h; rfl
      · subst h; rfl
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) :=
      fun _ _ h => nomatch h
    have hAlloca : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
      fun _ _ h => nomatch h
    have hMatch0 : DecBufsMatch bases db0 [.init polySliceBase .full polyBs, .init zSliceBase dqZ zBs] := by
      refine decBufsMatch_cons ?_ (decBufsMatch_cons ?_ decBufsMatch_nil)
      · refine ⟨polyBs, rfl, (fun _ => rfl), hPolyLen, by dsimp only; decide, hPolyLen, (fun _ h => nomatch h),
          (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
        intro o w sv hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hP0⟩
        · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hP1⟩
      · refine ⟨zBs, rfl, (fun h => nomatch h), hZLen, by dsimp only; decide, hZLen, (fun _ h => nomatch h),
          (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
        intro o w sv hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl, rfl⟩
        exact ⟨by dsimp only; decide, rfl, by
          dsimp only [MemW.bytes]; rw [List.drop_zero, List.take_of_length_le (by omega)]
          exact (encodeLE_w64_word64OfBytesLE hZLen).symm⟩
    have hAddOff : off + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
      dsimp only [off]
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
        show 32 * c + 32 = 32 * (c + 1) by omega]
    have hCondBool : (!((off + 32#64) - 512#64 == 0#64)) = decide (c + 1 < 16) := by
      rw [hAddOff]
      by_cases hlt : c + 1 < 16
      · have hNe : (BitVec.ofNat 64 (32 * (c + 1)) - 512#64 == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro hEq
          have hSub : BitVec.ofNat 64 (32 * (c + 1)) = 512#64 := by bv_solve
          have hTN := congrArg BitVec.toNat hSub
          simp [BitVec.toNat_ofNat] at hTN; omega
        simp [hlt, hNe]
      · have hEqC : c + 1 = 16 := by omega
        rw [hEqC]; decide
    have hOps : (promoteBlock Mem2RegPlan.empty 348 (decBlk 348)).ops =
        .orig (Op.pure (.bin .add .w64) [8, 10]) :: (((decBlk 348).ops.drop 1).map .orig ++ []) := by
      rw [promoteBlock_ops_empty Mem2RegPlan.empty 348 (decBlk 348) rfl rfl]
      conv_lhs => rw [b348_ops_split]
      simp
    have hArgsEq : b348IterVals off zSliceBase polyBase ctPtr fp = sargs.map (SymVal.eval bases) := rfl
    rw [hArgsEq]
    refine BufReaches.step_blk_eq (decBlk_getElem? 348 (by omega)) hOps ?_
    rw [← List.map_reverse]
    have hOp0Ev : evalCorePureOp symAddr ab tls (.bin .add .w64)
        (envGetList (sargs.reverse.map (SymVal.eval bases)) [8, 10]) = (SymVal.ptr 0 0).eval bases := by
      simp only [sargs, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, envGetList, List.map_cons, List.map_nil, envGet, List.getD_cons_zero,
        List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, bases, ↓reduceDIte]
      dsimp only [off]; rw [hPolySlice]; rfl
    refine bufFuncMReaches_pure_to_sym hOp0Ev ?_
    refine bufFuncMReaches_of_stepDecOpsFast hBases0 hSym hAlloca hStep hMatch0 ?_
    intro m' hm'
    simp only [evalPromotedOps, b348_term_eq, evalPromotedTerm]
    have hCondEval : envGet (e.map (SymVal.eval bases)) 0 = .bool (decide (c + 1 < 16)) := by
      rw [← decEnvGet_eval, hCond, SymVal.eval, hCondBool]
    rw [hCondEval]
    simp only [Val.asBool]
    have hTArgsEval : envGetList (e.map (SymVal.eval bases))
        [29, 39, 50, 49, 48, 47, 46, 45, 44, 43, 42] =
        ([29, 39, 50, 49, 48, 47, 46, 45, 44, 43, 42].map (decEnvGet e)).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_map]
      apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases e v).symm
    have hEArgsEval : envGetList (e.map (SymVal.eval bases)) [49, 48] =
        ([49, 48].map (decEnvGet e)).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_map]
      apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases e v).symm
    rw [hTArgsEval, hEArgsEval]
    obtain ⟨cPoly, r1, rfl, hMPoly, hm1⟩ := decBufsMatch_cons_elim hm'
    obtain ⟨cZ, r2, rfl, hMZ, hm2⟩ := decBufsMatch_cons_elim hm1
    have hNil := decBufsMatch_nil_elim hm2; subst hNil
    have hMeta := stepDecOpsFast_preserves_meta hStep
    have hMetaPoly : bPoly.base = polySliceBase ∧ bPoly.len = 32 ∧ bPoly.dq = .full ∧ bPoly.initBs = polyBs := by
      have h := hMeta 0; simp [db0] at h; exact h
    have hMetaZ : bZ.base = zSliceBase ∧ bZ.len = 8 ∧ bZ.dq = dqZ ∧ bZ.initBs = zBs := by
      have h := hMeta 1; simp [db0] at h; exact h
    have hMPoly' := hMPoly; obtain ⟨polyOut, hCPoly, _⟩ := hMPoly'; subst hCPoly
    have hMZ' := hMZ; obtain ⟨zOut, hCZ, _⟩ := hMZ'; subst hCZ
    have hZEq : zOut = zBs := decBuf_eq_init_of_dirty_nil rfl rfl hMetaZ.2.2.2 hMZ hDirtyZ
    have hPolyEq : polyOut = polyBs' := by
      have hW := decBuf_matches_write2x128 hMetaPoly.2.1 hMPoly hC0 hC16
      rw [hW]
      have hZTbl : HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
          (zWord.zeroExtend 128) 0x01000100050405040302030207060706#128 =
          Decaps768InvNttPure.hwZetaTblLayer2 c := by
        dsimp only [zWord]; rw [hZBs]; exact hwZetaTblLayer2_eq_off2140 hc
      have hPair := Decaps768InvNttPure.polyVec128_invNttStage2 hp0 hc
      rw [hZTbl]
      dsimp only [vLo, vHi, p1, polyBs']
      rw [← hPair]
    rw [hMetaPoly.1, hMetaPoly.2.2.1, hPolyEq, hMetaZ.1, hMetaZ.2.2.1, hZEq]
    have hSubZ : zSliceBase + BitVec.ofNat 64 18446744073709551608 = zSliceBase - 8#64 := by bv_solve
    by_cases hlt : c + 1 < 16
    · simp only [decide_eq_true_eq, eq_true hlt, ↓reduceIte, hTArgs]
      refine BufFuncMReaches.ret (BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩)
      simp only [b348IterVals, List.map_cons, List.map_nil, SymVal.eval, bases, hAddOff]
      change StepOutcome.jump 348 (_ :: Val.int W.w64 (zSliceBase + BitVec.ofNat 64 18446744073709551608) :: _) _ = _
      rw [hSubZ]
    · simp only [decide_eq_true_eq, eq_false hlt, ↓reduceIte, hEArgs]
      refine BufFuncMReaches.ret (BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩)
      simp only [List.map_cons, List.map_nil, SymVal.eval]

private theorem dec_sep_focus2_perm (A1 A2 A3 Z1 Z2 Z3 F : SepProp) :
    ((A1 ∗ A2 ∗ A3) ∗ (Z1 ∗ Z2 ∗ Z3) ∗ F) ⊢ ((A2 ∗ Z2 ∗ emp) ∗ (A1 ∗ A3 ∗ Z1 ∗ Z3 ∗ F)) := by
  sep_perm

private theorem dec_sep_unfocus2_perm (A1 A2 A3 Z1 Z2 Z3 F : SepProp) :
    ((A2 ∗ Z2 ∗ emp) ∗ (A1 ∗ A3 ∗ Z1 ∗ Z3 ∗ F)) ⊢ ((A1 ∗ A2 ∗ A3) ∗ (Z1 ∗ Z2 ∗ Z3) ∗ F) := by
  sep_perm

private theorem step_b348_to_b349_core
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {p0 p1 : Poly16} (hp0 : p0.size = 256)
    (hp1Eq : p1 = (CryptoGames.MLKEM.neonInvNttStage16 2 127 true p0).1)
    {zetasPtr ctPtr : BitVec 64} {dqZ : Dfrac} {zBs : List (BitVec 8)}
    (hzEq : zBs = Ntt1024Rodata.zetaAtom.bytes) (hzLen : zBs.length = 256) {F : SepProp}
    (hPost :
      (ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p1) ∗
       ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          349 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p0) ∗
     ptsTo zetasPtr dqZ zBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        348 (b348IterVals 0#64 (zetasPtr + 248#64) (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64))
        (initRegs (keptAllocaPlan 34800)) := by
  have hOneStep : ∀ (rem c : Nat) (hSum : c + (rem + 1) = 16),
      ((ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p1).take (32 * (c + 1)) ++ (poly16ToBytes p0).drop (32 * (c + 1))) ∗
        ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          (if c + 1 < 16 then 348 else 349)
          (if c + 1 < 16 then
            b348IterVals (BitVec.ofNat 64 (32 * (c + 1))) (zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1)))
              (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64)
          else [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)])
          (initRegs (keptAllocaPlan 34800))) →
      (ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p1).take (32 * c) ++ (poly16ToBytes p0).drop (32 * c)) ∗
       ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          348 (b348IterVals (BitVec.ofNat 64 (32 * c)) (zetasPtr + BitVec.ofNat 64 (248 - 8 * c))
            (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64)) (initRegs (keptAllocaPlan 34800)) := by
    intro rem c hSum hCont
    have hc : c < 16 := by omega
    let polySlice := (poly16ToBytes p0).drop (32 * c) |>.take 32
    let zSlice := (zBs.drop (248 - 8 * c)).take 8
    have hPolyLen : polySlice.length = 32 := by
      dsimp only [polySlice]; rw [List.length_take, List.length_drop, poly16ToBytes_length]; omega
    have hCurSplit :
        ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p1).take (32 * c) ++ (poly16ToBytes p0).drop (32 * c)) =
          ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p1).take (32 * c)) ∗
          ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c)) .full polySlice ∗
          ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes p0).drop (32 * (c + 1))) := by
      have hEq : (poly16ToBytes p1).take (32 * c) ++ (poly16ToBytes p0).drop (32 * c) =
          (poly16ToBytes p1).take (32 * c) ++ polySlice ++ (poly16ToBytes p0).drop (32 * (c + 1)) := by
        rw [List.append_assoc]; congr 1
        conv_lhs => rw [← List.take_append_drop 32 ((poly16ToBytes p0).drop (32 * c))]
        rw [List.drop_drop, show 32 * c + 32 = 32 * (c + 1) by omega]
      rw [hEq, ptsTo_split_abc _ _ _ _ (by
        rw [List.length_take, poly16ToBytes_length, hPolyLen, List.length_drop, poly16ToBytes_length]; omega)]
      simp only [List.length_take, poly16ToBytes_length, Nat.min_eq_left (show 32 * c ≤ 512 by omega), hPolyLen]
    have hZSplit :
        ptsTo zetasPtr dqZ zBs =
          ptsTo zetasPtr dqZ (zBs.take (248 - 8 * c)) ∗
          ptsTo (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)) dqZ zSlice ∗
          ptsTo (zetasPtr + BitVec.ofNat 64 ((248 - 8 * c) + 8)) dqZ
            (zBs.drop ((248 - 8 * c) + 8)) :=
      ptsTo_split_slice zetasPtr dqZ zBs (248 - 8 * c) 8
        (by rw [hzLen]; omega)
        (by rw [hzLen]; omega)
    have hPS : polySlice = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 ⟨2 * c, by omega⟩) ++
        leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 ⟨2 * c + 1, by omega⟩) :=
      poly16ToBytes_drop_take32 p0 hc
    have hP0 : polySlice.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 ⟨2 * c, by omega⟩) := by
      rw [hPS, List.take_append_of_le_length (by rw [dec_leBytes128_len]), List.take_of_length_le (by rw [dec_leBytes128_len])]
    have hP1 : (polySlice.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 ⟨2 * c + 1, by omega⟩) := by
      rw [hPS, List.drop_append, List.drop_of_length_le (by rw [dec_leBytes128_len]), List.nil_append,
        dec_leBytes128_len, Nat.sub_self, List.drop_zero,
        List.take_of_length_le (by rw [dec_leBytes128_len])]
    have hZSliceEq : zSlice = (Ntt1024Rodata.zetaAtom.bytes.drop (248 - 8 * c)).take 8 := by
      dsimp only [zSlice]; rw [hzEq]
    have hBuf := b348_one_iter_buf (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
      (rs := initRegs (keptAllocaPlan 34800))
      (polyBase := ab 0 + 28496#64)
      (polySliceBase := ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c))
      (zSliceBase := zetasPtr + BitVec.ofNat 64 (248 - 8 * c))
      (ctPtr := ctPtr) (fp := ab 0 + 34864#64) (dqZ := dqZ) hp0 hc rfl hPolyLen hZSliceEq hP0 hP1
    let F' :=
      ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p1).take (32 * c)) ∗
      ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes p0).drop (32 * (c + 1))) ∗
      ptsTo zetasPtr dqZ (zBs.take (248 - 8 * c)) ∗
      ptsTo (zetasPtr + BitVec.ofNat 64 ((248 - 8 * c) + 8)) dqZ
        (zBs.drop ((248 - 8 * c) + 8)) ∗ F
    have hPre :
        (ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p1).take (32 * c) ++ (poly16ToBytes p0).drop (32 * c)) ∗
         ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        (interpBufMem arm64V4Arch.logic
          [.init (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c)) .full polySlice,
           .init (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)) dqZ zSlice] ∗ F') := by
      rw [hCurSplit, hZSplit, interpBufMem_pair]; exact dec_sep_focus2_perm _ _ _ _ _ _ _
    refine Entails.trans hPre
      (arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid (bufReaches_keptAllocaPlan hBuf)
        (fun nb nvs nrs m' ⟨hm', hOut⟩ => by
          subst hm'
          rw [← hp1Eq]
          have hNextEq :
              (poly16ToBytes p1).take (32 * (c + 1)) ++ (poly16ToBytes p0).drop (32 * (c + 1)) =
              (poly16ToBytes p1).take (32 * c) ++
              (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c, by omega⟩) ++
               leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c + 1, by omega⟩)) ++
              (poly16ToBytes p0).drop (32 * (c + 1)) := by
            congr 1
            have hTake : (poly16ToBytes p1).take (32 * (c + 1)) =
                (poly16ToBytes p1).take (32 * c) ++ ((poly16ToBytes p1).drop (32 * c)).take 32 := by
              rw [show 32 * (c + 1) = 32 * c + 32 by omega, List.take_add]
            rw [hTake, poly16ToBytes_drop_take32 p1 hc]
          have hMerge :
              (interpBufMem arm64V4Arch.logic
                [.init (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c, by omega⟩) ++
                   leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c + 1, by omega⟩)),
                 .init (zetasPtr + BitVec.ofNat 64 (248 - 8 * c)) dqZ zSlice] ∗ F') ⊢
              (ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p1).take (32 * (c + 1)) ++ (poly16ToBytes p0).drop (32 * (c + 1))) ∗
               ptsTo zetasPtr dqZ zBs ∗ F) := by
            rw [hNextEq, ptsTo_split_abc _ _ _ _ (by
                rw [List.length_take, poly16ToBytes_length, List.length_append, dec_leBytes128_len, dec_leBytes128_len,
                    List.length_drop, poly16ToBytes_length]; omega),
                hZSplit, interpBufMem_pair]
            simp only [List.length_take, poly16ToBytes_length, Nat.min_eq_left (show 32 * c ≤ 512 by omega),
              List.length_append, dec_leBytes128_len, show 16 + 16 = 32 by rfl]
            exact dec_sep_unfocus2_perm _ _ _ _ _ _ _
          by_cases hlt : c + 1 < 16
          · simp only [hlt, ↓reduceIte] at hOut hCont
            cases hOut
            have hZStep : zetasPtr + BitVec.ofNat 64 (248 - 8 * c) - 8#64 =
                zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
              have hEqN : 248 - 8 * c = (248 - 8 * (c + 1)) + 8 := by omega
              rw [hEqN, BitVec.ofNat_add, show BitVec.ofNat 64 8 = 8#64 from rfl]
              bv_solve
            rw [hZStep]
            exact Entails.trans hMerge hCont
          · simp only [hlt, ↓reduceIte] at hOut hCont
            cases hOut
            exact Entails.trans hMerge hCont)
        (fun _ _ _ ⟨_, hOut⟩ => by split at hOut <;> nomatch hOut))
  have hLoop : ∀ (rem c : Nat) (hSum : c + (rem + 1) = 16),
      (ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p1).take (32 * c) ++ (poly16ToBytes p0).drop (32 * c)) ∗
       ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          348 (b348IterVals (BitVec.ofNat 64 (32 * c)) (zetasPtr + BitVec.ofNat 64 (248 - 8 * c))
            (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64)) (initRegs (keptAllocaPlan 34800)) := by
    intro rem
    induction rem with
    | zero =>
        intro c hSum
        refine hOneStep 0 c hSum ?_
        have hC16 : c + 1 = 16 := by omega
        simp only [hC16, Nat.lt_irrefl, ↓reduceIte,
          List.take_of_length_le (show (poly16ToBytes p1).length ≤ 32 * 16 by rw [poly16ToBytes_length]),
          List.drop_eq_nil_of_le (show (poly16ToBytes p0).length ≤ 32 * 16 by rw [poly16ToBytes_length]),
          List.append_nil]
        exact hPost
    | succ rem' ih =>
        intro c hSum
        refine hOneStep (rem' + 1) c hSum ?_
        have hlt : c + 1 < 16 := by omega
        simp only [hlt, ↓reduceIte]
        exact ih (c + 1) (by omega)
  have h0 := hLoop 15 0 rfl
  rw [take_mul_zero_append_drop_mul_zero,
      show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl,
      show BitVec.ofNat 64 (248 - 8 * 0) = 248#64 from rfl] at h0
  exact h0

private theorem step_b348_to_b349
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {p0 : Poly16} (hp0 : p0.size = 256) {zetasPtr ctPtr : BitVec 64} {dqZ : Dfrac} {F : SepProp}
    (hPost :
      let p1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true p0).1
      (ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p1) ∗
       ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          349 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p0) ∗
     ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        348 (b348IterVals 0#64 (zetasPtr + 248#64) (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64))
        (initRegs (keptAllocaPlan 34800)) :=
  step_b348_to_b349_core hp0 rfl rfl Ntt1024Rodata.zetaAtom_bytes_len hPost

private theorem step_b349_to_b350
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {ctPtr : BitVec 64} {F : SepProp}
    (hPost :
      (ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          350 (b350IterVals 0#64 (envCtx.symAddr 12) (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64))
          (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        349 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800)) := by
  have hBuf :
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          m' = [.init (ab 0 + 144#64) .full cst16_off2150Atom.bytes] ∧
          out = .jump 350 (b350IterVals 0#64 (envCtx.symAddr 12) (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64))
            (initRegs (keptAllocaPlan 34800)))
        349 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))
        [.init (ab 0 + 144#64) .full cst16_off2150Atom.bytes] arm64BufRawSem := by
    let bases : Nat → BitVec 64 := fun i =>
      if i = 0 then ab 0 + 144#64 else if i = 1 then ab 0 else envCtx.symAddr 12
    let db0 : List DecBuf :=
      [{ base := ab 0 + 144#64, len := 16, writable := false, initBs := cst16_off2150Atom.bytes,
         initReads := [(0, .w128, .val (.v128 0x01000100010001000302030203020302#128))] }]
    let sargs : List SymVal := [.val (.int .w64 ctPtr), .val (.int .w64 (ab 0 + 34864#64))]
    have hCheck := b349_sym_check (ab 0) ctPtr (ab 0 + 34864#64)
    dsimp only at hCheck
    cases hP1 : stepDecOpsFast b349SymMap b347AllocaMap ((decBlk 349).ops.take 4) sargs.reverse db0 with
    | none => rw [hP1] at hCheck; simp at hCheck
    | some p1 =>
      rcases p1 with ⟨e1, db1⟩
      rw [hP1] at hCheck; dsimp only at hCheck
      cases hP2 : stepDecOpsFast b349SymMap b347AllocaMap ((decBlk 349).ops.drop 5) (.ptr 0 0 :: e1) db1 with
      | none => rw [hP2] at hCheck; simp at hCheck
      | some p2 =>
        rcases p2 with ⟨e2, db2⟩
        rw [hP2] at hCheck
        cases db2 with
        | nil => simp at hCheck
        | cons b0 db2' =>
        cases db2' with
        | cons _ _ => simp at hCheck
        | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
        obtain ⟨hBr, hDirty⟩ := hCheck
        have hBases0 : ∀ i db, db0[i]? = some db → db.base = bases i := by
          intro i db h; cases i <;> simp [db0] at h; subst h; rfl
        have hSym : ∀ s sv, b349SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
          intro s sv h; unfold b349SymMap at h; split at h
          · rename_i hs; simp at hs; subst hs; cases h; rfl
          · simp at h
        have hAlloca : ∀ slot sv, b347AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
          intro slot sv h; unfold b347AllocaMap at h; split at h
          · rename_i hs; simp at hs; subst hs; cases h; rfl
          · simp at h
        have hMatch0 : DecBufsMatch bases db0 [.init (ab 0 + 144#64) .full cst16_off2150Atom.bytes] := by
          refine decBufsMatch_cons ?_ decBufsMatch_nil
          refine ⟨cst16_off2150Atom.bytes, rfl, (fun h => nomatch h), by dsimp only; decide,
            by dsimp only; decide, by dsimp only; decide,
            (fun _ h => nomatch h), (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h),
            (fun _ _ _ h => nomatch h)⟩
          intro o w sv hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
          rcases hMem with ⟨rfl, rfl, rfl⟩
          exact ⟨by dsimp only; decide, rfl, by
            simp only [List.drop_zero, SymVal.eval, encodeLE_w128_eq_leBytes128, cst16_off2150_eq_leBytes128]
            rfl⟩
        have hOps : (promoteBlock Mem2RegPlan.empty 349 (decBlk 349)).ops =
            ((decBlk 349).ops.take 4).map .orig ++
            (.orig (Op.pure (.allocaAddr 0 144) []) :: (((decBlk 349).ops.drop 5).map .orig ++ [])) := by
          rw [promoteBlock_ops_empty Mem2RegPlan.empty 349 (decBlk 349) rfl rfl]
          conv_lhs => rw [b349_ops_split]
          simp [List.map_append, List.append_assoc]
        have hArgsEq : [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] = sargs.map (SymVal.eval bases) := rfl
        rw [hArgsEq]
        refine BufReaches.step_blk_eq (decBlk_getElem? 349 (by omega)) hOps ?_
        rw [← List.map_reverse]
        refine bufFuncMReaches_of_stepDecOpsFast hBases0 hSym hAlloca hP1 hMatch0 ?_
        intro m1 hm1
        have hP1Ev : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.allocaAddr 0 144)
            (envGetList (e1.map (SymVal.eval bases)) []) = (SymVal.ptr 0 0).eval bases := rfl
        refine bufFuncMReaches_pure_to_sym hP1Ev ?_
        have hMeta1 := stepDecOpsFast_preserves_meta hP1
        have hBases1 : ∀ i db, db1[i]? = some db → db.base = bases i := by
          intro i db h; have hm := hMeta1 i; rw [h] at hm
          cases i <;> simp [db0] at hm; exact hm.1
        refine bufFuncMReaches_of_stepDecOpsFast hBases1 hSym hAlloca hP2 hm1 ?_
        intro m2 hm2
        simp only [evalPromotedOps, b349_term_eq, evalPromotedTerm]
        have hBrArgs : envGetList (e2.map (SymVal.eval bases)) [3, 2, 0, 16, 15, 8, 7, 9] =
            ([3, 2, 0, 16, 15, 8, 7, 9].map (decEnvGet e2)).map (SymVal.eval bases) := by
          simp only [envGetList, List.map_map]
          apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases e2 v).symm
        rw [hBrArgs, hBr]
        refine BufFuncMReaches.ret ?_
        obtain ⟨c0, r0, rfl, hM0, hm2'⟩ := decBufsMatch_cons_elim hm2
        have hNil := decBufsMatch_nil_elim hm2'; subst hNil
        have hMeta2 := stepDecOpsFast_preserves_meta hP2
        have hB0Meta : b0.base = ab 0 + 144#64 ∧ b0.len = 16 ∧ b0.dq = .full ∧ b0.initBs = cst16_off2150Atom.bytes := by
          have h1 := hMeta1 0; have h2 := hMeta2 0
          simp only [List.getElem?_cons_zero] at h1 h2
          cases hdb10 : db1[0]? with
          | none => rw [hdb10] at h1; simp [db0] at h1
          | some d10 =>
              rw [hdb10] at h1 h2
              simp only [db0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1 h2
              exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
        have hM0' := hM0; obtain ⟨bs0, hC0, _⟩ := hM0'; subst hC0
        have hBs0Eq : bs0 = cst16_off2150Atom.bytes :=
          decBuf_eq_init_of_dirty_nil rfl rfl hB0Meta.2.2.2 hM0 hDirty
        rw [hB0Meta.1, hB0Meta.2.2.1, hBs0Eq]
        refine BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩
        simp only [b350IterVals, List.map_cons, List.map_nil, SymVal.eval, bases]
        rfl
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0 + 144#64) .full cst16_off2150Atom.bytes] ∗ F)
    (by rw [interpBufMem_single]; sep_perm)
    (arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid (bufReaches_keptAllocaPlan hBuf)
      (fun nb nvs nrs m' ⟨hm', hOut⟩ => by
        subst hm'; cases hOut
        exact Entails.trans (by rw [interpBufMem_single]; sep_perm) hPost)
      (fun _ _ _ ⟨_, hOut⟩ => nomatch hOut))

private theorem b350_one_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {polyBase polySliceBase zSliceBase ctPtr fp : BitVec 64} {dqZ : Dfrac}
    {p1 : Poly16} (hp1 : p1.size = 256) {c : Nat} (hc : c < 16)
    (hPolySlice : polyBase + BitVec.ofNat 64 (32 * c) = polySliceBase)
    {polyBs zBs : List (BitVec 8)}
    (hPolyLen : polyBs.length = 32) (hZBs : zBs = (Ntt1024Rodata.zetaAtom.bytes.drop (124 - 4 * c)).take 4)
    (hP0 : polyBs.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c, by omega⟩))
    (hP1 : (polyBs.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c + 1, by omega⟩)) :
    let p2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1
    let polyBs' := leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p2 ⟨2 * c, by omega⟩) ++
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p2 ⟨2 * c + 1, by omega⟩)
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        m' = [.init polySliceBase .full polyBs', .init zSliceBase dqZ zBs] ∧
        (if c + 1 < 16 then
          out = .jump 350 (b350IterVals (BitVec.ofNat 64 (32 * (c + 1))) (zSliceBase - 4#64) polyBase ctPtr fp) rs
        else
          out = .jump 351 [.int .w64 ctPtr, .int .w64 fp] rs))
      350 (b350IterVals (BitVec.ofNat 64 (32 * c)) zSliceBase polyBase ctPtr fp) rs
      [.init polySliceBase .full polyBs, .init zSliceBase dqZ zBs] arm64BufRawSem := by
  intro p2 polyBs'
  let off : BitVec 64 := BitVec.ofNat 64 (32 * c)
  let bases : Nat → BitVec 64 := fun i => if i = 0 then polySliceBase else zSliceBase
  let vLo := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c, by omega⟩
  let vHi := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c + 1, by omega⟩
  let zWord := word32OfBytesLE zBs 0
  let sargs : List SymVal :=
    [ .val (.int .w64 off), .ptr 1 0, .val (.int .w64 polyBase),
      .val (.int .w64 ctPtr), .val (.int .w64 fp),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
      .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
      .val (.v128 0x01000100010001000302030203020302#128) ]
  let db0 : List DecBuf :=
    [{ base := polySliceBase, len := 32, initBs := polyBs,
       initReads := [(0, .w128, .val (.v128 vLo)), (16, .w128, .val (.v128 vHi))] },
     { base := zSliceBase, len := 4, dq := dqZ, writable := false, initBs := zBs,
       initReads := [(0, .w32, .val (.int .w32 zWord))] }]
  have hZLen : zBs.length = 4 := by
    rw [hZBs, List.length_take, List.length_drop, Ntt1024Rodata.zetaAtom_bytes_len]; omega
  have hCheck := b350_sym_check off polySliceBase zSliceBase polyBase ctPtr fp dqZ polyBs zBs vLo vHi zWord
  dsimp only at hCheck
  cases hStep : stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 350).ops.drop 1) (.ptr 0 0 :: sargs.reverse) db0 with
  | none => rw [hStep] at hCheck; simp at hCheck
  | some pRes =>
    rcases pRes with ⟨e, dbRes⟩
    rw [hStep] at hCheck
    cases dbRes with
    | nil => simp at hCheck
    | cons bPoly dbRes1 =>
    cases dbRes1 with
    | nil => simp at hCheck
    | cons bZ dbRes2 =>
    cases dbRes2 with
    | cons _ _ => simp at hCheck
    | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
    obtain ⟨hCond, hTArgs, hEArgs, hC0, hC16, hDirtyZ⟩ := hCheck
    have hBases0 : ∀ i db, db0[i]? = some db → db.base = bases i := by
      intro i db h; rcases i with _ | _ | i <;> simp [db0] at h
      · subst h; rfl
      · subst h; rfl
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) :=
      fun _ _ h => nomatch h
    have hAlloca : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
      fun _ _ h => nomatch h
    have hMatch0 : DecBufsMatch bases db0 [.init polySliceBase .full polyBs, .init zSliceBase dqZ zBs] := by
      refine decBufsMatch_cons ?_ (decBufsMatch_cons ?_ decBufsMatch_nil)
      · refine ⟨polyBs, rfl, (fun _ => rfl), hPolyLen, by dsimp only; decide, hPolyLen, (fun _ h => nomatch h),
          (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
        intro o w sv hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hP0⟩
        · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hP1⟩
      · refine ⟨zBs, rfl, (fun h => nomatch h), hZLen, by dsimp only; decide, hZLen, (fun _ h => nomatch h),
          (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
        intro o w sv hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl, rfl⟩
        exact ⟨by dsimp only; decide, rfl, by
          dsimp only [MemW.bytes]; rw [List.drop_zero, List.take_of_length_le (by omega)]
          exact (encodeLE_w32_word32OfBytesLE hZLen).symm⟩
    have hAddOff : off + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
      dsimp only [off]
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
        show 32 * c + 32 = 32 * (c + 1) by omega]
    have hCondBool : (!((off + 32#64) - 512#64 == 0#64)) = decide (c + 1 < 16) := by
      rw [hAddOff]
      by_cases hlt : c + 1 < 16
      · have hNe : (BitVec.ofNat 64 (32 * (c + 1)) - 512#64 == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro hEq
          have hSub : BitVec.ofNat 64 (32 * (c + 1)) = 512#64 := by bv_solve
          have hTN := congrArg BitVec.toNat hSub
          simp [BitVec.toNat_ofNat] at hTN; omega
        simp [hlt, hNe]
      · have hEqC : c + 1 = 16 := by omega
        rw [hEqC]; decide
    have hOps : (promoteBlock Mem2RegPlan.empty 350 (decBlk 350)).ops =
        .orig (Op.pure (.bin .add .w64) [5, 7]) :: (((decBlk 350).ops.drop 1).map .orig ++ []) := by
      rw [promoteBlock_ops_empty Mem2RegPlan.empty 350 (decBlk 350) rfl rfl]
      conv_lhs => rw [b350_ops_split]
      simp
    have hArgsEq : b350IterVals off zSliceBase polyBase ctPtr fp = sargs.map (SymVal.eval bases) := rfl
    rw [hArgsEq]
    refine BufReaches.step_blk_eq (decBlk_getElem? 350 (by omega)) hOps ?_
    rw [← List.map_reverse]
    have hOp0Ev : evalCorePureOp symAddr ab tls (.bin .add .w64)
        (envGetList (sargs.reverse.map (SymVal.eval bases)) [5, 7]) = (SymVal.ptr 0 0).eval bases := by
      simp only [sargs, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, envGetList, List.map_cons, List.map_nil, envGet, List.getD_cons_zero,
        List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, bases, ↓reduceDIte]
      dsimp only [off]; rw [hPolySlice]; rfl
    refine bufFuncMReaches_pure_to_sym hOp0Ev ?_
    refine bufFuncMReaches_of_stepDecOpsFast hBases0 hSym hAlloca hStep hMatch0 ?_
    intro m' hm'
    simp only [evalPromotedOps, b350_term_eq, evalPromotedTerm]
    have hCondEval : envGet (e.map (SymVal.eval bases)) 0 = .bool (decide (c + 1 < 16)) := by
      rw [← decEnvGet_eval, hCond, SymVal.eval, hCondBool]
    rw [hCondEval]
    simp only [Val.asBool]
    have hTArgsEval : envGetList (e.map (SymVal.eval bases))
        [25, 33, 41, 40, 39, 38, 37, 36] =
        ([25, 33, 41, 40, 39, 38, 37, 36].map (decEnvGet e)).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_map]
      apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases e v).symm
    have hEArgsEval : envGetList (e.map (SymVal.eval bases)) [40, 39] =
        ([40, 39].map (decEnvGet e)).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_map]
      apply List.map_congr_left; intro v _; exact (decEnvGet_eval bases e v).symm
    rw [hTArgsEval, hEArgsEval]
    obtain ⟨cPoly, r1, rfl, hMPoly, hm1⟩ := decBufsMatch_cons_elim hm'
    obtain ⟨cZ, r2, rfl, hMZ, hm2⟩ := decBufsMatch_cons_elim hm1
    have hNil := decBufsMatch_nil_elim hm2; subst hNil
    have hMeta := stepDecOpsFast_preserves_meta hStep
    have hMetaPoly : bPoly.base = polySliceBase ∧ bPoly.len = 32 ∧ bPoly.dq = .full ∧ bPoly.initBs = polyBs := by
      have h := hMeta 0; simp [db0] at h; exact h
    have hMetaZ : bZ.base = zSliceBase ∧ bZ.len = 4 ∧ bZ.dq = dqZ ∧ bZ.initBs = zBs := by
      have h := hMeta 1; simp [db0] at h; exact h
    have hMPoly' := hMPoly; obtain ⟨polyOut, hCPoly, _⟩ := hMPoly'; subst hCPoly
    have hMZ' := hMZ; obtain ⟨zOut, hCZ, _⟩ := hMZ'; subst hCZ
    have hZEq : zOut = zBs := decBuf_eq_init_of_dirty_nil rfl rfl hMetaZ.2.2.2 hMZ hDirtyZ
    have hPolyEq : polyOut = polyBs' := by
      have hW := decBuf_matches_write2x128 hMetaPoly.2.1 hMPoly hC0 hC16
      rw [hW, hwInvNttLayer4LoRaw_eq]
      have hZTbl : HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
          (zWord.zeroExtend 128) 0x01000100010001000302030203020302#128 =
          Decaps768InvNttPure.hwZetaTblLayer4 c := by
        dsimp only [zWord]; rw [hZBs]; exact hwZetaTblLayer4_eq_off2150 hc
      have hPair := Decaps768InvNttPure.polyVec128_invNttStage4 hp1 hc
      rw [hZTbl]
      dsimp only [vLo, vHi, p2, polyBs']
      rw [← hPair]
    rw [hMetaPoly.1, hMetaPoly.2.2.1, hPolyEq, hMetaZ.1, hMetaZ.2.2.1, hZEq]
    have hSubZ : zSliceBase + BitVec.ofNat 64 18446744073709551612 = zSliceBase - 4#64 := by bv_solve
    by_cases hlt : c + 1 < 16
    · simp only [decide_eq_true_eq, eq_true hlt, ↓reduceIte, hTArgs]
      refine BufFuncMReaches.ret (BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩)
      simp only [b350IterVals, List.map_cons, List.map_nil, SymVal.eval, bases, hAddOff]
      change StepOutcome.jump 350 (_ :: Val.int W.w64 (zSliceBase + BitVec.ofNat 64 18446744073709551612) :: _) _ = _
      rw [hSubZ]
    · simp only [decide_eq_true_eq, eq_false hlt, ↓reduceIte, hEArgs]
      refine BufFuncMReaches.ret (BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩)
      simp only [List.map_cons, List.map_nil, SymVal.eval]

private theorem step_b350_to_b351_core
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {p1 p2 : Poly16} (hp1 : p1.size = 256)
    (hp2Eq : p2 = (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1)
    {zetasPtr ctPtr : BitVec 64} {dqZ : Dfrac} {zBs : List (BitVec 8)}
    (hzEq : zBs = Ntt1024Rodata.zetaAtom.bytes) (hzLen : zBs.length = 256) {F : SepProp}
    (hPost :
      (ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p2) ∗
       ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          351 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p1) ∗
     ptsTo zetasPtr dqZ zBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        350 (b350IterVals 0#64 (zetasPtr + 124#64) (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64))
        (initRegs (keptAllocaPlan 34800)) := by
  have hOneStep : ∀ (rem c : Nat) (hSum : c + (rem + 1) = 16),
      ((ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p2).take (32 * (c + 1)) ++ (poly16ToBytes p1).drop (32 * (c + 1))) ∗
        ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          (if c + 1 < 16 then 350 else 351)
          (if c + 1 < 16 then
            b350IterVals (BitVec.ofNat 64 (32 * (c + 1))) (zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1)))
              (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64)
          else [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)])
          (initRegs (keptAllocaPlan 34800))) →
      (ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p2).take (32 * c) ++ (poly16ToBytes p1).drop (32 * c)) ∗
       ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          350 (b350IterVals (BitVec.ofNat 64 (32 * c)) (zetasPtr + BitVec.ofNat 64 (124 - 4 * c))
            (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64)) (initRegs (keptAllocaPlan 34800)) := by
    intro rem c hSum hCont
    have hc : c < 16 := by omega
    let polySlice := (poly16ToBytes p1).drop (32 * c) |>.take 32
    let zSlice := (zBs.drop (124 - 4 * c)).take 4
    have hPolyLen : polySlice.length = 32 := by
      dsimp only [polySlice]; rw [List.length_take, List.length_drop, poly16ToBytes_length]; omega
    have hCurSplit :
        ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p2).take (32 * c) ++ (poly16ToBytes p1).drop (32 * c)) =
          ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p2).take (32 * c)) ∗
          ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c)) .full polySlice ∗
          ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes p1).drop (32 * (c + 1))) := by
      have hEq : (poly16ToBytes p2).take (32 * c) ++ (poly16ToBytes p1).drop (32 * c) =
          (poly16ToBytes p2).take (32 * c) ++ polySlice ++ (poly16ToBytes p1).drop (32 * (c + 1)) := by
        rw [List.append_assoc]; congr 1
        conv_lhs => rw [← List.take_append_drop 32 ((poly16ToBytes p1).drop (32 * c))]
        rw [List.drop_drop, show 32 * c + 32 = 32 * (c + 1) by omega]
      rw [hEq, ptsTo_split_abc _ _ _ _ (by
        rw [List.length_take, poly16ToBytes_length, hPolyLen, List.length_drop, poly16ToBytes_length]; omega)]
      simp only [List.length_take, poly16ToBytes_length, Nat.min_eq_left (show 32 * c ≤ 512 by omega), hPolyLen]
    have hZSplit :
        ptsTo zetasPtr dqZ zBs =
          ptsTo zetasPtr dqZ (zBs.take (124 - 4 * c)) ∗
          ptsTo (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)) dqZ zSlice ∗
          ptsTo (zetasPtr + BitVec.ofNat 64 ((124 - 4 * c) + 4)) dqZ
            (zBs.drop ((124 - 4 * c) + 4)) :=
      ptsTo_split_slice zetasPtr dqZ zBs (124 - 4 * c) 4
        (by rw [hzLen]; omega)
        (by rw [hzLen]; omega)
    have hPS : polySlice = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c, by omega⟩) ++
        leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c + 1, by omega⟩) :=
      poly16ToBytes_drop_take32 p1 hc
    have hP0 : polySlice.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c, by omega⟩) := by
      rw [hPS, List.take_append_of_le_length (by rw [dec_leBytes128_len]), List.take_of_length_le (by rw [dec_leBytes128_len])]
    have hP1 : (polySlice.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1 ⟨2 * c + 1, by omega⟩) := by
      rw [hPS, List.drop_append, List.drop_of_length_le (by rw [dec_leBytes128_len]), List.nil_append,
        dec_leBytes128_len, Nat.sub_self, List.drop_zero,
        List.take_of_length_le (by rw [dec_leBytes128_len])]
    have hZSliceEq : zSlice = (Ntt1024Rodata.zetaAtom.bytes.drop (124 - 4 * c)).take 4 := by
      dsimp only [zSlice]; rw [hzEq]
    have hBuf := b350_one_iter_buf (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
      (rs := initRegs (keptAllocaPlan 34800))
      (polyBase := ab 0 + 28496#64)
      (polySliceBase := ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c))
      (zSliceBase := zetasPtr + BitVec.ofNat 64 (124 - 4 * c))
      (ctPtr := ctPtr) (fp := ab 0 + 34864#64) (dqZ := dqZ) hp1 hc rfl hPolyLen hZSliceEq hP0 hP1
    let F' :=
      ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p2).take (32 * c)) ∗
      ptsTo (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes p1).drop (32 * (c + 1))) ∗
      ptsTo zetasPtr dqZ (zBs.take (124 - 4 * c)) ∗
      ptsTo (zetasPtr + BitVec.ofNat 64 ((124 - 4 * c) + 4)) dqZ
        (zBs.drop ((124 - 4 * c) + 4)) ∗ F
    have hPre :
        (ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p2).take (32 * c) ++ (poly16ToBytes p1).drop (32 * c)) ∗
         ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        (interpBufMem arm64V4Arch.logic
          [.init (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c)) .full polySlice,
           .init (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)) dqZ zSlice] ∗ F') := by
      rw [hCurSplit, hZSplit, interpBufMem_pair]; exact dec_sep_focus2_perm _ _ _ _ _ _ _
    refine Entails.trans hPre
      (arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid (bufReaches_keptAllocaPlan hBuf)
        (fun nb nvs nrs m' ⟨hm', hOut⟩ => by
          subst hm'
          rw [← hp2Eq]
          have hNextEq :
              (poly16ToBytes p2).take (32 * (c + 1)) ++ (poly16ToBytes p1).drop (32 * (c + 1)) =
              (poly16ToBytes p2).take (32 * c) ++
              (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p2 ⟨2 * c, by omega⟩) ++
               leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p2 ⟨2 * c + 1, by omega⟩)) ++
              (poly16ToBytes p1).drop (32 * (c + 1)) := by
            congr 1
            have hTake : (poly16ToBytes p2).take (32 * (c + 1)) =
                (poly16ToBytes p2).take (32 * c) ++ ((poly16ToBytes p2).drop (32 * c)).take 32 := by
              rw [show 32 * (c + 1) = 32 * c + 32 by omega, List.take_add]
            rw [hTake, poly16ToBytes_drop_take32 p2 hc]
          have hMerge :
              (interpBufMem arm64V4Arch.logic
                [.init (ab 0 + 28496#64 + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p2 ⟨2 * c, by omega⟩) ++
                   leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p2 ⟨2 * c + 1, by omega⟩)),
                 .init (zetasPtr + BitVec.ofNat 64 (124 - 4 * c)) dqZ zSlice] ∗ F') ⊢
              (ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p2).take (32 * (c + 1)) ++ (poly16ToBytes p1).drop (32 * (c + 1))) ∗
               ptsTo zetasPtr dqZ zBs ∗ F) := by
            rw [hNextEq, ptsTo_split_abc _ _ _ _ (by
                rw [List.length_take, poly16ToBytes_length, List.length_append, dec_leBytes128_len, dec_leBytes128_len,
                    List.length_drop, poly16ToBytes_length]; omega),
                hZSplit, interpBufMem_pair]
            simp only [List.length_take, poly16ToBytes_length, Nat.min_eq_left (show 32 * c ≤ 512 by omega),
              List.length_append, dec_leBytes128_len, show 16 + 16 = 32 by rfl]
            exact dec_sep_unfocus2_perm _ _ _ _ _ _ _
          by_cases hlt : c + 1 < 16
          · simp only [hlt, ↓reduceIte] at hOut hCont
            cases hOut
            have hZStep : zetasPtr + BitVec.ofNat 64 (124 - 4 * c) - 4#64 =
                zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
              have hEqN : 124 - 4 * c = (124 - 4 * (c + 1)) + 4 := by omega
              rw [hEqN, BitVec.ofNat_add, show BitVec.ofNat 64 4 = 4#64 from rfl]
              bv_solve
            rw [hZStep]
            exact Entails.trans hMerge hCont
          · simp only [hlt, ↓reduceIte] at hOut hCont
            cases hOut
            exact Entails.trans hMerge hCont)
        (fun _ _ _ ⟨_, hOut⟩ => by split at hOut <;> nomatch hOut))
  have hLoop : ∀ (rem c : Nat) (hSum : c + (rem + 1) = 16),
      (ptsTo (ab 0 + 28496#64) .full ((poly16ToBytes p2).take (32 * c) ++ (poly16ToBytes p1).drop (32 * c)) ∗
       ptsTo zetasPtr dqZ zBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          350 (b350IterVals (BitVec.ofNat 64 (32 * c)) (zetasPtr + BitVec.ofNat 64 (124 - 4 * c))
            (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64)) (initRegs (keptAllocaPlan 34800)) := by
    intro rem
    induction rem with
    | zero =>
        intro c hSum
        refine hOneStep 0 c hSum ?_
        have hC16 : c + 1 = 16 := by omega
        simp only [hC16, Nat.lt_irrefl, ↓reduceIte,
          List.take_of_length_le (show (poly16ToBytes p2).length ≤ 32 * 16 by rw [poly16ToBytes_length]),
          List.drop_eq_nil_of_le (show (poly16ToBytes p1).length ≤ 32 * 16 by rw [poly16ToBytes_length]),
          List.append_nil]
        exact hPost
    | succ rem' ih =>
        intro c hSum
        refine hOneStep (rem' + 1) c hSum ?_
        have hlt : c + 1 < 16 := by omega
        simp only [hlt, ↓reduceIte]
        exact ih (c + 1) (by omega)
  have h0 := hLoop 15 0 rfl
  rw [take_mul_zero_append_drop_mul_zero,
      show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl,
      show BitVec.ofNat 64 (124 - 4 * 0) = 124#64 from rfl] at h0
  exact h0

private theorem step_b350_to_b351
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {p1 : Poly16} (hp1 : p1.size = 256) {zetasPtr ctPtr : BitVec 64} {dqZ : Dfrac} {F : SepProp}
    (hPost :
      let p2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1
      (ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p2) ∗
       ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          351 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p1) ∗
     ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        350 (b350IterVals 0#64 (zetasPtr + 124#64) (ab 0 + 28496#64) ctPtr (ab 0 + 34864#64))
        (initRegs (keptAllocaPlan 34800)) :=
  step_b350_to_b351_core hp1 rfl rfl Ntt1024Rodata.zetaAtom_bytes_len hPost

private theorem step_b347_to_b351
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {p0 : Poly16} (hp0 : p0.size = 256) {zetasPtr ctPtr : BitVec 64} {dqZ : Dfrac} {F : SepProp}
    (hSym10 : envCtx.symAddr 10 = zetasPtr + 248#64)
    (hSym12 : envCtx.symAddr 12 = zetasPtr + 124#64)
    (hPost :
      let p1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true p0).1
      let p2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1
      (ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
       ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
       ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p2) ∗
       ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          351 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
     ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
     ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p0) ∗
     ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        347 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800)) := by
  let p1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true p0).1
  have hp1 : p1.size = 256 := Decaps768InvNttPure.neonInvNttStage16_size hp0 (by omega) (by decide)
  refine Entails.trans (by sep_perm)
    (step_b347_to_b348 (F := ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
      ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p0) ∗
      ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ?_)
  rw [hSym10]
  refine Entails.trans (by sep_perm)
    (step_b348_to_b349 hp0 (dqZ := dqZ) (F := ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
      ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗ F) ?_)
  refine Entails.trans (by sep_perm)
    (step_b349_to_b350 (F := ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
      ptsTo (ab 0 + 28496#64) .full (poly16ToBytes p1) ∗
      ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ?_)
  rw [hSym12]
  refine Entails.trans (by sep_perm)
    (step_b350_to_b351 hp1 (dqZ := dqZ) (F := ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
      ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗ F) ?_)
  exact Entails.trans (by sep_perm) hPost

/-! ## Section 6: Phase 8D — InvNTT Layers 3–7 & `b375` `memcpy` (`b351..b375 → b376`) -/

private structure DecChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def DecChunk8.get {α : Type} (c : DecChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def decChunksToList {α : Type} : List (DecChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: decChunksToList rest

private def decChunksGetD {α : Type} (dflt : α) : List (DecChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => decChunksGetD dflt rest q m

private theorem decChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (DecChunk8 α)) (j : Nat),
      decChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (decChunksToList cs).getD j dflt
  | [], j => by simp [decChunksGetD, decChunksToList]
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
        rw [hDiv, hMod]
        exact decChunksGetD_eq dflt rest k

private inductive DecChunkEnv (α : Type) where
  | c0 (r : List (DecChunk8 α))
  | c1 (a0 : α) (r : List (DecChunk8 α))
  | c2 (a0 a1 : α) (r : List (DecChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (DecChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (DecChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (DecChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (DecChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (DecChunk8 α))

private def DecChunkEnv.push {α : Type} (e : DecChunkEnv α) (v : α) : DecChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def DecChunkEnv.pushList {α : Type} (e : DecChunkEnv α) : List α → DecChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def DecChunkEnv.ofArgs {α : Type} (args : List α) : DecChunkEnv α :=
  (DecChunkEnv.c0 []).pushList args

private def DecChunkEnv.getD {α : Type} (e : DecChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => decChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => decChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => decChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => decChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => decChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => decChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => decChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => decChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def DecChunkEnv.toList {α : Type} : DecChunkEnv α → List α
  | .c0 r => decChunksToList r
  | .c1 a0 r => a0 :: decChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: decChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: decChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: decChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: decChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: decChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: decChunksToList r

private theorem DecChunkEnv.toList_push {α : Type} (e : DecChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by
  cases e <;> rfl

private theorem DecChunkEnv.toList_pushList {α : Type} :
    ∀ (e : DecChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [DecChunkEnv.pushList, toList_pushList, toList_push]

private theorem DecChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (DecChunkEnv.ofArgs args).toList = args.reverse := by
  simpa [DecChunkEnv.ofArgs, DecChunkEnv.toList, decChunksToList] using
    DecChunkEnv.toList_pushList (DecChunkEnv.c0 []) args

private theorem DecChunkEnv.getD_eq {α : Type} (e : DecChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e <;> dsimp only [DecChunkEnv.getD, DecChunkEnv.toList]
  · exact decChunksGetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact decChunksGetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | exact decChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | j <;> first | rfl | exact decChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | exact decChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact decChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact decChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact decChunksGetD_eq dflt _ j

private def decEnvGetFE (fe : DecChunkEnv SymVal) (v : VarId) : SymVal :=
  fe.getD v (.val (.int .w64 0#64))

private def strictDecFE {β : Type} (fe : DecChunkEnv SymVal) (k : DecChunkEnv SymVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictDecFE_eq {β : Type} (fe : DecChunkEnv SymVal) (k : DecChunkEnv SymVal → β) :
    strictDecFE fe k = k fe := by
  cases fe <;> rfl

private def stepDecOpFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (fe : DecChunkEnv SymVal) (dbufs : List DecBuf) :
    Option (DecChunkEnv SymVal × List DecBuf) :=
  match op with
  | .pure p argVars =>
      (stepDecPure symMap allocaMap p (argVars.map (decEnvGetFE fe))).map fun sv =>
        (fe.push sv, dbufs)
  | .assert condVar =>
      match decEnvGetFE fe condVar with | .val (.bool true) => some (fe, dbufs) | _ => none
  | .isaRaw id argVars =>
      (decExtractVals (argVars.map (decEnvGetFE fe))).bind fun vals =>
        (evalDecRaw id argVars vals).map fun outs => (fe.pushList (outs.map .val), dbufs)
  | .load w addrVar =>
      match decEnvGetFE fe addrVar with
      | .ptr i off =>
          (dbufs[i]?).bind fun db => (decBufLoad db w off).map fun sv => (fe.push sv, dbufs)
      | _ => none
  | .store w addrVar valVar =>
      match decEnvGetFE fe addrVar with
      | .ptr i off =>
          (dbufs[i]?).bind fun db =>
            (decBufStore db w off (decEnvGetFE fe valVar)).map fun db' =>
              (fe, dbufs.set i db')
      | _ => none
  | _ => none

private def stepDecOpsFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → DecChunkEnv SymVal → List DecBuf →
    Option (DecChunkEnv SymVal × List DecBuf)
  | [], fe, dbufs => some (fe, dbufs)
  | op :: rest, fe, dbufs =>
      match stepDecOpFE symMap allocaMap op fe dbufs with
      | none => none
      | some (fe', dbufs') =>
          match op with
          | .store _ _ _ => strictDecBufs dbufs' fun dbufs'' =>
              stepDecOpsFE symMap allocaMap rest fe' dbufs''
          | _ => strictDecFE fe' fun fe'' =>
              stepDecOpsFE symMap allocaMap rest fe'' dbufs'

private theorem decEnvGetFE_eq {fe : DecChunkEnv SymVal} {senv : List SymVal}
    (hE : fe.toList = senv) (v : VarId) : decEnvGetFE fe v = decEnvGet senv v := by
  rw [← hE]; exact fe.getD_eq v (.val (.int .w64 0#64))

private theorem stepDecOpFE_eq
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {fe : DecChunkEnv SymVal} {senv : List SymVal} {dbufs : List DecBuf}
    (hE : fe.toList = senv) :
    match stepDecOpFE symMap allocaMap op fe dbufs, stepDecOp symMap allocaMap op senv dbufs with
    | none, none => True
    | some (fe', db1), some (senv', db2) => fe'.toList = senv' ∧ db1 = db2
    | _, _ => False := by
  have hMap : ∀ vs : List VarId, vs.map (decEnvGetFE fe) = vs.map (decEnvGet senv) := fun vs =>
    List.map_congr_left fun v _ => decEnvGetFE_eq hE v
  cases op with
  | pure p argVars =>
      simp only [stepDecOpFE, stepDecOp, hMap]
      cases stepDecPure symMap allocaMap p (argVars.map (decEnvGet senv)) with
      | none => trivial
      | some sv =>
          dsimp only [Option.map]
          exact ⟨by rw [DecChunkEnv.toList_push, hE], rfl⟩
  | assert condVar =>
      simp only [stepDecOpFE, stepDecOp, decEnvGetFE_eq hE]
      cases decEnvGet senv condVar with
      | val v => cases v with
        | bool b => cases b with
          | false => trivial
          | true => exact ⟨hE, rfl⟩
        | _ => trivial
      | _ => trivial
  | isaRaw id argVars =>
      simp only [stepDecOpFE, stepDecOp, hMap]
      cases decExtractVals (argVars.map (decEnvGet senv)) with
      | none => trivial
      | some vals =>
          dsimp only [Option.bind]
          cases evalDecRaw id argVars vals with
          | none => trivial
          | some outs =>
              dsimp only [Option.map]
              exact ⟨by rw [DecChunkEnv.toList_pushList, List.map_reverse, hE], rfl⟩
  | load w addrVar =>
      simp only [stepDecOpFE, stepDecOp, decEnvGetFE_eq hE]
      cases decEnvGet senv addrVar with
      | ptr i off =>
          dsimp only
          cases dbufs[i]? with
          | none => trivial
          | some db =>
              dsimp only [Option.bind]
              cases decBufLoad db w off with
              | none => trivial
              | some sv =>
                  dsimp only [Option.map]
                  exact ⟨by rw [DecChunkEnv.toList_push, hE], rfl⟩
      | _ => trivial
  | store w addrVar valVar =>
      simp only [stepDecOpFE, stepDecOp, decEnvGetFE_eq hE]
      cases decEnvGet senv addrVar with
      | ptr i off =>
          dsimp only
          cases dbufs[i]? with
          | none => trivial
          | some db =>
              dsimp only [Option.bind]
              cases decBufStore db w off (decEnvGet senv valVar) with
              | none => trivial
              | some db' =>
                  dsimp only [Option.map]
                  exact ⟨hE, rfl⟩
      | _ => trivial
  | _ => trivial

private theorem stepDecOpsFE_eq
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal} :
    ∀ (ops : List Op) {fe : DecChunkEnv SymVal} {senv : List SymVal} {dbufs : List DecBuf},
      fe.toList = senv →
      match stepDecOpsFE symMap allocaMap ops fe dbufs, stepDecOpsFast symMap allocaMap ops senv dbufs with
      | none, none => True
      | some (fe', db1), some (senv', db2) => fe'.toList = senv' ∧ db1 = db2
      | _, _ => False
  | [], _, _, _, hE => ⟨hE, rfl⟩
  | op :: rest, fe, senv, dbufs, hE => by
      simp only [stepDecOpsFE, stepDecOpsFast]
      have h1 := stepDecOpFE_eq (symMap := symMap) (allocaMap := allocaMap) (op := op) (dbufs := dbufs) hE
      cases hF : stepDecOpFE symMap allocaMap op fe dbufs with
      | none =>
          rw [hF] at h1
          cases hS : stepDecOp symMap allocaMap op senv dbufs with
          | none => trivial
          | some _ => rw [hS] at h1; exact False.elim h1
      | some pF =>
          rw [hF] at h1
          cases hS : stepDecOp symMap allocaMap op senv dbufs with
          | none => rw [hS] at h1; exact False.elim h1
          | some pS =>
              rw [hS] at h1
              rcases pF with ⟨fe', db1⟩
              rcases pS with ⟨senv', db2⟩
              dsimp only at h1 ⊢
              rcases h1 with ⟨hE', rfl⟩
              cases op <;> simp only [strictDecBufs_eq, strictDecFE_eq, strictDecHead_eq] <;>
                exact stepDecOpsFE_eq rest hE'

private theorem stepDecOpsFE_to_fast
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {fe fe' : DecChunkEnv SymVal} {senv : List SymVal} {dbufs db' : List DecBuf}
    (hE : fe.toList = senv)
    (hFE : stepDecOpsFE symMap allocaMap ops fe dbufs = some (fe', db')) :
    stepDecOpsFast symMap allocaMap ops senv dbufs = some (fe'.toList, db') := by
  have h := stepDecOpsFE_eq (symMap := symMap) (allocaMap := allocaMap) (dbufs := dbufs) ops hE
  rw [hFE] at h
  cases hS : stepDecOpsFast symMap allocaMap ops senv dbufs with
  | none => rw [hS] at h; exact False.elim h
  | some p =>
      rw [hS] at h; rcases p with ⟨senv', db2⟩; rcases h with ⟨rfl, rfl⟩; rfl

private theorem decEnvGetFE_map_eq (fe : DecChunkEnv SymVal) (vs : List VarId) :
    vs.map (decEnvGetFE fe) = vs.map (decEnvGet fe.toList) :=
  List.map_congr_left fun v _ => decEnvGetFE_eq rfl v

private def stepStraightChain
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) : Nat → List SymVal → List DecBuf → Option (BlockId × List SymVal × List DecBuf)
  | 0, sargs, dbufs => some (b, sargs, dbufs)
  | n + 1, sargs, dbufs =>
      match decBlkTree.get? b with
      | none => none
      | some blk =>
          match stepDecOpsFE symMap allocaMap blk.ops (DecChunkEnv.ofArgs sargs) dbufs with
          | none => none
          | some (fe, dbufs') =>
              match blk.term with
              | .br nxt targs =>
                  stepStraightChain symMap allocaMap nxt n (targs.map (decEnvGetFE fe)) dbufs'
              | _ => none

private theorem stepStraightChain_preserves_meta
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal} :
    ∀ {n : Nat} {b b' : BlockId} {sargs sargs' : List SymVal} {dbufs dbufs' : List DecBuf},
      stepStraightChain symMap allocaMap b n sargs dbufs = some (b', sargs', dbufs') →
      ∀ i : Nat, (dbufs'[i]?).map (fun (db : DecBuf) => (db.base, db.len, db.dq, db.initBs)) =
                 (dbufs[i]?).map (fun (db : DecBuf) => (db.base, db.len, db.dq, db.initBs))
  | 0, _, _, _, _, _, _, h, _ => by cases h; rfl
  | n + 1, b, b', sargs, sargs', dbufs, dbufs', h, i => by
      simp only [stepStraightChain, decBlkTree, MlKemV5SymEngine.get?_idxTreeOfList] at h
      cases hBlk : mlkemV5KyberDec_l1.blocks[b]? with
      | none => rw [hBlk] at h; simp at h
      | some blk =>
          rw [hBlk] at h; dsimp only at h
          cases hOpsFE : stepDecOpsFE symMap allocaMap blk.ops (DecChunkEnv.ofArgs sargs) dbufs with
          | none => rw [hOpsFE] at h; simp at h
          | some p =>
              rcases p with ⟨fe, dbufs1⟩
              rw [hOpsFE] at h; dsimp only at h
              have hEq := stepDecOpsFE_eq (symMap := symMap) (allocaMap := allocaMap) blk.ops
                (dbufs := dbufs) (DecChunkEnv.toList_ofArgs sargs)
              rw [hOpsFE] at hEq
              cases hOps : stepDecOpsFast symMap allocaMap blk.ops sargs.reverse dbufs with
              | none => rw [hOps] at hEq; exact False.elim hEq
              | some pS =>
                  rcases pS with ⟨e, dbufs1S⟩
                  rw [hOps] at hEq
                  rcases hEq with ⟨_, rfl⟩
                  cases hT : blk.term with
                  | br nxt targs =>
                      rw [hT] at h; dsimp only at h
                      have h1 := stepDecOpsFast_preserves_meta hOps i
                      have h2 := stepStraightChain_preserves_meta h i
                      exact h2.trans h1
                  | _ => rw [hT] at h; simp at h

private theorem bufReaches_of_stepStraightChain
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {rs : RegEnv}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot)) :
    ∀ {n : Nat} {b b' : BlockId} {sargs sargs' : List SymVal} {dbufs dbufs' : List DecBuf} {m : BufMem},
      (∀ i db, dbufs[i]? = some db → db.base = bases i) →
      stepStraightChain symMap allocaMap b n sargs dbufs = some (b', sargs', dbufs') →
      DecBufsMatch bases dbufs m →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' =>
          DecBufsMatch bases dbufs' m' ∧
          out = .jump b' (sargs'.map (SymVal.eval bases)) rs)
        b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem
  | 0, b, b', sargs, sargs', dbufs, dbufs', m, _, hChain, hMatch => by
      cases hChain
      exact BufReachesAux.done _ _ _ _ ⟨hMatch, rfl⟩
  | n + 1, b, b', sargs, sargs', dbufs, dbufs', m, hBases, hChain, hMatch => by
      simp only [stepStraightChain, decBlkTree, MlKemV5SymEngine.get?_idxTreeOfList] at hChain
      cases hBlk : mlkemV5KyberDec_l1.blocks[b]? with
      | none => rw [hBlk] at hChain; simp at hChain
      | some blk =>
          rw [hBlk] at hChain; dsimp only at hChain
          cases hOpsFE : stepDecOpsFE symMap allocaMap blk.ops (DecChunkEnv.ofArgs sargs) dbufs with
          | none => rw [hOpsFE] at hChain; simp at hChain
          | some p =>
              rcases p with ⟨fe, dbufs1⟩
              rw [hOpsFE] at hChain; dsimp only at hChain
              have hEq := stepDecOpsFE_eq (symMap := symMap) (allocaMap := allocaMap) blk.ops
                (dbufs := dbufs) (DecChunkEnv.toList_ofArgs sargs)
              rw [hOpsFE] at hEq
              cases hOps : stepDecOpsFast symMap allocaMap blk.ops sargs.reverse dbufs with
              | none => rw [hOps] at hEq; exact False.elim hEq
              | some pS =>
                  rcases pS with ⟨e, dbufs1S⟩
                  rw [hOps] at hEq
                  rcases hEq with ⟨hE', rfl⟩
                  cases hT : blk.term with
                  | br nxt targs =>
                      rw [hT] at hChain; dsimp only at hChain
                      have hMap : targs.map (decEnvGetFE fe) = targs.map (decEnvGet e) :=
                        List.map_congr_left fun v _ => decEnvGetFE_eq hE' v
                      rw [hMap] at hChain
                      have hBases1 : ∀ i db, dbufs1[i]? = some db → db.base = bases i := by
                        intro i db hAt
                        have hM := stepDecOpsFast_preserves_meta hOps i
                        rw [hAt, Option.map_some] at hM
                        cases h0 : dbufs[i]? with
                        | none => rw [h0] at hM; simp at hM
                        | some db0 =>
                            rw [h0, Option.map_some] at hM
                            simp only [Option.some.injEq, Prod.mk.injEq] at hM
                            rw [hM.1]; exact hBases i db0 h0
                      refine bufReaches_br_of_stepDecOpsFast hBlk hT hBases hSym hAlloca hOps hMatch ?_
                      intro m1 hm1
                      exact bufReaches_of_stepStraightChain hSym hAlloca hBases1 hChain hm1
                  | _ => rw [hT] at hChain; simp at hChain

private theorem arm64WpPromotedBlock_of_stepStraightChain
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {n : Nat} {b b' : BlockId} {sargs sargs' : List SymVal} {dbufs dbufs' : List DecBuf}
    {m : BufMem} {F : SepProp}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hBases : ∀ i db, dbufs[i]? = some db → db.base = bases i)
    (hChain : stepStraightChain symMap allocaMap b n sargs dbufs = some (b', sargs', dbufs'))
    (hMatch : DecBufsMatch bases dbufs m)
    (hCont : ∀ m', DecBufsMatch bases dbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          b' (sargs'.map (SymVal.eval bases)) (initRegs (keptAllocaPlan 34800))) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        b (sargs.map (SymVal.eval bases)) (initRegs (keptAllocaPlan 34800)) :=
  arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid
    (bufReaches_keptAllocaPlan
      (bufReaches_of_stepStraightChain (tls := cfg.tlsBase) (rs := initRegs (keptAllocaPlan 34800))
        hSym hAlloca hBases hChain hMatch))
    (fun _ _ _ m' ⟨hm', hOut⟩ => by cases hOut; exact hCont m' hm')
    (fun _ _ _ ⟨_, hOut⟩ => nomatch hOut)

private theorem decBufLoad_w128_slice {bases : Nat → BitVec 64} {db : DecBuf} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hMatch : db.Matches bases (.init db.base db.dq bs))
    (hLoad : decBufLoad db .w128 off = some (.val (.v128 v))) :
    (bs.drop off).take 16 = leBytes128 v := by
  have hRead := decBufLoad_sound hMatch hLoad
  obtain ⟨bs', hEq, _, hLen, hBnd, _, _, _, _, _, _⟩ := hMatch
  cases hEq
  have hRange : off + 16 ≤ bs.length := by
    rw [hLen]
    rcases db with ⟨base, len, dq, wr, ib, cb, ir, cr, ca, di⟩
    simp only [decBufLoad] at hLoad
    split at hLoad
    · rename_i hb; exact Nat.ble_eq.mp hb
    · simp at hLoad
  rw [BufCell.read_init_at db.base db.dq bs off .w128 (by rw [hLen]; exact hBnd) hRange] at hRead
  simp only [Option.some.injEq, SymVal.eval] at hRead
  have hEnc := congrArg (Val.encodeLE .w128) hRead
  rw [Val.encodeLE_decodeLE .w128 (by simp only [List.length_take, List.length_drop, MemW.bytes]; omega),
    encodeLE_w128_eq_leBytes128] at hEnc
  exact hEnc

private def readPolyDecBuf (db : DecBuf) : List (Option SymVal) :=
  (List.range 32).map fun i => decBufLoad db .w128 (28496 + 16 * i)

private def vec32ToSymOpts (f : Fin 32 → BitVec 128) : List (Option SymVal) :=
  (List.range 32).map fun i => some (.val (.v128 (f ⟨i % 32, Nat.mod_lt _ (by decide)⟩)))

private theorem readPolyDecBuf_eq_slices {bases : Nat → BitVec 64} {db : DecBuf} {bs : List (BitVec 8)}
    {f : Fin 32 → BitVec 128}
    (hMatch : db.Matches bases (.init db.base db.dq bs))
    (hRead : readPolyDecBuf db = vec32ToSymOpts f) :
    ∀ i : Fin 32, (bs.drop (28496 + 16 * i.val)).take 16 = leBytes128 (f i) := by
  intro i
  have hAt := congrArg (fun l => l[i.val]?) hRead
  simp only [readPolyDecBuf, vec32ToSymOpts, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.some.injEq] at hAt
  have hMod : (⟨i.val % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = i := by
    apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  rw [hMod] at hAt
  exact decBufLoad_w128_slice hMatch hAt

private def isInvNttDirtyRange (d : Nat × Nat) : Bool :=
  (Nat.ble 2448 d.1 && Nat.ble (d.1 + d.2) 2560) ||
  (Nat.ble 28496 d.1 && Nat.ble (d.1 + d.2) 29008)

private theorem decBuf_clean_outside_invNtt {bases : Nat → BitVec 64} {db : DecBuf} {bs : List (BitVec 8)}
    (hMatch : db.Matches bases (.init db.base db.dq bs))
    (hDirty : db.dirty.all isInvNttDirtyRange = true) :
    ∀ idx < db.len, ¬(2448 ≤ idx ∧ idx < 2560) → ¬(28496 ≤ idx ∧ idx < 29008) →
      bs[idx]? = db.initBs[idx]? := by
  obtain ⟨bs', hEq, _, _, _, _, _, hClean, _, _, _⟩ := hMatch
  cases hEq
  intro idx hlt hOut1 hOut2
  apply hClean idx hlt
  simp only [isCleanRange, List.all_eq_true]
  intro d hd
  have hIn := List.all_eq_true.mp hDirty d hd
  rcases d with ⟨lo, dlen⟩
  simp only [isInvNttDirtyRange, disjointRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hIn ⊢
  omega

private theorem poly16ToBytes_eq_of_vec32_slices {bs : List (BitVec 8)} {p : Poly16}
    (hLen : bs.length = 512)
    (hSlices : ∀ i : Fin 32, (bs.drop (16 * i.val)).take 16 =
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p i)) :
    bs = poly16ToBytes p := by
  apply List.ext_getElem (by rw [hLen, poly16ToBytes_length])
  intro idx h1 h2
  let k : Fin 32 := ⟨idx / 16, by omega⟩
  have hSl := hSlices k
  have hP := poly16ToBytes_drop_take16 p k.isLt
  have hEq : (bs.drop (16 * k.val)).take 16 = ((poly16ToBytes p).drop (16 * k.val)).take 16 :=
    hSl.trans hP.symm
  have hAt := congrArg (fun l => l[idx % 16]?) hEq
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at hAt
  simp only [Option.some.injEq, List.getElem_take, List.getElem_drop] at hAt
  have hIdx : 16 * k.val + idx % 16 = idx := by dsimp only [k]; omega
  simpa [hIdx] using hAt

private def alloca0Map (slot : AllocaId) : Option SymVal :=
  if slot == 0 then some (.ptr 0 0) else none

private def invNttCut359Args (ctPtr fp : BitVec 64) (s3 : Decaps768InvNttPure.Vec32) : List SymVal :=
  let s4 := Decaps768InvNttPure.hwStage4 s3
  [ .ptr 0 28672,
    .val (.int .w64 ctPtr),
    .val (.int .w64 fp),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s3.v26 s3.v24)),
    .val (.v128 s4.v19),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s3.v27 s3.v25)),
    .val (.v128 s4.v20),
    .val (.v128 s4.v18),
    .val (.v128 s4.v22),
    .val (.v128 s4.v17),
    .val (.v128 s4.v21),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s3.v23 s3.v21)
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1577#16)) 1)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s3.v27 s3.v25)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s3.v27 s3.v25)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 27758#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 48842#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s4.v4 s4.v0)),
    .val (.v128 s4.v5),
    .val (.v128 s4.v1),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s3.v23 s3.v21)
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 61737#16))
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s3.v26 s3.v24)
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s3.v26 s3.v24)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s3.v27 s3.v25)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 622#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s3.v26 s3.v24)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 27758#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s4.v4 s4.v0)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)) ]

private def invNttCut359Poly (s3 : Decaps768InvNttPure.Vec32) (i : Fin 32) : BitVec 128 :=
  if i.val < 16 then (Decaps768InvNttPure.hwStage4 s3).get i else s3.get i

private def invNttCut359Spills (s3 : Decaps768InvNttPure.Vec32) : List (Nat × MemW × SymVal) :=
  [ (2464, .w128, .val (.v128 s3.v27)),
    (2480, .w128, .val (.v128 s3.v26)),
    (2496, .w128, .val (.v128 (Decaps768InvNttPure.hwStage4 s3).v16)),
    (2512, .w128, .val (.v128 s3.v31)),
    (2544, .w128, .val (.v128 s3.v14)) ]

private def invNttCut365Args (ctPtr fp : BitVec 64) (s5 : Decaps768InvNttPure.Vec32) : List SymVal :=
  let s6 := Decaps768InvNttPure.hwStage6 s5
  [ .ptr 0 32624,
    .ptr 0 28496,
    .val (.int .w64 512#64),
    .val (.int .w64 14745#64),
    .ptr 0 32624,
    .val (.int .w64 ctPtr),
    .val (.int .w64 fp),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 64019#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 787#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
          (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s5.v10 s5.v2)
          (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)) 11)),
    .val (.v128 s5.v4),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s5.v11 s5.v3)
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s5.v11 s5.v3)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s5.v10 s5.v2)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s5.v11 s5.v3)),
    .val (.v128 s6.v9),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s5.v10 s5.v2)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 64019#16))),
    .val (.v128 s5.v13),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s5.v10 s5.v2)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 787#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
    .val (.v128 s5.v14),
    .val (.v128 s5.v7),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s5.v11 s5.v3)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 787#16))),
    .val (.v128 s5.v5),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)) ]

private def invNttCut365Poly (s5 : Decaps768InvNttPure.Vec32) (i : Fin 32) : BitVec 128 :=
  if i.val = 0 ∨ i.val = 1 ∨ i.val = 8 then (Decaps768InvNttPure.hwStage6 s5).get i else s5.get i

private def invNttCut369Args (ctPtr fp : BitVec 64) (s6 : Decaps768InvNttPure.Vec32) : List SymVal :=
  let s7 := Decaps768InvNttPure.hwStage7 s6
  [ .ptr 0 32624,
    .ptr 0 28496,
    .val (.int .w64 512#64),
    .ptr 0 32624,
    .val (.int .w64 ctPtr),
    .val (.int .w64 fp),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 64778#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 31498#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s6.v18 s6.v2)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s6.v19 s6.v3)),
    .val (.v128 s7.v1),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s6.v18 s6.v2)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s6.v19 s6.v3)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s6.v16 s6.v0)
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 64778#16)) 1)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
          (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s6.v16 s6.v0)
          (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 31498#16))
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)) 1)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s6.v17 s6.v1)
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 64778#16)) 1)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s6.v19 s6.v3)
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
    .val (.v128 s6.v4),
    .val (.v128 s6.v5),
    .val (.v128 s6.v21),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h s6.v18 s6.v2)
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h s6.v17 s6.v1)
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 31498#16))
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16))),
    .val (.v128 s6.v20),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)) ]

private def invNttCut369Poly (s6 : Decaps768InvNttPure.Vec32) (i : Fin 32) : BitVec 128 :=
  if i.val = 0 then (Decaps768InvNttPure.hwStage7 s6).v0 else s6.get i

private def invNttCut373Args (ctPtr fp : BitVec 64) (s7 : Decaps768InvNttPure.Vec32) : List SymVal :=
  let s8 := Decaps768InvNttPure.hwStage8Barrett s7
  [ .ptr 0 32624,
    .ptr 0 28496,
    .val (.int .w64 512#64),
    .ptr 0 32624,
    .val (.int .w64 ctPtr),
    .val (.int .w64 fp),
    .val (.v128 s7.v10),
    .val (.v128 s7.v11),
    .val (.v128 s7.v3),
    .val (.v128 s8.v2),
    .val (.v128 s7.v4),
    .val (.v128 s7.v5),
    .val (.v128 s7.v8),
    .val (.v128 s7.v9),
    .val (.v128 s7.v6),
    .val (.v128 s7.v7),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h s7.v3
          (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)) 11)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h s7.v8
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h s7.v7
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h s7.v9
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h s7.v5
          (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)) 11)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h s7.v6
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
      (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16))),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h s7.v4
          (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)) 11)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
    .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)) ]

private def invNttCut373Poly (s7 : Decaps768InvNttPure.Vec32) (i : Fin 32) : BitVec 128 :=
  if i.val = 0 ∨ i.val = 1 then (Decaps768InvNttPure.hwStage8Barrett s7).get i else s7.get i

private def mkStackDecBuf (ab0 : BitVec 64) (stack : List (BitVec 8))
    (f : Fin 32 → BitVec 128) (spills : List (Nat × MemW × SymVal)) : DecBuf :=
  { base := ab0, len := 34800, initBs := stack,
    initReads := spills,
    chunkRanges := [(28496, 29008, fun k => f ⟨k % 32, Nat.mod_lt _ (by decide)⟩)] }

private theorem invNtt_chunk1_check (ab0 ctPtr fp : BitVec 64) (stack : List (BitVec 8))
    (s2 : Decaps768InvNttPure.Vec32) :
    let s3 := Decaps768InvNttPure.hwStage3 s2
    let db0 := [mkStackDecBuf ab0 stack s2.get []]
    (match stepStraightChain emptySymMap alloca0Map 351 8
        [.val (.int .w64 ctPtr), .val (.int .w64 fp)] db0 with
     | some (b', sargs', [db']) =>
         some (b', sargs', readPolyDecBuf db',
           decBufLoad db' .w128 2464, decBufLoad db' .w128 2480,
           decBufLoad db' .w128 2496, decBufLoad db' .w128 2512,
           decBufLoad db' .w128 2544,
           db'.dirty.all isInvNttDirtyRange)
     | _ => none) =
    some (359, invNttCut359Args ctPtr fp s3,
      vec32ToSymOpts (invNttCut359Poly s3),
      some (.val (.v128 s3.v27)), some (.val (.v128 s3.v26)),
      some (.val (.v128 (Decaps768InvNttPure.hwStage4 s3).v16)),
      some (.val (.v128 s3.v31)), some (.val (.v128 s3.v14)),
      true) := rfl

private theorem invNtt_chunk2_check (ab0 ctPtr fp : BitVec 64) (stack : List (BitVec 8))
    (s3 : Decaps768InvNttPure.Vec32) :
    let s5 := Decaps768InvNttPure.hwStage5 (Decaps768InvNttPure.hwStage4 s3)
    let db0 := [mkStackDecBuf ab0 stack (invNttCut359Poly s3) (invNttCut359Spills s3)]
    (match stepStraightChain emptySymMap alloca0Map 359 6
        (invNttCut359Args ctPtr fp s3) db0 with
     | some (b', sargs', [db']) =>
         some (b', sargs', readPolyDecBuf db',
           decBufLoad db' .w128 2448, decBufLoad db' .w128 2528,
           db'.dirty.all isInvNttDirtyRange)
     | _ => none) =
    some (365, invNttCut365Args ctPtr fp s5,
      vec32ToSymOpts (invNttCut365Poly s5),
      some (.val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
      some (.val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16))),
      true) := rfl

private theorem invNtt_chunk3_check (ab0 ctPtr fp : BitVec 64) (stack : List (BitVec 8))
    (s5 : Decaps768InvNttPure.Vec32) :
    let s6 := Decaps768InvNttPure.hwStage6 s5
    let db0 := [mkStackDecBuf ab0 stack (invNttCut365Poly s5) []]
    (match stepStraightChain emptySymMap alloca0Map 365 4
        (invNttCut365Args ctPtr fp s5) db0 with
     | some (b', sargs', [db']) =>
         some (b', sargs', readPolyDecBuf db', db'.dirty.all isInvNttDirtyRange,
           isCleanRange db'.dirty 2448 16, isCleanRange db'.dirty 2528 16)
     | _ => none) =
    some (369, invNttCut369Args ctPtr fp s6,
      vec32ToSymOpts (invNttCut369Poly s6), true, true, true) := rfl

private theorem invNtt_chunk4_check (ab0 ctPtr fp : BitVec 64) (stack : List (BitVec 8))
    (s6 : Decaps768InvNttPure.Vec32) :
    let s7 := Decaps768InvNttPure.hwStage7 s6
    let db0 := [mkStackDecBuf ab0 stack (invNttCut369Poly s6) []]
    (match stepStraightChain emptySymMap alloca0Map 369 4
        (invNttCut369Args ctPtr fp s6) db0 with
     | some (b', sargs', [db']) =>
         some (b', sargs', readPolyDecBuf db', db'.dirty.all isInvNttDirtyRange,
           isCleanRange db'.dirty 2448 16, isCleanRange db'.dirty 2528 16)
     | _ => none) =
    some (373, invNttCut373Args ctPtr fp s7,
      vec32ToSymOpts (invNttCut373Poly s7), true, true, true) := rfl

private theorem invNtt_chunk5_check (ab0 ctPtr fp : BitVec 64) (stack : List (BitVec 8))
    (s7 : Decaps768InvNttPure.Vec32) :
    let s8 := Decaps768InvNttPure.hwStage8Barrett s7
    let db0 := [mkStackDecBuf ab0 stack (invNttCut373Poly s7) []]
    (match stepStraightChain emptySymMap alloca0Map 373 2
        (invNttCut373Args ctPtr fp s7) db0 with
     | some (375, sargs375, db375) =>
       match stepDecOpsFast emptySymMap alloca0Map ((decBlk 375).ops.take 34) sargs375.reverse db375 with
       | some (ePre, [db']) =>
           some (ePre.length,
             [48, 47, 46, 45, 44, 43].map (decEnvGet ePre),
             readPolyDecBuf db',
             db'.dirty.all isInvNttDirtyRange,
             isCleanRange db'.dirty 2448 16, isCleanRange db'.dirty 2528 16)
       | _ => none
     | _ => none) =
    some (49,
      [.ptr 0 32624, .ptr 0 28496, .val (.int .w64 512#64),
       .ptr 0 32624, .val (.int .w64 ctPtr), .val (.int .w64 fp)],
      vec32ToSymOpts s8.get, true, true, true) := rfl

private theorem b375_ops_split :
    (decBlk 375).ops =
      (decBlk 375).ops.take 34 ++ [Op.call 2 1 [48, 47, 46]] ++ (decBlk 375).ops.drop 35 := rfl

private theorem b375_term_eq :
    (decBlk 375).term = Term.br 376 [10, 8, 6, 69, 68, 4, 16, 18, 23, 22, 2, 0] := rfl

private def b375PostCallEnv (ctPtr fp : BitVec 64) (u : Nat → SymVal) : List SymVal :=
  (List.range 44).map u ++ [.val (.int .w64 fp), .val (.int .w64 ctPtr), .ptr 0 32624] ++
  (List.range 3).map (fun k => u (47 + k))

private theorem b375_postCall_check (ab0 ctPtr fp : BitVec 64) (stack : List (BitVec 8))
    (u : Nat → SymVal) :
    let db0 : List DecBuf :=
      [{ base := ab0, len := 34800, writable := false, initBs := stack,
         initReads := [
           (2448, .w128, .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
           (2528, .w128, .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)))
         ] }]
    (match stepDecOpsFast emptySymMap alloca0Map ((decBlk 375).ops.drop 35)
        (b375PostCallEnv ctPtr fp u) db0 with
     | some (e, [b0]) =>
         some ([10, 8, 6, 69, 68, 4, 16, 18, 23, 22, 2, 0].map (decEnvGet e), b0.dirty)
     | _ => none) =
    some (
      [ .ptr 0 32640, .ptr 0 26464, .ptr 0 33152,
        .val (.int .w64 ctPtr), .val (.int .w64 fp), .val (.int .w64 16#64),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16)),
        .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16)),
        .val (.int .w64 1441#64), .val (.int .w64 55457#64) ],
      []) := rfl

private theorem mkStackDecBuf_matches {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {stack : List (BitVec 8)} {f : Fin 32 → BitVec 128} {spills : List (Nat × MemW × SymVal)}
    (hLen : stack.length = 34800)
    (hPoly : ∀ i : Fin 32, (stack.drop (28496 + 16 * i.val)).take 16 = leBytes128 (f i))
    (hSpills : ∀ o w sv, (o, w, sv) ∈ spills →
      o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
      (stack.drop o).take w.bytes = Val.encodeLE w (sv.eval bases)) :
    (mkStackDecBuf ab0 stack f spills).Matches bases (.init ab0 .full stack) := by
  refine ⟨stack, rfl, (fun _ => rfl), hLen, by dsimp only [mkStackDecBuf]; decide, hLen,
    (fun _ h => nomatch h), (fun _ _ _ => rfl), hSpills, ?_, (fun _ _ _ h => nomatch h)⟩
  intro lo hi fn hMem
  simp only [mkStackDecBuf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
  rcases hMem with ⟨rfl, rfl, rfl⟩
  refine ⟨by dsimp only [mkStackDecBuf]; decide, fun off hlo hhi hmod => ?_⟩
  let k : Nat := (off - 28496) / 16
  have hk : k < 32 := by omega
  have hOffEq : off = 28496 + 16 * k := by omega
  rw [hOffEq, encodeLE_w128_eq_leBytes128]
  have hFin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
    apply Fin.ext; exact Nat.mod_eq_of_lt hk
  simpa [hFin, k, mkStackDecBuf] using hPoly ⟨k, hk⟩

private theorem b375PostCallEnv_eq {ctPtr fp : BitVec 64} {ePre : List SymVal} {retSym : SymVal}
    (hLen : ePre.length = 49)
    (h43 : decEnvGet ePre 43 = .val (.int .w64 fp))
    (h44 : decEnvGet ePre 44 = .val (.int .w64 ctPtr))
    (h45 : decEnvGet ePre 45 = .ptr 0 32624) :
    retSym :: ePre = b375PostCallEnv ctPtr fp (decEnvGet (retSym :: ePre)) := by
  apply List.ext_getElem
  · simp [b375PostCallEnv, hLen]
  · intro i hi1 hi2
    have hI50 : i < 50 := by simp only [List.length_cons, hLen] at hi1; exact hi1
    have hD : decEnvGet (retSym :: ePre) i = (retSym :: ePre)[i]'hi1 := by
      simp [decEnvGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
    have hE : ∀ k (hk : k < 49), decEnvGet ePre k = (retSym :: ePre)[k + 1]'(by rw [List.length_cons, hLen]; exact Nat.add_lt_add_right hk 1) := by
      intro k hk
      simp [decEnvGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < ePre.length by rw [hLen]; exact hk)]
    by_cases h1 : i < 44
    · simp only [b375PostCallEnv, List.append_assoc,
        List.getElem_append_left (show i < ((List.range 44).map _).length by simp; omega),
        List.getElem_map, List.getElem_range]
      exact hD.symm
    · by_cases h2 : i < 47
      · have hCases : i = 44 ∨ i = 45 ∨ i = 46 := by omega
        rcases hCases with rfl | rfl | rfl
        · rw [← hE 43 (by decide), h43]; rfl
        · rw [← hE 44 (by decide), h44]; rfl
        · rw [← hE 45 (by decide), h45]; rfl
      · have hCases : i = 47 ∨ i = 48 ∨ i = 49 := by omega
        rcases hCases with rfl | rfl | rfl <;> exact hD.symm

private theorem step_b351_to_b376
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {p0 : Poly16} (hp0 : p0.size = 256) {ctPtr : BitVec 64} {dqCt : Dfrac} {stack0 : List (BitVec 8)} {F : SepProp}
    (hCalls : KyberDecReencVCallsOk envCtx dqCt)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 34800)
    (hP2 : (stack0.drop 28496).take 512 =
      poly16ToBytes (CryptoGames.MLKEM.neonInvNttStage16 4 63 false
        (CryptoGames.MLKEM.neonInvNttStage16 2 127 true p0).1).1)
    (hPost : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (stack1.drop 32624).take 512 = poly16ToBytes (CryptoGames.MLKEM.neonInvNttMontgomery16 p0) →
      (∀ idx < 34800, ¬(2448 ≤ idx ∧ idx < 2560) → ¬(28496 ≤ idx ∧ idx < 29008) →
        ¬(32624 ≤ idx ∧ idx < 33136) → stack1[idx]? = stack0[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          376 (b376IterVals (ab 0 + 32640#64) (ab 0 + 26464#64) (ab 0 + 33152#64)
            ctPtr (ab 0 + 34864#64) 16#64) (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        351 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)] (initRegs (keptAllocaPlan 34800)) := by
  let p1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true p0).1
  let p2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1
  let s2 := Decaps768InvNttPure.Vec32.ofFn (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p2)
  let s3 := Decaps768InvNttPure.hwStage3 s2
  let s4 := Decaps768InvNttPure.hwStage4 s3
  let s5 := Decaps768InvNttPure.hwStage5 s4
  let s6 := Decaps768InvNttPure.hwStage6 s5
  let s7 := Decaps768InvNttPure.hwStage7 s6
  let s8 := Decaps768InvNttPure.hwStage8Barrett s7
  let fp := ab 0 + 34864#64
  let bases : Nat → BitVec 64 := fun _ => ab 0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) :=
    fun _ _ h => nomatch h
  have hAlloca : ∀ slot sv, alloca0Map slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; unfold alloca0Map at h; split at h
    · rename_i hs; simp at hs; subst hs; cases h; rfl
    · simp at h
  have hBases1 : ∀ (db : DecBuf), db.base = ab 0 → ∀ i d, [db][i]? = some d → d.base = bases i := by
    intro db hB i d h; cases i <;> simp at h; subst h; exact hB
  -- Helper to run one straight-line chunk on stack
  have hS2Slices : ∀ i : Fin 32, (stack0.drop (28496 + 16 * i.val)).take 16 = leBytes128 (s2.get i) := by
    intro i
    have hP := poly16ToBytes_drop_take16 p2 i.isLt
    have hSl : (stack0.drop (28496 + 16 * i.val)).take 16 = ((stack0.drop 28496).take 512 |>.drop (16 * i.val)).take 16 := by
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    rw [hSl, hP2, hP]
    simp only [s2, Decaps768InvNttPure.Vec32.get_ofFn]
  -- Chunk 1: b351..b358 -> b359
  have hC1 := invNtt_chunk1_check (ab 0) ctPtr fp stack0 s2
  dsimp only at hC1
  cases hStep1 : stepStraightChain emptySymMap alloca0Map 351 8
      [.val (.int .w64 ctPtr), .val (.int .w64 fp)] [mkStackDecBuf (ab 0) stack0 s2.get []] with
  | none => rw [hStep1] at hC1; simp at hC1
  | some pC1 =>
    rcases pC1 with ⟨b1, sa1, db1L⟩
    rw [hStep1] at hC1
    cases db1L with
    | nil => simp at hC1
    | cons db1 db1R =>
    cases db1R with
    | cons _ _ => simp at hC1
    | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hC1
    obtain ⟨rfl, rfl, hPoly1, hSp1a, hSp1b, hSp1c, hSp1d, hSp1e, hDirty1⟩ := hC1
    refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0] ∗ F)
      (by rw [interpBufMem_single]; sep_perm)
      (arm64WpPromotedBlock_of_stepStraightChain hSym hAlloca (hBases1 _ rfl) hStep1
        (decBufsMatch_cons (mkStackDecBuf_matches hLen0 hS2Slices (fun _ _ _ h => nomatch h)) decBufsMatch_nil) ?_)
    intro m1 hm1
    obtain ⟨c1, r1, rfl, hM1, hm1'⟩ := decBufsMatch_cons_elim hm1
    have hNil1 := decBufsMatch_nil_elim hm1'; subst hNil1
    have hMeta1 : db1.base = ab 0 ∧ db1.len = 34800 ∧ db1.dq = .full ∧ db1.initBs = stack0 := by
      have h := stepStraightChain_preserves_meta hStep1 0; simp [mkStackDecBuf] at h; exact h
    have hM1' := hM1; obtain ⟨stack1, hCell1, _, hLen1', _⟩ := hM1'; subst hCell1
    have hLen1 : stack1.length = 34800 := hLen1'.trans hMeta1.2.1
    have hPoly1Sl := readPolyDecBuf_eq_slices hM1 hPoly1
    have hClean1 := decBuf_clean_outside_invNtt hM1 hDirty1
    have hS1Spills : ∀ o w sv, (o, w, sv) ∈ invNttCut359Spills s3 →
        o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
        (stack1.drop o).take w.bytes = Val.encodeLE w (sv.eval bases) := by
      intro o w sv hMem
      simp only [invNttCut359Spills, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using decBufLoad_w128_slice hM1 hSp1a⟩
      · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using decBufLoad_w128_slice hM1 hSp1b⟩
      · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using decBufLoad_w128_slice hM1 hSp1c⟩
      · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using decBufLoad_w128_slice hM1 hSp1d⟩
      · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using decBufLoad_w128_slice hM1 hSp1e⟩
    rw [hMeta1.1, hMeta1.2.2.1]
    -- Chunk 2: b359..b364 -> b365
    have hC2 := invNtt_chunk2_check (ab 0) ctPtr fp stack1 s3
    dsimp only at hC2
    cases hStep2 : stepStraightChain emptySymMap alloca0Map 359 6
        (invNttCut359Args ctPtr fp s3) [mkStackDecBuf (ab 0) stack1 (invNttCut359Poly s3) (invNttCut359Spills s3)] with
    | none => rw [hStep2] at hC2; simp at hC2
    | some pC2 =>
      rcases pC2 with ⟨b2, sa2, db2L⟩
      rw [hStep2] at hC2
      cases db2L with
      | nil => simp at hC2
      | cons db2 db2R =>
      cases db2R with
      | cons _ _ => simp at hC2
      | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hC2
      obtain ⟨rfl, rfl, hPoly2, hSp2448, hSp2528, hDirty2⟩ := hC2
      refine arm64WpPromotedBlock_of_stepStraightChain hSym hAlloca (hBases1 _ rfl) hStep2
        (decBufsMatch_cons (mkStackDecBuf_matches hLen1 hPoly1Sl hS1Spills) decBufsMatch_nil) ?_
      intro m2 hm2
      obtain ⟨c2, r2, rfl, hM2, hm2'⟩ := decBufsMatch_cons_elim hm2
      have hNil2 := decBufsMatch_nil_elim hm2'; subst hNil2
      have hMeta2 : db2.base = ab 0 ∧ db2.len = 34800 ∧ db2.dq = .full ∧ db2.initBs = stack1 := by
        have h := stepStraightChain_preserves_meta hStep2 0; simp [mkStackDecBuf] at h; exact h
      have hM2' := hM2; obtain ⟨stack2, hCell2, _, hLen2', _⟩ := hM2'; subst hCell2
      have hLen2 : stack2.length = 34800 := hLen2'.trans hMeta2.2.1
      have hPoly2Sl := readPolyDecBuf_eq_slices hM2 hPoly2
      have hClean2 := decBuf_clean_outside_invNtt hM2 hDirty2
      have h2448_2 : (stack2.drop 2448).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16) :=
        decBufLoad_w128_slice hM2 hSp2448
      have h2528_2 : (stack2.drop 2528).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) :=
        decBufLoad_w128_slice hM2 hSp2528
      rw [hMeta2.1, hMeta2.2.2.1]
      -- Chunk 3: b365..b368 -> b369
      have hC3 := invNtt_chunk3_check (ab 0) ctPtr fp stack2 s5
      dsimp only at hC3
      cases hStep3 : stepStraightChain emptySymMap alloca0Map 365 4
          (invNttCut365Args ctPtr fp s5) [mkStackDecBuf (ab 0) stack2 (invNttCut365Poly s5) []] with
      | none => rw [hStep3] at hC3; simp at hC3
      | some pC3 =>
        rcases pC3 with ⟨b3, sa3, db3L⟩
        rw [hStep3] at hC3
        cases db3L with
        | nil => simp at hC3
        | cons db3 db3R =>
        cases db3R with
        | cons _ _ => simp at hC3
        | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hC3
        obtain ⟨rfl, rfl, hPoly3, hDirty3, hCl2448_3, hCl2528_3⟩ := hC3
        refine arm64WpPromotedBlock_of_stepStraightChain hSym hAlloca (hBases1 _ rfl) hStep3
          (decBufsMatch_cons (mkStackDecBuf_matches hLen2 hPoly2Sl (fun _ _ _ h => nomatch h)) decBufsMatch_nil) ?_
        intro m3 hm3
        obtain ⟨c3, r3, rfl, hM3, hm3'⟩ := decBufsMatch_cons_elim hm3
        have hNil3 := decBufsMatch_nil_elim hm3'; subst hNil3
        have hMeta3 : db3.base = ab 0 ∧ db3.len = 34800 ∧ db3.dq = .full ∧ db3.initBs = stack2 := by
          have h := stepStraightChain_preserves_meta hStep3 0; simp [mkStackDecBuf] at h; exact h
        have hM3' := hM3; obtain ⟨stack3, hCell3, _, hLen3', _⟩ := hM3'; subst hCell3
        have hLen3 : stack3.length = 34800 := hLen3'.trans hMeta3.2.1
        have hPoly3Sl := readPolyDecBuf_eq_slices hM3 hPoly3
        have hClean3 := decBuf_clean_outside_invNtt hM3 hDirty3
        have h2448_3 : (stack3.drop 2448).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16) := by
          rw [decBuf_clean_slice hM3 (by rw [hMeta3.2.1]; decide) hCl2448_3, hMeta3.2.2.2]; exact h2448_2
        have h2528_3 : (stack3.drop 2528).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) := by
          rw [decBuf_clean_slice hM3 (by rw [hMeta3.2.1]; decide) hCl2528_3, hMeta3.2.2.2]; exact h2528_2
        rw [hMeta3.1, hMeta3.2.2.1]
        -- Chunk 4: b369..b372 -> b373
        have hC4 := invNtt_chunk4_check (ab 0) ctPtr fp stack3 s6
        dsimp only at hC4
        cases hStep4 : stepStraightChain emptySymMap alloca0Map 369 4
            (invNttCut369Args ctPtr fp s6) [mkStackDecBuf (ab 0) stack3 (invNttCut369Poly s6) []] with
        | none => rw [hStep4] at hC4; simp at hC4
        | some pC4 =>
          rcases pC4 with ⟨b4, sa4, db4L⟩
          rw [hStep4] at hC4
          cases db4L with
          | nil => simp at hC4
          | cons db4 db4R =>
          cases db4R with
          | cons _ _ => simp at hC4
          | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hC4
          obtain ⟨rfl, rfl, hPoly4, hDirty4, hCl2448_4, hCl2528_4⟩ := hC4
          refine arm64WpPromotedBlock_of_stepStraightChain hSym hAlloca (hBases1 _ rfl) hStep4
            (decBufsMatch_cons (mkStackDecBuf_matches hLen3 hPoly3Sl (fun _ _ _ h => nomatch h)) decBufsMatch_nil) ?_
          intro m4 hm4
          obtain ⟨c4, r4, rfl, hM4, hm4'⟩ := decBufsMatch_cons_elim hm4
          have hNil4 := decBufsMatch_nil_elim hm4'; subst hNil4
          have hMeta4 : db4.base = ab 0 ∧ db4.len = 34800 ∧ db4.dq = .full ∧ db4.initBs = stack3 := by
            have h := stepStraightChain_preserves_meta hStep4 0; simp [mkStackDecBuf] at h; exact h
          have hM4' := hM4; obtain ⟨stack4, hCell4, _, hLen4', _⟩ := hM4'; subst hCell4
          have hLen4 : stack4.length = 34800 := hLen4'.trans hMeta4.2.1
          have hPoly4Sl := readPolyDecBuf_eq_slices hM4 hPoly4
          have hClean4 := decBuf_clean_outside_invNtt hM4 hDirty4
          have h2448_4 : (stack4.drop 2448).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16) := by
            rw [decBuf_clean_slice hM4 (by rw [hMeta4.2.1]; decide) hCl2448_4, hMeta4.2.2.2]; exact h2448_3
          have h2528_4 : (stack4.drop 2528).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) := by
            rw [decBuf_clean_slice hM4 (by rw [hMeta4.2.1]; decide) hCl2528_4, hMeta4.2.2.2]; exact h2528_3
          rw [hMeta4.1, hMeta4.2.2.1]
          -- Chunk 5: b373..b374 -> b375, then b375.take 34, memcpy, b375.drop 35 -> b376
          have hC5 := invNtt_chunk5_check (ab 0) ctPtr fp stack4 s7
          dsimp only at hC5
          cases hStep5a : stepStraightChain emptySymMap alloca0Map 373 2
              (invNttCut373Args ctPtr fp s7) [mkStackDecBuf (ab 0) stack4 (invNttCut373Poly s7) []] with
          | none => rw [hStep5a] at hC5; simp at hC5
          | some pC5a =>
            rcases pC5a with ⟨b5a, sa375, db375L⟩
            rw [hStep5a] at hC5
            have hB5aEq : b5a = 375 := by
              by_cases hb : b5a = 375
              · exact hb
              · simp [hb] at hC5
            subst hB5aEq
            simp only at hC5
            cases hStep5b : stepDecOpsFast emptySymMap alloca0Map ((decBlk 375).ops.take 34)
                sa375.reverse db375L with
            | none => rw [hStep5b] at hC5; simp at hC5
            | some pC5b =>
              rcases pC5b with ⟨ePre, db5L⟩
              rw [hStep5b] at hC5
              cases db5L with
              | nil => simp at hC5
              | cons db5 db5R =>
              cases db5R with
              | cons _ _ => simp at hC5
              | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hC5
              obtain ⟨hEPreLen, hEPre6, hPoly5, hDirty5, hCl2448_5, hCl2528_5⟩ := hC5
              refine arm64WpPromotedBlock_of_stepStraightChain hSym hAlloca (hBases1 _ rfl) hStep5a
                (decBufsMatch_cons (mkStackDecBuf_matches hLen4 hPoly4Sl (fun _ _ _ h => nomatch h)) decBufsMatch_nil) ?_
              intro m5a hm5a
              -- Now at b375! Split b375.ops into take 34 ++ [call 2 1] ++ drop 35
              refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberDecV5_reencV_keptPlan_valid)
              rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 375 (decBlk_lookup (b := 375) (by decide))]
              have hOps375 : (promoteBlock (keptAllocaPlan 34800) 375 (decBlk 375)).ops =
                  ((decBlk 375).ops.take 34).map .orig ++
                  (.orig (Op.call 2 1 [48, 47, 46]) :: ((decBlk 375).ops.drop 35).map .orig) := by
                conv_lhs => rw [promoteBlock_ops_empty _ 375 _ rfl rfl, b375_ops_split]
                simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
              have hTerm375 : (promoteBlock (keptAllocaPlan 34800) 375 (decBlk 375)).term =
                  (decBlk 375).term := rfl
              rw [hOps375, ← List.map_reverse]
              have hBases5a : ∀ i db, db375L[i]? = some db → db.base = bases i := by
                intro i db hAt
                have hM := stepStraightChain_preserves_meta hStep5a i
                rw [hAt, Option.map_some] at hM
                cases i <;> simp [mkStackDecBuf] at hM
                exact hM.1
              refine arm64WpFuncM_of_stepDecOpsFast hBases5a hSym hAlloca hStep5b hm5a ?_
              intro m5b hm5b
              obtain ⟨c5, r5, rfl, hM5, hm5'⟩ := decBufsMatch_cons_elim hm5b
              have hNil5 := decBufsMatch_nil_elim hm5'; subst hNil5
              have hMeta5 : db5.base = ab 0 ∧ db5.len = 34800 ∧ db5.dq = .full ∧ db5.initBs = stack4 := by
                have h1 := stepStraightChain_preserves_meta hStep5a 0
                have h2 := stepDecOpsFast_preserves_meta hStep5b 0
                simp only [List.getElem?_cons_zero] at h1 h2
                cases hd375 : db375L[0]? with
                | none => rw [hd375] at h1; simp [mkStackDecBuf] at h1
                | some d375 =>
                    rw [hd375] at h1 h2
                    simp only [mkStackDecBuf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1 h2
                    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
              have hM5' := hM5; obtain ⟨stack5, hCell5, _, hLen5', _⟩ := hM5'; subst hCell5
              have hLen5 : stack5.length = 34800 := hLen5'.trans hMeta5.2.1
              have hPoly5Sl := readPolyDecBuf_eq_slices hM5 hPoly5
              have hClean5 := decBuf_clean_outside_invNtt hM5 hDirty5
              -- Prove (stack5.drop 28496).take 512 = poly16ToBytes (neonInvNttMontgomery16 p0)
              have hInvVecs : s8.get = HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
                  (CryptoGames.MLKEM.neonInvNttMontgomery16 p0) := by
                have hFull := Decaps768InvNttPure.hwInvNttFull_polyVec128 hp0
                  (v1 := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p1)
                  (v2 := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p2)
                  (fun c hc => Decaps768InvNttPure.polyVec128_invNttStage2 hp0 hc)
                  (fun c hc => Decaps768InvNttPure.polyVec128_invNttStage4
                    (Decaps768InvNttPure.neonInvNttStage16_size hp0 (by omega) (by decide)) hc)
                exact hFull
              have hInvBytes : (stack5.drop 28496).take 512 =
                  poly16ToBytes (CryptoGames.MLKEM.neonInvNttMontgomery16 p0) := by
                apply poly16ToBytes_eq_of_vec32_slices (by simp [hLen5])
                intro i
                rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
                rw [hPoly5Sl i, hInvVecs]
              have h2448_5 : (stack5.drop 2448).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16) := by
                rw [decBuf_clean_slice hM5 (by rw [hMeta5.2.1]; decide) hCl2448_5, hMeta5.2.2.2]; exact h2448_4
              have h2528_5 : (stack5.drop 2528).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) := by
                rw [decBuf_clean_slice hM5 (by rw [hMeta5.2.1]; decide) hCl2528_5, hMeta5.2.2.2]; exact h2528_4
              rw [hMeta5.1, hMeta5.2.2.1]
              -- Step op[34]: memcpy(ab 0 + 32624, ab 0 + 28496, 512)
              rw [evalPromotedOps_call_cons]
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEPre6
              obtain ⟨hE48, hE47, hE46, hE45, hE44, hE43⟩ := hEPre6
              have hCallArgs : envGetList (ePre.map (SymVal.eval bases)) [48, 47, 46] =
                  [.int .w64 (ab 0 + 32624#64), .int .w64 (ab 0 + 28496#64), .int .w64 512#64] := by
                simp only [envGetList, List.map_cons, List.map_nil, ← decEnvGet_eval,
                  hE48, hE47, hE46, SymVal.eval, bases]
              rw [hCallArgs]
              let invBs := poly16ToBytes (CryptoGames.MLKEM.neonInvNttMontgomery16 p0)
              have hInvBsLen : invBs.length = 512 := poly16ToBytes_length _
              obtain ⟨R5, hSp5, hMg5⟩ := ptsTo_update_disjoint1 (ab 0) stack5 invBs 28496 512 32624
                (by omega) (by omega) (by omega)
              have hAb32624 : (ab 0 + 32624#64).toNat + (512#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
                have h1 : (ab 0 + 32624#64).toNat = (ab 0).toNat + 32624 := by
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                simp only [BitVec.toNat_ofNat]; omega
              have hAb28496 : (ab 0 + 28496#64).toNat + (512#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
                have h1 : (ab 0 + 28496#64).toNat = (ab 0).toNat + 28496 := by
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                simp only [BitVec.toNat_ofNat]; omega
              refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full ((stack5.drop 32624).take 512) invBs)
                (hCalls.memcpy_ok _ _) (F := R5 ∗ F) ?_ ?_
              · rw [interpBufMem_single]
                simp only [memcpyFullV4Spec, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
                rw [hSp5, hInvBytes, hInvBsLen]
                refine sep_pure_intro_l ⟨by simp [List.length_take, List.length_drop, hLen5],
                  by decide, hAb32624, hAb28496⟩ ?_
                sep_perm
              · intro rets
                simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, Val.as64]
                refine sep_pure_elim_2 fun hRets => ?_
                subst hRets
                let stack6 := updateSlice stack5 32624 invBs
                have hLen6 : stack6.length = 34800 := by
                  dsimp only [stack6]; rw [updateSlice_length (by omega), hLen5]
                have hInv6 : (stack6.drop 32624).take 512 = invBs :=
                  updateSlice_slice_eq hInvBsLen (by omega)
                have h2448_6 : (stack6.drop 2448).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16) := by
                  rw [updateSlice_slice_disjoint (by omega) (by omega)]; exact h2448_5
                have h2528_6 : (stack6.drop 2528).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16) := by
                  rw [updateSlice_slice_disjoint (by omega) (by omega)]; exact h2528_5
                have hStack6Pts : (R5 ∗ F) ∗
                    (ptsTo (ab 0 + 32624#64) .full invBs ∗ ptsTo (ab 0 + 28496#64) .full invBs) ⊢
                    interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack6] ∗ F := by
                  rw [interpBufMem_single]
                  rw [hInvBytes] at hMg5
                  have hM : ptsTo (ab 0) .full stack6 =
                      ptsTo (ab 0 + 28496#64) .full invBs ∗ ptsTo (ab 0 + 32624#64) .full invBs ∗ R5 := hMg5.symm
                  rw [hM]; sep_perm
                refine Entails.trans hStack6Pts ?_
                let retSym : SymVal := .val (.int .w64 (ab 0 + 32624#64))
                have hPostEnv : retSym :: ePre = b375PostCallEnv ctPtr fp (decEnvGet (retSym :: ePre)) :=
                  b375PostCallEnv_eq hEPreLen hE43 hE44 hE45
                have hPostEnvMap : [Val.int W.w64 (ab 0 + 32624#64)].reverse ++ ePre.map (SymVal.eval bases) =
                    (b375PostCallEnv ctPtr fp (decEnvGet (retSym :: ePre))).map (SymVal.eval bases) := by
                  rw [← hPostEnv]; rfl
                rw [hPostEnvMap]
                have hPC := b375_postCall_check (ab 0) ctPtr fp stack6 (decEnvGet (retSym :: ePre))
                dsimp only at hPC
                let db6In : List DecBuf :=
                  [{ base := ab 0, len := 34800, writable := false, initBs := stack6,
                     initReads := [
                       (2448, .w128, .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
                       (2528, .w128, .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)))
                     ] }]
                cases hStep6 : stepDecOpsFast emptySymMap alloca0Map ((decBlk 375).ops.drop 35)
                    (b375PostCallEnv ctPtr fp (decEnvGet (retSym :: ePre))) db6In with
                | none => rw [hStep6] at hPC; simp at hPC
                | some p6 =>
                  rcases p6 with ⟨e6, db6L⟩
                  rw [hStep6] at hPC
                  cases db6L with
                  | nil => simp at hPC
                  | cons b6 db6R =>
                  cases db6R with
                  | cons _ _ => simp at hPC
                  | nil =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hPC
                  obtain ⟨hBr376, hDirty6⟩ := hPC
                  have hIR6 : ∀ o w sv, (o, w, sv) ∈
                      [(2448, .w128, .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))),
                       (2528, .w128, .val (.v128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)))] →
                      o + w.bytes ≤ 34800 ∧ symValHasMemW w sv = true ∧
                      (stack6.drop o).take w.bytes = Val.encodeLE w (sv.eval bases) := by
                    intro o w sv hMem
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
                    rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                    · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using h2448_6⟩
                    · exact ⟨by decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using h2528_6⟩
                  have hM6In : DecBufsMatch bases db6In [.init (ab 0) .full stack6] := by
                    refine decBufsMatch_cons ?_ decBufsMatch_nil
                    exact ⟨stack6, rfl, (fun h => nomatch h), hLen6, by dsimp only [db6In]; decide, hLen6,
                      (fun _ h => nomatch h), (fun _ _ _ => rfl), hIR6,
                      (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
                  refine arm64WpFuncM_of_stepDecOpsFast (hBases := hBases1 _ rfl) hSym hAlloca hStep6 hM6In ?_
                  intro m6 hm6
                  obtain ⟨c6, r6, rfl, hM6, hm6'⟩ := decBufsMatch_cons_elim hm6
                  have hNil6 := decBufsMatch_nil_elim hm6'; subst hNil6
                  have hMeta6 : b6.base = ab 0 ∧ b6.len = 34800 ∧ b6.dq = .full ∧ b6.initBs = stack6 := by
                    have h := stepDecOpsFast_preserves_meta hStep6 0; simp [db6In] at h; exact h
                  have hM6' := hM6; obtain ⟨stack6', hCell6, _⟩ := hM6'; subst hCell6
                  have hEq6 : stack6' = stack6 :=
                    decBuf_eq_init_of_dirty_nil rfl rfl hMeta6.2.2.2 hM6 hDirty6
                  rw [hMeta6.1, hMeta6.2.2.1, hEq6, interpBufMem_single]
                  simp only [evalPromotedOps, b375_term_eq, evalPromotedTerm, arm64WpFuncM_ret]
                  have hBrArgs : envGetList (e6.map (SymVal.eval bases))
                      [10, 8, 6, 69, 68, 4, 16, 18, 23, 22, 2, 0] =
                      b376IterVals (ab 0 + 32640#64) (ab 0 + 26464#64) (ab 0 + 33152#64)
                        ctPtr (ab 0 + 34864#64) 16#64 := by
                    rw [envGetList_map_dec, hBr376]; rfl
                  rw [hBrArgs]
                  refine Entails.trans (by sep_perm) (hPost stack6 hLen6 hInv6 ?_)
                  intro idx hlt hOut1 hOut2 hOut3
                  have h65 : stack6[idx]? = stack5[idx]? :=
                    updateSlice_getElem?_outside (by omega) (by omega)
                  have h54 : stack5[idx]? = stack4[idx]? := by
                    rw [← hMeta5.2.2.2]; exact hClean5 idx (by rw [hMeta5.2.1]; exact hlt) hOut1 hOut2
                  have h43 : stack4[idx]? = stack3[idx]? := by
                    rw [← hMeta4.2.2.2]; exact hClean4 idx (by rw [hMeta4.2.1]; exact hlt) hOut1 hOut2
                  have h32 : stack3[idx]? = stack2[idx]? := by
                    rw [← hMeta3.2.2.2]; exact hClean3 idx (by rw [hMeta3.2.1]; exact hlt) hOut1 hOut2
                  have h21 : stack2[idx]? = stack1[idx]? := by
                    rw [← hMeta2.2.2.2]; exact hClean2 idx (by rw [hMeta2.2.1]; exact hlt) hOut1 hOut2
                  have h10 : stack1[idx]? = stack0[idx]? := by
                    rw [← hMeta1.2.2.2]; exact hClean1 idx (by rw [hMeta1.2.1]; exact hlt) hOut1 hOut2
                  exact h65.trans (h54.trans (h43.trans (h32.trans (h21.trans h10))))

/-! ## Section 7: Phase 8B — Rank-4 NTT Dot Product (`b339..b346 → b347`) -/

private def dotAccSpills (acc : Fin 32 → BitVec 128) : List (Nat × MemW × SymVal) :=
  [ (2352, .w128, .val (.v128 (acc 12))),
    (2368, .w128, .val (.v128 (acc 11))),
    (2384, .w128, .val (.v128 (acc 10))),
    (2400, .w128, .val (.v128 (acc 9))),
    (2416, .w128, .val (.v128 (acc 8))),
    (2432, .w128, .val (.v128 (acc 7))),
    (2448, .w128, .val (.v128 (acc 6))),
    (2464, .w128, .val (.v128 (acc 5))),
    (2480, .w128, .val (.v128 (acc 4))),
    (2496, .w128, .val (.v128 (acc 3))),
    (2512, .w128, .val (.v128 (acc 2))),
    (2528, .w128, .val (.v128 (acc 1))),
    (2544, .w128, .val (.v128 (acc 0))) ]

private def dotB339SymArgs (k zBase tPtr rPtr ctPtr fp prodPtr : BitVec 64)
    (acc : Fin 32 → BitVec 128) : List SymVal :=
  [ .val (.int .w64 k), .val (.int .w64 zBase), .val (.int .w64 62209#64),
    .val (.int .w64 tPtr), .val (.int .w64 rPtr), .val (.int .w64 ctPtr), .val (.int .w64 fp),
    .val (.v128 0#128), .val (.v128 (acc 31)), .val (.v128 (acc 23)),
    .val (.int .w64 3329#64),
    .val (.v128 (acc 25)), .val (.v128 (acc 26)), .val (.v128 (acc 27)),
    .val (.v128 (acc 13)), .val (.v128 (acc 14)), .val (.v128 (acc 15)),
    .val (.v128 (acc 16)), .val (.v128 (acc 17)),
    .val (.v128 (acc 20)), .val (.v128 (acc 24)),
    .val (.v128 (acc 18)), .val (.v128 (acc 19)),
    .val (.v128 (acc 21)), .val (.v128 (acc 22)),
    .val (.int .w64 prodPtr),
    .val (.v128 (acc 28)), .val (.v128 (acc 29)), .val (.v128 (acc 30)) ]

private def dotB339Vals (k zBase tPtr rPtr ctPtr fp prodPtr : BitVec 64)
    (acc : Fin 32 → BitVec 128) : List Val :=
  (dotB339SymArgs k zBase tPtr rPtr ctPtr fp prodPtr acc).map (SymVal.eval (fun _ => 0#64))

private def dotB340SymArgs (k1 zBase tPtr rPtr ctPtr fp prodPtr off : BitVec 64)
    (zPtrSym : SymVal) (acc : Fin 32 → BitVec 128) : List SymVal :=
  [ .val (.int .w64 k1), .val (.int .w64 zBase), .val (.int .w64 62209#64),
    .val (.int .w64 tPtr), .val (.int .w64 rPtr), .val (.int .w64 ctPtr), .val (.int .w64 fp),
    .val (.v128 0#128), .val (.v128 (acc 31)), .val (.v128 (acc 23)),
    .val (.int .w64 3329#64),
    .val (.v128 (acc 25)), .val (.v128 (acc 26)), .val (.v128 (acc 27)),
    .val (.v128 (acc 13)), .val (.v128 (acc 14)), .val (.v128 (acc 15)),
    .val (.v128 (acc 16)), .val (.v128 (acc 17)),
    .val (.v128 (acc 20)), .val (.v128 (acc 24)),
    .val (.v128 (acc 18)), .val (.v128 (acc 19)),
    .val (.v128 (acc 21)), .val (.v128 (acc 22)),
    .val (.int .w64 prodPtr),
    .val (.int .w64 off), zPtrSym,
    .val (.v128 (acc 28)), .val (.v128 (acc 29)), .val (.v128 (acc 30)) ]

private def dotB340Vals (k1 zBase tPtr rPtr ctPtr fp prodPtr off zPtr : BitVec 64)
    (acc : Fin 32 → BitVec 128) : List Val :=
  (dotB340SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr off (.val (.int .w64 zPtr)) acc).map
    (SymVal.eval (fun _ => 0#64))

private def dotB344SymArgs (k1 zBase tPtr rPtr ctPtr fp prodPtr off : BitVec 64)
    (zPtrSym : SymVal) (acc : Fin 32 → BitVec 128) (z0 z1 z2 z3 : BitVec 16) : List SymVal :=
  dotB340SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr off zPtrSym acc ++
  [ .val (.int .w64 (z0.zeroExtend 64)),
    .val (.int .w64 (z2.zeroExtend 64)),
    .val (.int .w64 (z3.zeroExtend 64)),
    .val (.int .w64 (z1.zeroExtend 64)) ]

private def b344MulVecs (lhs0 lhs1 rhs0 rhs1 : BitVec 128)
    (z0 z1 z2 z3 : BitVec 16) : BitVec 128 × BitVec 128 :=
  let v17 := HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 ((62209#64 : BitVec 64).truncate 16)
  let v18 := HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 ((3329#64 : BitVec 64).truncate 16)
  let z0_64 := z0.zeroExtend 64
  let z1_64 := z1.zeroExtend 64
  let z2_64 := z2.zeroExtend 64
  let z3_64 := z3.zeroExtend 64
  let v20 := Ntt768SimdBase.simdIns16
    (Ntt768SimdBase.simdIns16
      (Ntt768SimdBase.simdIns16 ((z0_64.truncate 32).zeroExtend 128) 1 (z2_64.truncate 16))
      2 (((0#32 - z0_64.truncate 32).zeroExtend 64).truncate 16))
    3 (((0#32 - z2_64.truncate 32).zeroExtend 64).truncate 16)
  let v21 := Ntt768SimdBase.simdIns16
    (Ntt768SimdBase.simdIns16
      (Ntt768SimdBase.simdIns16 ((z1_64.truncate 32).zeroExtend 128) 1 (z3_64.truncate 16))
      2 (((0#32 - z1_64.truncate 32).zeroExtend 64).truncate 16))
    3 (((0#32 - z3_64.truncate 32).zeroExtend 64).truncate 16)
  let v6 := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h lhs0 lhs1
  let v2 := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h lhs0 lhs1
  let v7 := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h rhs0 rhs1
  let v4 := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h rhs0 rhs1
  let v16a := HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h v6 v7
  let v19a := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h v6 v7
  let v3a := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmull4s false v4 v6
  let v6a := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmull4s true v4 v6
  let v16b := HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h v16a v17
  let v19b := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h v19a 1
  let v3b := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmlal4s false v3a v7 v2
  let v6b := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmlal4s true v6a v7 v2
  let v16c := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h v19b
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h v16b v18) 1)
  let v5a := HookDischarge.CryptoMlKem.Poly.SimdOps.simdExt16b v16c v16c 8
  let v16d := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmlal4s false
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmull4s false v16c v20) v4 v2
  let v5b := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmlal4s true
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmull4s false v5a v21) v4 v2
  let oddLo := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h v3b v6b
  let oddHi := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h v3b v6b
  let evLo := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h v16d v5b
  let evHi := HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h v16d v5b
  let oddRed := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h oddHi
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h oddLo v17) v18) 1)
  let evRed := HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h evHi
    (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h evLo v17) v18) 1)
  Encaps2NttMulPure.unshufflePair evRed oddRed

private theorem b344MulVecs_eq_nttMulChunkVecs (lhs0 lhs1 rhs0 rhs1 : BitVec 128)
    (z0 z1 z2 z3 : BitVec 16) :
    b344MulVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 =
      Encaps2NttMulPure.nttMulChunkVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 := by
  have hz32 : ∀ z : BitVec 16, ((z.zeroExtend 64).truncate 32).zeroExtend 128 = (z.zeroExtend 32).zeroExtend 128 := by
    intro z; bv_solve
  have hz16 : ∀ z : BitVec 16, (z.zeroExtend 64).truncate 16 = z := by
    intro z; bv_solve
  have hzn : ∀ z : BitVec 16, ((0#32 - (z.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16 = -z := by
    intro z; bv_solve
  dsimp only [b344MulVecs, Encaps2NttMulPure.nttMulChunkVecs]
  rw [hz32 z0, hz32 z1, hz16 z2, hz16 z3, hzn z0, hzn z1, hzn z2, hzn z3]
  rfl

private theorem encodeLE_w16_word16OfBytesLE {bs : List (BitVec 8)} {off : Nat}
    (hLen : off + 2 ≤ bs.length) :
    Val.encodeLE .w16 (.int .w16 (word16OfBytesLE bs off)) = (bs.drop off).take 2 := by
  have h1 : off < bs.length := by omega
  have h2 : off + 1 < bs.length := by omega
  have hSlice : (bs.drop off).take 2 = [bs[off], bs[off + 1]] := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      simp only [List.length_cons, List.length_nil] at hi2
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl <;> simp [List.getElem_take, List.getElem_drop]
  rw [hSlice]
  have hW : word16OfBytesLE bs off =
      (bs[off + 1].zeroExtend 16 <<< 8) ||| bs[off].zeroExtend 16 := by
    simp only [word16OfBytesLE, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
    bv_solve
  rw [hW]
  simp only [Val.encodeLE, Val.asInt, AsmCore.leBytes16, List.cons.injEq, and_true]
  constructor <;> bv_solve

private theorem zeta_ne_0x8000_cond_false {z : BitVec 16} (hz : z ≠ 0x8000#16) :
    (((z.zeroExtend 64).truncate 32 - 32768#32) == 0#32) = false := by
  by_contra h
  have ht : ((z.zeroExtend 64).truncate 32 - 32768#32) = 0#32 := by
    simpa [beq_iff_eq] using h
  apply hz
  bv_solve

private def isDot339DirtyRange (r : Nat × Nat) : Bool :=
  Nat.ble 30576 r.1 && Nat.ble (r.1 + r.2) 31088

private def isDot345DirtyRange (r : Nat × Nat) : Bool :=
  (Nat.ble 2352 r.1 && Nat.ble (r.1 + r.2) 2560) ||
  (Nat.ble 28496 r.1 && Nat.ble (r.1 + r.2) 29008)

private theorem b339_sym_check (ab0 k zBase tPtr rPtr ctPtr fp prodPtr : BitVec 64)
    (acc : Fin 32 → BitVec 128) (stack : List (BitVec 8)) :
    let db0 : List DecBuf := [{ base := ab0, len := 34800, initBs := stack }]
    let sargs := dotB339SymArgs k zBase tPtr rPtr ctPtr fp prodPtr acc
    (match stepDecOpsFast emptySymMap alloca0Map (decBlk 339).ops sargs.reverse db0 with
     | some (e, [b0]) =>
         some ([34, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50,
                49, 48, 47, 46, 45, 44, 43, 42, 36, 32, 41, 40, 39].map (decEnvGet e),
               b0.dirty.all isDot339DirtyRange)
     | _ => none) =
    some (dotB340SymArgs (k + 1#64) zBase tPtr rPtr ctPtr fp prodPtr 0#64 (.val (.int .w64 zBase)) acc, true) := rfl

private theorem b339_term_eq :
    (decBlk 339).term = Term.br 340 [34, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53,
      52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 36, 32, 41, 40, 39] := rfl

private theorem step_b339_to_b340
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {k zBase tPtr rPtr ctPtr fp prodPtr : BitVec 64} {acc : Fin 32 → BitVec 128}
    {stack0 : List (BitVec 8)} {F : SepProp}
    (hLen0 : stack0.length = 34800)
    (hPost : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (∀ idx < 34800, ¬(30576 ≤ idx ∧ idx < 31088) → stack1[idx]? = stack0[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          340 (dotB340Vals (k + 1#64) zBase tPtr rPtr ctPtr fp prodPtr 0#64 zBase acc)
          (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        339 (dotB339Vals k zBase tPtr rPtr ctPtr fp prodPtr acc)
        (initRegs (keptAllocaPlan 34800)) := by
  let bases : Nat → BitVec 64 := fun _ => ab 0
  let db0 : List DecBuf := [{ base := ab 0, len := 34800, initBs := stack0 }]
  let sargs := dotB339SymArgs k zBase tPtr rPtr ctPtr fp prodPtr acc
  have hCheck := b339_sym_check (ab 0) k zBase tPtr rPtr ctPtr fp prodPtr acc stack0
  dsimp only at hCheck
  cases hStep : stepDecOpsFast emptySymMap alloca0Map (decBlk 339).ops sargs.reverse db0 with
  | none => rw [hStep] at hCheck; simp at hCheck
  | some p =>
    rcases p with ⟨e, dbRes⟩
    rw [hStep] at hCheck
    cases dbRes with
    | nil => simp at hCheck
    | cons b0 dbR =>
    cases dbR with
    | cons _ _ => simp at hCheck
    | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
    obtain ⟨hBr, hDirty⟩ := hCheck
    have hBases0 : ∀ i db, db0[i]? = some db → db.base = bases i := by
      intro i db h; cases i <;> simp [db0] at h; subst h; rfl
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) :=
      fun _ _ h => nomatch h
    have hAlloca : ∀ slot sv, alloca0Map slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; simp only [alloca0Map] at h; split at h
      · rename_i hs; have hs0 : slot = 0 := by simpa using hs
        subst hs0; cases h; simp [SymVal.eval, bases]
      · simp at h
    have hM0 : DecBufsMatch bases db0 [.init (ab 0) .full stack0] := by
      refine decBufsMatch_cons ?_ decBufsMatch_nil
      exact ⟨stack0, rfl, (fun _ => rfl), hLen0, by dsimp only [db0]; decide, hLen0,
        (fun _ h => nomatch h), (fun _ _ _ => rfl),
        (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    have hEvalIn : sargs.map (SymVal.eval bases) = dotB339Vals k zBase tPtr rPtr ctPtr fp prodPtr acc := by
      rfl
    have hBuf : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          DecBufsMatch bases [b0] m' ∧
          out = .jump 340 (dotB340Vals (k + 1#64) zBase tPtr rPtr ctPtr fp prodPtr 0#64 zBase acc)
            (initRegs (keptAllocaPlan 34800)))
        339 (dotB339Vals k zBase tPtr rPtr ctPtr fp prodPtr acc)
        (initRegs (keptAllocaPlan 34800)) [.init (ab 0) .full stack0] arm64BufRawSem := by
      rw [← hEvalIn]
      refine bufReaches_br_of_stepDecOpsFast (decBlk_getElem? 339 (by omega)) b339_term_eq
        hBases0 hSym hAlloca hStep hM0 ?_
      intro m1 hm1
      rw [hBr]
      refine BufReachesAux.done _ _ _ _ ⟨hm1, rfl⟩
    refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0] ∗ F)
      (by rw [interpBufMem_single]; sep_perm)
      (arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid (bufReaches_keptAllocaPlan hBuf)
        (fun _ _ _ m1 ⟨hm1, hOut⟩ => by
          cases hOut
          obtain ⟨c1, r1, rfl, hM1, hm1'⟩ := decBufsMatch_cons_elim hm1
          have hNil := decBufsMatch_nil_elim hm1'; subst hNil
          have hMeta : b0.base = ab 0 ∧ b0.len = 34800 ∧ b0.dq = .full ∧ b0.initBs = stack0 := by
            have h := stepDecOpsFast_preserves_meta hStep 0; simp [db0] at h; exact h
          have hM1' := hM1; obtain ⟨stack1, hCell1, _, hLen1', _, _, _, hClean, _⟩ := hM1'; subst hCell1
          have hLen1 : stack1.length = 34800 := hLen1'.trans hMeta.2.1
          rw [hMeta.1, hMeta.2.2.1, interpBufMem_single]
          refine Entails.trans (by sep_perm) (hPost stack1 hLen1 ?_)
          intro idx hlt hOut30576
          rw [← hMeta.2.2.2]
          apply hClean idx (by rw [hMeta.2.1]; exact hlt)
          simp only [isCleanRange, List.all_eq_true]
          intro ⟨lo, dlen⟩ hMem
          have hR := (List.all_eq_true.mp hDirty) (lo, dlen) hMem
          simp only [isDot339DirtyRange, Bool.and_eq_true, Nat.ble_eq] at hR
          simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega)
        (fun _ _ _ ⟨_, hOut⟩ => nomatch hOut))

private theorem b340_sym_check (k1 zBase tPtr rPtr ctPtr fp prodPtr off : BitVec 64)
    (tSliceBase rSliceBase prodSliceBase zSliceBase : BitVec 64) (dqT dqR dqZ : Dfrac)
    (tBs rBs prodBs zBs : List (BitVec 8))
    (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16)
    (acc : Fin 32 → BitVec 128) :
    let db0 : List DecBuf :=
      [{ base := tSliceBase, len := 32, dq := dqT, writable := false, initBs := tBs,
         initReads := [(0, .w128, .val (.v128 lhs0)), (16, .w128, .val (.v128 lhs1))] },
       { base := rSliceBase, len := 32, dq := dqR, writable := false, initBs := rBs,
         initReads := [(0, .w128, .val (.v128 rhs0)), (16, .w128, .val (.v128 rhs1))] },
       { base := prodSliceBase, len := 32, initBs := prodBs },
       { base := zSliceBase, len := 8, dq := dqZ, writable := false, initBs := zBs,
         initReads := [(0, .w16, .val (.int .w16 z0)), (2, .w16, .val (.int .w16 z1)),
                       (4, .w16, .val (.int .w16 z2)), (6, .w16, .val (.int .w16 z3))] }]
    let s340 := dotB340SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr off (.ptr 3 6) acc
    (match stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 340).ops s340.reverse db0 with
     | some (e0, db1) =>
       let s341 := [42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25,
         24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (decEnvGet e0)
       match stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 341).ops s341.reverse db1 with
       | some (e1, db2) =>
         let s342 := [43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26,
           25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (decEnvGet e1)
         match stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 342).ops s342.reverse db2 with
         | some (e2, db3) =>
           let s343 := [44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27,
             26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (decEnvGet e2)
           match stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 343).ops s343.reverse db3 with
           | some (e3, db4) =>
             let s344 := [45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28,
               27, 26, 25, 24, 23, 22, 21, 20, 19, 10, 17, 16, 15, 14, 13, 8, 12].map (decEnvGet e3)
             some (decEnvGet e0 2, decEnvGet e1 2, decEnvGet e2 2, decEnvGet e3 2, s344, db4)
           | none => none
         | none => none
       | none => none
     | none => none) =
    some (
      .val (.bool (((z0.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
      .val (.bool (((z2.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
      .val (.bool (((z1.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
      .val (.bool (((z3.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
      dotB344SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr off (.ptr 3 14) acc z0 z1 z2 z3,
      db0) := rfl

private theorem b344_ops_split :
    (decBlk 344).ops =
      (decBlk 344).ops.take 2 ++ ((decBlk 344).ops.drop 2 |>.take 44) ++
      [Op.pure (.bin .add .w64) [55, 54]] ++ (decBlk 344).ops.drop 47 := rfl

private theorem b344_ops_01 :
    (decBlk 344).ops.take 2 =
      [Op.pure (.bin .add .w64) [31, 8], Op.pure (.bin .add .w64) [31, 9]] := rfl

private theorem b340_term_eq :
    (decBlk 340).term = Term.condBr 2 382 [] 341
      [42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25,
       24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8] := rfl

private theorem b341_term_eq :
    (decBlk 341).term = Term.condBr 2 383 [] 342
      [43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26,
       25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8] := rfl

private theorem b342_term_eq :
    (decBlk 342).term = Term.condBr 2 384 [] 343
      [44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27,
       26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8] := rfl

private theorem b343_term_eq :
    (decBlk 343).term = Term.condBr 2 385 [] 344
      [45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28,
       27, 26, 25, 24, 23, 22, 21, 20, 19, 10, 17, 16, 15, 14, 13, 8, 12] := rfl

private theorem b344_term_eq :
    (decBlk 344).term = Term.condBr 0
      340 [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
           107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 40, 96, 95, 94, 93]
      345 [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
           107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 95, 94, 93] := rfl

private theorem b344_sym_check (k1 zBase tPtr rPtr ctPtr fp prodPtr off : BitVec 64)
    (tSliceBase rSliceBase prodSliceBase zSliceBase : BitVec 64) (dqT dqR dqZ : Dfrac)
    (tBs rBs prodBs zBs : List (BitVec 8))
    (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16)
    (acc : Fin 32 → BitVec 128) :
    let db0 : List DecBuf :=
      [{ base := tSliceBase, len := 32, dq := dqT, writable := false, initBs := tBs,
         initReads := [(0, .w128, .val (.v128 lhs0)), (16, .w128, .val (.v128 lhs1))] },
       { base := rSliceBase, len := 32, dq := dqR, writable := false, initBs := rBs,
         initReads := [(0, .w128, .val (.v128 rhs0)), (16, .w128, .val (.v128 rhs1))] },
       { base := prodSliceBase, len := 32, initBs := prodBs },
       { base := zSliceBase, len := 8, dq := dqZ, writable := false, initBs := zBs,
         initReads := [(0, .w16, .val (.int .w16 z0)), (2, .w16, .val (.int .w16 z1)),
                       (4, .w16, .val (.int .w16 z2)), (6, .w16, .val (.int .w16 z3))] }]
    let s344 := dotB344SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr off (.ptr 3 14) acc z0 z1 z2 z3
    let pair := b344MulVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3
    (match stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 344).ops.drop 2 |>.take 44)
        (.ptr 1 0 :: .ptr 0 0 :: s344.reverse) db0 with
     | some (e1, db1) =>
       match stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 344).ops.drop 47)
           (.ptr 2 0 :: e1) db1 with
       | some (e2, [bT, bR, bP, bZ]) =>
           some (decEnvGet e1 55, decEnvGet e1 54,
             decEnvGet e2 0,
             [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
              107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 40, 96, 95, 94, 93].map (decEnvGet e2),
             [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108,
              107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 95, 94, 93].map (decEnvGet e2),
             lookupCache bP.cache 0 .w128,
             lookupCache bP.cache 16 .w128,
             bT.dirty, bR.dirty, bZ.dirty)
       | _ => none
     | none => none) =
    some (
      .val (.int .w64 prodPtr), .val (.int .w64 off),
      .val (.bool (!((off + 32#64) - 512#64 == 0#64))),
      dotB340SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr (off + 32#64) (.ptr 3 14) acc,
      dotB339SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr acc,
      some (.val (.v128 pair.1)),
      some (.val (.v128 pair.2)),
      [], [], []) := rfl

private theorem b340_to_b344_one_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64} {rs : RegEnv}
    {k1 zBase tPtr rPtr ctPtr fp prodPtr : BitVec 64}
    {tSliceBase rSliceBase prodSliceBase zSliceBase : BitVec 64}
    {dqT dqR dqZ : Dfrac} {tPoly rPoly : Poly16} {acc : Fin 32 → BitVec 128}
    {c : Nat} (hc : c < 16)
    (hTSlice : tPtr + BitVec.ofNat 64 (32 * c) = tSliceBase)
    (hRSlice : rPtr + BitVec.ofNat 64 (32 * c) = rSliceBase)
    (hPSlice : prodPtr + BitVec.ofNat 64 (32 * c) = prodSliceBase)
    {tBs rBs prodBs zBs : List (BitVec 8)}
    (hTLen : tBs.length = 32) (hRLen : rBs.length = 32) (hPLen : prodBs.length = 32)
    (hZBs : zBs = (Ntt1024Rodata.zetaAtom.bytes.drop (128 + 8 * c)).take 8)
    (hT0 : tBs.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 tPoly ⟨2 * c, by omega⟩))
    (hT1 : (tBs.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 tPoly ⟨2 * c + 1, by omega⟩))
    (hR0 : rBs.take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 rPoly ⟨2 * c, by omega⟩))
    (hR1 : (rBs.drop 16).take 16 = leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 rPoly ⟨2 * c + 1, by omega⟩)) :
    let prodPoly := CryptoGames.MLKEM.neonPolyNttMul16 tPoly rPoly
    let prodBs' := leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly ⟨2 * c, by omega⟩) ++
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly ⟨2 * c + 1, by omega⟩)
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        m' = [.init tSliceBase dqT tBs, .init rSliceBase dqR rBs,
              .init prodSliceBase .full prodBs', .init zSliceBase dqZ zBs] ∧
        (if c + 1 < 16 then
          out = .jump 340 (dotB340Vals k1 zBase tPtr rPtr ctPtr fp prodPtr
            (BitVec.ofNat 64 (32 * (c + 1))) (zSliceBase + 14#64) acc) rs
        else
          out = .jump 345 (dotB339Vals k1 zBase tPtr rPtr ctPtr fp prodPtr acc) rs))
      340 (dotB340Vals k1 zBase tPtr rPtr ctPtr fp prodPtr
        (BitVec.ofNat 64 (32 * c)) (zSliceBase + 6#64) acc)
      rs [.init tSliceBase dqT tBs, .init rSliceBase dqR rBs,
          .init prodSliceBase .full prodBs, .init zSliceBase dqZ zBs] arm64BufRawSem := by
  intro prodPoly prodBs'
  let off : BitVec 64 := BitVec.ofNat 64 (32 * c)
  let bases : Nat → BitVec 64 := fun i =>
    match i with | 0 => tSliceBase | 1 => rSliceBase | 2 => prodSliceBase | _ => zSliceBase
  let lhs0 := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 tPoly ⟨2 * c, by omega⟩
  let lhs1 := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 tPoly ⟨2 * c + 1, by omega⟩
  let rhs0 := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 rPoly ⟨2 * c, by omega⟩
  let rhs1 := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 rPoly ⟨2 * c + 1, by omega⟩
  let z0 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c)
  let z1 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 1)
  let z2 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 2)
  let z3 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + 3)
  have hZLen : zBs.length = 8 := by rw [hZBs, List.length_take, List.length_drop, Ntt1024Rodata.zetaAtom_bytes_len]; omega
  have hZWord : ∀ j (hj : j < 4), (zBs.drop (2 * j)).take 2 =
      Val.encodeLE .w16 (.int .w16 (HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + j))) := by
    intro j hj
    have hW := encodeLE_w16_word16OfBytesLE (bs := zBs) (off := 2 * j) (by omega)
    have hSub : (zBs.drop (2 * j)).take 2 =
        (Ntt1024Rodata.zetaAtom.bytes.drop (2 * (64 + 4 * c + j))).take 2 := by
      rw [hZBs, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
      congr 2; omega
    have hEqW : word16OfBytesLE zBs (2 * j) = HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt (64 + 4 * c + j) := by
      rw [← Ntt1024Rodata.zetaAtom_word16 (show 64 + 4 * c + j < 128 by omega)]
      have h0 : zBs.getD (2 * j) 0#8 = Ntt1024Rodata.zetaAtom.bytes.getD (2 * (64 + 4 * c + j)) 0#8 := by
        have := congrArg (fun l => l.getD 0 0#8) hSub
        simpa [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] using this
      have h1 : zBs.getD (2 * j + 1) 0#8 = Ntt1024Rodata.zetaAtom.bytes.getD (2 * (64 + 4 * c + j) + 1) 0#8 := by
        have := congrArg (fun l => l.getD 1 0#8) hSub
        simpa [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] using this
      simp only [word16OfBytesLE, h0, h1]
    rw [← hEqW]; exact hW.symm
  have hz0_ne : z0 ≠ 0x8000#16 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt_ne_0x8000 (by omega)
  have hz1_ne : z1 ≠ 0x8000#16 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt_ne_0x8000 (by omega)
  have hz2_ne : z2 ≠ 0x8000#16 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt_ne_0x8000 (by omega)
  have hz3_ne : z3 ≠ 0x8000#16 := HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt_ne_0x8000 (by omega)
  let db0 : List DecBuf :=
    [{ base := tSliceBase, len := 32, dq := dqT, writable := false, initBs := tBs,
       initReads := [(0, .w128, .val (.v128 lhs0)), (16, .w128, .val (.v128 lhs1))] },
     { base := rSliceBase, len := 32, dq := dqR, writable := false, initBs := rBs,
       initReads := [(0, .w128, .val (.v128 rhs0)), (16, .w128, .val (.v128 rhs1))] },
     { base := prodSliceBase, len := 32, initBs := prodBs },
     { base := zSliceBase, len := 8, dq := dqZ, writable := false, initBs := zBs,
       initReads := [(0, .w16, .val (.int .w16 z0)), (2, .w16, .val (.int .w16 z1)),
                     (4, .w16, .val (.int .w16 z2)), (6, .w16, .val (.int .w16 z3))] }]
  let s340 := dotB340SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr off (.ptr 3 6) acc
  have hBases0 : ∀ i db, db0[i]? = some db → db.base = bases i := by
    intro i db h; rcases i with _ | _ | _ | _ | i <;> simp [db0] at h <;> (subst h; rfl)
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) :=
    fun _ _ h => nomatch h
  have hAlloca : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
    fun _ _ h => nomatch h
  have hMatch0 : DecBufsMatch bases db0
      [.init tSliceBase dqT tBs, .init rSliceBase dqR rBs,
       .init prodSliceBase .full prodBs, .init zSliceBase dqZ zBs] := by
    refine decBufsMatch_cons ?_ (decBufsMatch_cons ?_ (decBufsMatch_cons ?_ (decBufsMatch_cons ?_ decBufsMatch_nil)))
    · refine ⟨tBs, rfl, (fun h => nomatch h), hTLen, by dsimp only; decide, hTLen,
        (fun _ h => nomatch h), (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      intro o w sv hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hT0⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hT1⟩
    · refine ⟨rBs, rfl, (fun h => nomatch h), hRLen, by dsimp only; decide, hRLen,
        (fun _ h => nomatch h), (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      intro o w sv hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hR0⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hR1⟩
    · exact ⟨prodBs, rfl, (fun _ => rfl), hPLen, by dsimp only; decide, hPLen,
        (fun _ h => nomatch h), (fun _ _ _ => rfl),
        (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    · refine ⟨zBs, rfl, (fun h => nomatch h), hZLen, by dsimp only; decide, hZLen,
        (fun _ h => nomatch h), (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      intro o w sv hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, z0] using hZWord 0 (by decide)⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, z1] using hZWord 1 (by decide)⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, z2] using hZWord 2 (by decide)⟩
      · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, z3] using hZWord 3 (by decide)⟩
  have hC40 := b340_sym_check k1 zBase tPtr rPtr ctPtr fp prodPtr off
    tSliceBase rSliceBase prodSliceBase zSliceBase dqT dqR dqZ tBs rBs prodBs zBs
    lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 acc
  dsimp only at hC40
  cases hSt0 : stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 340).ops s340.reverse db0 with
  | none => rw [hSt0] at hC40; simp at hC40
  | some p0 =>
    rcases p0 with ⟨e0, db1⟩; rw [hSt0] at hC40; dsimp only at hC40
    let s341 := [42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25,
      24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (decEnvGet e0)
    cases hSt1 : stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 341).ops s341.reverse db1 with
    | none => rw [hSt1] at hC40; simp at hC40
    | some p1 =>
      rcases p1 with ⟨e1, db2⟩; rw [hSt1] at hC40; dsimp only at hC40
      let s342 := [43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26,
        25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (decEnvGet e1)
      cases hSt2 : stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 342).ops s342.reverse db2 with
      | none => rw [hSt2] at hC40; simp at hC40
      | some p2 =>
        rcases p2 with ⟨e2, db3⟩; rw [hSt2] at hC40; dsimp only at hC40
        let s343 := [44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27,
          26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (decEnvGet e2)
        cases hSt3 : stepDecOpsFast emptySymMap emptyAllocaMap (decBlk 343).ops s343.reverse db3 with
        | none => rw [hSt3] at hC40; simp at hC40
        | some p3 =>
          rcases p3 with ⟨e3, db4⟩; rw [hSt3] at hC40; dsimp only at hC40
          simp only [Option.some.injEq, Prod.mk.injEq] at hC40
          obtain ⟨hCond0, hCond1, hCond2, hCond3, hS344, hDb4⟩ := hC40
          subst hDb4
          have hBases1 : ∀ i db, db1[i]? = some db → db.base = bases i := by
            intro i db h; have hm := stepDecOpsFast_preserves_meta hSt0 i; rw [h, Option.map_some] at hm
            cases h0 : db0[i]? with
            | none => rw [h0] at hm; simp at hm
            | some d0 => rw [h0, Option.map_some] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
                         rw [hm.1]; exact hBases0 i d0 h0
          have hBases2 : ∀ i db, db2[i]? = some db → db.base = bases i := by
            intro i db h; have hm := stepDecOpsFast_preserves_meta hSt1 i; rw [h, Option.map_some] at hm
            cases h0 : db1[i]? with
            | none => rw [h0] at hm; simp at hm
            | some d0 => rw [h0, Option.map_some] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
                         rw [hm.1]; exact hBases1 i d0 h0
          have hBases3 : ∀ i db, db3[i]? = some db → db.base = bases i := by
            intro i db h; have hm := stepDecOpsFast_preserves_meta hSt2 i; rw [h, Option.map_some] at hm
            cases h0 : db2[i]? with
            | none => rw [h0] at hm; simp at hm
            | some d0 => rw [h0, Option.map_some] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
                         rw [hm.1]; exact hBases2 i d0 h0
          have hS340Eval : s340.map (SymVal.eval bases) =
              dotB340Vals k1 zBase tPtr rPtr ctPtr fp prodPtr off (zSliceBase + 6#64) acc := rfl
          rw [← hS340Eval]
          refine bufReaches_condBr_of_stepDecOpsFast (decBlk_getElem? 340 (by omega)) b340_term_eq
            hBases0 hSym hAlloca hSt0
            (by rw [hCond0]; simp only [SymVal.eval, zeta_ne_0x8000_cond_false hz0_ne]; rfl) hMatch0 ?_
          intro m1 hm1
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine bufReaches_condBr_of_stepDecOpsFast (decBlk_getElem? 341 (by omega)) b341_term_eq
            hBases1 hSym hAlloca hSt1
            (by rw [hCond1]; simp only [SymVal.eval, zeta_ne_0x8000_cond_false hz2_ne]; rfl) hm1 ?_
          intro m2 hm2
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine bufReaches_condBr_of_stepDecOpsFast (decBlk_getElem? 342 (by omega)) b342_term_eq
            hBases2 hSym hAlloca hSt2
            (by rw [hCond2]; simp only [SymVal.eval, zeta_ne_0x8000_cond_false hz1_ne]; rfl) hm2 ?_
          intro m3 hm3
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine bufReaches_condBr_of_stepDecOpsFast (decBlk_getElem? 343 (by omega)) b343_term_eq
            hBases3 hSym hAlloca hSt3
            (by rw [hCond3]; simp only [SymVal.eval, zeta_ne_0x8000_cond_false hz3_ne]; rfl) hm3 ?_
          intro m4 hm4
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hS344]
          -- Now at b344!
          let s344 := dotB344SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr off (.ptr 3 14) acc z0 z1 z2 z3
          have hC44 := b344_sym_check k1 zBase tPtr rPtr ctPtr fp prodPtr off
            tSliceBase rSliceBase prodSliceBase zSliceBase dqT dqR dqZ tBs rBs prodBs zBs
            lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 acc
          dsimp only at hC44
          cases hP1 : stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 344).ops.drop 2 |>.take 44)
              (.ptr 1 0 :: .ptr 0 0 :: s344.reverse) db0 with
          | none => rw [hP1] at hC44; simp at hC44
          | some p44a =>
            rcases p44a with ⟨e44a, db44a⟩; rw [hP1] at hC44; dsimp only at hC44
            cases hP2 : stepDecOpsFast emptySymMap emptyAllocaMap ((decBlk 344).ops.drop 47)
                (.ptr 2 0 :: e44a) db44a with
            | none => rw [hP2] at hC44; simp at hC44
            | some p44b =>
              rcases p44b with ⟨e44b, db44b⟩; rw [hP2] at hC44
              cases db44b with
              | nil => simp at hC44
              | cons bT dbR1 =>
              cases dbR1 with
              | nil => simp at hC44
              | cons bR dbR2 =>
              cases dbR2 with
              | nil => simp at hC44
              | cons bP dbR3 =>
              cases dbR3 with
              | nil => simp at hC44
              | cons bZ dbR4 =>
              cases dbR4 with
              | cons _ _ => simp at hC44
              | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hC44
              obtain ⟨hE55, hE54, hCond44, hTArgs44, hEArgs44, hCP0, hCP16, hDT, hDR, hDZ⟩ := hC44
              have hPOps : (promoteBlock Mem2RegPlan.empty 344 (decBlk 344)).ops =
                  ((decBlk 344).ops.take 2).map .orig ++
                  (((decBlk 344).ops.drop 2 |>.take 44).map .orig ++
                   (.orig (Op.pure (.bin .add .w64) [55, 54]) ::
                    ((decBlk 344).ops.drop 47).map .orig)) := by
                rw [promoteBlock_ops_empty Mem2RegPlan.empty 344 (decBlk 344) rfl rfl]
                conv_lhs => rw [b344_ops_split]
                simp [List.map_append, List.append_assoc]
              refine BufReaches.step_blk_eq (decBlk_getElem? 344 (by omega)) hPOps ?_
              rw [b344_ops_01]
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
              rw [← List.map_reverse]
              refine bufFuncMReaches_pure_to_sym (sv := .ptr 0 0) ?_ ?_
              · rw [envGetList_map_dec]
                simp only [List.map_cons, List.map_nil, evalCorePureOp, SymVal.eval, bases]
                exact congrArg (Val.int .w64) hTSlice
              refine bufFuncMReaches_pure_to_sym (sv := .ptr 1 0) ?_ ?_
              · rw [envGetList_map_dec]
                simp only [List.map_cons, List.map_nil, evalCorePureOp, SymVal.eval, bases]
                exact congrArg (Val.int .w64) hRSlice
              refine bufFuncMReaches_of_stepDecOpsFast hBases0 hSym hAlloca hP1 hm4 ?_
              intro m44a hm44a
              have hBases44a : ∀ i db, db44a[i]? = some db → db.base = bases i := by
                intro i db h; have hm := stepDecOpsFast_preserves_meta hP1 i; rw [h, Option.map_some] at hm
                cases h0 : db0[i]? with
                | none => rw [h0] at hm; simp at hm
                | some d0 => rw [h0, Option.map_some] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
                             rw [hm.1]; exact hBases0 i d0 h0
              refine bufFuncMReaches_pure_to_sym (sv := .ptr 2 0) ?_ ?_
              · rw [envGetList_map_dec]
                simp only [List.map_cons, List.map_nil, hE55, hE54, evalCorePureOp, SymVal.eval, bases]
                exact congrArg (Val.int .w64) hPSlice
              rw [← List.append_nil (((decBlk 344).ops.drop 47).map PromotedOp.orig)]
              refine bufFuncMReaches_of_stepDecOpsFast hBases44a hSym hAlloca hP2 hm44a ?_
              intro m44b hm44b
              simp only [evalPromotedOps, b344_term_eq, evalPromotedTerm]
              obtain ⟨cT, r1, rfl, hMT, hm1'⟩ := decBufsMatch_cons_elim hm44b
              obtain ⟨cR, r2, rfl, hMR, hm2'⟩ := decBufsMatch_cons_elim hm1'
              obtain ⟨cP, r3, rfl, hMP, hm3'⟩ := decBufsMatch_cons_elim hm2'
              obtain ⟨cZ, r4, rfl, hMZ, hm4'⟩ := decBufsMatch_cons_elim hm3'
              have hNil := decBufsMatch_nil_elim hm4'; subst hNil
              have hMetaAll : ∀ (i : Nat), ([bT, bR, bP, bZ][i]?).map (fun (d : DecBuf) => (d.base, d.len, d.dq, d.initBs)) =
                  (db0[i]?).map (fun (d : DecBuf) => (d.base, d.len, d.dq, d.initBs)) := by
                intro i
                have h1 := stepDecOpsFast_preserves_meta hP1 i
                have h2 := stepDecOpsFast_preserves_meta hP2 i
                exact h2.trans h1
              have hMetaT : bT.base = tSliceBase ∧ bT.len = 32 ∧ bT.dq = dqT ∧ bT.initBs = tBs := by
                have h := hMetaAll 0; simp [db0] at h; exact h
              have hMetaR : bR.base = rSliceBase ∧ bR.len = 32 ∧ bR.dq = dqR ∧ bR.initBs = rBs := by
                have h := hMetaAll 1; simp [db0] at h; exact h
              have hMetaP : bP.base = prodSliceBase ∧ bP.len = 32 ∧ bP.dq = .full ∧ bP.initBs = prodBs := by
                have h := hMetaAll 2; simp [db0] at h; exact h
              have hMetaZ : bZ.base = zSliceBase ∧ bZ.len = 8 ∧ bZ.dq = dqZ ∧ bZ.initBs = zBs := by
                have h := hMetaAll 3; simp [db0] at h; exact h
              have hMT' := hMT; obtain ⟨tBs', hCT, _⟩ := hMT'; subst hCT
              have hMR' := hMR; obtain ⟨rBs', hCR, _⟩ := hMR'; subst hCR
              have hMP' := hMP; obtain ⟨pBs', hCP, _, hPLen', _⟩ := hMP'; subst hCP
              have hMZ' := hMZ; obtain ⟨zBs', hCZ, _⟩ := hMZ'; subst hCZ
              have hTEq : tBs' = tBs := decBuf_eq_init_of_dirty_nil rfl rfl hMetaT.2.2.2 hMT hDT
              have hREq : rBs' = rBs := decBuf_eq_init_of_dirty_nil rfl rfl hMetaR.2.2.2 hMR hDR
              have hZEq : zBs' = zBs := decBuf_eq_init_of_dirty_nil rfl rfl hMetaZ.2.2.2 hMZ hDZ
              have hPairEq : b344MulVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 =
                  (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly ⟨2 * c, by omega⟩,
                   HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly ⟨2 * c + 1, by omega⟩) := by
                rw [b344MulVecs_eq_nttMulChunkVecs]
                exact Encaps2NttMulPure.nttMulChunkVecs_eq_polyVec128 tPoly rPoly c hc
              have hP0Sl : pBs'.take 16 = leBytes128 (b344MulVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3).1 := by
                have hLd : decBufLoad bP .w128 0 = some (.val (.v128 (b344MulVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3).1)) := by
                  rcases bP with ⟨b, l, dq, wr, ib, cb, ir, cr, ca, di⟩
                  simp only [decBufLoad] at ⊢
                  have hBle : Nat.ble (0 + MemW.w128.bytes) l = true := by
                    dsimp only at hMetaP; rw [hMetaP.2.1]; decide
                  simp only [hBle, ↓reduceIte]; rw [hCP0]
                simpa [List.drop_zero] using decBufLoad_w128_slice hMP hLd
              have hP1Sl : (pBs'.drop 16).take 16 = leBytes128 (b344MulVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3).2 := by
                have hLd : decBufLoad bP .w128 16 = some (.val (.v128 (b344MulVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3).2)) := by
                  rcases bP with ⟨b, l, dq, wr, ib, cb, ir, cr, ca, di⟩
                  simp only [decBufLoad] at ⊢
                  have hBle : Nat.ble (16 + MemW.w128.bytes) l = true := by
                    dsimp only at hMetaP; rw [hMetaP.2.1]; decide
                  simp only [hBle, ↓reduceIte]; rw [hCP16]
                exact decBufLoad_w128_slice hMP hLd
              have hPEq : pBs' = prodBs' := by
                have hPL32 : pBs'.length = 32 := hPLen'.trans hMetaP.2.1
                rw [← List.take_append_drop 16 pBs',
                  show pBs'.drop 16 = (pBs'.drop 16).take 16 from (List.take_of_length_le (by simp [hPL32])).symm,
                  hP0Sl, hP1Sl, hPairEq]
              have hAddOff : off + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
                dsimp only [off]
                rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
                  show 32 * c + 32 = 32 * (c + 1) by omega]
              have hCondEv : envGet (e44b.map (SymVal.eval bases)) 0 =
                  .bool (decide (c + 1 < 16)) := by
                have h0 : envGet (e44b.map (SymVal.eval bases)) 0 = (decEnvGet e44b 0).eval bases :=
                  (decEnvGet_eval bases e44b 0).symm
                rw [h0, hCond44, hAddOff]
                simp only [SymVal.eval]
                congr 1
                by_cases hlt : c + 1 < 16
                · have hne : BitVec.ofNat 64 (32 * (c + 1)) - 512#64 ≠ 0#64 := by
                    intro heq
                    have hEq2 : BitVec.ofNat 64 (32 * (c + 1)) = 512#64 :=
                      (show ∀ x : BitVec 64, x - 512#64 = 0#64 → x = 512#64 by intro x h; bv_solve) _ heq
                    have := congrArg BitVec.toNat hEq2
                    simp only [BitVec.toNat_ofNat] at this; omega
                  simp [hlt, hne]
                · have hc15 : c + 1 = 16 := by omega
                  simp [hc15]
              rw [hCondEv]
              have hMemEq : ([.init bT.base bT.dq tBs', .init bR.base bR.dq rBs',
                  .init bP.base bP.dq pBs', .init bZ.base bZ.dq zBs'] : BufMem) =
                  [.init tSliceBase dqT tBs, .init rSliceBase dqR rBs,
                   .init prodSliceBase .full prodBs', .init zSliceBase dqZ zBs] := by
                rw [hMetaT.1, hMetaT.2.2.1, hTEq, hMetaR.1, hMetaR.2.2.1, hREq,
                    hMetaP.1, hMetaP.2.2.1, hPEq, hMetaZ.1, hMetaZ.2.2.1, hZEq]
              by_cases hlt : c + 1 < 16
              · simp only [hlt, decide_true, ↓reduceIte]
                refine BufFuncMReaches.ret ?_
                rw [hMemEq]
                refine BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩
                rw [envGetList_map_dec, hTArgs44, hAddOff]
                rfl
              · simp only [hlt, decide_false, ↓reduceIte]
                refine BufFuncMReaches.ret ?_
                rw [hMemEq]
                refine BufReachesAux.done _ _ _ _ ⟨rfl, ?_⟩
                rw [envGetList_map_dec, hEArgs44]
                rfl

private theorem step_b340_to_b345
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {k1 zBase tPtr rPtr ctPtr fp prodPtr zetasPtr : BitVec 64}
    {dqT dqR dqZ : Dfrac} {tPoly rPoly : Poly16} {acc : Fin 32 → BitVec 128}
    {prodInit : List (BitVec 8)} {F : SepProp}
    (hZBase : zBase = zetasPtr + 134#64)
    (hProdLen : prodInit.length = 512)
    (hPost :
      (ptsTo tPtr dqT (poly16ToBytes tPoly) ∗
       ptsTo rPtr dqR (poly16ToBytes rPoly) ∗
       ptsTo prodPtr .full (poly16ToBytes (CryptoGames.MLKEM.neonPolyNttMul16 tPoly rPoly)) ∗
       ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          345 (dotB339Vals k1 zBase tPtr rPtr ctPtr fp prodPtr acc)
          (initRegs (keptAllocaPlan 34800))) :
    (ptsTo tPtr dqT (poly16ToBytes tPoly) ∗
     ptsTo rPtr dqR (poly16ToBytes rPoly) ∗
     ptsTo prodPtr .full prodInit ∗
     ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        340 (dotB340Vals k1 zBase tPtr rPtr ctPtr fp prodPtr 0#64 zBase acc)
        (initRegs (keptAllocaPlan 34800)) := by
  let prodPoly := CryptoGames.MLKEM.neonPolyNttMul16 tPoly rPoly
  have hOneStep : ∀ (rem c : Nat) (hSum : c + (rem + 1) = 16),
      ((ptsTo tPtr dqT (poly16ToBytes tPoly) ∗
        ptsTo rPtr dqR (poly16ToBytes rPoly) ∗
        ptsTo prodPtr .full ((poly16ToBytes prodPoly).take (32 * (c + 1)) ++ prodInit.drop (32 * (c + 1))) ∗
        ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          (if c + 1 < 16 then 340 else 345)
          (if c + 1 < 16 then
            dotB340Vals k1 zBase tPtr rPtr ctPtr fp prodPtr
              (BitVec.ofNat 64 (32 * (c + 1))) (zetasPtr + BitVec.ofNat 64 (128 + 8 * (c + 1)) + 6#64) acc
           else dotB339Vals k1 zBase tPtr rPtr ctPtr fp prodPtr acc)
          (initRegs (keptAllocaPlan 34800))) →
      (ptsTo tPtr dqT (poly16ToBytes tPoly) ∗
       ptsTo rPtr dqR (poly16ToBytes rPoly) ∗
       ptsTo prodPtr .full ((poly16ToBytes prodPoly).take (32 * c) ++ prodInit.drop (32 * c)) ∗
       ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          340 (dotB340Vals k1 zBase tPtr rPtr ctPtr fp prodPtr
            (BitVec.ofNat 64 (32 * c)) (zetasPtr + BitVec.ofNat 64 (128 + 8 * c) + 6#64) acc)
          (initRegs (keptAllocaPlan 34800)) := by
    intro rem c hSum hCont
    have hc : c < 16 := by omega
    let tSlice := ((poly16ToBytes tPoly).drop (32 * c)).take 32
    let rSlice := ((poly16ToBytes rPoly).drop (32 * c)).take 32
    let pSlice := (prodInit.drop (32 * c)).take 32
    let zSlice := (Ntt1024Rodata.zetaAtom.bytes.drop (128 + 8 * c)).take 8
    have hTSplit := ptsTo_split_slice tPtr dqT (poly16ToBytes tPoly) (32 * c) 32
      (by simp; omega) (by simp)
    have hRSplit := ptsTo_split_slice rPtr dqR (poly16ToBytes rPoly) (32 * c) 32
      (by simp; omega) (by simp)
    have hZSplit := ptsTo_split_slice zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes (128 + 8 * c) 8
      (by rw [Ntt1024Rodata.zetaAtom_bytes_len]; omega) (by rw [Ntt1024Rodata.zetaAtom_bytes_len]; decide)
    have hPSplit :
        ptsTo prodPtr .full ((poly16ToBytes prodPoly).take (32 * c) ++ prodInit.drop (32 * c)) =
          ptsTo prodPtr .full ((poly16ToBytes prodPoly).take (32 * c)) ∗
          ptsTo (prodPtr + BitVec.ofNat 64 (32 * c)) .full pSlice ∗
          ptsTo (prodPtr + BitVec.ofNat 64 (32 * c + 32)) .full (prodInit.drop (32 * (c + 1))) := by
      have hEq : (poly16ToBytes prodPoly).take (32 * c) ++ prodInit.drop (32 * c) =
          (poly16ToBytes prodPoly).take (32 * c) ++ pSlice ++ prodInit.drop (32 * (c + 1)) := by
        rw [List.append_assoc]; congr 1
        conv_lhs => rw [← List.take_append_drop 32 (prodInit.drop (32 * c))]
        rw [List.drop_drop, show 32 * c + 32 = 32 * (c + 1) by omega]
      rw [hEq, ptsTo_split_abc _ _ _ _ (by simp [pSlice, hProdLen]; omega)]
      simp only [pSlice, List.length_take, poly16ToBytes_length, Nat.min_eq_left (show 32 * c ≤ 512 by omega),
        List.length_drop, hProdLen, Nat.min_eq_left (show 32 ≤ 512 - 32 * c by omega)]
    have hTS := poly16ToBytes_drop_take32 tPoly hc
    have hRS := poly16ToBytes_drop_take32 rPoly hc
    have hBuf := b340_to_b344_one_iter_buf (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
      (rs := initRegs (keptAllocaPlan 34800)) (k1 := k1) (zBase := zBase)
      (tPtr := tPtr) (rPtr := rPtr) (ctPtr := ctPtr) (fp := fp) (prodPtr := prodPtr)
      (tSliceBase := tPtr + BitVec.ofNat 64 (32 * c))
      (rSliceBase := rPtr + BitVec.ofNat 64 (32 * c))
      (prodSliceBase := prodPtr + BitVec.ofNat 64 (32 * c))
      (zSliceBase := zetasPtr + BitVec.ofNat 64 (128 + 8 * c))
      (dqT := dqT) (dqR := dqR) (dqZ := dqZ) (tPoly := tPoly) (rPoly := rPoly) (acc := acc)
      hc rfl rfl rfl
      (tBs := tSlice) (rBs := rSlice) (prodBs := pSlice) (zBs := zSlice)
      (by simp [tSlice]; omega) (by simp [rSlice]; omega) (by simp [pSlice, hProdLen]; omega) rfl
      (by dsimp only [tSlice]; rw [hTS, List.take_left' (by simp)])
      (by dsimp only [tSlice]; rw [hTS, List.drop_left' (by simp), List.take_of_length_le (by simp)])
      (by dsimp only [rSlice]; rw [hRS, List.take_left' (by simp)])
      (by dsimp only [rSlice]; rw [hRS, List.drop_left' (by simp), List.take_of_length_le (by simp)])
    let F' : SepProp :=
      ptsTo tPtr dqT ((poly16ToBytes tPoly).take (32 * c)) ∗
      ptsTo (tPtr + BitVec.ofNat 64 (32 * c + 32)) dqT ((poly16ToBytes tPoly).drop (32 * c + 32)) ∗
      ptsTo rPtr dqR ((poly16ToBytes rPoly).take (32 * c)) ∗
      ptsTo (rPtr + BitVec.ofNat 64 (32 * c + 32)) dqR ((poly16ToBytes rPoly).drop (32 * c + 32)) ∗
      ptsTo prodPtr .full ((poly16ToBytes prodPoly).take (32 * c)) ∗
      ptsTo (prodPtr + BitVec.ofNat 64 (32 * c + 32)) .full (prodInit.drop (32 * (c + 1))) ∗
      ptsTo zetasPtr dqZ (Ntt1024Rodata.zetaAtom.bytes.take (128 + 8 * c)) ∗
      ptsTo (zetasPtr + BitVec.ofNat 64 ((128 + 8 * c) + 8)) dqZ
        (Ntt1024Rodata.zetaAtom.bytes.drop ((128 + 8 * c) + 8)) ∗ F
    have hPre :
        (ptsTo tPtr dqT (poly16ToBytes tPoly) ∗
         ptsTo rPtr dqR (poly16ToBytes rPoly) ∗
         ptsTo prodPtr .full ((poly16ToBytes prodPoly).take (32 * c) ++ prodInit.drop (32 * c)) ∗
         ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        (interpBufMem arm64V4Arch.logic
          [.init (tPtr + BitVec.ofNat 64 (32 * c)) dqT tSlice,
           .init (rPtr + BitVec.ofNat 64 (32 * c)) dqR rSlice,
           .init (prodPtr + BitVec.ofNat 64 (32 * c)) .full pSlice,
           .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ zSlice] ∗ F') := by
      rw [hTSplit, hRSplit, hPSplit, hZSplit, interpBufMem_quad]; dsimp only [F']; sep_perm
    refine Entails.trans hPre
      (arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid (bufReaches_keptAllocaPlan hBuf)
        (fun nb nvs nrs m' ⟨hm', hOut⟩ => by
          subst hm'
          have hNextEq :
              (poly16ToBytes prodPoly).take (32 * (c + 1)) ++ prodInit.drop (32 * (c + 1)) =
              (poly16ToBytes prodPoly).take (32 * c) ++
              (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly ⟨2 * c, by omega⟩) ++
               leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly ⟨2 * c + 1, by omega⟩)) ++
              prodInit.drop (32 * (c + 1)) := by
            congr 1
            have hTake : (poly16ToBytes prodPoly).take (32 * (c + 1)) =
                (poly16ToBytes prodPoly).take (32 * c) ++ ((poly16ToBytes prodPoly).drop (32 * c)).take 32 := by
              rw [show 32 * (c + 1) = 32 * c + 32 by omega, List.take_add]
            rw [hTake, poly16ToBytes_drop_take32 prodPoly hc]
          have hMerge :
              (interpBufMem arm64V4Arch.logic
                [.init (tPtr + BitVec.ofNat 64 (32 * c)) dqT tSlice,
                 .init (rPtr + BitVec.ofNat 64 (32 * c)) dqR rSlice,
                 .init (prodPtr + BitVec.ofNat 64 (32 * c)) .full
                   (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly ⟨2 * c, by omega⟩) ++
                    leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly ⟨2 * c + 1, by omega⟩)),
                 .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ zSlice] ∗ F') ⊢
              (ptsTo tPtr dqT (poly16ToBytes tPoly) ∗
               ptsTo rPtr dqR (poly16ToBytes rPoly) ∗
               ptsTo prodPtr .full ((poly16ToBytes prodPoly).take (32 * (c + 1)) ++ prodInit.drop (32 * (c + 1))) ∗
               ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) := by
            rw [hNextEq, ptsTo_split_abc _ _ _ _ (by simp [hProdLen]; omega),
                hTSplit, hRSplit, hZSplit, interpBufMem_quad]
            simp only [List.length_take, poly16ToBytes_length, Nat.min_eq_left (show 32 * c ≤ 512 by omega),
              List.length_append, show ∀ v : BitVec 128, (leBytes128 v).length = 16 from fun _ => by simp,
              show 16 + 16 = 32 by rfl]
            dsimp only [F']; sep_perm
          by_cases hlt : c + 1 < 16
          · simp only [hlt, ↓reduceIte] at hOut hCont
            cases hOut
            have hZStep : zetasPtr + BitVec.ofNat 64 (128 + 8 * c) + 14#64 =
                zetasPtr + BitVec.ofNat 64 (128 + 8 * (c + 1)) + 6#64 := by
              rw [show 128 + 8 * (c + 1) = (128 + 8 * c) + 8 by omega,
                BitVec.ofNat_add (128 + 8 * c) 8, show BitVec.ofNat 64 8 = 8#64 from rfl]
              bv_solve
            rw [hZStep]
            exact Entails.trans hMerge hCont
          · simp only [hlt, ↓reduceIte] at hOut hCont
            cases hOut
            exact Entails.trans hMerge hCont)
        (fun _ _ _ ⟨_, hOut⟩ => by split at hOut <;> nomatch hOut))
  have hLoop : ∀ (rem c : Nat) (hSum : c + (rem + 1) = 16),
      (ptsTo tPtr dqT (poly16ToBytes tPoly) ∗
       ptsTo rPtr dqR (poly16ToBytes rPoly) ∗
       ptsTo prodPtr .full ((poly16ToBytes prodPoly).take (32 * c) ++ prodInit.drop (32 * c)) ∗
       ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          340 (dotB340Vals k1 zBase tPtr rPtr ctPtr fp prodPtr
            (BitVec.ofNat 64 (32 * c)) (zetasPtr + BitVec.ofNat 64 (128 + 8 * c) + 6#64) acc)
          (initRegs (keptAllocaPlan 34800)) := by
    intro rem
    induction rem with
    | zero =>
        intro c hSum
        refine hOneStep 0 c hSum ?_
        have hC16 : c + 1 = 16 := by omega
        simp only [hC16, Nat.lt_irrefl, ↓reduceIte,
          List.take_of_length_le (show (poly16ToBytes prodPoly).length ≤ 32 * 16 by simp),
          List.drop_eq_nil_of_le (show prodInit.length ≤ 32 * 16 by omega),
          List.append_nil]
        exact hPost
    | succ rem' ih =>
        intro c hSum
        refine hOneStep (rem' + 1) c hSum ?_
        have hlt : c + 1 < 16 := by omega
        simp only [hlt, ↓reduceIte]
        exact ih (c + 1) (by omega)
  have hStart := hLoop 15 0 (by omega)
  have hZ0 : zetasPtr + BitVec.ofNat 64 (128 + 8 * 0) + 6#64 = zBase := by
    rw [hZBase, show 128 + 8 * 0 = 128 by rfl, show BitVec.ofNat 64 128 = 128#64 from rfl]
    bv_solve
  simpa [hZ0] using hStart

private def dotAccAdd (prod acc : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun i => HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h (prod i) (acc i)

private def readDotSpillsDecBuf (db : DecBuf) : List (Option SymVal) :=
  (List.range 13).map fun j => decBufLoad db .w128 (2352 + 16 * j)

private def dotSpillsToSymOpts (acc : Fin 32 → BitVec 128) : List (Option SymVal) :=
  (List.range 13).map fun j => some (.val (.v128 (acc ⟨(12 - j) % 32, Nat.mod_lt _ (by decide)⟩)))

private theorem b345_b346_sym_check (ab0 k1 zBase tPtr rPtr ctPtr fp prodPtr : BitVec 64)
    (prod acc : Fin 32 → BitVec 128) (stack : List (BitVec 8)) :
    let db0 : List DecBuf :=
      [{ base := ab0, len := 34800, initBs := stack,
         initReads := dotAccSpills acc,
         chunkRanges := [(30576, 31088, fun k => prod ⟨k % 32, Nat.mod_lt _ (by decide)⟩)] }]
    let s345 := dotB339SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr acc
    let acc' := dotAccAdd prod acc
    (match stepStraightChain emptySymMap alloca0Map 345 1 s345 db0 with
     | some (b1, s346, db1) =>
       if b1 == 346 then
         match stepDecOpsFE emptySymMap alloca0Map (decBlk 346).ops (DecChunkEnv.ofArgs s346) db1 with
         | some (fe, [b0]) =>
             some (decEnvGetFE fe 0,
               [113, 112, 111, 110, 109, 108, 107, 106, 10, 42, 102, 34, 22, 26, 94, 70, 74,
                62, 66, 46, 30, 54, 58, 50, 38, 82, 14, 18, 8].map (decEnvGetFE fe),
               [108, 107].map (decEnvGetFE fe),
               readPolyDecBuf b0,
               readDotSpillsDecBuf b0,
               b0.dirty.all isDot345DirtyRange)
         | _ => none
       else none
     | _ => none) =
    some (
      .val (.bool (!(k1 - 4#64 == 0#64))),
      dotB339SymArgs k1 zBase (tPtr + 512#64) (rPtr + 512#64) ctPtr fp prodPtr acc',
      [.val (.int .w64 ctPtr), .val (.int .w64 fp)],
      vec32ToSymOpts acc',
      dotSpillsToSymOpts acc',
      true) := rfl

private theorem b346_term_eq :
    (decBlk 346).term = Term.condBr 0
      339 [113, 112, 111, 110, 109, 108, 107, 106, 10, 42, 102, 34, 22, 26, 94, 70, 74,
           62, 66, 46, 30, 54, 58, 50, 38, 82, 14, 18, 8]
      347 [108, 107] := rfl

private theorem step_b345_to_b339_or_b347
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {k1 zBase tPtr rPtr ctPtr fp prodPtr : BitVec 64}
    {prod acc : Fin 32 → BitVec 128} {stack0 : List (BitVec 8)} {F : SepProp}
    (hLen0 : stack0.length = 34800)
    (hSpills0 : ∀ j : Fin 13, (stack0.drop (2352 + 16 * j.val)).take 16 = leBytes128 (acc ⟨12 - j.val, by omega⟩))
    (hProd0 : ∀ i : Fin 32, (stack0.drop (30576 + 16 * i.val)).take 16 = leBytes128 (prod i))
    (hPost : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (∀ i : Fin 32, (stack1.drop (28496 + 16 * i.val)).take 16 = leBytes128 (dotAccAdd prod acc i)) →
      (∀ j : Fin 13, (stack1.drop (2352 + 16 * j.val)).take 16 = leBytes128 (dotAccAdd prod acc ⟨12 - j.val, by omega⟩)) →
      (∀ idx < 34800, ¬(2352 ≤ idx ∧ idx < 2560) → ¬(28496 ≤ idx ∧ idx < 29008) →
        stack1[idx]? = stack0[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          (if !(k1 - 4#64 == 0#64) then 339 else 347)
          (if !(k1 - 4#64 == 0#64) then
            dotB339Vals k1 zBase (tPtr + 512#64) (rPtr + 512#64) ctPtr fp prodPtr (dotAccAdd prod acc)
           else [.int .w64 ctPtr, .int .w64 fp])
          (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        345 (dotB339Vals k1 zBase tPtr rPtr ctPtr fp prodPtr acc)
        (initRegs (keptAllocaPlan 34800)) := by
  let bases : Nat → BitVec 64 := fun _ => ab 0
  let db0 : List DecBuf :=
    [{ base := ab 0, len := 34800, initBs := stack0,
       initReads := dotAccSpills acc,
       chunkRanges := [(30576, 31088, fun k => prod ⟨k % 32, Nat.mod_lt _ (by decide)⟩)] }]
  let s345 := dotB339SymArgs k1 zBase tPtr rPtr ctPtr fp prodPtr acc
  have hCheck := b345_b346_sym_check (ab 0) k1 zBase tPtr rPtr ctPtr fp prodPtr prod acc stack0
  dsimp only at hCheck
  cases hSt1 : stepStraightChain emptySymMap alloca0Map 345 1 s345 db0 with
  | none => rw [hSt1] at hCheck; simp at hCheck
  | some p1 =>
    rcases p1 with ⟨b1, s346, db1⟩
    rw [hSt1] at hCheck
    have hb1 : b1 = 346 := by
      by_cases h : b1 = 346; · exact h
      · simp [h] at hCheck
    subst hb1; simp only [beq_self_eq_true, ↓reduceIte] at hCheck
    cases hSt2FE : stepDecOpsFE emptySymMap alloca0Map (decBlk 346).ops (DecChunkEnv.ofArgs s346) db1 with
    | none => rw [hSt2FE] at hCheck; simp at hCheck
    | some p2 =>
      rcases p2 with ⟨fe, db2⟩
      rw [hSt2FE] at hCheck
      cases db2 with
      | nil => simp at hCheck
      | cons b0 dbR =>
      cases dbR with
      | cons _ _ => simp at hCheck
      | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
      obtain ⟨hCondFE, hTArgsFE, hEArgsFE, hPoly, hSpills, hDirty⟩ := hCheck
      let e := fe.toList
      have hSt2 : stepDecOpsFast emptySymMap alloca0Map (decBlk 346).ops s346.reverse db1 = some (e, [b0]) :=
        stepDecOpsFE_to_fast (DecChunkEnv.toList_ofArgs s346) hSt2FE
      have hCond : decEnvGet e 0 = .val (.bool (!(k1 - 4#64 == 0#64))) := by
        rw [← decEnvGetFE_eq rfl]; exact hCondFE
      have hTArgs : [113, 112, 111, 110, 109, 108, 107, 106, 10, 42, 102, 34, 22, 26, 94, 70, 74,
          62, 66, 46, 30, 54, 58, 50, 38, 82, 14, 18, 8].map (decEnvGet e) =
          dotB339SymArgs k1 zBase (tPtr + 512#64) (rPtr + 512#64) ctPtr fp prodPtr (dotAccAdd prod acc) := by
        rw [← decEnvGetFE_map_eq]; exact hTArgsFE
      have hEArgs : [108, 107].map (decEnvGet e) = [.val (.int .w64 ctPtr), .val (.int .w64 fp)] := by
        rw [← decEnvGetFE_map_eq]; exact hEArgsFE
      have hBases0 : ∀ i db, db0[i]? = some db → db.base = bases i := by
        intro i db h; cases i <;> simp [db0] at h; subst h; rfl
      have hBases1 : ∀ i db, db1[i]? = some db → db.base = bases i := by
        intro i db h; have hm := stepStraightChain_preserves_meta hSt1 i
        rw [h, Option.map_some] at hm; cases i <;> simp [db0] at hm; exact hm.1
      have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) :=
        fun _ _ h => nomatch h
      have hAlloca : ∀ slot sv, alloca0Map slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
        intro slot sv h; simp only [alloca0Map] at h; split at h
        · rename_i hs; have hs0 : slot = 0 := by simpa using hs
          subst hs0; cases h; simp [SymVal.eval, bases]
        · simp at h
      have hM0 : DecBufsMatch bases db0 [.init (ab 0) .full stack0] := by
        refine decBufsMatch_cons ?_ decBufsMatch_nil
        refine ⟨stack0, rfl, (fun _ => rfl), hLen0, by dsimp only [db0]; decide, hLen0,
          (fun _ h => nomatch h), (fun _ _ _ => rfl), ?_, ?_, (fun _ _ _ h => nomatch h)⟩
        · intro o w sv hMem
          simp only [dotAccSpills, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
          rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨0, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨1, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨2, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨3, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨4, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨5, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨6, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨7, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨8, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨9, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨10, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨11, by decide⟩⟩
          · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using hSpills0 ⟨12, by decide⟩⟩
        · intro lo hi fn hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
          rcases hMem with ⟨rfl, rfl, rfl⟩
          refine ⟨by dsimp only [db0]; decide, fun off hlo hhi hmod => ?_⟩
          let k : Nat := (off - 30576) / 16
          have hk : k < 32 := by omega
          have hOffEq : off = 30576 + 16 * k := by omega
          rw [hOffEq, encodeLE_w128_eq_leBytes128]
          have hFin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
            apply Fin.ext; exact Nat.mod_eq_of_lt hk
          simpa [hFin, k, db0] using hProd0 ⟨k, hk⟩
      have hEvalIn : s345.map (SymVal.eval bases) = dotB339Vals k1 zBase tPtr rPtr ctPtr fp prodPtr acc := rfl
      refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0] ∗ F)
        (by rw [interpBufMem_single]; sep_perm) ?_
      rw [← hEvalIn]
      refine arm64WpPromotedBlock_of_stepStraightChain hSym hAlloca hBases0 hSt1 hM0 ?_
      intro m1 hm1
      have hBuf2 : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
          (fun out m' =>
            DecBufsMatch bases [b0] m' ∧
            out = .jump (if !(k1 - 4#64 == 0#64) then 339 else 347)
              (if !(k1 - 4#64 == 0#64) then
                dotB339Vals k1 zBase (tPtr + 512#64) (rPtr + 512#64) ctPtr fp prodPtr (dotAccAdd prod acc)
               else [.int .w64 ctPtr, .int .w64 fp])
              (initRegs (keptAllocaPlan 34800)))
          346 (s346.map (SymVal.eval bases)) (initRegs (keptAllocaPlan 34800)) m1 arm64BufRawSem := by
        refine bufReaches_condBr_of_stepDecOpsFast (decBlk_getElem? 346 (by omega)) b346_term_eq
          hBases1 hSym hAlloca hSt2 (by rw [hCond]; rfl) hm1 ?_
        intro m2 hm2
        cases hB : (!(k1 - 4#64 == 0#64))
        · simp only [Bool.false_eq_true, ↓reduceIte, hEArgs]
          exact BufReachesAux.done _ _ _ _ ⟨hm2, rfl⟩
        · simp only [↓reduceIte, hTArgs]
          exact BufReachesAux.done _ _ _ _ ⟨hm2, rfl⟩
      refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencV_keptPlan_valid
        (bufReaches_keptAllocaPlan hBuf2)
        (fun _ _ _ m2 ⟨hm2, hOut⟩ => by
          cases hOut
          obtain ⟨c2, r2, rfl, hM2, hm2'⟩ := decBufsMatch_cons_elim hm2
          have hNil := decBufsMatch_nil_elim hm2'; subst hNil
          have hMeta : b0.base = ab 0 ∧ b0.len = 34800 ∧ b0.dq = .full ∧ b0.initBs = stack0 := by
            have h1 := stepStraightChain_preserves_meta hSt1 0
            have h2 := stepDecOpsFast_preserves_meta hSt2 0
            simp only [List.getElem?_cons_zero] at h1 h2
            cases hd1 : db1[0]? with
            | none => rw [hd1] at h1; simp [db0] at h1
            | some d1 =>
                rw [hd1] at h1 h2
                simp only [db0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1 h2
                exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
          have hM2' := hM2; obtain ⟨stack1, hCell1, _, hLen1', _, _, _, hClean, _⟩ := hM2'; subst hCell1
          have hLen1 : stack1.length = 34800 := hLen1'.trans hMeta.2.1
          have hPolySl := readPolyDecBuf_eq_slices hM2 hPoly
          have hSpillSl : ∀ j : Fin 13, (stack1.drop (2352 + 16 * j.val)).take 16 =
              leBytes128 (dotAccAdd prod acc ⟨12 - j.val, by omega⟩) := by
            intro j
            have hAt := congrArg (fun l => l[j.val]?) hSpills
            simp only [readDotSpillsDecBuf, dotSpillsToSymOpts, List.getElem?_map,
              List.getElem?_range j.isLt, Option.map_some, Option.some.injEq] at hAt
            have hFin : (⟨(12 - j.val) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨12 - j.val, by omega⟩ := by
              apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
            rw [hFin] at hAt
            exact decBufLoad_w128_slice hM2 hAt
          rw [hMeta.1, hMeta.2.2.1, interpBufMem_single]
          refine Entails.trans (by sep_perm) (hPost stack1 hLen1 hPolySl hSpillSl ?_)
          intro idx hlt hOut1 hOut2
          rw [← hMeta.2.2.2]
          apply hClean idx (by rw [hMeta.2.1]; exact hlt)
          simp only [isCleanRange, List.all_eq_true]
          intro ⟨lo, dlen⟩ hMem
          have hR := (List.all_eq_true.mp hDirty) (lo, dlen) hMem
          simp only [isDot345DirtyRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hR
          simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega)
        (fun _ _ _ ⟨_, hOut⟩ => nomatch hOut)

private theorem ptsTo_split_disjoint3 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 o2 o3 len : Nat) (h1 : o1 + len ≤ o2) (h2 : o2 + len ≤ o3) (h3 : o3 + len ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take len) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take len) ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take len) ∗ R ∧
      ∀ new3 : List (BitVec 8), new3.length = len →
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take len) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take len) ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full new3 ∗ R =
        ptsTo base .full (updateSlice bs o3 new3) := by
  have hS3 := ptsTo_split_slice base .full bs o3 len h3 hbnd
  let pre3 := bs.take o3
  have hPre3Len : pre3.length = o3 := by simp [pre3]; omega
  have hS2 := ptsTo_split_slice base .full pre3 o2 len (by omega) (by omega)
  let pre2 := pre3.take o2
  have hPre2Len : pre2.length = o2 := by simp [pre2, hPre3Len]; omega
  have hS1 := ptsTo_split_slice base .full pre2 o1 len (by omega) (by omega)
  have hSl1 : (pre2.drop o1).take len = (bs.drop o1).take len := by
    dsimp only [pre2, pre3]
    rw [List.take_take, Nat.min_eq_left (by omega : o2 ≤ o3), List.drop_take,
      List.take_take, Nat.min_eq_left (by omega : len ≤ o2 - o1)]
  have hSl2 : (pre3.drop o2).take len = (bs.drop o2).take len := by
    dsimp only [pre3]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega : len ≤ o3 - o2)]
  refine ⟨ptsTo base .full (pre2.take o1) ∗
          ptsTo (base + BitVec.ofNat 64 (o1 + len)) .full (pre2.drop (o1 + len)) ∗
          ptsTo (base + BitVec.ofNat 64 (o2 + len)) .full (pre3.drop (o2 + len)) ∗
          ptsTo (base + BitVec.ofNat 64 (o3 + len)) .full (bs.drop (o3 + len)), ?_, ?_⟩
  · rw [hS3, hS2, hS1, hSl1, hSl2]
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  · intro new3 hNew3
    have hUpd : ptsTo base .full (updateSlice bs o3 new3) =
        ptsTo base .full pre3 ∗
        ptsTo (base + BitVec.ofNat 64 o3) .full new3 ∗
        ptsTo (base + BitVec.ofNat 64 (o3 + len)) .full (bs.drop (o3 + len)) := by
      unfold updateSlice
      rw [ptsTo_split_abc base (bs.take o3) new3 (bs.drop (o3 + new3.length))
        (by simp [hNew3]; omega)]
      simp only [List.length_take, Nat.min_eq_left (show o3 ≤ bs.length by omega), hNew3, pre3]
    rw [hUpd, hS2, hS1, hSl1, hSl2]
    exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem poly16ToBytes_slice_eq_leBytes128 (p : Poly16) (i : Fin 32) :
    ((poly16ToBytes p).drop (16 * i.val)).take 16 =
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p i) := by
  rw [← Encaps2Defs.polyVec128_bytesToPoly16_poly16ToBytes p i,
    ← Encaps2Defs.word128_eq_polyVec128 (poly16ToBytes p) i]
  have hLen : (((poly16ToBytes p).drop (16 * i.val)).take 16).length = 16 := by
    simp [poly16ToBytes_length]; omega
  have hW : word128OfBytesLE (((poly16ToBytes p).drop (16 * i.val)).take 16) 0 =
      word128OfBytesLE (poly16ToBytes p) (16 * i.val) :=
    Encaps2Defs.readSlice16_word128 (poly16ToBytes p) (16 * i.val) (by simp; omega)
  rw [← hW, leBytes128_word128OfBytesLE hLen]

private theorem step_b339_one_outer
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {k : Nat} (hk : k < 4) {zetasPtr ctPtr : BitVec 64} {dqZ : Dfrac}
    {tPoly rPoly : Poly16} {acc : Fin 32 → BitVec 128}
    {stack0 : List (BitVec 8)} {F : SepProp}
    (hLen0 : stack0.length = 34800)
    (hSpills0 : ∀ j : Fin 13, (stack0.drop (2352 + 16 * j.val)).take 16 = leBytes128 (acc ⟨12 - j.val, by omega⟩))
    (hTk : (stack0.drop (12480 + 512 * k)).take 512 = poly16ToBytes tPoly)
    (hRk : (stack0.drop (14560 + 512 * k)).take 512 = poly16ToBytes rPoly)
    (hPost : ∀ stack1 : List (BitVec 8),
      let acc' := dotAccAdd (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
        (CryptoGames.MLKEM.neonPolyNttMul16 tPoly rPoly)) acc
      stack1.length = 34800 →
      (∀ i : Fin 32, (stack1.drop (28496 + 16 * i.val)).take 16 = leBytes128 (acc' i)) →
      (∀ j : Fin 13, (stack1.drop (2352 + 16 * j.val)).take 16 = leBytes128 (acc' ⟨12 - j.val, by omega⟩)) →
      (∀ idx < 34800, ¬(2352 ≤ idx ∧ idx < 2560) → ¬(28496 ≤ idx ∧ idx < 29008) →
        ¬(30576 ≤ idx ∧ idx < 31088) → stack1[idx]? = stack0[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          (if k + 1 < 4 then 339 else 347)
          (if k + 1 < 4 then
            dotB339Vals (BitVec.ofNat 64 (k + 1)) (zetasPtr + 134#64)
              (ab 0 + BitVec.ofNat 64 (12480 + 512 * (k + 1)))
              (ab 0 + BitVec.ofNat 64 (14560 + 512 * (k + 1)))
              ctPtr (ab 0 + 34864#64) (ab 0 + 30576#64) acc'
           else [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)])
          (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        339 (dotB339Vals (BitVec.ofNat 64 k) (zetasPtr + 134#64)
          (ab 0 + BitVec.ofNat 64 (12480 + 512 * k))
          (ab 0 + BitVec.ofNat 64 (14560 + 512 * k))
          ctPtr (ab 0 + 34864#64) (ab 0 + 30576#64) acc)
        (initRegs (keptAllocaPlan 34800)) := by
  refine step_b339_to_b340 (F := ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) hLen0 ?_
  intro stackA hLenA hCleanA
  have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [hK1]
  have hTkA : (stackA.drop (12480 + 512 * k)).take 512 = poly16ToBytes tPoly := by
    rw [← hTk]; apply slice_eq_of_getElem?; intro j hj
    exact hCleanA _ (by omega) (by omega)
  have hRkA : (stackA.drop (14560 + 512 * k)).take 512 = poly16ToBytes rPoly := by
    rw [← hRk]; apply slice_eq_of_getElem?; intro j hj
    exact hCleanA _ (by omega) (by omega)
  obtain ⟨R, hSp, hMg⟩ := ptsTo_split_disjoint3 (ab 0) stackA
    (12480 + 512 * k) (14560 + 512 * k) 30576 512 (by omega) (by omega) (by omega) (by omega)
  rw [hTkA, hRkA] at hSp hMg
  refine Entails.trans (Q :=
      ptsTo (ab 0 + BitVec.ofNat 64 (12480 + 512 * k)) .full (poly16ToBytes tPoly) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (14560 + 512 * k)) .full (poly16ToBytes rPoly) ∗
      ptsTo (ab 0 + 30576#64) .full ((stackA.drop 30576).take 512) ∗
      ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ (R ∗ F))
    (by rw [hSp]; sep_perm) ?_
  refine step_b340_to_b345 (dqT := .full) (dqR := .full) (dqZ := dqZ) rfl
    (by simp [List.length_take, List.length_drop, hLenA]) ?_
  let prodPoly := CryptoGames.MLKEM.neonPolyNttMul16 tPoly rPoly
  let stackB := updateSlice stackA 30576 (poly16ToBytes prodPoly)
  have hLenB : stackB.length = 34800 := by
    dsimp only [stackB]; rw [updateSlice_length (by simp; omega), hLenA]
  have hRejoin :
      (ptsTo (ab 0 + BitVec.ofNat 64 (12480 + 512 * k)) .full (poly16ToBytes tPoly) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (14560 + 512 * k)) .full (poly16ToBytes rPoly) ∗
       ptsTo (ab 0 + 30576#64) .full (poly16ToBytes prodPoly) ∗
       ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ (R ∗ F)) ⊢
      (ptsTo (ab 0) .full stackB ∗ ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) := by
    have hM := hMg (poly16ToBytes prodPoly) (poly16ToBytes_length _)
    rw [← hM]; sep_perm
  refine Entails.trans hRejoin ?_
  have hSpillsB : ∀ j : Fin 13, (stackB.drop (2352 + 16 * j.val)).take 16 = leBytes128 (acc ⟨12 - j.val, by omega⟩) := by
    intro j
    rw [updateSlice_slice_disjoint (by simp [hLenA]) (by simp; omega)]
    rw [← hSpills0 j]; apply slice_eq_of_getElem?; intro m hm
    exact hCleanA _ (by omega) (by omega)
  have hProdB : ∀ i : Fin 32, (stackB.drop (30576 + 16 * i.val)).take 16 =
      leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 prodPoly i) := by
    have hPB : (stackB.drop 30576).take 512 = poly16ToBytes prodPoly :=
      updateSlice_slice_eq (poly16ToBytes_length _) (by simp; omega)
    intro i
    have hSl := congrArg (fun l => (l.drop (16 * i.val)).take 16) hPB
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at hSl
    rw [hSl, poly16ToBytes_slice_eq_leBytes128 prodPoly i]
  refine step_b345_to_b339_or_b347 (F := ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F)
    hLenB hSpillsB hProdB ?_
  intro stackC hLenC hPolyC hSpillsC hCleanC
  have hCondEq : (!(BitVec.ofNat 64 (k + 1) - 4#64 == 0#64)) = decide (k + 1 < 4) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hTNext : ab 0 + BitVec.ofNat 64 (12480 + 512 * k) + 512#64 =
      ab 0 + BitVec.ofNat 64 (12480 + 512 * (k + 1)) := by
    rw [show 12480 + 512 * (k + 1) = (12480 + 512 * k) + 512 by omega,
      BitVec.ofNat_add (12480 + 512 * k) 512, show BitVec.ofNat 64 512 = 512#64 from rfl]; bv_solve
  have hRNext : ab 0 + BitVec.ofNat 64 (14560 + 512 * k) + 512#64 =
      ab 0 + BitVec.ofNat 64 (14560 + 512 * (k + 1)) := by
    rw [show 14560 + 512 * (k + 1) = (14560 + 512 * k) + 512 by omega,
      BitVec.ofNat_add (14560 + 512 * k) 512, show BitVec.ofNat 64 512 = 512#64 from rfl]; bv_solve
  rw [hCondEq, hTNext, hRNext]
  simp only [decide_eq_true_eq]
  refine hPost stackC hLenC hPolyC hSpillsC ?_
  intro idx hlt hOut1 hOut2 hOut3
  have hCB := hCleanC idx hlt hOut1 hOut2
  have hBA : stackB[idx]? = stackA[idx]? :=
    updateSlice_getElem?_outside (by simp [hLenA]) (by simp; omega)
  have hA0 := hCleanA idx hlt hOut3
  exact hCB.trans (hBA.trans hA0)

private def dot4Poly16 (t0 t1 t2 t3 r0 r1 r2 r3 : Poly16) : Poly16 :=
  let m0 := CryptoGames.MLKEM.neonPolyNttMul16 t0 r0
  let m1 := CryptoGames.MLKEM.neonPolyNttMul16 t1 r1
  let m2 := CryptoGames.MLKEM.neonPolyNttMul16 t2 r2
  let m3 := CryptoGames.MLKEM.neonPolyNttMul16 t3 r3
  HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
    (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16
      (HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16 m0 m1) m2) m3

private theorem dot4Poly16_size (t0 t1 t2 t3 r0 r1 r2 r3 : Poly16) :
    (dot4Poly16 t0 t1 t2 t3 r0 r1 r2 r3).size = 256 := by
  simp [dot4Poly16, HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16]

private theorem getD_ofFn_256 {α : Type} (f : Fin 256 → α) (idx : Nat) (d : α) (h : idx < 256) :
    (Array.ofFn f).getD idx d = f ⟨idx, h⟩ := by
  simp [Array.getD, h]

private theorem dotAccAdd4_eq_dot4Poly16 (t0 t1 t2 t3 r0 r1 r2 r3 : Poly16) (i : Fin 32) :
    dotAccAdd (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 (CryptoGames.MLKEM.neonPolyNttMul16 t3 r3))
      (dotAccAdd (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 (CryptoGames.MLKEM.neonPolyNttMul16 t2 r2))
        (dotAccAdd (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 (CryptoGames.MLKEM.neonPolyNttMul16 t1 r1))
          (dotAccAdd (HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 (CryptoGames.MLKEM.neonPolyNttMul16 t0 r0))
            (fun _ => 0#128)))) i =
    HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 (dot4Poly16 t0 t1 t2 t3 r0 r1 r2 r3) i := by
  apply HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16
  intro j
  simp only [dotAccAdd, dot4Poly16,
    HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h,
    HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128,
    HookDischarge.CryptoMlKem.Poly.NttMul.polyAdd16,
    getD_ofFn_256 _ _ _ (show 8 * i.val + j.val < 256 by omega)]
  have hZero : HookDischarge.CryptoMlKem.Poly.Lane16.lane16 0#128 j = 0#16 := by
    fin_cases j <;> decide
  rw [hZero]
  bv_solve

private theorem step_b339_to_b347
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr ctPtr : BitVec 64} {dqZ : Dfrac}
    {t0 t1 t2 t3 r0 r1 r2 r3 : Poly16} {stack0 : List (BitVec 8)} {F : SepProp}
    (hLen0 : stack0.length = 34800)
    (hSpills0 : ∀ j : Fin 13, (stack0.drop (2352 + 16 * j.val)).take 16 = leBytes128 0#128)
    (hT0 : (stack0.drop 12480).take 512 = poly16ToBytes t0)
    (hT1 : (stack0.drop 12992).take 512 = poly16ToBytes t1)
    (hT2 : (stack0.drop 13504).take 512 = poly16ToBytes t2)
    (hT3 : (stack0.drop 14016).take 512 = poly16ToBytes t3)
    (hR0 : (stack0.drop 14560).take 512 = poly16ToBytes r0)
    (hR1 : (stack0.drop 15072).take 512 = poly16ToBytes r1)
    (hR2 : (stack0.drop 15584).take 512 = poly16ToBytes r2)
    (hR3 : (stack0.drop 16096).take 512 = poly16ToBytes r3)
    (hPost : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (stack1.drop 28496).take 512 = poly16ToBytes (dot4Poly16 t0 t1 t2 t3 r0 r1 r2 r3) →
      (∀ idx < 34800, ¬(2352 ≤ idx ∧ idx < 2560) → ¬(28496 ≤ idx ∧ idx < 29008) →
        ¬(30576 ≤ idx ∧ idx < 31088) → stack1[idx]? = stack0[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          347 [.int .w64 ctPtr, .int .w64 (ab 0 + 34864#64)]
          (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        339 (dotB339Vals 0#64 (zetasPtr + 134#64) (ab 0 + 12480#64) (ab 0 + 14560#64)
          ctPtr (ab 0 + 34864#64) (ab 0 + 30576#64) (fun _ => 0#128))
        (initRegs (keptAllocaPlan 34800)) := by
  refine step_b339_one_outer (k := 0) (by decide) (tPoly := t0) (rPoly := r0) (acc := fun _ => 0#128)
    hLen0 hSpills0 hT0 hR0 ?_
  intro stack1 _ hLen1 _ hSp1 hCl1
  have hT1_1 : (stack1.drop 12992).take 512 = poly16ToBytes t1 := by
    rw [← hT1]; apply slice_eq_of_getElem?; intro j hj; exact hCl1 _ (by omega) (by omega) (by omega) (by omega)
  have hR1_1 : (stack1.drop 15072).take 512 = poly16ToBytes r1 := by
    rw [← hR1]; apply slice_eq_of_getElem?; intro j hj; exact hCl1 _ (by omega) (by omega) (by omega) (by omega)
  simp only [show 0 + 1 < 4 by decide, ↓reduceIte]
  refine step_b339_one_outer (k := 1) (by decide) (tPoly := t1) (rPoly := r1) hLen1 hSp1 hT1_1 hR1_1 ?_
  intro stack2 _ hLen2 _ hSp2 hCl2
  have hT2_2 : (stack2.drop 13504).take 512 = poly16ToBytes t2 := by
    rw [← hT2]; apply slice_eq_of_getElem?; intro j hj
    exact (hCl2 _ (by omega) (by omega) (by omega) (by omega)).trans
      (hCl1 _ (by omega) (by omega) (by omega) (by omega))
  have hR2_2 : (stack2.drop 15584).take 512 = poly16ToBytes r2 := by
    rw [← hR2]; apply slice_eq_of_getElem?; intro j hj
    exact (hCl2 _ (by omega) (by omega) (by omega) (by omega)).trans
      (hCl1 _ (by omega) (by omega) (by omega) (by omega))
  simp only [show 1 + 1 < 4 by decide, ↓reduceIte]
  refine step_b339_one_outer (k := 2) (by decide) (tPoly := t2) (rPoly := r2) hLen2 hSp2 hT2_2 hR2_2 ?_
  intro stack3 _ hLen3 _ hSp3 hCl3
  have hT3_3 : (stack3.drop 14016).take 512 = poly16ToBytes t3 := by
    rw [← hT3]; apply slice_eq_of_getElem?; intro j hj
    exact (hCl3 _ (by omega) (by omega) (by omega) (by omega)).trans
      ((hCl2 _ (by omega) (by omega) (by omega) (by omega)).trans
        (hCl1 _ (by omega) (by omega) (by omega) (by omega)))
  have hR3_3 : (stack3.drop 16096).take 512 = poly16ToBytes r3 := by
    rw [← hR3]; apply slice_eq_of_getElem?; intro j hj
    exact (hCl3 _ (by omega) (by omega) (by omega) (by omega)).trans
      ((hCl2 _ (by omega) (by omega) (by omega) (by omega)).trans
        (hCl1 _ (by omega) (by omega) (by omega) (by omega)))
  simp only [show 2 + 1 < 4 by decide, ↓reduceIte]
  refine step_b339_one_outer (k := 3) (by decide) (tPoly := t3) (rPoly := r3) hLen3 hSp3 hT3_3 hR3_3 ?_
  intro stack4 _ hLen4 hPoly4 _ hCl4
  simp only [show ¬(3 + 1 < 4) by decide, ↓reduceIte]
  have hDotBytes : (stack4.drop 28496).take 512 = poly16ToBytes (dot4Poly16 t0 t1 t2 t3 r0 r1 r2 r3) := by
    apply poly16ToBytes_eq_of_vec32_slices (by simp [hLen4])
    intro i
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    rw [hPoly4 i]
    exact congrArg leBytes128 (dotAccAdd4_eq_dot4Poly16 t0 t1 t2 t3 r0 r1 r2 r3 i)
  refine hPost stack4 hLen4 hDotBytes ?_
  intro idx hlt hO1 hO2 hO3
  exact (hCl4 idx hlt hO1 hO2 hO3).trans
    ((hCl3 idx hlt hO1 hO2 hO3).trans
      ((hCl2 idx hlt hO1 hO2 hO3).trans (hCl1 idx hlt hO1 hO2 hO3)))

/-! ## Section 8: Phase 8A — `rHat` Copy, `e2` Gather, `m'` Decompress, Zero Acc (`b333..b338 → b339`) -/

private theorem ptsTo_update_disjoint1_lo (base : BitVec 64) (bs p1 : List (BitVec 8))
    (o1 o2 l2 : Nat)
    (h1 : o1 + p1.length ≤ o2) (h2 : o2 + l2 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp,
      ptsTo base .full bs =
        ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take p1.length) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗ R ∧
      (ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗ R) =
      ptsTo base .full (updateSlice bs o1 p1) := by
  have hS := ptsTo_split_slice base .full bs o1 p1.length (by omega) hbnd
  have hTail : ptsTo (base + BitVec.ofNat 64 (o1 + p1.length)) .full (bs.drop (o1 + p1.length)) =
      ptsTo (base + BitVec.ofNat 64 (o1 + p1.length)) .full ((bs.drop (o1 + p1.length)).take (o2 - (o1 + p1.length))) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)) := by
    have hT := ptsTo_split_slice (base + BitVec.ofNat 64 (o1 + p1.length)) .full
      (bs.drop (o1 + p1.length)) (o2 - (o1 + p1.length)) l2
      (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)
    rw [hT, List.drop_drop, List.drop_drop,
      show o1 + p1.length + (o2 - (o1 + p1.length)) = o2 by omega,
      show o1 + p1.length + (o2 - (o1 + p1.length) + l2) = o2 + l2 by omega,
      bv64_add_ofNat_eq base (c := o2) (by omega),
      bv64_add_ofNat_eq base (c := o2 + l2) (by omega)]
  refine ⟨ptsTo base .full (bs.take o1) ∗
          ptsTo (base + BitVec.ofNat 64 (o1 + p1.length)) .full ((bs.drop (o1 + p1.length)).take (o2 - (o1 + p1.length))) ∗
          ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)), ?_, ?_⟩
  · rw [hS, hTail]
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  · have hUpd : ptsTo base .full (updateSlice bs o1 p1) =
        ptsTo base .full (bs.take o1) ∗
        ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗
        ptsTo (base + BitVec.ofNat 64 (o1 + p1.length)) .full (bs.drop (o1 + p1.length)) := by
      unfold updateSlice
      rw [ptsTo_split_abc base (bs.take o1) p1 (bs.drop (o1 + p1.length)) (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left (show o1 ≤ bs.length by omega)]
    rw [hUpd, hTail]
    exact Entails.antisymm (by sep_perm) (by sep_perm)

private def hwDecomp1Expr (b : BitVec 8) : BitVec 128 :=
  HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 (((1665#32 : BitVec 32).zeroExtend 64).truncate 16) &&&
    ~~~HookDischarge.CryptoMlKem.Poly.SimdOps.simdCmeqZero8h
      (HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshl8h
        (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 (((b.zeroExtend 32).zeroExtend 64).truncate 16))
        0xfff9fffafffbfffcfffdfffe00ff0000#128 &&&
      0x00010001000100010001000100010001#128)

private theorem hwDecomp1Expr_eq (b : BitVec 8) :
    hwDecomp1Expr b = Decaps768ReencVPure.hwDecompress1ByteVec b := by
  have h1 : ((1665#32 : BitVec 32).zeroExtend 64).truncate 16 = 0x0681#16 := by decide
  have h2 : ((b.zeroExtend 32).zeroExtend 64).truncate 16 = b.zeroExtend 16 := by bv_solve
  dsimp only [hwDecomp1Expr]
  rw [h1, h2, KyberEncapsUV2a.sshl_cst2740_eq]
  exact KyberEncapsUV2a.hd1_eq b

private def kyberDecMSpillOrder : List Nat :=
  [1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 15,
   17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 29, 26, 27, 31, 30, 28]

private def b333InitReads (mByte : Nat → BitVec 8) (ctPtr : BitVec 64) (e2Vec : Fin 32 → BitVec 128) :
    List (Nat × MemW × SymVal) :=
  [ (0, .w32, .val (.int .w32 ((mByte 1).zeroExtend 32))),
    (4, .w32, .val (.int .w32 ((mByte 0).zeroExtend 32))),
    (8, .w32, .val (.int .w32 ((mByte 3).zeroExtend 32))),
    (12, .w32, .val (.int .w32 ((mByte 2).zeroExtend 32))),
    (16, .w32, .val (.int .w32 ((mByte 4).zeroExtend 32))),
    (20, .w32, .val (.int .w32 ((mByte 5).zeroExtend 32))),
    (24, .w32, .val (.int .w32 ((mByte 7).zeroExtend 32))),
    (28, .w32, .val (.int .w32 ((mByte 6).zeroExtend 32))),
    (32, .w32, .val (.int .w32 ((mByte 8).zeroExtend 32))),
    (36, .w32, .val (.int .w32 ((mByte 9).zeroExtend 32))),
    (40, .w32, .val (.int .w32 ((mByte 11).zeroExtend 32))),
    (44, .w32, .val (.int .w32 ((mByte 10).zeroExtend 32))),
    (48, .w32, .val (.int .w32 ((mByte 12).zeroExtend 32))),
    (52, .w32, .val (.int .w32 ((mByte 13).zeroExtend 32))),
    (56, .w32, .val (.int .w32 ((mByte 14).zeroExtend 32))),
    (60, .w32, .val (.int .w32 ((mByte 15).zeroExtend 32))),
    (64, .w32, .val (.int .w32 ((mByte 17).zeroExtend 32))),
    (68, .w32, .val (.int .w32 ((mByte 16).zeroExtend 32))),
    (72, .w32, .val (.int .w32 ((mByte 18).zeroExtend 32))),
    (76, .w32, .val (.int .w32 ((mByte 19).zeroExtend 32))),
    (80, .w32, .val (.int .w32 ((mByte 21).zeroExtend 32))),
    (84, .w32, .val (.int .w32 ((mByte 20).zeroExtend 32))),
    (88, .w32, .val (.int .w32 ((mByte 22).zeroExtend 32))),
    (92, .w32, .val (.int .w32 ((mByte 23).zeroExtend 32))),
    (96, .w32, .val (.int .w32 ((mByte 25).zeroExtend 32))),
    (100, .w32, .val (.int .w32 ((mByte 24).zeroExtend 32))),
    (104, .w32, .val (.int .w32 ((mByte 29).zeroExtend 32))),
    (108, .w32, .val (.int .w32 ((mByte 26).zeroExtend 32))),
    (112, .w32, .val (.int .w32 ((mByte 27).zeroExtend 32))),
    (116, .w32, .val (.int .w32 ((mByte 31).zeroExtend 32))),
    (120, .w32, .val (.int .w32 ((mByte 30).zeroExtend 32))),
    (124, .w32, .val (.int .w32 ((mByte 28).zeroExtend 32))),
    (136, .w64, .val (.int .w64 ctPtr)),
    (2096, .w128, .val (.v128 (e2Vec ⟨30, by decide⟩))),
    (2128, .w128, .val (.v128 (e2Vec ⟨31, by decide⟩))) ]

private theorem b333InitReads_eq_map (mByte : Nat → BitVec 8) (ctPtr : BitVec 64)
    (e2Vec : Fin 32 → BitVec 128) :
    b333InitReads mByte ctPtr e2Vec =
      (List.range 32).map (fun j =>
        (4 * j, .w32, .val (.int .w32 ((mByte (kyberDecMSpillOrder.getD j 0)).zeroExtend 32)))) ++
      [ (136, .w64, .val (.int .w64 ctPtr)),
        (2096, .w128, .val (.v128 (e2Vec ⟨30, by decide⟩))),
        (2128, .w128, .val (.v128 (e2Vec ⟨31, by decide⟩))) ] := rfl

private theorem kyberDecMSpillBytes_word32 (m' : List (BitVec 8)) (j : Nat) (hj : j < 32) :
    ((kyberDecMSpillBytes m').drop (4 * j)).take 4 =
      leBytes32 ((m'.getD (kyberDecMSpillOrder.getD j 0) 0#8).zeroExtend 32) := by
  have hLen4 : ∀ b : BitVec 8, (leBytes32 (b.zeroExtend 32)).length = 4 := fun _ => by simp
  have hCons0 : ∀ (a b : List (BitVec 8)), a.length = 4 → ((a ++ b).drop 0).take 4 = a := by
    intro a b ha; rw [List.drop_zero, List.take_left' ha]
  have hConsS : ∀ (a b : List (BitVec 8)) (k : Nat), a.length = 4 →
      ((a ++ b).drop (4 * (k + 1))).take 4 = (b.drop (4 * k)).take 4 := by
    intro a b k ha
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, ha,
      show 4 * (k + 1) - 4 = 4 * k by omega]
  have hGo : ∀ (xs : List Nat) (k : Nat) (hk : k < xs.length),
      (((xs.map fun idx => leBytes32 ((m'.getD idx 0#8).zeroExtend 32)).flatten).drop (4 * k)).take 4 =
        leBytes32 ((m'.getD (xs.getD k 0) 0#8).zeroExtend 32) := by
    intro xs
    induction xs with
    | nil => intro k hk; simp at hk
    | cons x rest ih =>
        intro k hk
        simp only [List.map_cons, List.flatten_cons]
        cases k with
        | zero =>
            rw [Nat.mul_zero, hCons0 _ _ (hLen4 _)]
            simp
        | succ k' =>
            rw [hConsS _ _ k' (hLen4 _)]
            simpa using ih k' (by simp at hk; omega)
  have hFlat : kyberDecMSpillBytes m' =
      (kyberDecMSpillOrder.map fun idx => leBytes32 ((m'.getD idx 0#8).zeroExtend 32)).flatten := by
    unfold kyberDecMSpillBytes kyberDecMSpillOrder
    generalize leBytes32 = f
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
  rw [hFlat]
  exact hGo kyberDecMSpillOrder j (by simp [kyberDecMSpillOrder]; exact hj)

private def b333SymMap (sym8 : BitVec 64) (s : SymId) : Option SymVal :=
  if s == 48 then some (.ptr 1 0)
  else if s == 8 then some (.val (.int .w64 sym8))
  else none

private def isPrepDirtyRange (r : Nat × Nat) : Bool :=
  (Nat.ble 2352 r.1 && Nat.ble (r.1 + r.2) 2560) ||
  (Nat.ble 26448 r.1 && Nat.ble (r.1 + r.2) 26960) ||
  (Nat.ble 28496 r.1 && Nat.ble (r.1 + r.2) 29008) ||
  (Nat.ble 33136 r.1 && Nat.ble (r.1 + r.2) 33648)

private def readMDecompDecBuf (db : DecBuf) : List (Option SymVal) :=
  (List.range 32).map fun i => decBufLoad db .w128 (26448 + 16 * i)

private def readE2DecBuf (db : DecBuf) : List (Option SymVal) :=
  (List.range 32).map fun i => decBufLoad db .w128 (33136 + 16 * i)

private theorem b333_ops_split :
    (decBlk 333).ops =
      (decBlk 333).ops.take 11 ++ [Op.call 2 1 [5, 3, 7]] ++ (decBlk 333).ops.drop 12 := rfl

private theorem b333_term_eq :
    (decBlk 333).term = Term.br 334
      [84, 3, 2, 115, 103, 114, 52, 61, 13, 19, 1, 11, 0, 12, 9, 14, 79] := rfl

private theorem b333_pre_sym_check (ab0 : BitVec 64) (stack : List (BitVec 8)) :
    let db0 : List DecBuf := [{ base := ab0, len := 34800, initBs := stack }]
    let sargs : List SymVal := [.ptr 0 12480, .ptr 0 34864]
    (match stepDecOpsFE emptySymMap alloca0Map ((decBlk 333).ops.take 11) (DecChunkEnv.ofArgs sargs) db0 with
     | some (fe, [b0]) => some ([5, 3, 7].map (decEnvGetFE fe), b0.dirty)
     | _ => none) =
    some ([.ptr 0 14560, .ptr 0 26448, .val (.int .w64 2048#64)], []) := rfl

private theorem b333_pre_step_initBs (ab0 : BitVec 64) (s0 s1 : List (BitVec 8)) :
    let sargs : List SymVal := [.ptr 0 12480, .ptr 0 34864]
    stepDecOpsFE emptySymMap alloca0Map ((decBlk 333).ops.take 11) (DecChunkEnv.ofArgs sargs)
      [{ base := ab0, len := 34800, initBs := s1 }] =
    (stepDecOpsFE emptySymMap alloca0Map ((decBlk 333).ops.take 11) (DecChunkEnv.ofArgs sargs)
      [{ base := ab0, len := 34800, initBs := s0 }]).map
      (fun (fe, _) => (fe, [{ base := ab0, len := 34800, initBs := s1 }])) := rfl

private def b338CutArgs (sym8 ctPtr : BitVec 64) (m31 : BitVec 8) : List SymVal :=
  [ .val (.int .w64 0#64), .val (.int .w64 sym8), .val (.int .w64 62209#64),
    .ptr 0 12480, .ptr 0 14560, .val (.int .w64 ctPtr), .ptr 0 34864,
    .val (.v128 0#128), .val (.v128 0#128), .val (.int .w64 3329#64),
    .val (.v128 (hwDecomp1Expr m31)), .ptr 0 30576 ]

private def readMDecomp31DecBuf (db : DecBuf) : List (Option SymVal) :=
  (List.range 31).map fun i => decBufLoad db .w128 (26448 + 16 * i)

private def readSpills7DecBuf (db : DecBuf) : List (Option SymVal) :=
  (List.range 7).map fun j => decBufLoad db .w128 (2448 + 16 * j)

private def readSpills6DecBuf (db : DecBuf) : List (Option SymVal) :=
  (List.range 6).map fun j => decBufLoad db .w128 (2352 + 16 * j)

private def isPrep338DirtyRange (r : Nat × Nat) : Bool :=
  (Nat.ble 2352 r.1 && Nat.ble (r.1 + r.2) 2448) ||
  (Nat.ble 26944 r.1 && Nat.ble (r.1 + r.2) 26960) ||
  (Nat.ble 28656 r.1 && Nat.ble (r.1 + r.2) 29008)

private theorem b333_to_b338_sym_check (ab0 sym8 sym48 ctPtr : BitVec 64) (dq48 : Dfrac)
    (stack : List (BitVec 8)) (mByte : Nat → BitVec 8) (e2Vec : Fin 32 → BitVec 128) (retSym : SymVal) :
    let sargs : List SymVal := [.ptr 0 12480, .ptr 0 34864]
    let dbPre : List DecBuf := [{ base := ab0, len := 34800, initBs := stack }]
    let dbPost : List DecBuf :=
      [{ base := ab0, len := 34800, initBs := stack,
         initReads := b333InitReads mByte ctPtr e2Vec,
         chunkRanges := [(1600, 2080, fun k => e2Vec ⟨k % 32, Nat.mod_lt _ (by decide)⟩)] },
       { base := sym48, len := 16, dq := dq48, writable := false, initBs := cst16_off2330Atom.bytes,
         initReads := [(0, .w128, .val (.v128 0xfff9fffafffbfffcfffdfffe00ff0000#128))] }]
    (match stepDecOpsFE emptySymMap alloca0Map ((decBlk 333).ops.take 11) (DecChunkEnv.ofArgs sargs) dbPre with
     | some (fePre, _) =>
       match stepDecOpsFE (b333SymMap sym8) alloca0Map ((decBlk 333).ops.drop 12) (fePre.push retSym) dbPost with
       | some (fe333, db333) =>
         let s334 := [84, 3, 2, 115, 103, 114, 52, 61, 13, 19, 1, 11, 0, 12, 9, 14, 79].map (decEnvGetFE fe333)
         match stepStraightChain (b333SymMap sym8) alloca0Map 334 4 s334 db333 with
         | some (bMid, s338, dbMid) =>
             if bMid == 338 then
               match dbMid with
               | [b0, b1] =>
                   some (s338, readMDecomp31DecBuf b0, readE2DecBuf b0, readSpills7DecBuf b0,
                     decBufLoad b0 .w128 28624, decBufLoad b0 .w128 28640,
                     b0.dirty.all isPrepDirtyRange, b1.dirty)
               | _ => none
             else none
         | _ => none
       | none => none
     | none => none) =
    some (
      b338CutArgs sym8 ctPtr (mByte 31),
      (List.range 31).map (fun i => some (.val (.v128 (hwDecomp1Expr (mByte i))))),
      vec32ToSymOpts e2Vec,
      (List.range 7).map (fun _ => some (.val (.v128 0#128))),
      some (.val (.v128 0#128)),
      some (.val (.v128 0#128)),
      true,
      []) := rfl

private theorem b338_to_b339_sym_check (ab0 sym8 ctPtr : BitVec 64)
    (stack : List (BitVec 8)) (m31 : BitVec 8) :
    let db0 : List DecBuf :=
      [{ base := ab0, len := 34800, initBs := stack,
         initReads := [(28624, .w128, .val (.v128 0#128)), (28640, .w128, .val (.v128 0#128))] }]
    (match stepStraightChain emptySymMap alloca0Map 338 1 (b338CutArgs sym8 ctPtr m31) db0 with
     | some (bEnd, s339, dbEnd) =>
         if bEnd == 339 then
           match dbEnd with
           | [b0] =>
               some (s339, decBufLoad b0 .w128 26944, readSpills6DecBuf b0, b0.dirty.all isPrep338DirtyRange)
           | _ => none
         else none
     | _ => none) =
    some (
      [ .val (.int .w64 0#64), .val (.int .w64 sym8), .val (.int .w64 62209#64),
        .ptr 0 12480, .ptr 0 14560, .val (.int .w64 ctPtr), .ptr 0 34864,
        .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
        .val (.int .w64 3329#64),
        .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
        .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
        .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
        .val (.v128 0#128), .val (.v128 0#128),
        .ptr 0 30576,
        .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128) ],
      some (.val (.v128 (hwDecomp1Expr m31))),
      (List.range 6).map (fun _ => some (.val (.v128 0#128))),
      true) := rfl

private theorem dec_b333_sep_enter (A B F : SepProp) :
    (A ∗ B ∗ F) ⊢ ((A ∗ emp) ∗ (B ∗ F)) := by sep_perm

private theorem dec_b333_sep_call_pre (A B R C F : SepProp) :
    (((A ∗ B ∗ R) ∗ emp) ∗ (C ∗ F)) ⊢ ((A ∗ B) ∗ (R ∗ C ∗ F)) := by sep_perm

private theorem dec_b333_sep_call_post (A B R C F : SepProp) :
    ((R ∗ C ∗ F) ∗ (A ∗ B)) ⊢ (((A ∗ B ∗ R) ∗ C ∗ emp) ∗ F) := by sep_perm

private theorem dec_b333_sep_mid (A B F : SepProp) :
    ((A ∗ B ∗ emp) ∗ F) ⊢ ((A ∗ emp) ∗ (B ∗ F)) := by sep_perm

private theorem step_b333_to_b339
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {ctPtr : BitVec 64} {dqCt dq48 : Dfrac}
    {r0 r1 r2 r3 e2 : Poly16} {m' stack0 : List (BitVec 8)} {F : SepProp}
    (hCalls : KyberDecReencVCallsOk envCtx dqCt)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 34800)
    (hmLen : m'.length = 32)
    (hMSpill : (stack0.drop 0).take 128 = kyberDecMSpillBytes m')
    (hCtPtr : (stack0.drop 136).take 8 = leBytes64 ctPtr)
    (hE2_0 : (stack0.drop 1600).take 480 = (poly16ToBytes e2).take 480)
    (hE2_30 : (stack0.drop 2096).take 16 = ((poly16ToBytes e2).drop 480).take 16)
    (hE2_31 : (stack0.drop 2128).take 16 = ((poly16ToBytes e2).drop 496).take 16)
    (hR0 : (stack0.drop 26448).take 512 = poly16ToBytes r0)
    (hR1 : (stack0.drop 26960).take 512 = poly16ToBytes r1)
    (hR2 : (stack0.drop 27472).take 512 = poly16ToBytes r2)
    (hR3 : (stack0.drop 27984).take 512 = poly16ToBytes r3)
    (hPost : ∀ stack2 : List (BitVec 8),
      let m16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
      stack2.length = 34800 →
      (stack2.drop 14560).take 512 = poly16ToBytes r0 →
      (stack2.drop 15072).take 512 = poly16ToBytes r1 →
      (stack2.drop 15584).take 512 = poly16ToBytes r2 →
      (stack2.drop 16096).take 512 = poly16ToBytes r3 →
      (stack2.drop 26448).take 512 = poly16ToBytes m16 →
      (stack2.drop 33136).take 512 = poly16ToBytes e2 →
      (∀ j : Fin 13, (stack2.drop (2352 + 16 * j.val)).take 16 = leBytes128 0#128) →
      (∀ idx < 34800,
        ¬(2352 ≤ idx ∧ idx < 2560) → ¬(14560 ≤ idx ∧ idx < 16608) →
        ¬(26448 ≤ idx ∧ idx < 26960) → ¬(28496 ≤ idx ∧ idx < 29008) →
        ¬(33136 ≤ idx ∧ idx < 33648) → stack2[idx]? = stack0[idx]?) →
      (ptsTo (ab 0) .full stack2 ∗ ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
          339 (dotB339Vals 0#64 (envCtx.symAddr 8) (ab 0 + 12480#64) (ab 0 + 14560#64)
            ctPtr (ab 0 + 34864#64) (ab 0 + 30576#64) (fun _ => 0#128))
          (initRegs (keptAllocaPlan 34800))) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        333 (kyberDecB333Args (ab 0)) (initRegs (keptAllocaPlan 34800)) := by
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 | 1 => envCtx.symAddr 48 | _ => 0#64
  let sargs : List SymVal := [.ptr 0 12480, .ptr 0 34864]
  let dbPre : List DecBuf := [{ base := ab 0, len := 34800, initBs := stack0 }]
  have hSymEmpty : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) :=
    fun _ _ h => nomatch h
  have hSym333 : ∀ s sv, b333SymMap (envCtx.symAddr 8) s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro s sv h; simp only [b333SymMap] at h
    split at h
    · rename_i hs; have hs48 : s = 48 := by simpa using hs
      subst hs48; cases h; simp [SymVal.eval, bases]
    · split at h
      · rename_i hs; have hs8 : s = 8 := by simpa using hs
        subst hs8; cases h; rfl
      · simp at h
  have hAlloca : ∀ slot sv, alloca0Map slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; simp only [alloca0Map] at h; split at h
    · rename_i hs; have hs0 : slot = 0 := by simpa using hs
      subst hs0; cases h; simp [SymVal.eval, bases]
    · simp at h
  have hCPre := b333_pre_sym_check (ab 0) stack0
  dsimp only at hCPre
  cases hStPreFE : stepDecOpsFE emptySymMap alloca0Map ((decBlk 333).ops.take 11) (DecChunkEnv.ofArgs sargs) dbPre with
  | none => rw [hStPreFE] at hCPre; simp at hCPre
  | some pPre =>
    rcases pPre with ⟨fePre, dbPre1⟩
    rw [hStPreFE] at hCPre
    cases dbPre1 with
    | nil => simp at hCPre
    | cons bPre1 dbPreR =>
    cases dbPreR with
    | cons _ _ => simp at hCPre
    | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hCPre
    obtain ⟨hCallArgsSymFE, hDirtyPre⟩ := hCPre
    let ePre := fePre.toList
    have hStPre : stepDecOpsFast emptySymMap alloca0Map ((decBlk 333).ops.take 11) sargs.reverse dbPre =
        some (ePre, [bPre1]) :=
      stepDecOpsFE_to_fast (DecChunkEnv.toList_ofArgs sargs) hStPreFE
    have hCallArgsSym : [5, 3, 7].map (decEnvGet ePre) =
        [.ptr 0 14560, .ptr 0 26448, .val (.int .w64 2048#64)] := by
      rw [← decEnvGetFE_map_eq]; exact hCallArgsSymFE
    refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberDecV5_reencV_keptPlan_valid)
    rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 333 (decBlk_lookup (b := 333) (by decide))]
    have hOps333 : (promoteBlock (keptAllocaPlan 34800) 333 (decBlk 333)).ops =
        ((decBlk 333).ops.take 11).map .orig ++
        (.orig (Op.call 2 1 [5, 3, 7]) :: ((decBlk 333).ops.drop 12).map .orig) := by
      conv_lhs => rw [promoteBlock_ops_empty _ 333 _ rfl rfl, b333_ops_split]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [hOps333]
    have hInArgs : (kyberDecB333Args (ab 0)).reverse = sargs.reverse.map (SymVal.eval bases) := rfl
    rw [hInArgs]
    have hBasesPre : ∀ i db, dbPre[i]? = some db → db.base = bases i := by
      intro i db h; cases i <;> simp [dbPre] at h; subst h; rfl
    refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0] ∗
        (ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗ F))
      (by rw [interpBufMem_single]; exact dec_b333_sep_enter _ _ _) ?_
    refine arm64WpFuncM_of_stepDecOpsFast hBasesPre hSymEmpty hAlloca hStPre
      (decBuf_matches_init_34800 hLen0 (fun _ _ _ h => nomatch h)) ?_
    intro mPre hmPre
    obtain ⟨stack0', rfl, _, hBPre, _, hDqPre, hInitPre, hMPre⟩ := decBuf_single_elim hStPre hmPre
    have hStack0Eq : stack0' = stack0 :=
      decBuf_eq_init_of_dirty_nil hBPre hDqPre hInitPre hMPre hDirtyPre
    subst stack0'
    -- Op[11]: memcpy(ab 0 + 14560, ab 0 + 26448, 2048)
    rw [evalPromotedOps_call_cons]
    have hCallArgs : envGetList (ePre.map (SymVal.eval bases)) [5, 3, 7] =
        [.int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 26448#64), .int .w64 2048#64] := by
      rw [envGetList_map_dec, hCallArgsSym]; rfl
    rw [hCallArgs]
    let rHatBs := poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2 ++ poly16ToBytes r3
    have hRHatLen : rHatBs.length = 2048 := by simp [rHatBs]
    have hRHatIn : (stack0.drop 26448).take 2048 = rHatBs := by
      have h01 := slice_concat hR0 hR1
      have h012 := slice_concat h01 hR2
      exact slice_concat h012 hR3
    obtain ⟨R1, hSp1, hMg1⟩ := ptsTo_update_disjoint1_lo (ab 0) stack0 rHatBs 14560 26448 2048
      (by omega) (by omega) (by omega)
    have hAb14560 : (ab 0 + 14560#64).toNat + (2048#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
      have h1 : (ab 0 + 14560#64).toNat = (ab 0).toNat + 14560 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      simp only [BitVec.toNat_ofNat]; omega
    have hAb26448 : (ab 0 + 26448#64).toNat + (2048#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
      have h1 : (ab 0 + 26448#64).toNat = (ab 0).toNat + 26448 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      simp only [BitVec.toNat_ofNat]; omega
    refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full ((stack0.drop 14560).take 2048) rHatBs)
      (hCalls.memcpy_ok _ _) (F := R1 ∗ ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗ F) ?_ ?_
    · rw [interpBufMem_single]
      simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      rw [hSp1, hRHatIn, hRHatLen]
      refine sep_pure_intro_l ⟨by simp [List.length_take, List.length_drop, hLen0],
        by decide, hAb14560, hAb26448⟩ ?_
      exact dec_b333_sep_call_pre _ _ _ _ _
    · intro rets
      simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      refine sep_pure_elim_2 fun hRets => ?_
      subst hRets
      let stack1 := updateSlice stack0 14560 rHatBs
      have hLen1 : stack1.length = 34800 := by
        dsimp only [stack1]; rw [updateSlice_length (by omega), hLen0]
      have hRHat1 : (stack1.drop 14560).take 2048 = rHatBs :=
        updateSlice_slice_eq hRHatLen (by omega)
      have hStack1Pts :
          ((R1 ∗ ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗ F) ∗
           (ptsTo (ab 0 + 14560#64) .full rHatBs ∗ ptsTo (ab 0 + 26448#64) .full rHatBs)) ⊢
          (interpBufMem arm64V4Arch.logic
            [.init (ab 0) .full stack1, .init (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes] ∗ F) := by
        rw [interpBufMem_pair]
        rw [hRHatIn] at hMg1
        rw [← hMg1]; exact dec_b333_sep_call_post _ _ _ _ _
      refine Entails.trans hStack1Pts ?_
      let retSym : SymVal := .val (.int .w64 (ab 0 + 14560#64))
      have hPostEnv : [Val.int .w64 (ab 0 + 14560#64)].reverse ++ ePre.map (SymVal.eval bases) =
          (retSym :: ePre).map (SymVal.eval bases) := rfl
      rw [hPostEnv]
      let mByte : Nat → BitVec 8 := fun idx => m'.getD idx 0#8
      let e2Vec : Fin 32 → BitVec 128 := HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 e2
      let dbPost : List DecBuf :=
        [{ base := ab 0, len := 34800, initBs := stack1,
           initReads := b333InitReads mByte ctPtr e2Vec,
           chunkRanges := [(1600, 2080, fun k => e2Vec ⟨k % 32, Nat.mod_lt _ (by decide)⟩)] },
         { base := envCtx.symAddr 48, len := 16, dq := dq48, writable := false, initBs := cst16_off2330Atom.bytes,
           initReads := [(0, .w128, .val (.v128 0xfff9fffafffbfffcfffdfffe00ff0000#128))] }]
      have hCPost := b333_to_b338_sym_check (ab 0) (envCtx.symAddr 8) (envCtx.symAddr 48) ctPtr dq48
        stack1 mByte e2Vec retSym
      dsimp only at hCPost
      have hStPre1 : stepDecOpsFE emptySymMap alloca0Map ((decBlk 333).ops.take 11) (DecChunkEnv.ofArgs sargs)
          [{ base := ab 0, len := 34800, initBs := stack1 }] =
          some (fePre, [{ base := ab 0, len := 34800, initBs := stack1 }]) := by
        have hEq1 := b333_pre_step_initBs (ab 0) stack0 stack1
        dsimp only at hEq1
        rw [hEq1, hStPreFE]; rfl
      rw [hStPre1] at hCPost; dsimp only at hCPost
      cases hSt333FE : stepDecOpsFE (b333SymMap (envCtx.symAddr 8)) alloca0Map
          ((decBlk 333).ops.drop 12) (fePre.push retSym) dbPost with
      | none => rw [hSt333FE] at hCPost; simp at hCPost
      | some p333 =>
        rcases p333 with ⟨fe333, db333⟩
        rw [hSt333FE] at hCPost; dsimp only at hCPost
        let e333 := fe333.toList
        have hSt333 : stepDecOpsFast (b333SymMap (envCtx.symAddr 8)) alloca0Map
            ((decBlk 333).ops.drop 12) (retSym :: ePre) dbPost = some (e333, db333) :=
          stepDecOpsFE_to_fast (by rw [DecChunkEnv.toList_push]) hSt333FE
        have hS334Eq : [84, 3, 2, 115, 103, 114, 52, 61, 13, 19, 1, 11, 0, 12, 9, 14, 79].map (decEnvGetFE fe333) =
            [84, 3, 2, 115, 103, 114, 52, 61, 13, 19, 1, 11, 0, 12, 9, 14, 79].map (decEnvGet e333) :=
          decEnvGetFE_map_eq fe333 _
        rw [hS334Eq] at hCPost
        let s334 := [84, 3, 2, 115, 103, 114, 52, 61, 13, 19, 1, 11, 0, 12, 9, 14, 79].map (decEnvGet e333)
        cases hChain : stepStraightChain (b333SymMap (envCtx.symAddr 8)) alloca0Map 334 4 s334 db333 with
        | none => rw [hChain] at hCPost; simp at hCPost
        | some pCh =>
          rcases pCh with ⟨bMid, s338, dbMid⟩
          rw [hChain] at hCPost
          have hbMid : bMid = 338 := by
            by_cases h : bMid = 338; · exact h
            · simp [h] at hCPost
          subst hbMid; simp only [beq_self_eq_true, ↓reduceIte] at hCPost
          cases dbMid with
          | nil => simp at hCPost
          | cons b0 dbMid1 =>
          cases dbMid1 with
          | nil => simp at hCPost
          | cons b1 dbMid2 =>
          cases dbMid2 with
          | cons _ _ => simp at hCPost
          | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hCPost
          obtain ⟨hS338, hM31Out, hE2Out, hSp7Out, hZ28624, hZ28640, hDirty0, hDirty1⟩ := hCPost
          have hBasesPost : ∀ i db, dbPost[i]? = some db → db.base = bases i := by
            intro i db h; rcases i with _ | _ | i <;> simp [dbPost] at h <;> (subst h; rfl)
          have hBases333 : ∀ i db, db333[i]? = some db → db.base = bases i := by
            intro i db h; have hm := stepDecOpsFast_preserves_meta hSt333 i
            rw [h, Option.map_some] at hm
            cases h0 : dbPost[i]? with
            | none => rw [h0] at hm; simp at hm
            | some d0 => rw [h0, Option.map_some] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
                         rw [hm.1]; exact hBasesPost i d0 h0
          have hMatchPost : DecBufsMatch bases dbPost
              [.init (ab 0) .full stack1, .init (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes] := by
            refine decBufsMatch_cons ?_ (decBufsMatch_cons ?_ decBufsMatch_nil)
            · refine ⟨stack1, rfl, (fun _ => rfl), hLen1, by dsimp only [dbPost]; decide, hLen1,
                (fun _ h => nomatch h), (fun _ _ _ => rfl), ?_, ?_, (fun _ _ _ h => nomatch h)⟩
              · intro o w sv hMem
                dsimp only [dbPost] at hMem
                rw [b333InitReads_eq_map] at hMem
                simp only [List.mem_append, List.mem_map, List.mem_range,
                  List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
                rcases hMem with ⟨j, hj, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · refine ⟨by dsimp only [MemW.bytes]; omega, rfl, ?_⟩
                  rw [SymVal.eval, encodeLE_w32_eq_leBytes32]
                  rw [updateSlice_slice_disjoint (by omega) (by dsimp only [MemW.bytes]; omega)]
                  have hSl := congrArg (fun l => (l.drop (4 * j)).take 4) hMSpill
                  rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at hSl
                  rw [hSl]; exact kyberDecMSpillBytes_word32 m' j hj
                · refine ⟨by dsimp only; decide, rfl, ?_⟩
                  rw [SymVal.eval, encodeLE_w64_eq_leBytes64]
                  rw [updateSlice_slice_disjoint (by omega) (by dsimp only [MemW.bytes]; omega)]; exact hCtPtr
                · refine ⟨by dsimp only; decide, rfl, ?_⟩
                  rw [SymVal.eval, encodeLE_w128_eq_leBytes128]
                  rw [updateSlice_slice_disjoint (by omega) (by dsimp only [MemW.bytes]; omega), hE2_30]
                  exact poly16ToBytes_slice_eq_leBytes128 e2 ⟨30, by decide⟩
                · refine ⟨by dsimp only; decide, rfl, ?_⟩
                  rw [SymVal.eval, encodeLE_w128_eq_leBytes128]
                  rw [updateSlice_slice_disjoint (by omega) (by dsimp only [MemW.bytes]; omega), hE2_31]
                  exact poly16ToBytes_slice_eq_leBytes128 e2 ⟨31, by decide⟩
              · intro lo hi fn hMem
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
                rcases hMem with ⟨rfl, rfl, rfl⟩
                refine ⟨by dsimp only [dbPost]; decide, fun off hlo hhi hmod => ?_⟩
                let k : Nat := (off - 1600) / 16
                have hk : k < 30 := by omega
                have hOffEq : off = 1600 + 16 * k := by omega
                rw [hOffEq, encodeLE_w128_eq_leBytes128]
                dsimp only [dbPost]
                rw [updateSlice_slice_disjoint (by omega) (by omega)]
                have hSl := congrArg (fun l => (l.drop (16 * k)).take 16) hE2_0
                rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at hSl
                rw [hSl, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                have hFin : (⟨(1600 + 16 * k - 1600) / 16 % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
                    ⟨k, by omega⟩ := by
                  apply Fin.ext; dsimp only; omega
                rw [hFin]
                exact poly16ToBytes_slice_eq_leBytes128 e2 ⟨k, by omega⟩
            · refine ⟨cst16_off2330Atom.bytes, rfl, (fun h => nomatch h), by dsimp only; decide,
                by dsimp only; decide, by dsimp only; decide, (fun _ h => nomatch h),
                (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h),
                (fun _ _ _ h => nomatch h)⟩
              intro o w sv hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
              rcases hMem with ⟨rfl, rfl, rfl⟩
              refine ⟨by dsimp only; decide, rfl, ?_⟩
              dsimp only [MemW.bytes, SymVal.eval]
              rw [encodeLE_w128_eq_leBytes128, List.drop_zero, List.take_of_length_le (by decide)]
              rw [← Ntt1024Rodata.cst16_off2330_word128]
              exact (leBytes128_word128OfBytesLE (by decide)).symm
          refine arm64WpFuncM_of_stepDecOpsFast hBasesPost hSym333 hAlloca hSt333 hMatchPost ?_
          intro m333 hm333
          simp only [evalPromotedOps, b333_term_eq, evalPromotedTerm, arm64WpFuncM_ret]
          rw [envGetList_map_dec]
          refine arm64WpPromotedBlock_of_stepStraightChain hSym333 hAlloca hBases333 hChain hm333 ?_
          intro mMid hmMid
          obtain ⟨c0, rMid1, rfl, hM0, hmMid1⟩ := decBufsMatch_cons_elim hmMid
          obtain ⟨c1, rMid2, rfl, hM1, hmMid2⟩ := decBufsMatch_cons_elim hmMid1
          have hNilMid := decBufsMatch_nil_elim hmMid2; subst hNilMid
          have hMetaAll : ∀ (i : Nat), ([b0, b1][i]?).map (fun (d : DecBuf) => (d.base, d.len, d.dq, d.initBs)) =
              (dbPost[i]?).map (fun (d : DecBuf) => (d.base, d.len, d.dq, d.initBs)) := by
            intro i
            have h1 := stepDecOpsFast_preserves_meta hSt333 i
            have h2 := stepStraightChain_preserves_meta hChain i
            exact h2.trans h1
          have hMeta0 : b0.base = ab 0 ∧ b0.len = 34800 ∧ b0.dq = .full ∧ b0.initBs = stack1 := by
            have h := hMetaAll 0; simp [dbPost] at h; exact h
          have hMeta1 : b1.base = envCtx.symAddr 48 ∧ b1.len = 16 ∧ b1.dq = dq48 ∧ b1.initBs = cst16_off2330Atom.bytes := by
            have h := hMetaAll 1; simp [dbPost] at h; exact h
          have hM0' := hM0; obtain ⟨stackMid, hC0, _, hLenMid', _, _, _, hCleanMid, _⟩ := hM0'; subst hC0
          have hM1' := hM1; obtain ⟨ro48', hC1, _⟩ := hM1'; subst hC1
          have hLenMid : stackMid.length = 34800 := hLenMid'.trans hMeta0.2.1
          have hRo48Eq : ro48' = cst16_off2330Atom.bytes :=
            decBuf_eq_init_of_dirty_nil rfl rfl hMeta1.2.2.2 hM1 hDirty1
          have hCleanM1 : ∀ idx < 34800,
              ¬(2352 ≤ idx ∧ idx < 2560) → ¬(26448 ≤ idx ∧ idx < 26960) →
              ¬(28496 ≤ idx ∧ idx < 29008) → ¬(33136 ≤ idx ∧ idx < 33648) →
              stackMid[idx]? = stack1[idx]? := by
            intro idx hlt hO1 hO2 hO3 hO4
            rw [← hMeta0.2.2.2]
            apply hCleanMid idx (by rw [hMeta0.2.1]; exact hlt)
            simp only [isCleanRange, List.all_eq_true]
            intro ⟨lo, dlen⟩ hMem
            have hR := (List.all_eq_true.mp hDirty0) (lo, dlen) hMem
            simp only [isPrepDirtyRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hR
            simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega
          have h28624_Mid : (stackMid.drop 28624).take 16 = leBytes128 0#128 := decBufLoad_w128_slice hM0 hZ28624
          have h28640_Mid : (stackMid.drop 28640).take 16 = leBytes128 0#128 := decBufLoad_w128_slice hM0 hZ28640
          have hM31_Mid : ∀ i : Nat, (hi : i < 31) →
              (stackMid.drop (26448 + 16 * i)).take 16 = leBytes128 (hwDecomp1Expr (mByte i)) := by
            intro i hi
            have hAt := congrArg (fun l => l[i]?) hM31Out
            simp only [readMDecomp31DecBuf, List.getElem?_map,
              List.getElem?_range hi, Option.map_some, Option.some.injEq] at hAt
            exact decBufLoad_w128_slice hM0 hAt
          have hE2_Mid : ∀ i : Fin 32,
              (stackMid.drop (33136 + 16 * i.val)).take 16 = leBytes128 (e2Vec i) := by
            intro i
            have hAt := congrArg (fun l => l[i.val]?) hE2Out
            simp only [readE2DecBuf, vec32ToSymOpts, List.getElem?_map,
              List.getElem?_range i.isLt, Option.map_some, Option.some.injEq] at hAt
            have hFin : (⟨i.val % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = i := by
              apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
            rw [hFin] at hAt
            exact decBufLoad_w128_slice hM0 hAt
          have hSp7_Mid : ∀ j : Nat, (hj : j < 7) →
              (stackMid.drop (2448 + 16 * j)).take 16 = leBytes128 0#128 := by
            intro j hj
            have hAt := congrArg (fun l => l[j]?) hSp7Out
            simp only [readSpills7DecBuf, List.getElem?_map,
              List.getElem?_range hj, Option.map_some, Option.some.injEq] at hAt
            exact decBufLoad_w128_slice hM0 hAt
          -- Now step b338 → b339!
          rw [hMeta0.1, hMeta0.2.2.1, hMeta1.1, hMeta1.2.2.1, hRo48Eq, hS338]
          refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackMid] ∗
              (ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗ F))
            (by rw [interpBufMem_pair, interpBufMem_single]; exact dec_b333_sep_mid _ _ _) ?_
          let db338 : List DecBuf :=
            [{ base := ab 0, len := 34800, initBs := stackMid,
               initReads := [(28624, .w128, .val (.v128 0#128)), (28640, .w128, .val (.v128 0#128))] }]
          have hC338 := b338_to_b339_sym_check (ab 0) (envCtx.symAddr 8) ctPtr stackMid (mByte 31)
          dsimp only at hC338
          cases hCh338 : stepStraightChain emptySymMap alloca0Map 338 1
              (b338CutArgs (envCtx.symAddr 8) ctPtr (mByte 31)) db338 with
          | none => rw [hCh338] at hC338; simp at hC338
          | some p338 =>
            rcases p338 with ⟨bEnd, s339, dbEnd⟩
            rw [hCh338] at hC338
            have hbEnd : bEnd = 339 := by
              by_cases h : bEnd = 339; · exact h
              · simp [h] at hC338
            subst hbEnd; simp only [beq_self_eq_true, ↓reduceIte] at hC338
            cases dbEnd with
            | nil => simp at hC338
            | cons bEnd0 dbEndR =>
            cases dbEndR with
            | cons _ _ => simp at hC338
            | nil =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hC338
            obtain ⟨hS339, hM31End, hSp6End, hDirty338⟩ := hC338
            have hBases338 : ∀ i db, db338[i]? = some db → db.base = bases i := by
              intro i db h; cases i <;> simp [db338] at h; subst h; rfl
            have hMatch338 : DecBufsMatch bases db338 [.init (ab 0) .full stackMid] := by
              refine decBufsMatch_cons ?_ decBufsMatch_nil
              refine ⟨stackMid, rfl, (fun _ => rfl), hLenMid, by dsimp only [db338]; decide, hLenMid,
                (fun _ h => nomatch h), (fun _ _ _ => rfl), ?_, (fun _ _ _ h => nomatch h),
                (fun _ _ _ h => nomatch h)⟩
              intro o w sv hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
              rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using h28624_Mid⟩
              · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, encodeLE_w128_eq_leBytes128] using h28640_Mid⟩
            refine arm64WpPromotedBlock_of_stepStraightChain hSymEmpty hAlloca hBases338 hCh338 hMatch338 ?_
            intro mEnd hmEnd
            obtain ⟨cEnd, rEnd, rfl, hMEnd, hmEnd'⟩ := decBufsMatch_cons_elim hmEnd
            have hNilEnd := decBufsMatch_nil_elim hmEnd'; subst hNilEnd
            have hMetaEnd : bEnd0.base = ab 0 ∧ bEnd0.len = 34800 ∧ bEnd0.dq = .full ∧ bEnd0.initBs = stackMid := by
              have h := stepStraightChain_preserves_meta hCh338 0; simp [db338] at h; exact h
            have hMEnd' := hMEnd; obtain ⟨stack2, hCEnd, _, hLen2', _, _, _, hClean2, _⟩ := hMEnd'; subst hCEnd
            have hLen2 : stack2.length = 34800 := hLen2'.trans hMetaEnd.2.1
            have hClean2M : ∀ idx < 34800,
                ¬(2352 ≤ idx ∧ idx < 2448) → ¬(26944 ≤ idx ∧ idx < 26960) →
                ¬(28656 ≤ idx ∧ idx < 29008) → stack2[idx]? = stackMid[idx]? := by
              intro idx hlt hO1 hO2 hO3
              rw [← hMetaEnd.2.2.2]
              apply hClean2 idx (by rw [hMetaEnd.2.1]; exact hlt)
              simp only [isCleanRange, List.all_eq_true]
              intro ⟨lo, dlen⟩ hMem
              have hR := (List.all_eq_true.mp hDirty338) (lo, dlen) hMem
              simp only [isPrep338DirtyRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hR
              simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega
            have hClean21 : ∀ idx < 34800,
                ¬(2352 ≤ idx ∧ idx < 2560) → ¬(26448 ≤ idx ∧ idx < 26960) →
                ¬(28496 ≤ idx ∧ idx < 29008) → ¬(33136 ≤ idx ∧ idx < 33648) →
                stack2[idx]? = stack1[idx]? := by
              intro idx hlt hO1 hO2 hO3 hO4
              exact (hClean2M idx hlt (by omega) (by omega) (by omega)).trans
                (hCleanM1 idx hlt hO1 hO2 hO3 hO4)
            have hRHat2 : (stack2.drop 14560).take 2048 = rHatBs := by
              rw [← hRHat1]; apply slice_eq_of_getElem?; intro j hj
              exact hClean21 _ (by omega) (by omega) (by omega) (by omega) (by omega)
            have hR0_2 : (stack2.drop 14560).take 512 = poly16ToBytes r0 := by
              have := congrArg (fun l => l.take 512) hRHat2
              rw [List.take_take, Nat.min_eq_left (by omega)] at this
              rw [this]; dsimp only [rHatBs]; rw [List.append_assoc, List.append_assoc, List.take_left' (by simp)]
            have hR1_2 : (stack2.drop 15072).take 512 = poly16ToBytes r1 := by
              have := congrArg (fun l => (l.drop 512).take 512) hRHat2
              rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at this
              rw [this]; dsimp only [rHatBs]
              rw [List.append_assoc, List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
            have hR2_2 : (stack2.drop 15584).take 512 = poly16ToBytes r2 := by
              have := congrArg (fun l => (l.drop 1024).take 512) hRHat2
              rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at this
              rw [this]; dsimp only [rHatBs]
              rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
            have hR3_2 : (stack2.drop 16096).take 512 = poly16ToBytes r3 := by
              have := congrArg (fun l => (l.drop 1536).take 512) hRHat2
              rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at this
              rw [this]; dsimp only [rHatBs]
              rw [List.drop_left' (by simp), List.take_of_length_le (by simp)]
            let m16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
            have hM16_2 : (stack2.drop 26448).take 512 = poly16ToBytes m16 := by
              apply poly16ToBytes_eq_of_vec32_slices (by simp [hLen2])
              intro i
              rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
              by_cases hi : i.val < 31
              · have hSlEq : (stack2.drop (26448 + 16 * i.val)).take 16 =
                    (stackMid.drop (26448 + 16 * i.val)).take 16 := by
                  apply slice_eq_of_getElem?; intro j hj
                  exact hClean2M _ (by omega) (by omega) (by omega) (by omega)
                rw [hSlEq, hM31_Mid i.val hi, hwDecomp1Expr_eq,
                  Decaps768ReencVPure.hwDecompress1ByteVec_eq_polyVec128 hmLen i]
              · have hi31 : i.val = 31 := by omega
                rw [hi31]
                have h31 := decBufLoad_w128_slice hMEnd hM31End
                rw [show 26448 + 16 * 31 = 26944 by decide, h31, hwDecomp1Expr_eq]
                have hFin : (⟨31, by decide⟩ : Fin 32) = i := by apply Fin.ext; exact hi31.symm
                rw [← hFin]
                exact congrArg leBytes128 (Decaps768ReencVPure.hwDecompress1ByteVec_eq_polyVec128 hmLen ⟨31, by decide⟩)
            have hE2_2 : (stack2.drop 33136).take 512 = poly16ToBytes e2 := by
              apply poly16ToBytes_eq_of_vec32_slices (by simp [hLen2])
              intro i
              rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
              have hSlEq : (stack2.drop (33136 + 16 * i.val)).take 16 =
                  (stackMid.drop (33136 + 16 * i.val)).take 16 := by
                apply slice_eq_of_getElem?; intro j hj
                exact hClean2M _ (by omega) (by omega) (by omega) (by omega)
              rw [hSlEq]; exact hE2_Mid i
            have hSpills_2 : ∀ j : Fin 13, (stack2.drop (2352 + 16 * j.val)).take 16 = leBytes128 0#128 := by
              intro j
              by_cases hj : j.val < 6
              · have hAt := congrArg (fun l => l[j.val]?) hSp6End
                simp only [readSpills6DecBuf, List.getElem?_map,
                  List.getElem?_range hj, Option.map_some, Option.some.injEq] at hAt
                exact decBufLoad_w128_slice hMEnd hAt
              · have hSlEq : (stack2.drop (2352 + 16 * j.val)).take 16 =
                    (stackMid.drop (2352 + 16 * j.val)).take 16 := by
                  apply slice_eq_of_getElem?; intro m hm
                  exact hClean2M _ (by omega) (by omega) (by omega) (by omega)
                rw [hSlEq, show 2352 + 16 * j.val = 2448 + 16 * (j.val - 6) by omega]
                exact hSp7_Mid (j.val - 6) (by omega)
            rw [hMetaEnd.1, hMetaEnd.2.2.1, interpBufMem_single, hS339]
            have hArgs339 :
                ([ .val (.int .w64 0#64), .val (.int .w64 (envCtx.symAddr 8)), .val (.int .w64 62209#64),
                   .ptr 0 12480, .ptr 0 14560, .val (.int .w64 ctPtr), .ptr 0 34864,
                   .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
                   .val (.int .w64 3329#64),
                   .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
                   .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
                   .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
                   .val (.v128 0#128), .val (.v128 0#128),
                   .ptr 0 30576,
                   .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128) ] : List SymVal).map
                  (SymVal.eval bases) =
                dotB339Vals 0#64 (envCtx.symAddr 8) (ab 0 + 12480#64) (ab 0 + 14560#64)
                  ctPtr (ab 0 + 34864#64) (ab 0 + 30576#64) (fun _ => 0#128) := rfl
            rw [hArgs339]
            refine Entails.trans (by sep_perm)
              (hPost stack2 hLen2 hR0_2 hR1_2 hR2_2 hR3_2 hM16_2 hE2_2 hSpills_2 ?_)
            intro idx hlt hO1 hO2 hO3 hO4 hO5
            have h21 := hClean21 idx hlt hO1 hO3 hO4 hO5
            have h10 : stack1[idx]? = stack0[idx]? :=
              updateSlice_getElem?_outside (by omega) (by omega)
            exact h21.trans h10

/-! ## Section 9: Pure Math Glue & Top-Level `kyberDecV5_reencV_ok` -/

private theorem reencVPoly16_eq_vEncPostPoly16 (inv16 e2_16 m16 : Poly16) :
    Decaps768ReencVPure.reencVPoly16 inv16 e2_16 m16 =
      Ntt1024InvBase.vEncPostPoly16 inv16 e2_16 m16 := by
  apply Array.ext
  · simp [Decaps768ReencVPure.reencVPoly16, Ntt1024InvBase.vEncPostPoly16]
  · intro i hi1 hi2
    simp only [Decaps768ReencVPure.reencVPoly16, Ntt1024InvBase.vEncPostPoly16, Array.getElem_ofFn]
    congr 1; bv_solve

private theorem decodeAndDecompress1_represents (m' : List (BitVec 8)) :
    HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents
      ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c)
      (decodeAndDecompress 1 m') :=
  (HookDischarge.CryptoMlKem.Poly.Compress.decodeAndDecompress_poly16_spec m' (Or.inl rfl)
    (fun i hi => HookDischarge.CryptoMlKem.Poly.Serialize.Decode1.byteDecodeRaw_lt_two_pow 1 (by omega) m' i hi)).2

private theorem polyAdd_size_256 (a b : Poly) : (polyAdd a b).size = 256 := by
  unfold polyAdd; exact Array.size_ofFn

private theorem reencV_ser5_eq_compressAndEncode
    {t0 t1 t2 t3 r0 r1 r2 r3 e2 : Poly16} {ft0 ft1 ft2 ft3 fr0 fr1 fr2 fr3 fe2 : Poly}
    {m' : List (BitVec 8)}
    (ht0_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 t0)
    (ht1_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 t1)
    (ht2_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 t2)
    (ht3_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 t3)
    (hr0_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 r0)
    (hr1_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 r1)
    (hr2_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 r2)
    (hr3_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 r3)
    (he2_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 2 e2)
    (ht0_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents t0 ft0)
    (ht1_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents t1 ft1)
    (ht2_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents t2 ft2)
    (ht3_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents t3 ft3)
    (hr0_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents r0 fr0)
    (hr1_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents r1 fr1)
    (hr2_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents r2 fr2)
    (hr3_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents r3 fr3)
    (he2_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents e2 fe2) :
    let dot := dot4Poly16 t0 t1 t2 t3 r0 r1 r2 r3
    let inv16 := CryptoGames.MLKEM.neonInvNttMontgomery16 dot
    let m16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
    let vOut := Decaps768ReencVPure.reencVPoly16 inv16 e2 m16
    ser5DoneBytes vOut 16 =
      compressAndEncode 5
        (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3])) fe2)
          (decodeAndDecompress 1 m')) := by
  intro dot inv16 m16 vOut
  have hDot : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 8704 dot ∧
      HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresentsMontInv dot
        (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3]) :=
    HookDischarge.CryptoMlKem.Poly.NttMul.neonVecDotNtt4_spec
      (fa := #[ft0, ft1, ft2, ft3]) (fb := #[fr0, fr1, fr2, fr3])
      ht0_b ht1_b ht2_b ht3_b hr0_b hr1_b hr2_b hr3_b
      ht0_r ht1_r ht2_r ht3_r hr0_r hr1_r hr2_r hr3_r
  have hCan := HookDischarge.CryptoMlKem.Poly.InvNtt.vecDotNtt_canonical 4
    #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3]
  have hVSpec := Ntt1024InvBase.vEncPostPoly16_spec hDot.1 hDot.2 hCan he2_b he2_r
    (KyberEncapsUV2a.decodeAndDecompress1_bounded1665 m') (decodeAndDecompress1_represents m')
  have hVEq : vOut = Ntt1024InvBase.vEncPostPoly16 inv16 e2 m16 :=
    reencVPoly16_eq_vEncPostPoly16 inv16 e2 m16
  have hVSize : vOut.size = 256 := by rw [hVEq]; exact Ntt1024InvBase.vEncPostPoly16_size _ _ _
  have hB2P : bytesToPoly16 (poly16ToBytes vOut) = vOut :=
    Encaps2Defs.bytesToPoly16_poly16ToBytes hVSize
  rw [ser5DoneBytes_16_eq_chunkPrefixBytes]
  have hFlat := Ntt1024SerBase.compressChunkVec_flatten_eq_compressAndEncode (d := 5)
    (Or.inr (Or.inl rfl)) (inBytes := poly16ToBytes vOut)
    (f := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3])) fe2)
      (decodeAndDecompress 1 m'))
    (polyAdd_size_256 _ _)
    (by rw [hB2P, hVEq]; exact Ntt1024SerBase.polyBounded16_imp_compress_bounds (by omega) hVSpec.1)
    (by rw [hB2P, hVEq]; exact hVSpec.2)
  rw [hB2P] at hFlat
  exact hFlat

/-- **Wave 4C Phase 8 (`b333..b381 → ret`)** for `neon::kyber_decapsulate`
    (`mlkemV5KyberDec_l1` under `keptAllocaPlan 34800`).

    From block `333` with `kyberDecB333Args (ab 0)` (`[ab 0 + 12480#64, ab 0 + 34864#64]`):
    1. `b333..b338 → b339`: copies `rHat[0..3]` (`26448..28496 → 14560..16608`), gathers scattered
       `e2` (`1600..2080`, `2096..2112`, `2128..2144 → 33136..33648`), decompresses spilled `m'`
       (`0..128 → 26448..26960`), loads `ctPtr` (`136..144`), and zeroes the dot accumulator.
    2. `b339..b346 → b347`: rank-4 NTT dot product `dot = tHat · rHat` (`12480..14528` ×
       `14560..16608 → 28496..29008`).
    3. `b347..b375 → b376`: 7-layer NEON InvNTT (`28496..29008 → 32624..33136`).
    4. `b376..b379 → b380`: `v' = Barrett(InvNTT(tHat · rHat) + e2 + decompress_1(m'))` and
       Compress5/Serialize5 writing `ct2'` (`160` B) into `26240..26400`.
    5. `b380..b381 → ret`: copies `ct' = ct1' ++ ct2'` (`24832..26400 → 30576..32144`), computes
       `H(ct) = SHA3-256(ct)` (`sym 50`), `ssRej = SHAKE-256(kRejPre ‖ H(ct), 32)` (`sym 16`),
       `ssGood = SHAKE-256(kBar' ‖ H(ct), 32)` (`sym 16`), invokes
       `compare_ciphertexts_select_shared_secret_in_constant_time` (`sym 51`, `ccId 4`, `n = 49`)
       writing `if ctBs == ct1' ++ ct2' then ssGood else ssRej` (`32` B) to `sretPtr` (from
       `128..136`), reclaims `ptsTo (ab 0) .full _` to `|==> planKeptRes (keptAllocaPlan 34800) ab`,
       and returns `[]`. -/
public theorem kyberDecV5_reencV_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr ctPtr zetasPtr : BitVec 64} {dqCt dqZ dq48 dq49 : Dfrac}
    {t0 t1 t2 t3 r0 r1 r2 r3 e2 : Poly16}
    {ft0 ft1 ft2 ft3 fr0 fr1 fr2 fr3 fe2 : Poly}
    {m' ctBs ct1' kBar' kRejPre stack0 : List (BitVec 8)} {F : SepProp}
    (hCalls : KyberDecReencVCallsOk envCtx dqCt)
    (hSym8 : envCtx.symAddr 8 = zetasPtr + 134#64)
    (hSym10 : envCtx.symAddr 10 = zetasPtr + 248#64)
    (hSym12 : envCtx.symAddr 12 = zetasPtr + 124#64)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCtPtrBnd : ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 34800)
    (hmLen : m'.length = 32)
    (hCtLen : ctBs.length = 1568)
    (hCt1'Len : ct1'.length = 1408)
    (hKBarLen : kBar'.length = 32)
    (hKRejLen : kRejPre.length = 32)
    (hMSpill0 : (stack0.drop 0).take 128 = kyberDecMSpillBytes m')
    (hSret0 : (stack0.drop 128).take 8 = leBytes64 sretPtr)
    (hCtPtr0 : (stack0.drop 136).take 8 = leBytes64 ctPtr)
    (hOff2150 : (stack0.drop 144).take 16 = cst16_off2150Atom.bytes)
    (hOff2140 : (stack0.drop 160).take 16 = cst16_off2140Atom.bytes)
    (hE2_0 : (stack0.drop 1600).take 480 = (poly16ToBytes e2).take 480)
    (hE2_30 : (stack0.drop 2096).take 16 = ((poly16ToBytes e2).drop 480).take 16)
    (hE2_31 : (stack0.drop 2128).take 16 = ((poly16ToBytes e2).drop 496).take 16)
    (hKBar0 : (stack0.drop 2624).take 32 = kBar')
    (hT0 : (stack0.drop 12480).take 512 = poly16ToBytes t0)
    (hT1 : (stack0.drop 12992).take 512 = poly16ToBytes t1)
    (hT2 : (stack0.drop 13504).take 512 = poly16ToBytes t2)
    (hT3 : (stack0.drop 14016).take 512 = poly16ToBytes t3)
    (hCt1'0 : (stack0.drop 24832).take 1408 = ct1')
    (hR0 : (stack0.drop 26448).take 512 = poly16ToBytes r0)
    (hR1 : (stack0.drop 26960).take 512 = poly16ToBytes r1)
    (hR2 : (stack0.drop 27472).take 512 = poly16ToBytes r2)
    (hR3 : (stack0.drop 27984).take 512 = poly16ToBytes r3)
    (hKRej0 : (stack0.drop 34560).take 32 = kRejPre)
    (ht0_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 t0)
    (ht1_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 t1)
    (ht2_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 t2)
    (ht3_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 t3)
    (hr0_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 r0)
    (hr1_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 r1)
    (hr2_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 r2)
    (hr3_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 4095 r3)
    (he2_b : HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 2 e2)
    (ht0_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents t0 ft0)
    (ht1_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents t1 ft1)
    (ht2_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents t2 ft2)
    (ht3_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents t3 ft3)
    (hr0_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents r0 fr0)
    (hr1_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents r1 fr1)
    (hr2_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents r2 fr2)
    (hr3_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents r3 fr3)
    (he2_r : HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents e2 fe2)
    (hPost :
      let ct2' := compressAndEncode 5
        (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3])) fe2)
          (decodeAndDecompress 1 m'))
      let hCt := sha3_256List ctBs
      let ssGood := shake256List 32 (kBar' ++ hCt)
      let ssRej := shake256List 32 (kRejPre ++ hCt)
      (ptsTo ctPtr dqCt ctBs ∗
       ptsTo sretPtr .full (if ctBs == ct1' ++ ct2' then ssGood else ssRej) ∗
       kyberDecReencVRoSep envCtx zetasPtr dqZ dq48 dq49 ∗ F) ⊢ post []) :
    (ptsTo (ab 0) .full stack0 ∗
     ptsTo ctPtr dqCt ctBs ∗
     ptsToUninit sretPtr 32 ∗
     kyberDecReencVRoSep envCtx zetasPtr dqZ dq48 dq49 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800) post tailPost
        333 (kyberDecB333Args (ab 0)) (initRegs (keptAllocaPlan 34800)) := by
  -- 1. Phase 8A: b333..b338 → b339
  refine Entails.trans (Q := ptsTo (ab 0) .full stack0 ∗
      ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗
      (ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗
       ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
       ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F))
    (by dsimp only [kyberDecReencVRoSep]; sep_perm) ?_
  refine step_b333_to_b339 hCalls hAb hLen0 hmLen hMSpill0 hCtPtr0 hE2_0 hE2_30 hE2_31
    hR0 hR1 hR2 hR3 ?_
  intro stack1 _ hLen1 hR0_1 hR1_1 hR2_1 hR3_1 hM16_1 hE2_1 hSp1 hCl10
  let m16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
  have hPres1 : ∀ {off len : Nat} {val : List (BitVec 8)},
      off + len ≤ 34800 →
      (off + len ≤ 2352 ∨ 2560 ≤ off) → (off + len ≤ 14560 ∨ 16608 ≤ off) →
      (off + len ≤ 26448 ∨ 26960 ≤ off) → (off + len ≤ 28496 ∨ 29008 ≤ off) →
      (off + len ≤ 33136 ∨ 33648 ≤ off) →
      (stack0.drop off).take len = val → (stack1.drop off).take len = val := by
    intro off len val hB h1 h2 h3 h4 h5 hEq
    rw [← hEq]; apply slice_eq_of_getElem?; intro j hj
    exact hCl10 (off + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hT0_1 := hPres1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hT0
  have hT1_1 := hPres1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hT1
  have hT2_1 := hPres1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hT2
  have hT3_1 := hPres1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hT3
  -- 2. Phase 8B: b339..b346 → b347
  rw [hSym8]
  refine Entails.trans (Q := ptsTo (ab 0) .full stack1 ∗
      ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗
      (ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗
       ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
       ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F))
    (by sep_perm) ?_
  refine step_b339_to_b347 hLen1 hSp1 hT0_1 hT1_1 hT2_1 hT3_1 hR0_1 hR1_1 hR2_1 hR3_1 ?_
  intro stack2 hLen2 hDot2 hCl21
  let dot := dot4Poly16 t0 t1 t2 t3 r0 r1 r2 r3
  have hDotSz : dot.size = 256 := dot4Poly16_size _ _ _ _ _ _ _ _
  have hPres2 : ∀ {off len : Nat} {val : List (BitVec 8)},
      off + len ≤ 34800 →
      (off + len ≤ 2352 ∨ 2560 ≤ off) → (off + len ≤ 28496 ∨ 29008 ≤ off) →
      (off + len ≤ 30576 ∨ 31088 ≤ off) →
      (stack1.drop off).take len = val → (stack2.drop off).take len = val := by
    intro off len val hB h1 h2 h3 hEq
    rw [← hEq]; apply slice_eq_of_getElem?; intro j hj
    exact hCl21 (off + j) (by omega) (by omega) (by omega) (by omega)
  have hOff2150_2 : (stack2.drop 144).take 16 = cst16_off2150Atom.bytes :=
    hPres2 (by omega) (by omega) (by omega) (by omega)
      (hPres1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hOff2150)
  have hOff2140_2 : (stack2.drop 160).take 16 = cst16_off2140Atom.bytes :=
    hPres2 (by omega) (by omega) (by omega) (by omega)
      (hPres1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hOff2140)
  have hOff32_2 : (stack2.drop 144).take 32 = cst16_off2150Atom.bytes ++ cst16_off2140Atom.bytes :=
    slice_concat hOff2150_2 hOff2140_2
  -- 3. Phase 8C: b347..b350 → b351
  let p1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true dot).1
  let p2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1
  obtain ⟨R3, hSp3, hMg3⟩ := ptsTo_update_disjoint1 (ab 0) stack2 (poly16ToBytes p2) 144 32 28496
    (by omega) (by simp [hLen2]) (by omega)
  have hRo144Split : ptsTo (ab 0 + 144#64) .full (cst16_off2150Atom.bytes ++ cst16_off2140Atom.bytes) =
      ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
      ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes := by
    rw [ptsTo_append (by decide)]
    have hL : cst16_off2150Atom.bytes.length = 16 := by decide
    rw [hL, bv64_add_ofNat_eq (ab 0) (c := 160) rfl]
  rw [hOff32_2, hRo144Split, poly16ToBytes_length, hDot2] at hSp3
  rw [hOff32_2, hRo144Split] at hMg3
  refine Entails.trans (Q := ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
      ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
      ptsTo (ab 0 + 28496#64) .full (poly16ToBytes dot) ∗
      ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗
      (R3 ∗ ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗
       ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
       ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F))
    (by rw [hSp3]; sep_perm) ?_
  refine step_b347_to_b351 hDotSz hSym10 hSym12 ?_
  let stack3 := updateSlice stack2 28496 (poly16ToBytes p2)
  have hLen3 : stack3.length = 34800 := by
    dsimp only [stack3]; rw [updateSlice_length (by simp [hLen2]), hLen2]
  have hP2_3 : (stack3.drop 28496).take 512 = poly16ToBytes p2 :=
    updateSlice_slice_eq (poly16ToBytes_length _) (by simp [hLen2])
  -- 4. Phase 8D: b351..b375 → b376
  refine Entails.trans (Q := ptsTo (ab 0) .full stack3 ∗
      (ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗
       ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗
       ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
       ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F))
    (by rw [← hMg3]; sep_perm) ?_
  refine step_b351_to_b376 hDotSz hCalls hAb hLen3 hP2_3 ?_
  intro stack4 hLen4 hInv4 hCl43
  let inv16 := CryptoGames.MLKEM.neonInvNttMontgomery16 dot
  have hPres4 : ∀ {off len : Nat} {val : List (BitVec 8)},
      off + len ≤ 34800 →
      (off + len ≤ 2448 ∨ 2560 ≤ off) → (off + len ≤ 28496 ∨ 29008 ≤ off) →
      (off + len ≤ 32624 ∨ 33136 ≤ off) →
      (stack2.drop off).take len = val → (stack4.drop off).take len = val := by
    intro off len val hB h1 h2 h3 hEq
    rw [← hEq]; apply slice_eq_of_getElem?; intro j hj
    have h43 := hCl43 (off + j) (by omega) (by omega) (by omega) (by omega)
    have h32 : stack3[off + j]? = stack2[off + j]? :=
      updateSlice_getElem?_outside (by simp [hLen2]) (by simp; omega)
    exact h43.trans h32
  have hM16_4 : (stack4.drop 26448).take 512 = poly16ToBytes m16 :=
    hPres4 (by omega) (by omega) (by omega) (by omega) (hPres2 (by omega) (by omega) (by omega) (by omega) hM16_1)
  have hE2_4 : (stack4.drop 33136).take 512 = poly16ToBytes e2 :=
    hPres4 (by omega) (by omega) (by omega) (by omega) (hPres2 (by omega) (by omega) (by omega) (by omega) hE2_1)
  have hInvE2_4 : (stack4.drop 32624).take 1024 = poly16ToBytes inv16 ++ poly16ToBytes e2 :=
    slice_concat hInv4 hE2_4
  -- 5. Phase 8E part 1: b376 → b377
  let vOut := Decaps768ReencVPure.reencVPoly16 inv16 e2 m16
  obtain ⟨R4, hSp4, hMg4⟩ := ptsTo_update_disjoint1 (ab 0) stack4 (poly16ToBytes vOut ++ poly16ToBytes e2)
    26448 512 32624 (by omega) (by simp [hLen4]) (by omega)
  have hVE2Split : ∀ (a : Poly16),
      ptsTo (ab 0 + 32624#64) .full (poly16ToBytes a ++ poly16ToBytes e2) =
      ptsTo (ab 0 + 32624#64) .full (poly16ToBytes a) ∗ ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2) := by
    intro a; rw [ptsTo_append (by simp), poly16ToBytes_length, bv64_add_ofNat_eq (ab 0) (c := 33136) rfl]
  simp only [List.length_append, poly16ToBytes_length, show 512 + 512 = 1024 by rfl] at hSp4
  rw [hM16_4, hInvE2_4, hVE2Split inv16] at hSp4
  rw [hM16_4, hVE2Split vOut] at hMg4
  refine Entails.trans (Q := ptsTo (ab 0 + 32624#64) .full (poly16ToBytes inv16) ∗
      ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
      ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2) ∗
      (R4 ∗ ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗
       ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗
       ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
       ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F))
    (by rw [hSp4]; sep_perm) ?_
  refine step_b376_to_b377 ?_
  let stack5 := updateSlice stack4 32624 (poly16ToBytes vOut ++ poly16ToBytes e2)
  have hLen5 : stack5.length = 34800 := by
    dsimp only [stack5]; rw [updateSlice_length (by simp [hLen4]), hLen4]
  have hVOut5 : (stack5.drop 32624).take 512 = poly16ToBytes vOut := by
    have h1024 : (stack5.drop 32624).take 1024 = poly16ToBytes vOut ++ poly16ToBytes e2 :=
      updateSlice_slice_eq (by simp) (by simp [hLen4])
    have := congrArg (fun l => l.take 512) h1024
    rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' (by simp)] at this
    exact this
  have hCt1'_5 : (stack5.drop 24832).take 1408 = ct1' := by
    rw [updateSlice_slice_disjoint (by simp [hLen4]) (by simp)]
    exact hPres4 (by omega) (by omega) (by omega) (by omega)
      (hPres2 (by omega) (by omega) (by omega) (by omega)
        (hPres1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hCt1'0))
  let ct2Old := (stack5.drop 26240).take 160
  have hCt2OldLen : ct2Old.length = 160 := by simp [ct2Old, hLen5]
  have hCtOld5 : (stack5.drop 24832).take 1568 = ct1' ++ ct2Old :=
    slice_concat hCt1'_5 (rfl : (stack5.drop (24832 + 1408)).take 160 = ct2Old)
  -- 6. Phase 8E part 2: b377..b379 → b380
  let ct2' := ser5DoneBytes vOut 16
  have hCt2'Len : ct2'.length = 160 := ser5DoneBytes_length vOut 16 (by omega)
  obtain ⟨R5, hSp5, hMg5⟩ := ptsTo_update_disjoint1_lo (ab 0) stack5 (ct1' ++ ct2') 24832 32624 512
    (by simp [hCt1'Len, hCt2'Len]) (by omega) (by omega)
  simp only [List.length_append, hCt1'Len, hCt2'Len, show 1408 + 160 = 1568 by rfl] at hSp5
  rw [hCtOld5, hVOut5] at hSp5
  rw [hVOut5] at hMg5
  refine Entails.trans (Q := ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
      ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vOut) ∗
      ptsTo (ab 0 + 24832#64) .full (ct1' ++ ct2Old) ∗
      (R5 ∗ ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗
       ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗
       ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F))
    (by
      change (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vOut) ∗
              ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
              ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2) ∗ _) ⊢ _
      refine Entails.trans (Q := (ptsTo (ab 0 + 26448#64) .full (poly16ToBytes m16) ∗
          (ptsTo (ab 0 + 32624#64) .full (poly16ToBytes vOut) ∗
           ptsTo (ab 0 + 33136#64) .full (poly16ToBytes e2)) ∗ R4) ∗
          (ptsTo zetasPtr dqZ Ntt1024Rodata.zetaAtom.bytes ∗
           ptsTo (envCtx.symAddr 48) dq48 cst16_off2330Atom.bytes ∗
           ptsTo (envCtx.symAddr 49) dq49 cst8_off130Atom.bytes ∗
           ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗ F)) (by sep_perm) ?_
      rw [hMg4, hSp5]; sep_perm) ?_
  refine step_b377_to_b380 hCt1'Len hCt2OldLen _ ?_
  let stack6 := updateSlice stack5 24832 (ct1' ++ ct2')
  have hLen6 : stack6.length = 34800 := by
    dsimp only [stack6]; rw [updateSlice_length (by simp [hCt1'Len, hCt2'Len, hLen5]), hLen5]
  have hCt'6 : (stack6.drop 24832).take 1568 = ct1' ++ ct2' :=
    updateSlice_slice_eq (by simp [hCt1'Len, hCt2'Len]) (by simp [hLen5])
  have hPres6 : ∀ {off len : Nat} {val : List (BitVec 8)},
      off + len ≤ 34800 →
      (off + len ≤ 2352 ∨ 2560 ≤ off) → (off + len ≤ 14560 ∨ 16608 ≤ off) →
      (off + len ≤ 24832 ∨ 26960 ≤ off) → (off + len ≤ 28496 ∨ 29008 ≤ off) →
      (off + len ≤ 30576 ∨ 31088 ≤ off) → (off + len ≤ 32624 ∨ 33648 ≤ off) →
      (stack0.drop off).take len = val → (stack6.drop off).take len = val := by
    intro off len val hB h1 h2 h3 h4 h5 h6 hEq
    rw [updateSlice_slice_disjoint (by simp [hCt1'Len, hCt2'Len, hLen5]) (by simp [hCt1'Len, hCt2'Len]; omega)]
    rw [updateSlice_slice_disjoint (by simp [hLen4]) (by simp; omega)]
    exact hPres4 (by omega) (by omega) (by omega) (by omega)
      (hPres2 (by omega) (by omega) (by omega) (by omega)
        (hPres1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hEq))
  have hSret6 : (stack6.drop 128).take 8 = leBytes64 sretPtr :=
    hPres6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hSret0
  have hKBar6 : (stack6.drop 2624).take 32 = kBar' :=
    hPres6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hKBar0
  have hKRej6 : (stack6.drop 34560).take 32 = kRejPre :=
    hPres6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hKRej0
  -- 7. Phase 8F: b380..b381 → ret
  refine Entails.trans (Q := ptsTo (ab 0) .full stack6 ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32 ∗
      (kyberDecReencVRoSep envCtx zetasPtr dqZ dq48 dq49 ∗ F))
    (by dsimp only [kyberDecReencVRoSep]; rw [← hMg5]; sep_perm) ?_
  refine step_b380_to_ret hCalls hAb hCtPtrBnd hLen6 hCtLen (by simp [hCt1'Len, hCt2'Len])
    hKBarLen hKRejLen hSret6 hKBar6 hCt'6 hKRej6 ?_
  have hCt2Eq : ct2' = compressAndEncode 5
      (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3])) fe2)
        (decodeAndDecompress 1 m')) :=
    reencV_ser5_eq_compressAndEncode ht0_b ht1_b ht2_b ht3_b hr0_b hr1_b hr2_b hr3_b he2_b
      ht0_r ht1_r ht2_r ht3_r hr0_r hr1_r hr2_r hr3_r he2_r
  dsimp only
  rw [hCt2Eq]
  exact hPost

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencV
