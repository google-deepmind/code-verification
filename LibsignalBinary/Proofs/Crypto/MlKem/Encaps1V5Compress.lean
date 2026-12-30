/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps1DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Phase 6 (`b231..b240` → `ret`) for `mlkem768::incremental::encapsulate1_serialized`

Verifies the tail of `mlkemV5Encaps1_l1` (`keptAllocaPlan 16896`) from block `231` through return:
1. `b231`: copies `u[0..2]` (`0x8b0..0xeb0` → `0x10e0..0x16e0`) and stores 4 NEON `compress_10` constants.
2. `b232..b235` (outer loop `i = 0, 1, 2`): stages `u[i]`, runs the 16-iteration NEON `compress_10 +
   serialize_10` loop (`b234`, `16 × 20` B = `320` B), and copies `ct1[i]` to `0x2cd0 + 320 * i`.
3. `b236..b237`: assembles `EncapsState` (`rHat[0..2] ++ e2 ++ randBytes`, `2080` B) at `0x8b0`, stages
   `ct1` (`960` B) at `0x1ad0` and `ss` (`32` B) at `0x36c0`, and calls `EncapsState::to_bytes` (`sym 36`).
4. `b239..b240`: writes `ss` (`32` B) to `ssPtr`, copies `ct1` (`960` B) to `sretPtr + 1`, writes tag `0#8`
   to `sretPtr`, returns via `b240`, and reclaims the `16896`-byte stack alloca.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Compress
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails SepProp bupd_frame_r bupd_intro emp emp_sepConj ptsTo ptsToUninit
  ptsToUninit_split ptsTo_append ptsTo_uninit_of_full pure_elim sepConj_emp sepConj_mono_left
  sepConj_mono_right sepImp_elim sepImp_intro)
open AtomSep.Pure (leBytes128_length leBytes128_word128OfBytesLE)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly compressCoeff compressAndEncode)
open GeneratedLean.VDec.MlKemV5Encaps1Decomp (mlkemV5Encaps1_l1)
open ProofLib.V4 (AllocaId BlockId MemW Op SymId V4CallSpec Val envGet envGetList)
open ProofLib.Arm64.V4 (Arm64CallCfg Arm64EnvCtx arm64V4Arch)
open ProofLib.Core.V5 (BufCell BufFuncMReaches BufMem BufReaches FuncM Mem2RegPlan PromotedOp RegEnv
  StepOutcome allSlotPartitions checkMem2Reg evalPromotedBlockStep evalPromotedBlockStep_of_eq
  evalPromotedOps evalPromotedTerm interpBufMem planKeptRes promoteBlock promoteBlock_ops_empty
  promoteFn slotKeptRes updateBytes wpFuncM_bind wpFuncM_of_bufFuncMReaches)
open ProofLib.Arm64.V5 (arm64BufRawSem arm64WpFuncM arm64WpFuncM_call arm64WpFuncM_ret
  arm64WpPromotedBlock arm64WpPromotedBlock_of_bufReaches arm64WpPromotedBlock_step
  interpBufMem_arm64_init interpBufMem_arm64_nil interpBufMem_arm64_uninit)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes (
  encapsStateBytes encapsStateBytes_eq_append encapsStateBytes_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 dup8x16 lane8 lane16 lane64 lane16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdCmltZero8h simdExt16b simdSli2d simdSli4s simdSqdmulh4s
  simdTrn1_4s simdTrn1_8h simdTrn2_4s simdTrn2_8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonCompress8h lane16_neonCompress8h neonCompressLane16_of_mod neonCompressLane16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeHalf byteEncodeChunk_eq_append_half byteEncodeChunkVec_eq_append_half
  compressAndEncode_eq_flatten_chunks)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh (
  neonSerialize10Bytes neonSerialize10Bytes_eq neonSerialize10Half neonSerialize10Mix unpack32)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup4x32 simdAdd4s simdShl4s simdUshr4s)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  e2RevBytesFrom e2RevBytesFrom_length poly16VecBytes poly16VecBytes_eq_centered
  poly16VecBytes_length polyBounded16_mono vecs128Bytes vecs128BytesFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase (
  leBytes128_pair_eq_32 ser10ChunkAt ser10ChunkAt_length ser10_compress_eq ser10_mix_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymBuf SymBuf.Matches SymBufsMatch SymVal bufFuncMReaches_of_stepMlKemOps
  bufReaches_keptAllocaPlan disjointRange envGetList_map_symVal envGet_map_symVal
  evalMlKemRaw evalPromotedOps_append_bind extractVals keptAllocaPlan stepMlKemOp
  stepMlKemOps stepMlKemPure strictHead symBufsMatch_cons symBufsMatch_cons_elim
  symBufsMatch_nil symBufsMatch_nil_elim symEnvGet)

/-! ## 1. Public Callee Contracts & Plan Certificates -/

/-- Abstract `memcpy(dst, src, n)` contract at `(sym := 2, ccId := 1)` overwriting initialized `dst`. -/
@[expose] def Encaps1MemcpyFullOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (n : Nat) (dstBs srcBs : List (BitVec 8)),
    dstBs.length = n → srcBs.length = n → n < 2 ^ 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + n ≤ 2 ^ 64 → src.toNat + n ≤ 2 ^ 64 →
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝)

/-- Abstract `memcpy(dst, src, 960)` contract at `(sym := 2, ccId := 1)` writing into uninit `dst`. -/
@[expose] def Encaps1MemcpyUninit960Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (srcBs : List (BitVec 8)),
    srcBs.length = 960 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + 960 ≤ 2 ^ 64 → src.toNat + 960 ≤ 2 ^ 64 →
        (ptsToUninit dst 960 ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 960#64]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 960#64] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝)

/-- Abstract `EncapsState::to_bytes(src, dst, len)` contract at `(sym := 36, ccId := 1)`
    matching `PolyNeon.encapsStateToBytesSpec .full esBytes` for `2080 ≤ len.toNat`. -/
@[expose] def Encaps1ToBytesOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (esBytes : List (BitVec 8)),
    esBytes.length = 2080 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 36 1 spec ∧
      (∀ src dst len : BitVec 64,
        2080 ≤ len.toNat →
        (ptsTo src .full esBytes ∗ ptsToUninit dst 2080) ⊢
          spec.pre [.int .w64 src, .int .w64 dst, .int .w64 len]) ∧
      (∀ src dst len : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 src, .int .w64 dst, .int .w64 len] rets ⊢
          ⌜rets = [.int .w64 0xff#64]⌝ ∗ ptsTo src .full esBytes ∗ ptsTo dst .full esBytes)

private theorem checkMem2Reg_encaps1Plan :
    checkMem2Reg mlkemV5Encaps1_l1 (keptAllocaPlan 16896) = true := rfl

private theorem planKeptRes_encaps1Plan (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab =
      ptsToUninit (ab 0) 16896 := by
  have hPart : allSlotPartitions mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) =
      [(0, [.kept 0 0 16896])] := rfl
  rw [planKeptRes, hPart]
  simp [slotKeptRes, sepConj_emp]

/-! ## 2. Pure Byte-Slice, Write-Log (`stepBufLog`), & Generic Stack `memcpy` Helpers -/

private theorem drop_take_sub (bs : List (BitVec 8)) (a b n m : Nat) (h : b + m ≤ n) :
    (((bs.drop a).take n).drop b).take m = (bs.drop (a + b)).take m := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem slice_append_split (bs : List (BitVec 8)) (off n m : Nat) :
    (bs.drop off).take (n + m) = (bs.drop off).take n ++ (bs.drop (off + n)).take m := by
  rw [List.take_add, List.drop_drop]

private theorem list_eq_of_chunks (bs cs : List (BitVec 8)) (k n : Nat)
    (hb : bs.length = n * k) (hc : cs.length = n * k)
    (hChunk : ∀ j < n, (bs.drop (k * j)).take k = (cs.drop (k * j)).take k) : bs = cs := by
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  by_cases hk : k = 0
  · subst hk; omega
  · have hq : i / k < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hr : i % k < k := Nat.mod_lt i (Nat.pos_of_ne_zero hk)
    have hEq := congrArg (fun l => l[i % k]?) (hChunk (i / k) hq)
    rw [List.getElem?_take_of_lt hr, List.getElem?_take_of_lt hr, List.getElem?_drop, List.getElem?_drop,
        Nat.div_add_mod i k, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hEq
    exact Option.some.inj hEq

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat} (hR : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes; simp only [List.length_append, List.length_take, List.length_drop]; omega

private theorem updateBytes_slice_eq {bs patch : List (BitVec 8)} {off : Nat} (hR : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  unfold updateBytes
  have hT : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append, hT, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_left' rfl]

private theorem updateBytes_slice_disjoint {bs patch : List (BitVec 8)} {off off' len' : Nat}
    (hR : off + patch.length ≤ bs.length) (hD : off' + len' ≤ off ∨ off + patch.length ≤ off') :
    ((updateBytes bs off patch).drop off').take len' = (bs.drop off').take len' := by
  unfold updateBytes; have hT : (bs.take off).length = off := by simp; omega
  rcases hD with hL | hG
  · rw [List.append_assoc, List.drop_append, show off' - (bs.take off).length = 0 by omega,
        List.take_append, show ((bs.take off).drop off').length = off - off' by simp; omega,
        show len' - (off - off') = 0 by omega, List.take_zero, List.append_nil,
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.drop_append, show (bs.take off ++ patch).length = off + patch.length by simp [hT],
        List.drop_eq_nil_of_le (by simp [hT]; omega), List.nil_append,
        List.drop_drop, show off + patch.length + (off' - (off + patch.length)) = off' by omega]

private def applyWrites (writes : List (Nat × MemW × Val)) (bs : List (BitVec 8)) : List (BitVec 8) :=
  writes.foldr (fun p acc => updateBytes acc p.1 (Val.encodeLE p.2.1 p.2.2)) bs

private theorem applyWrites_length {writes : List (Nat × MemW × Val)} {bs : List (BitVec 8)}
    (hB : ∀ p ∈ writes, p.1 + p.2.1.bytes ≤ bs.length) : (applyWrites writes bs).length = bs.length := by
  induction writes with
  | nil => rfl
  | cons p rest ih =>
      have hRest := ih fun q hq => hB q (List.mem_cons_of_mem p hq)
      have hp : p.1 + (Val.encodeLE p.2.1 p.2.2).length ≤ (applyWrites rest bs).length := by
        rw [Val.encodeLE_length, hRest]; exact hB p List.mem_cons_self
      exact (updateBytes_length hp).trans hRest

private theorem applyWrites_slice_disjoint {writes : List (Nat × MemW × Val)} {bs : List (BitVec 8)} {off len : Nat}
    (hB : ∀ p ∈ writes, p.1 + p.2.1.bytes ≤ bs.length)
    (hD : ∀ p ∈ writes, off + len ≤ p.1 ∨ p.1 + p.2.1.bytes ≤ off) :
    ((applyWrites writes bs).drop off).take len = (bs.drop off).take len := by
  induction writes with
  | nil => rfl
  | cons p rest ih =>
      have hRest := applyWrites_length fun q hq => hB q (List.mem_cons_of_mem p hq)
      have hp : p.1 + (Val.encodeLE p.2.1 p.2.2).length ≤ (applyWrites rest bs).length := by
        rw [Val.encodeLE_length, hRest]; exact hB p List.mem_cons_self
      have hd : off + len ≤ p.1 ∨ p.1 + (Val.encodeLE p.2.1 p.2.2).length ≤ off := by
        rw [Val.encodeLE_length]; exact hD p List.mem_cons_self
      exact (updateBytes_slice_disjoint hp hd).trans
        (ih (fun q hq => hB q (List.mem_cons_of_mem p hq)) (fun q hq => hD q (List.mem_cons_of_mem p hq)))

private theorem applyWrites_slice_disjoint_all {writes : List (Nat × MemW × Val)} {bs : List (BitVec 8)} {off len : Nat}
    (hB : ∀ p ∈ writes, p.1 + p.2.1.bytes ≤ bs.length)
    (hAll : (writes.all fun p => disjointRange off len p.1 p.2.1.bytes) = true) :
    ((applyWrites writes bs).drop off).take len = (bs.drop off).take len :=
  applyWrites_slice_disjoint hB fun p hp => by
    have h1 := List.all_eq_true.mp hAll p hp; simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at h1; exact h1

private theorem applyWrites_slice_head {p : Nat × MemW × Val} {rest : List (Nat × MemW × Val)} {bs : List (BitVec 8)}
    (hB : ∀ q ∈ p :: rest, q.1 + q.2.1.bytes ≤ bs.length) :
    ((applyWrites (p :: rest) bs).drop p.1).take p.2.1.bytes = Val.encodeLE p.2.1 p.2.2 := by
  have hRest := applyWrites_length fun q hq => hB q (List.mem_cons_of_mem p hq)
  simpa [applyWrites, Val.encodeLE_length] using updateBytes_slice_eq (bs := applyWrites rest bs)
    (off := p.1) (patch := Val.encodeLE p.2.1 p.2.2) (by rw [Val.encodeLE_length, hRest]; exact hB p List.mem_cons_self)

private def enc1AllocaMap : AllocaId → Option SymVal | 0 => some (.ptr 0 0) | _ => none

private theorem enc1AllocaMap_sound {ab : AllocaId → BitVec 64} {bases : Nat → BitVec 64}
    (h0 : bases 0 = ab 0) :
    ∀ slot sv, enc1AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
  intro slot sv h; unfold enc1AllocaMap at h; split at h
  · cases h; simp [SymVal.eval, h0]
  · cases h

private theorem strictHead_eq_self {β : Type} (senv : List SymVal) (k : List SymVal → β) :
    strictHead senv k = k senv := by
  cases senv with | nil => rfl | cons sv _ => cases sv <;> rfl

private def stepEnc1Pure (p : ProofLib.V4.CorePureOp) (sargs : List SymVal) : Option SymVal :=
  match p, sargs with
  | .bin .or .w64, [.val (.int .w64 0#64), .ptr i off] => some (.ptr i off)
  | .bin .or .w64, [.ptr i off, .val (.int .w64 0#64)] => some (.ptr i off)
  | _, _ => stepMlKemPure (fun _ => none) enc1AllocaMap p sargs

/-- Symbolic stepper over straight-line / loop-body ops with a chronological write log on buffer 0
    (supporting `.w8`/`.w32`/`.w64`/`.w128` stores without invalidating untouched slices). -/
private def stepBufLog
    (loadFn : Nat → MemW → Nat → Option SymVal) :
    List Op → List SymVal → List (Nat × MemW × Val) →
    Option (List SymVal × List (Nat × MemW × Val))
  | [], senv, writes => some (senv, writes)
  | op :: rest, senv, writes =>
      match op with
      | .pure p argVars =>
          match stepEnc1Pure p (argVars.map (symEnvGet senv)) with
          | some sv => strictHead (sv :: senv) fun senv' => stepBufLog loadFn rest senv' writes
          | none => none
      | .isaRaw id argVars =>
          match (extractVals (argVars.map (symEnvGet senv))).bind (evalMlKemRaw id) with
          | some outs =>
              strictHead (outs.reverse.map .val ++ senv) fun senv' => stepBufLog loadFn rest senv' writes
          | none => none
      | .load w addrVar =>
          match symEnvGet senv addrVar with
          | .ptr i off =>
              if i != 0 || (Nat.ble (off + w.bytes) 16896 &&
                  writes.all (fun p => disjointRange off w.bytes p.1 p.2.1.bytes)) then
                match loadFn i w off with
                | some sv => strictHead (sv :: senv) fun senv' => stepBufLog loadFn rest senv' writes
                | none => none
              else none
          | _ => none
      | .store w addrVar valVar =>
          match symEnvGet senv addrVar, symEnvGet senv valVar with
          | .ptr 0 off, .val v =>
              if Nat.ble (off + w.bytes) 16896 then
                stepBufLog loadFn rest senv ((off, w, v) :: writes)
              else none
          | _, _ => none
      | _ => none

private theorem stepBufLog_writes_bound {loadFn : Nat → MemW → Nat → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {writes0 writes' : List (Nat × MemW × Val)}
    (hStep : stepBufLog loadFn ops senv writes0 = some (senv', writes'))
    (hW0 : ∀ p ∈ writes0, p.1 + p.2.1.bytes ≤ 16896) : ∀ p ∈ writes', p.1 + p.2.1.bytes ≤ 16896 := by
  induction ops generalizing senv writes0 with
  | nil => cases hStep; exact hW0
  | cons op rest ih =>
      cases op <;> simp only [stepBufLog] at hStep <;> try cases hStep
      · split at hStep <;> [rw [strictHead_eq_self] at hStep; cases hStep]; exact ih hStep hW0
      · split at hStep <;> try cases hStep
        split at hStep <;> try cases hStep
        split at hStep <;> [rw [strictHead_eq_self] at hStep; cases hStep]; exact ih hStep hW0
      · split at hStep <;> try cases hStep
        split at hStep <;> try cases hStep
        rename_i hLe; simp only [Nat.ble_eq] at hLe
        exact ih hStep fun p hp => by rcases List.mem_cons.mp hp with rfl | hM; exact hLe; exact hW0 p hM
      · split at hStep <;> [rw [strictHead_eq_self] at hStep; cases hStep]; exact ih hStep hW0

private def constSymBufOfCell : BufCell → SymBuf
  | .init base dq bs => { base := base, len := bs.length, dq := dq, constBytes := some bs }
  | .uninit base len => { base := base, len := len }

private theorem constSymBufs_match (m : BufMem)
    (hInit : ∀ c ∈ m, ∃ base dq bs, c = .init base dq bs ∧ bs.length ≤ 2 ^ 64) :
    SymBufsMatch (m.map constSymBufOfCell) m := by
  induction m with
  | nil => exact symBufsMatch_nil
  | cons c rest ih =>
      rcases hInit c List.mem_cons_self with ⟨base, dq, bs, rfl, hB⟩
      exact symBufsMatch_cons (SymBuf.Matches.init_constBytes hB)
        (ih fun c' hc' => hInit c' (List.mem_cons_of_mem _ hc'))

private theorem constSymBufs_elim {m m' : BufMem}
    (hInit : ∀ c ∈ m, ∃ base dq bs, c = .init base dq bs ∧ bs.length ≤ 2 ^ 64)
    (hM : SymBufsMatch (m.map constSymBufOfCell) m') : m' = m := by
  induction m generalizing m' with
  | nil => exact symBufsMatch_nil_elim hM
  | cons c rest ih =>
      rcases hInit c List.mem_cons_self with ⟨base, dq, bs, rfl, _⟩
      rcases symBufsMatch_cons_elim hM with ⟨c', rest', rfl, hHead, hTail⟩
      rcases hHead with ⟨bs', rfl, _, _, hConst, _⟩
      rw [hConst bs rfl, ih (fun c'' hc'' => hInit c'' (List.mem_cons_of_mem _ hc'')) hTail]
      rfl

private theorem stepBufLog_sound_aux {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} {loadFn : Nat → MemW → Nat → Option SymVal}
    {stack0 : List (BitVec 8)} {roCells : List BufCell} (hStack0 : stack0.length = 16896)
    (hRoInit : ∀ c ∈ roCells, ∃ base dq bs, c = .init base dq bs ∧ bs.length ≤ 2 ^ 64)
    (hBases0 : bases 0 = ab 0)
    (hRoBases : ∀ j c, roCells[j]? = some c → ∃ base dq bs, c = .init base dq bs ∧ base = bases (j + 1))
    (hLoad : ∀ i w off sv, loadFn i w off = some sv →
      ((BufCell.init (ab 0) .full stack0 :: roCells)[i]?).bind
        (fun c => c.read (bases i + BitVec.ofNat 64 off) w) = some (sv.eval bases))
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal} {writes0 writes' : List (Nat × MemW × Val)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hW0 : ∀ p ∈ writes0, p.1 + p.2.1.bytes ≤ 16896)
    (hStep : stepBufLog loadFn ops senv writes0 = some (senv', writes'))
    (hCont : BufFuncMReaches (.init (ab 0) .full (applyWrites writes' stack0) :: roCells)
      (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches (.init (ab 0) .full (applyWrites writes0 stack0) :: roCells)
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  induction ops generalizing senv writes0 with
  | nil => cases hStep; exact hCont
  | cons op ops ih =>
      have hCurLen : (applyWrites writes0 stack0).length = 16896 :=
        (applyWrites_length (by simpa [hStack0] using hW0)).trans hStack0
      let mCur : BufMem := .init (ab 0) .full (applyWrites writes0 stack0) :: roCells
      have hInitCur : ∀ c ∈ mCur, ∃ base dq bs, c = .init base dq bs ∧ bs.length ≤ 2 ^ 64 := fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hR; exact ⟨ab 0, .full, _, rfl, by omega⟩; exact hRoInit c hR
      have hBasesCur : ∀ i sb, (mCur.map constSymBufOfCell)[i]? = some sb → sb.base = bases i := fun i sb hi => by
        rw [List.getElem?_map, Option.map_eq_some_iff] at hi; rcases hi with ⟨c, hc, rfl⟩
        cases i with
        | zero => simp [mCur] at hc; subst hc; exact hBases0.symm
        | succ j => simp [mCur] at hc; rcases hRoBases j c hc with ⟨_, _, _, rfl, hEq⟩; exact hEq
      cases op with
      | pure p argVars =>
          simp only [stepBufLog] at hStep
          cases hP : stepEnc1Pure p (argVars.map (symEnvGet senv)) with
          | none => rw [hP] at hStep; cases hStep
          | some sv =>
              rw [hP] at hStep; dsimp only at hStep; rw [strictHead_eq_self] at hStep
              by_cases hOr0 : ∃ a b i off, p = .bin .or .w64 ∧ argVars = [a, b] ∧
                  ((symEnvGet senv a = .val (.int .w64 0#64) ∧ symEnvGet senv b = .ptr i off) ∨
                   (symEnvGet senv a = .ptr i off ∧ symEnvGet senv b = .val (.int .w64 0#64)))
              · rcases hOr0 with ⟨a, b, i, off, rfl, rfl, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
                · simp only [stepEnc1Pure, List.map_cons, List.map_nil, ha, hb, Option.some.injEq] at hP; subst hP
                  cases off with
                  | zero =>
                      simp only [List.map_cons, List.cons_append, evalPromotedOps, envGetList,
                        envGet_map_symVal, List.map_nil, ha, hb, SymVal.eval, ProofLib.V4.evalCorePureOp,
                        ProofLib.V4.evalBinOp, ProofLib.V4.argAt, List.getD, List.getElem?_cons_zero,
                        List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.zero_or]
                      exact ih hW0 hStep
                  | succ n =>
                      simp only [List.map_cons, List.cons_append, evalPromotedOps, envGetList,
                        envGet_map_symVal, List.map_nil, ha, hb, SymVal.eval, ProofLib.V4.evalCorePureOp,
                        ProofLib.V4.evalBinOp, ProofLib.V4.argAt, List.getD, List.getElem?_cons_zero,
                        List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.zero_or]
                      exact ih hW0 hStep
                · simp only [stepEnc1Pure, List.map_cons, List.map_nil, ha, hb, Option.some.injEq] at hP; subst hP
                  cases off with
                  | zero =>
                      simp only [List.map_cons, List.cons_append, evalPromotedOps, envGetList,
                        envGet_map_symVal, List.map_nil, ha, hb, SymVal.eval, ProofLib.V4.evalCorePureOp,
                        ProofLib.V4.evalBinOp, ProofLib.V4.argAt, List.getD, List.getElem?_cons_zero,
                        List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.or_zero]
                      exact ih hW0 hStep
                  | succ n =>
                      simp only [List.map_cons, List.cons_append, evalPromotedOps, envGetList,
                        envGet_map_symVal, List.map_nil, ha, hb, SymVal.eval, ProofLib.V4.evalCorePureOp,
                        ProofLib.V4.evalBinOp, ProofLib.V4.argAt, List.getD, List.getElem?_cons_zero,
                        List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.or_zero]
                      exact ih hW0 hStep
              · have hMP : stepMlKemPure (fun _ => none) enc1AllocaMap p (argVars.map (symEnvGet senv)) = some sv := by
                  unfold stepEnc1Pure at hP; split at hP
                  · rename_i i off hEq; exfalso
                    rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hEq
                    exact hOr0 ⟨a, b, i, off, rfl, rfl, Or.inl hEq⟩
                  · rename_i i off hEq; exfalso
                    rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hEq
                    exact hOr0 ⟨a, b, i, off, rfl, rfl, Or.inr hEq⟩
                  · exact hP
                have hOne : stepMlKemOps (fun _ => none) enc1AllocaMap [.pure p argVars] senv
                    (mCur.map constSymBufOfCell) = some (sv :: senv, mCur.map constSymBufOfCell) := by
                  simp [stepMlKemOps, stepMlKemOp, hMP]
                rw [show (Op.pure p argVars :: ops).map PromotedOp.orig ++ rest =
                    ([Op.pure p argVars].map PromotedOp.orig) ++ (ops.map .orig ++ rest) from rfl]
                refine bufFuncMReaches_of_stepMlKemOps hBasesCur (fun _ _ h => by cases h)
                  (enc1AllocaMap_sound hBases0) hOne
                  (constSymBufs_match mCur hInitCur) fun m' hM' => ?_
                rw [constSymBufs_elim hInitCur hM']; exact ih hW0 hStep
      | isaRaw id argVars =>
          simp only [stepBufLog] at hStep
          cases hR : (extractVals (argVars.map (symEnvGet senv))).bind (evalMlKemRaw id) with
          | none => rw [hR] at hStep; cases hStep
          | some outs =>
              rw [hR] at hStep; dsimp only at hStep; rw [strictHead_eq_self] at hStep
              have hOne : stepMlKemOps (fun _ => none) enc1AllocaMap [.isaRaw id argVars] senv
                  (mCur.map constSymBufOfCell) = some (outs.reverse.map .val ++ senv, mCur.map constSymBufOfCell) := by
                simp only [Option.bind_eq_some_iff] at hR; rcases hR with ⟨_, hEx, hEv⟩
                simp [stepMlKemOps, stepMlKemOp, hEx, hEv]
              rw [show (Op.isaRaw id argVars :: ops).map PromotedOp.orig ++ rest =
                  ([Op.isaRaw id argVars].map PromotedOp.orig) ++ (ops.map .orig ++ rest) from rfl]
              refine bufFuncMReaches_of_stepMlKemOps hBasesCur (fun _ _ h => by cases h)
                (enc1AllocaMap_sound hBases0) hOne (constSymBufs_match mCur hInitCur) fun m' hM' => ?_
              rw [constSymBufs_elim hInitCur hM']; exact ih hW0 hStep
      | load w addrVar =>
          simp only [stepBufLog] at hStep
          cases hA : symEnvGet senv addrVar <;> rw [hA] at hStep <;> dsimp only at hStep <;> try cases hStep
          rename_i idx off; split at hStep <;> try cases hStep
          rename_i hDisj
          cases hL : loadFn idx w off with
          | none => rw [hL] at hStep; cases hStep
          | some sv =>
              rw [hL] at hStep; dsimp only at hStep; rw [strictHead_eq_self] at hStep
              have hRd0 := hLoad idx w off sv hL; simp only [Option.bind_eq_some_iff] at hRd0
              rcases hRd0 with ⟨c0, hGet0, hRead0⟩
              simp only [List.map_cons, List.cons_append, evalPromotedOps, envGet_map_symVal, hA]
              have hPtrEval : ((SymVal.ptr idx off).eval bases).as64 = bases idx + BitVec.ofNat 64 off := by
                cases off with | zero => simp [SymVal.eval, Val.as64] | succ _ => rfl
              rw [hPtrEval]
              cases idx with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet0; subst hGet0
                  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at hDisj
                  have hReadCur : (BufCell.init (ab 0) .full (applyWrites writes0 stack0)).read
                      (bases 0 + BitVec.ofNat 64 off) w = some (sv.eval bases) := by
                    rw [hBases0] at hRead0 ⊢; rw [BufCell.read_init_at _ _ _ off w (by omega) (by omega)] at hRead0 ⊢
                    rw [applyWrites_slice_disjoint_all (by simpa [hStack0] using hW0) hDisj.2]; exact hRead0
                  exact BufFuncMReaches.load_at (idx := 0) rfl hReadCur (ih hW0 hStep)
              | succ j =>
                  simp only [List.getElem?_cons_succ] at hGet0
                  exact BufFuncMReaches.load_at (idx := j + 1) (by simp [hGet0]) hRead0 (ih hW0 hStep)
      | store w addrVar valVar =>
          cases hA : symEnvGet senv addrVar with
          | ptr idx off =>
              cases idx with
              | succ _ => simp [stepBufLog, hA] at hStep
              | zero =>
                  cases hV : symEnvGet senv valVar with
                  | val v =>
                      simp only [stepBufLog, hA, hV] at hStep; split at hStep <;> try cases hStep
                      rename_i hLe; simp only [Nat.ble_eq] at hLe
                      simp only [List.map_cons, List.cons_append, evalPromotedOps, envGet_map_symVal, hA, hV]
                      have hPtrEval : ((SymVal.ptr 0 off).eval bases).as64 = ab 0 + BitVec.ofNat 64 off := by
                        rw [← hBases0]; cases off with | zero => simp [SymVal.eval, Val.as64] | succ _ => rfl
                      rw [hPtrEval, show (SymVal.val v).eval bases = v from rfl]
                      exact BufFuncMReaches.store_at (idx := 0) rfl
                        (BufCell.write_init_at (ab 0) (applyWrites writes0 stack0) off w v (by omega) (by omega))
                        (ih (fun p hp => by rcases List.mem_cons.mp hp with rfl | hM; exact hLe; exact hW0 p hM) hStep)
                  | _ => simp [stepBufLog, hA, hV] at hStep
          | _ => simp [stepBufLog, hA] at hStep
      | _ => cases hStep

/-! ## 3. Pure `ser10` Compress + Serialize & Polynomial Slice Lemmas -/

private theorem vecs128BytesFrom_chunk16 (vecs : Fin 32 → BitVec 128) :
    ∀ (k n j : Nat), j < n → ((vecs128BytesFrom vecs k n).drop (16 * j)).take 16 =
      leBytes128 (vecs ⟨(k + j) % 32, Nat.mod_lt _ (by decide)⟩)
  | _, 0, _, hj => by omega
  | k, n + 1, 0, _ => by
      dsimp only [vecs128BytesFrom]; rw [Nat.mul_zero, List.drop_zero,
        List.take_append_of_le_length (by rw [leBytes128_length]), List.take_of_length_le (by rw [leBytes128_length]), Nat.add_zero]
  | k, n + 1, j + 1, hj => by
      dsimp only [vecs128BytesFrom]
      rw [show 16 * (j + 1) = 16 + 16 * j by omega, List.drop_append,
        List.drop_eq_nil_of_le (by rw [leBytes128_length]; omega), List.nil_append,
        show 16 + 16 * j - (leBytes128 _).length = 16 * j by rw [leBytes128_length]; omega,
        vecs128BytesFrom_chunk16 vecs (k + 1) n j (by omega), show k + 1 + j = k + (j + 1) by omega]

private theorem poly16VecBytes_chunk16 (p : Poly16) (j : Nat) (hj : j < 32) :
    ((poly16VecBytes p).drop (16 * j)).take 16 = leBytes128 (PolyVec128 p ⟨j, hj⟩) := by
  simpa [poly16VecBytes, vecs128Bytes, Nat.zero_add, Nat.mod_eq_of_lt hj] using
    vecs128BytesFrom_chunk16 (PolyVec128 p) 0 32 j hj

private theorem e2RevBytesFrom_chunk16 (vecs : Fin 32 → BitVec 128) :
    ∀ (n j : Nat), j < n → ((e2RevBytesFrom vecs n).drop (16 * j)).take 16 =
      leBytes128 (vecs ⟨(3 + (n - 1 - j)) % 32, Nat.mod_lt _ (by decide)⟩)
  | 0, _, hj => by omega
  | n + 1, 0, _ => by
      dsimp only [e2RevBytesFrom]; rw [Nat.mul_zero, List.drop_zero,
        List.take_append_of_le_length (by rw [leBytes128_length]), List.take_of_length_le (by rw [leBytes128_length])]; rfl
  | n + 1, j + 1, hj => by
      dsimp only [e2RevBytesFrom]
      rw [show 16 * (j + 1) = 16 + 16 * j by omega, List.drop_append,
        List.drop_eq_nil_of_le (by rw [leBytes128_length]; omega), List.nil_append,
        show 16 + 16 * j - (leBytes128 _).length = 16 * j by rw [leBytes128_length]; omega,
        e2RevBytesFrom_chunk16 vecs n j (by omega), show n + 1 - 1 - (j + 1) = n - 1 - j by omega]

private theorem poly16VecBytes_eq_of_chunks16 {bs : List (BitVec 8)} {p : Poly16} (hLen : bs.length = 512)
    (hChunk : ∀ j (hj : j < 32), (bs.drop (16 * j)).take 16 = leBytes128 (PolyVec128 p ⟨j, hj⟩)) :
    bs = poly16VecBytes p :=
  list_eq_of_chunks bs (poly16VecBytes p) 16 32 hLen (poly16VecBytes_length p) fun j hj => by
    rw [hChunk j hj, poly16VecBytes_chunk16 p j hj]

private def ser10MixStep (v : BitVec 128) : BitVec 128 :=
  let u := simdAdd8h (simdCmltZero8h v &&& dup8x16 3329#16) v
  let e := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s u 10 &&& dup4x32 0x03ffffff#32)
    (dup4x32 1664#32)) (dup4x32 10321340#32)) 4
  let o := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s u 6 &&& dup4x32 67107840#32)
    (dup4x32 1664#32)) (dup4x32 10321340#32)) 4
  let c := simdTrn1_8h e o &&& dup8x16 0x03ff#16
  let mixt := simdSli4s (simdTrn1_8h c c) (simdTrn2_8h c c) 10
  simdSli2d (simdTrn1_4s mixt mixt) (simdTrn2_4s mixt mixt) 20

private theorem ser10MixStep_eq (v : BitVec 128) :
    ser10MixStep v = neonSerialize10Mix (neonCompress8h 10 v) := by
  unfold ser10MixStep
  have hc : (simdTrn1_8h
      (simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s (simdAdd8h (simdCmltZero8h v &&& dup8x16 3329#16) v) 10 &&& dup4x32 0x03ffffff#32)
        (dup4x32 1664#32)) (dup4x32 10321340#32)) 4)
      (simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s (simdAdd8h (simdCmltZero8h v &&& dup8x16 3329#16) v) 6 &&& dup4x32 67107840#32)
        (dup4x32 1664#32)) (dup4x32 10321340#32)) 4) &&& dup8x16 0x03ff#16) = neonCompress8h 10 v :=
    ser10_compress_eq v
  dsimp only; rw [hc]; exact ser10_mix_eq v

private def ser10Writes20 (base : Nat) (m0 m1 : BitVec 128) : List (Nat × MemW × Val) :=
  [ (base + 15, .w32, .int .w32 ((simdExt16b m1 m1 8).truncate 32)),
    (base + 19, .w8,  .int .w8  (((lane8 m1 12).zeroExtend 128).truncate 8)),
    (base + 14, .w8,  .int .w8  (((lane8 m1 4).zeroExtend 128).truncate 8)),
    (base + 9,  .w8,  .int .w8  (((lane8 m0 12).zeroExtend 128).truncate 8)),
    (base + 5,  .w32, .int .w32 ((simdExt16b m0 m0 8).truncate 32)),
    (base + 4,  .w8,  .int .w8  (((lane8 m0 4).zeroExtend 128).truncate 8)),
    (base + 10, .w32, .int .w32 (m1.truncate 32)),
    (base,      .w32, .int .w32 (m0.truncate 32)) ]

private theorem val_encodeLE_w32_eq_unpack32 (m : BitVec 128) :
    Val.encodeLE .w32 (.int .w32 (m.truncate 32)) = unpack32 ((lane64 m 0).truncate 32) := by
  have hEq : m.truncate 32 = (lane64 m 0).truncate 32 := by ext k hk; simp [lane64]; omega
  rw [hEq]; rfl

private theorem val_encodeLE_w8_zext (b : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 ((b.zeroExtend 128).truncate 8)) = [b] := by
  have hEq : (b.zeroExtend 128).truncate 8 = b := by ext k hk; simp
  rw [hEq]; rfl

private theorem applyWrites_slice_at {writes : List (Nat × MemW × Val)} {bs : List (BitVec 8)}
    {k : Nat} {p : Nat × MemW × Val}
    (hWB : ∀ q ∈ writes, q.1 + q.2.1.bytes ≤ bs.length)
    (hSplit : writes = writes.take k ++ p :: writes.drop (k + 1))
    (hDisj : ∀ q ∈ writes.take k, p.1 + p.2.1.bytes ≤ q.1 ∨ q.1 + q.2.1.bytes ≤ p.1) :
    ((applyWrites writes bs).drop p.1).take p.2.1.bytes = Val.encodeLE p.2.1 p.2.2 := by
  have hPre : applyWrites writes bs =
      applyWrites (writes.take k) (applyWrites (p :: writes.drop (k + 1)) bs) := by
    conv_lhs => rw [hSplit]
    simp [applyWrites, List.foldr_append]
  have hSubLen : (applyWrites (p :: writes.drop (k + 1)) bs).length = bs.length :=
    applyWrites_length fun q hq => hWB q (by rw [hSplit]; exact List.mem_append_right _ hq)
  rw [hPre, applyWrites_slice_disjoint (fun q hq => by rw [hSubLen]; exact hWB q (by rw [hSplit]; exact List.mem_append_left _ hq)) hDisj]
  exact applyWrites_slice_head fun q hq => hWB q (by rw [hSplit]; exact List.mem_append_right _ hq)

private theorem applyWrites_ser10_slice {bs : List (BitVec 8)} {base : Nat} {c0 c1 : BitVec 128}
    (hB : base + 20 ≤ bs.length) :
    ((applyWrites (ser10Writes20 base (neonSerialize10Mix c0) (neonSerialize10Mix c1)) bs).drop base).take 20 =
      neonSerialize10Bytes c0 c1 := by
  set m0 := neonSerialize10Mix c0; set m1 := neonSerialize10Mix c1
  set ws := ser10Writes20 base m0 m1; set bs' := applyWrites ws bs
  have hWB : ∀ p ∈ ws, p.1 + p.2.1.bytes ≤ bs.length := fun p hp => by
    simp only [ws, ser10Writes20, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [MemW.bytes] <;> omega
  have hAt (k : Nat) (p : Nat × MemW × Val) (hS : ws = ws.take k ++ p :: ws.drop (k + 1))
      (hD : ∀ q ∈ ws.take k, p.1 + p.2.1.bytes ≤ q.1 ∨ q.1 + q.2.1.bytes ≤ p.1) :
      (bs'.drop p.1).take p.2.1.bytes = Val.encodeLE p.2.1 p.2.2 := applyWrites_slice_at hWB hS hD
  have h0 := hAt 7 (base, .w32, .int .w32 (m0.truncate 32)) rfl fun q hq => by
    simp only [ws, ser10Writes20, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have h4 := hAt 5 (base + 4, .w8, .int .w8 (((lane8 m0 4).zeroExtend 128).truncate 8)) rfl fun q hq => by
    simp only [ws, ser10Writes20, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have h5 := hAt 4 (base + 5, .w32, .int .w32 ((simdExt16b m0 m0 8).truncate 32)) rfl fun q hq => by
    simp only [ws, ser10Writes20, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have h9 := hAt 3 (base + 9, .w8, .int .w8 (((lane8 m0 12).zeroExtend 128).truncate 8)) rfl fun q hq => by
    simp only [ws, ser10Writes20, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have h10 := hAt 6 (base + 10, .w32, .int .w32 (m1.truncate 32)) rfl fun q hq => by
    simp only [ws, ser10Writes20, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have h14 := hAt 2 (base + 14, .w8, .int .w8 (((lane8 m1 4).zeroExtend 128).truncate 8)) rfl fun q hq => by
    simp only [ws, ser10Writes20, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have h15 := hAt 0 (base + 15, .w32, .int .w32 ((simdExt16b m1 m1 8).truncate 32)) rfl fun _ hq => by simp [List.take] at hq
  have h19 := hAt 1 (base + 19, .w8, .int .w8 (((lane8 m1 12).zeroExtend 128).truncate 8)) rfl fun q hq => by
    simp only [ws, ser10Writes20, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; dsimp [MemW.bytes]; omega
  rw [show (20 : Nat) = 4 + (1 + (4 + (1 + (4 + (1 + (4 + 1)))))) by decide]; repeat rw [slice_append_split]
  simp only [Nat.add_assoc, Nat.reduceAdd, h0, h4, h5, h9, h10, h14, h15, h19,
    val_encodeLE_w32_eq_unpack32, val_encodeLE_w8_zext]
  dsimp only [neonSerialize10Bytes, neonSerialize10Half, m0, m1]; simp only [List.append_assoc]

private theorem flatten_chunks20_slice (chunks : Nat → List (BitVec 8)) (hLen : ∀ j < 16, (chunks j).length = 20) :
    ((List.range 16).map chunks).flatten.length = 320 ∧
    ∀ j < 16, ((((List.range 16).map chunks).flatten).drop (20 * j)).take 20 = chunks j := by
  suffices ∀ m ≤ 16, (((List.range m).map chunks).flatten).length = 20 * m ∧
      ∀ j < m, ((((List.range m).map chunks).flatten).drop (20 * j)).take 20 = chunks j from this 16 (Nat.le_refl 16)
  intro m hm; induction m with
  | zero => exact ⟨rfl, fun _ hj => by omega⟩
  | succ m ih =>
      have ⟨hL, hS⟩ := ih (by omega); have hcm := hLen m (by omega)
      rw [List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine ⟨by rw [List.length_append, hL, hcm]; omega, fun j hj => ?_⟩
      by_cases hjm : j < m
      · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop, hL]; omega)]; exact hS j hjm
      · have hjeq : j = m := by omega
        rw [hjeq, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 20 * m - (((List.range m).map chunks).flatten).length = 0 by omega, List.drop_zero, List.take_of_length_le (by omega)]

private def ser10Poly (u : Poly16) : List (BitVec 8) := ((List.range 16).map (ser10ChunkAt u)).flatten

private theorem ser10Poly_length (u : Poly16) : (ser10Poly u).length = 320 :=
  (flatten_chunks20_slice (ser10ChunkAt u) (fun c _ => ser10ChunkAt_length u c)).1

private theorem ser10Poly_eq_of_chunks20 {bs : List (BitVec 8)} {u : Poly16} (hLen : bs.length = 320)
    (hChunk : ∀ c < 16, (bs.drop (20 * c)).take 20 = ser10ChunkAt u c) : bs = ser10Poly u := by
  have hF := flatten_chunks20_slice (ser10ChunkAt u) (fun c _ => ser10ChunkAt_length u c)
  exact list_eq_of_chunks bs (ser10Poly u) 20 16 hLen hF.1 fun c hc => (hChunk c hc).trans (hF.2 c hc).symm

private theorem ser10Poly_eq_compressAndEncode {Bu : Int} {u : Poly16} {f : Poly}
    (hBu : Bu < 3329) (hbnd : PolyBounded16 Bu u) (hrep : PolyRepresents u f) : ser10Poly u = compressAndEncode 10 f := by
  rw [ser10Poly, compressAndEncode_eq_flatten_chunks 10 (by decide) f]
  apply congrArg List.flatten; apply List.map_congr_left; intro c hc; have hc16 : c < 16 := List.mem_range.mp hc
  rw [ser10ChunkAt, neonSerialize10Bytes_eq, byteEncodeChunkVec_eq_append_half, byteEncodeChunk_eq_append_half]
  have hmap : ∀ idx, (f.map (compressCoeff 10)).getD idx 0 = compressCoeff 10 (f.getD idx 0) := fun idx => by
    by_cases h : idx < f.size; simp [Array.getD, h]; simp only [Array.getD, Array.size_map, h, ↓reduceDIte]; decide
  have hlane : ∀ (v : Nat) (hv : v < 32) (j : Fin 8), lane16 (neonCompress8h 10 (PolyVec128 u ⟨v, hv⟩)) j =
      BitVec.ofNat 16 ((f.map (compressCoeff 10)).getD (8 * v + j.val) 0) := fun v hv j => by
    have hidx : 8 * v + j.val < 256 := by omega
    rw [lane16_neonCompress8h (by decide) (by decide), lane16_polyVec128, hmap]
    have h_u := hbnd.2 (8 * v + j.val) hidx; have h_r := hrep.2 (8 * v + j.val) hidx
    have hlo : -3329 ≤ (u.getD (8 * v + j.val) 0#16).toInt := by omega
    have hhi : (u.getD (8 * v + j.val) 0#16).toInt < 3329 := by omega
    have hnat := neonCompressLane16_of_mod (d := 10) (by decide) hlo hhi h_r
    have hlt2 := (neonCompressLane16_spec (d := 10) (by decide) hlo hhi).2
    apply BitVec.eq_of_toNat_eq; rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  apply congrArg₂ List.append
  · apply congrArg (byteEncodeHalf 10); funext j
    simpa [show 8 * (2 * (c % 16)) + j.val = 16 * c + j.val by rw [Nat.mod_eq_of_lt hc16]; omega] using hlane (2 * (c % 16)) (by omega) j
  · apply congrArg (byteEncodeHalf 10); funext j
    simpa [show 8 * (2 * (c % 16) + 1) + j.val = 16 * c + (8 + j.val) by rw [Nat.mod_eq_of_lt hc16]; omega] using hlane (2 * (c % 16) + 1) (by omega) j

/-! ## 4. Tier-2 `arm64WpFuncM` Lifts & Generic Stack `memcpy` -/

private theorem sep_pure_elim_l {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) : (⌜φ⌝ ∗ P) ⊢ Q :=
  sepImp_elim (pure_elim fun hφ => sepImp_intro (by rw [emp_sepConj]; exact h hφ))

private theorem val_encodeLE_w128_eq (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  simp only [Val.encodeLE, leBytes128]

private theorem val_encodeLE_w64_eq (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  simp only [Val.encodeLE, leBytes64]

private theorem read_init_w128_of_slice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hB : bs.length ≤ 2 ^ 64) (hR : off + 16 ≤ bs.length) (hSl : (bs.drop off).take 16 = leBytes128 v) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w128 = some (.v128 v) := by
  rw [BufCell.read_init_at base dq bs off .w128 hB hR, hSl, ← val_encodeLE_w128_eq]
  exact congrArg some (Val.decodeLE_encodeLE .w128 rfl)

private theorem read_init_w64_of_slice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 64}
    (hB : bs.length ≤ 2 ^ 64) (hR : off + 8 ≤ bs.length) (hSl : (bs.drop off).take 8 = leBytes64 v) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w64 = some (.int .w64 v) := by
  rw [BufCell.read_init_at base dq bs off .w64 hB hR, hSl, ← val_encodeLE_w64_eq]
  exact congrArg some (Val.decodeLE_encodeLE .w64 rfl)

private theorem arm64WpFuncM_of_stepBufLog {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp}
    {Qtail : List Val → SepProp} {bases : Nat → BitVec 64} {loadFn : Nat → MemW → Nat → Option SymVal}
    {stack0 : List (BitVec 8)} {roCells : List BufCell} {F : SepProp} {ops : List Op}
    {rest : List PromotedOp} {senv senv' : List SymVal} {writes' : List (Nat × MemW × Val)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hStack0 : stack0.length = 16896)
    (hRoInit : ∀ c ∈ roCells, ∃ base dq bs, c = .init base dq bs ∧ bs.length ≤ 2 ^ 64)
    (hBases0 : bases 0 = ab 0)
    (hRoBases : ∀ j c, roCells[j]? = some c → ∃ base dq bs, c = .init base dq bs ∧ base = bases (j + 1))
    (hLoad : ∀ i w off sv, loadFn i w off = some sv →
      ((BufCell.init (ab 0) .full stack0 :: roCells)[i]?).bind
        (fun c => c.read (bases i + BitVec.ofNat 64 off) w) = some (sv.eval bases))
    (hStep : stepBufLog loadFn ops senv [] = some (senv', writes'))
    (hCont : (ptsTo (ab 0) .full (applyWrites writes' stack0) ∗ interpBufMem arm64V4Arch.logic roCells ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo (ab 0) .full stack0 ∗ interpBufMem arm64V4Arch.logic roCells ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]; rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hReach : BufFuncMReaches (.init (ab 0) .full stack0 :: roCells)
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ []) (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ m' = .init (ab 0) .full (applyWrites writes' stack0) :: roCells) arm64BufRawSem :=
    stepBufLog_sound_aux hStack0 hRoInit hBases0 hRoBases hLoad (fun _ h => by cases h) hStep (BufFuncMReaches.ret ⟨rfl, rfl⟩)
  rw [List.append_nil] at hReach
  have hPre : (ptsTo (ab 0) .full stack0 ∗ interpBufMem arm64V4Arch.logic roCells ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack0 :: roCells) ∗ F) := by
    rw [interpBufMem_arm64_init]; sep_perm
  refine hPre.trans (wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach fun _ _ ⟨hp, hm⟩ => ?_)
  subst hp; subst hm; rw [interpBufMem_arm64_init]
  change ((ptsTo (ab 0) .full (applyWrites writes' stack0) ∗ interpBufMem arm64V4Arch.logic roCells) ∗ F) ⊢ _
  exact Entails.trans (by sep_perm) hCont

private theorem arm64WpFuncM_of_stepBufLog_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp}
    {Qtail : List Val → SepProp} {loadFn : Nat → MemW → Nat → Option SymVal}
    {stack0 : List (BitVec 8)} {F : SepProp} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {writes' : List (Nat × MemW × Val)} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} (hStack0 : stack0.length = 16896)
    (hLoad : ∀ i w off sv, loadFn i w off = some sv →
      ([BufCell.init (ab 0) .full stack0][i]?).bind (fun c => c.read (ab 0 + BitVec.ofNat 64 off) w) = some (sv.eval (fun _ => ab 0)))
    (hStep : stepBufLog loadFn ops senv [] = some (senv', writes'))
    (hCont : (ptsTo (ab 0) .full (applyWrites writes' stack0) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval (fun _ => ab 0))) regs k)) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  have h1 := arm64WpFuncM_of_stepBufLog (bases := fun _ => ab 0) (roCells := [])
    hStack0 (fun _ h => by cases h) rfl (fun _ _ h => by cases h) hLoad hStep
    (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact hCont)
  rw [interpBufMem_arm64_nil, emp_sepConj] at h1; exact h1

private theorem ptsTo_split3 {base : BitVec 64} {bs : List (BitVec 8)} {a b : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hAB : a + b ≤ bs.length) :
    ptsTo base .full bs = (ptsTo base .full (bs.take a) ∗
      ptsTo (base + BitVec.ofNat 64 a) .full ((bs.drop a).take b) ∗
      ptsTo (base + BitVec.ofNat 64 (a + b)) .full (bs.drop (a + b))) := by
  have h1 : bs = bs.take a ++ ((bs.drop a).take b ++ bs.drop (a + b)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hLa : (bs.take a).length = a := by simp; omega
  have hLb : ((bs.drop a).take b).length = b := by simp; omega
  have hLbc : ((bs.drop a).take b ++ bs.drop (a + b)).length = bs.length - a := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  conv_lhs => rw [h1]
  rw [ptsTo_append (by omega), hLa, ptsTo_append (by simp; omega), hLb, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_join3 {base : BitVec 64} {p m s : List (BitVec 8)} {a b : Nat}
    (hP : p.length = a) (hM : m.length = b) (hB : a + b + s.length ≤ 2 ^ 64) :
    (ptsTo base .full p ∗ ptsTo (base + BitVec.ofNat 64 a) .full m ∗
     ptsTo (base + BitVec.ofNat 64 (a + b)) .full s) = ptsTo base .full (p ++ m ++ s) := by
  rw [List.append_assoc, ptsTo_append (by simp [hP, hM]; omega), hP,
      ptsTo_append (by simp [hM]; omega), hM, BitVec.add_assoc, ← BitVec.ofNat_add]

private def stackMemcpy (stack : List (BitVec 8)) (dstOff srcOff n : Nat) : List (BitVec 8) :=
  updateBytes stack dstOff ((stack.drop srcOff).take n)

private theorem stackMemcpy_length {stack : List (BitVec 8)} {dstOff srcOff n : Nat}
    (hLen : stack.length = 16896) (hDst : dstOff + n ≤ 16896) (hSrc : srcOff + n ≤ 16896) :
    (stackMemcpy stack dstOff srcOff n).length = 16896 := by
  have hP : ((stack.drop srcOff).take n).length = n := by simp; omega
  exact (updateBytes_length (by omega)).trans hLen

private theorem stackMemcpy_dst {stack : List (BitVec 8)} {dstOff srcOff n : Nat}
    (hLen : stack.length = 16896) (hDst : dstOff + n ≤ 16896) (hSrc : srcOff + n ≤ 16896) :
    ((stackMemcpy stack dstOff srcOff n).drop dstOff).take n = (stack.drop srcOff).take n := by
  have hP : ((stack.drop srcOff).take n).length = n := by simp; omega
  simpa [stackMemcpy, hP] using updateBytes_slice_eq (bs := stack) (off := dstOff) (patch := (stack.drop srcOff).take n) (by omega)

private theorem stackMemcpy_disjoint {stack : List (BitVec 8)} {dstOff srcOff n off len : Nat}
    (hLen : stack.length = 16896) (hDst : dstOff + n ≤ 16896) (hSrc : srcOff + n ≤ 16896)
    (hD : off + len ≤ dstOff ∨ dstOff + n ≤ off) :
    ((stackMemcpy stack dstOff srcOff n).drop off).take len = (stack.drop off).take len := by
  have hP : ((stack.drop srcOff).take n).length = n := by simp; omega
  exact updateBytes_slice_disjoint (by omega) (by omega)

private theorem ptsTo_split5 {base : BitVec 64} {bs : List (BitVec 8)} {a b n : Nat}
    (hLen : bs.length ≤ 2 ^ 64) (hAB : a + n ≤ b) (hB : b + n ≤ bs.length) :
    ptsTo base .full bs = (ptsTo base .full (bs.take a) ∗
      ptsTo (base + BitVec.ofNat 64 a) .full ((bs.drop a).take n) ∗
      ptsTo (base + BitVec.ofNat 64 (a + n)) .full ((bs.drop (a + n)).take (b - (a + n))) ∗
      ptsTo (base + BitVec.ofNat 64 b) .full ((bs.drop b).take n) ∗
      ptsTo (base + BitVec.ofNat 64 (b + n)) .full (bs.drop (b + n))) := by
  rw [ptsTo_split3 (a := a) (b := n) hLen (by omega),
      ptsTo_split3 (base := base + BitVec.ofNat 64 (a + n)) (a := b - (a + n)) (b := n) (by simp; omega) (by simp; omega)]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show a + n + (b - (a + n)) = b by omega, show a + n + (b - (a + n) + n) = b + n by omega]

private theorem ptsTo_join5_update {base : BitVec 64} {bs pA pB : List (BitVec 8)} {a b n : Nat}
    (hLen : bs.length ≤ 2 ^ 64) (hAB : a + n ≤ b) (hB : b + n ≤ bs.length) (hPa : pA.length = n) (hPb : pB.length = n) :
    (ptsTo base .full (bs.take a) ∗ ptsTo (base + BitVec.ofNat 64 a) .full pA ∗
     ptsTo (base + BitVec.ofNat 64 (a + n)) .full ((bs.drop (a + n)).take (b - (a + n))) ∗
     ptsTo (base + BitVec.ofNat 64 b) .full pB ∗ ptsTo (base + BitVec.ofNat 64 (b + n)) .full (bs.drop (b + n))) =
    ptsTo base .full (bs.take a ++ pA ++ (bs.drop (a + n)).take (b - (a + n)) ++ pB ++ bs.drop (b + n)) := by
  have hTail : ptsTo (base + BitVec.ofNat 64 (a + n)) .full ((bs.drop (a + n)).take (b - (a + n)) ++ pB ++ bs.drop (b + n)) =
      (ptsTo (base + BitVec.ofNat 64 (a + n)) .full ((bs.drop (a + n)).take (b - (a + n))) ∗
       ptsTo (base + BitVec.ofNat 64 b) .full pB ∗ ptsTo (base + BitVec.ofNat 64 (b + n)) .full (bs.drop (b + n))) := by
    rw [← ptsTo_join3 (base := base + BitVec.ofNat 64 (a + n)) (a := b - (a + n)) (b := n) (by simp; omega) hPb (by simp; omega)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add,
      show a + n + (b - (a + n)) = b by omega, show a + n + (b - (a + n) + n) = b + n by omega]
  rw [show bs.take a ++ pA ++ (bs.drop (a + n)).take (b - (a + n)) ++ pB ++ bs.drop (b + n) =
        bs.take a ++ pA ++ ((bs.drop (a + n)).take (b - (a + n)) ++ pB ++ bs.drop (b + n)) by simp [List.append_assoc],
      ← ptsTo_join3 (a := a) (b := n) (by simp; omega) hPa (by simp [hPb]; omega), hTail]

private theorem step_stack_memcpy {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {stack : List (BitVec 8)} {F : SepProp} {dstOff srcOff n : Nat} {k : List Val → FuncM α}
    (hMemcpy : Encaps1MemcpyFullOk envCtx) (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hLen : stack.length = 16896) (hDst : dstOff + n ≤ 16896) (hSrc : srcOff + n ≤ 16896)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hCont : (ptsTo (ab 0) .full (stackMemcpy stack dstOff srcOff n) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (.call 2 1 [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 n)] k) := by
  let dstBs := (stack.drop dstOff).take n; let srcBs := (stack.drop srcOff).take n
  have hDstLen : dstBs.length = n := by simp [dstBs]; omega
  have hSrcLen : srcBs.length = n := by simp [srcBs]; omega
  have hDstVa : (ab 0 + BitVec.ofNat 64 dstOff).toNat + n ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hSrcVa : (ab 0 + BitVec.ofNat 64 srcOff).toNat + n ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases hMemcpy n dstBs srcBs hDstLen hSrcLen (by omega) with ⟨spec, hCall, hPre, hPost⟩
  let a := min dstOff srcOff; let b := max dstOff srcOff
  have hAB : a + n ≤ b := by dsimp only [a, b]; omega
  have hB : b + n ≤ stack.length := by dsimp only [b]; omega
  have hSplitPre : (ptsTo (ab 0 + BitVec.ofNat 64 a) .full ((stack.drop a).take n) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 b) .full ((stack.drop b).take n)) ⊢
      (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full dstBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs) := by
    rcases hDisj with hLt | hGt
    · have ha : a = dstOff := Nat.min_eq_left (by omega); have hb : b = srcOff := Nat.max_eq_right (by omega)
      rw [ha, hb]; exact Entails.refl _
    · have ha : a = srcOff := Nat.min_eq_right (by omega); have hb : b = dstOff := Nat.max_eq_left (by omega)
      rw [ha, hb]; sep_perm
  have hPostPerm : (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs) ⊢
      (ptsTo (ab 0 + BitVec.ofNat 64 a) .full srcBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 b) .full srcBs) := by
    rcases hDisj with hLt | hGt
    · rw [show a = dstOff from Nat.min_eq_left (by omega), show b = srcOff from Nat.max_eq_right (by omega)]; exact Entails.refl _
    · rw [show a = srcOff from Nat.min_eq_right (by omega), show b = dstOff from Nat.max_eq_left (by omega)]; sep_perm
  have hEq : stack.take a ++ srcBs ++ (stack.drop (a + n)).take (b - (a + n)) ++ srcBs ++ stack.drop (b + n) =
      stackMemcpy stack dstOff srcOff n := by
    dsimp only [stackMemcpy, updateBytes]; rw [hSrcLen]
    rcases hDisj with hLt | hGt
    · rw [show a = dstOff from Nat.min_eq_left (by omega), show b = srcOff from Nat.max_eq_right (by omega)]
      have hR : (stack.drop (dstOff + n)).take (srcOff - (dstOff + n)) ++
          ((stack.drop srcOff).take n ++ stack.drop (srcOff + n)) = stack.drop (dstOff + n) := by
        rw [show stack.drop (srcOff + n) = (stack.drop srcOff).drop n by rw [List.drop_drop], List.take_append_drop,
            show stack.drop srcOff = (stack.drop (dstOff + n)).drop (srcOff - (dstOff + n)) by
              rw [List.drop_drop, show dstOff + n + (srcOff - (dstOff + n)) = srcOff by omega], List.take_append_drop]
      simp only [List.append_assoc]; exact congrArg (fun l => stack.take dstOff ++ (srcBs ++ l)) hR
    · rw [show a = srcOff from Nat.min_eq_right (by omega), show b = dstOff from Nat.max_eq_left (by omega)]
      have hP : stack.take srcOff ++ srcBs ++ (stack.drop (srcOff + n)).take (dstOff - (srcOff + n)) = stack.take dstOff := by
        dsimp only [srcBs]; rw [List.append_assoc, ← List.drop_drop, ← List.take_add, ← List.take_add,
          show srcOff + (n + (dstOff - (srcOff + n))) = dstOff by omega]
      rw [hP]
  refine arm64WpFuncM_call spec
    (F := ptsTo (ab 0) .full (stack.take a) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (a + n)) .full ((stack.drop (a + n)).take (b - (a + n))) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (b + n)) .full (stack.drop (b + n)) ∗ F) hCall ?_ fun rets => ?_
  · rw [ptsTo_split5 (a := a) (b := b) (n := n) (by omega) hAB hB]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (hSplitPre.trans (hPre _ _ hDstVa hSrcVa)))
  · refine (sepConj_mono_right _ (hPost _ _ rets)).trans <|
      Entails.trans (Q := ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝ ∗
        ((ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs) ∗
         ptsTo (ab 0) .full (stack.take a) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (a + n)) .full ((stack.drop (a + n)).take (b - (a + n))) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (b + n)) .full (stack.drop (b + n)) ∗ F))
        (by sep_perm) (sep_pure_elim_l fun hRet => ?_)
    subst hRet
    refine (sepConj_mono_left _ hPostPerm).trans (Entails.trans ?_ hCont)
    rw [← hEq, ← ptsTo_join5_update (a := a) (b := b) (n := n) (by omega) hAB hB hSrcLen hSrcLen]; sep_perm

private theorem step_stack_memcpy_abs {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {stack : List (BitVec 8)} {F : SepProp} {dstOff srcOff n : Nat} {k : List Val → FuncM α}
    (hMemcpy : Encaps1MemcpyFullOk envCtx) (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hLen : stack.length = 16896) (hDst : dstOff + n ≤ 16896) (hSrc : srcOff + n ≤ 16896)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (stack'.drop dstOff).take n = (stack.drop srcOff).take n →
      (∀ off len, off + len ≤ dstOff ∨ dstOff + n ≤ off → (stack'.drop off).take len = (stack.drop off).take len) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 2 1 [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 n)] k) :=
  step_stack_memcpy hMemcpy hab hLen hDst hSrc hDisj
    (hCont _ (stackMemcpy_length hLen hDst hSrc) (stackMemcpy_dst hLen hDst hSrc) (fun _ _ hD => stackMemcpy_disjoint hLen hDst hSrc hD))

private theorem arm64WpBlock_enter {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {regs : RegEnv} {P : SepProp}
    (hBlk : mlkemV5Encaps1_l1.blocks[bid]? = some mlkemV5Encaps1_l1.blocks[bid]!)
    (hBody : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (mlkemV5Encaps1_l1.blocks[bid]!.ops.map .orig) args.reverse regs
        (fun e r => evalPromotedTerm mlkemV5Encaps1_l1.blocks[bid]!.term e r))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost bid args regs := by
  refine hBody.trans ?_
  rw [← promoteBlock_ops_empty (keptAllocaPlan 16896) bid _ rfl rfl,
      ← evalPromotedBlockStep_of_eq mlkemV5Encaps1_l1 (keptAllocaPlan 16896) envCtx.symAddr ab cfg.tlsBase bid hBlk args regs]
  exact arm64WpPromotedBlock_step checkMem2Reg_encaps1Plan

private theorem step_bufLog_stack_memcpy {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {Q : α → SepProp}
    {Qtail : List Val → SepProp} {loadFn : Nat → MemW → Nat → Option SymVal}
    {stack0 : List (BitVec 8)} {F : SepProp} {ops : List Op} {argVars : List ProofLib.V4.VarId}
    {rest : List PromotedOp} {senv senv' : List SymVal} {writes' : List (Nat × MemW × Val)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {dstOff srcOff n : Nat}
    (hMemcpy : Encaps1MemcpyFullOk envCtx) (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hStack0 : stack0.length = 16896)
    (hLoad : ∀ i w off sv, loadFn i w off = some sv →
      ([BufCell.init (ab 0) .full stack0][i]?).bind (fun c => c.read (ab 0 + BitVec.ofNat 64 off) w) = some (sv.eval (fun _ => ab 0)))
    (hStep : stepBufLog loadFn ops senv [] = some (senv', writes'))
    (hArgs : argVars.map (symEnvGet senv') = [.ptr 0 dstOff, .ptr 0 srcOff, .val (.int .w64 (BitVec.ofNat 64 n))])
    (hDst : dstOff + n ≤ 16896) (hSrc : srcOff + n ≤ 16896) (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hCont : (ptsTo (ab 0) .full (stackMemcpy (applyWrites writes' stack0) dstOff srcOff n) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest ((SymVal.ptr 0 dstOff :: senv').map (SymVal.eval (fun _ => ab 0))) regs k)) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ PromotedOp.orig (.call 2 1 argVars) :: rest) (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  refine arm64WpFuncM_of_stepBufLog_stack hStack0 hLoad hStep ?_
  have hLen1 : (applyWrites writes' stack0).length = 16896 :=
    (applyWrites_length (by rw [hStack0]; exact stepBufLog_writes_bound hStep (fun _ h => by cases h))).trans hStack0
  have hEvalPtr : ∀ off, (SymVal.ptr 0 off).eval (fun _ => ab 0) = .int .w64 (ab 0 + BitVec.ofNat 64 off) := fun off => by
    cases off with | zero => simp [SymVal.eval] | succ _ => rfl
  rw [evalPromotedOps, envGetList_map_symVal, hArgs]
  simp only [List.map_cons, List.map_nil, hEvalPtr]; dsimp only [SymVal.eval]
  refine step_stack_memcpy hMemcpy hab hLen1 hDst hSrc hDisj ?_
  simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, hEvalPtr] using hCont

/-! ## 5. Inner `b233..b234` Compress10 + Serialize10 Loop (`BufReaches`) -/

private def b234SArgs (p1Val p5Val : BitVec 64) (c : Nat) : List SymVal :=
  [ .ptr 0 2224, .val (.int .w64 p1Val), .ptr 0 15712, .ptr 0 16560, .ptr 0 4320,
    .val (.int .w64 p5Val), .ptr 0 11472,
    .val (.int .w64 (BitVec.ofNat 64 (0x10000000000000000 - 320 + 20 * c))),
    .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup4x32 1664#32)),
    .ptr 0 (2240 + 32 * c),
    .val (.v128 (dup4x32 67107840#32)), .val (.v128 (dup4x32 10321340#32)) ]

private def b235SArgs (p1Val p5Val : BitVec 64) : List SymVal :=
  [ .ptr 0 2224, .val (.int .w64 p1Val), .ptr 0 15712, .ptr 0 16560, .ptr 0 4320,
    .val (.int .w64 p5Val), .ptr 0 11472 ]

private def b234LoadFn (v0 v1 : BitVec 128) (c : Nat) : Nat → MemW → Nat → Option SymVal
  | 0, .w128, off =>
      if off == 2224 + 32 * c then some (.val (.v128 v0))
      else if off == 2240 + 32 * c then some (.val (.v128 v1))
      else none
  | _, _, _ => none

private abbrev b234StepProp (p1Val p5Val : BitVec 64) (v0 v1 : BitVec 128) (c : Nat) : Prop :=
  ∃ senv',
    stepBufLog (b234LoadFn v0 v1 c) mlkemV5Encaps1_l1.blocks[234]!.ops
      (b234SArgs p1Val p5Val c).reverse [] =
    some (senv', ser10Writes20 (16560 + 20 * c) (ser10MixStep v0) (ser10MixStep v1)) ∧
    symEnvGet senv' 0 = .val (.bool (decide (c + 1 < 16))) ∧
    [101, 100, 99, 98, 97, 96, 95, 78, 93, 92, 71, 90, 89].map (symEnvGet senv') =
      b234SArgs p1Val p5Val (c + 1) ∧
    [101, 100, 99, 98, 97, 96, 95].map (symEnvGet senv') = b235SArgs p1Val p5Val

private theorem b234_step_lo (p1Val p5Val : BitVec 64) (v0 v1 : BitVec 128) (c : Fin 8) :
    b234StepProp p1Val p5Val v0 v1 c.val := by fin_cases c <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem b234_step_hi (p1Val p5Val : BitVec 64) (v0 v1 : BitVec 128) (c : Fin 8) :
    b234StepProp p1Val p5Val v0 v1 (c.val + 8) := by fin_cases c <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem b234_step_aux (p1Val p5Val : BitVec 64) (v0 v1 : BitVec 128) (c : Nat) (hc : c < 16) :
    b234StepProp p1Val p5Val v0 v1 c := by
  by_cases hlt : c < 8
  · exact b234_step_lo p1Val p5Val v0 v1 ⟨c, hlt⟩
  · simpa [show c - 8 + 8 = c by omega] using b234_step_hi p1Val p5Val v0 v1 ⟨c - 8, by omega⟩

private theorem step_b234_loop {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} (p1Val p5Val : BitVec 64) (u : Poly16) (stackInit : List (BitVec 8))
    (hExit : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (∀ off len, off + len ≤ 16560 → (stack'.drop off).take len = (stackInit.drop off).take len) →
      (stack'.drop 16560).take 320 = ser10Poly u →
      Stop (.jump 235 ((b235SArgs p1Val p5Val).map (SymVal.eval (fun _ => ab 0))) []) [.init (ab 0) .full stack']) :
    ∀ (rem c : Nat) (_hsum : c + rem = 16) (_hpos : 0 < rem) (stack : List (BitVec 8)),
      stackInit.length = 16896 → stack.length = 16896 →
      (∀ off len, off + len ≤ 16560 → (stack.drop off).take len = (stackInit.drop off).take len) →
      (stack.drop 2224).take 512 = poly16VecBytes u →
      (∀ j < c, (stack.drop (16560 + 20 * j)).take 20 = ser10ChunkAt u j) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        234 ((b234SArgs p1Val p5Val c).map (SymVal.eval (fun _ => ab 0))) []
        [.init (ab 0) .full stack] arm64BufRawSem := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem ih =>
      intro c hsum _ stack hInitLen hLen hPres hU hDone
      let v0 := PolyVec128 u ⟨2 * c, by omega⟩; let v1 := PolyVec128 u ⟨2 * c + 1, by omega⟩
      rcases b234_step_aux p1Val p5Val v0 v1 c (by omega) with ⟨senv', hStep, hCondEq, hLoopArgs, hExitArgs⟩
      refine BufReaches.step_blk_eq (b := 234) (blk := mlkemV5Encaps1_l1.blocks[234]!) rfl
        (promoteBlock_ops_empty Mem2RegPlan.empty 234 _ rfl rfl) ?_
      rw [← List.append_nil (mlkemV5Encaps1_l1.blocks[234]!.ops.map PromotedOp.orig), ← List.map_reverse]
      have hLoadOk : ∀ i w off sv, b234LoadFn v0 v1 c i w off = some sv →
          ([BufCell.init (ab 0) .full stack][i]?).bind
            (fun cell => cell.read (ab 0 + BitVec.ofNat 64 off) w) = some (sv.eval (fun _ => ab 0)) := fun i w off sv hL => by
        cases i with
        | succ _ => simp [b234LoadFn] at hL
        | zero =>
            cases w <;> simp only [b234LoadFn] at hL <;> try cases hL
            split at hL
            · rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; cases hL
              exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) (by
                rw [show 2224 + 32 * c = 2224 + 16 * (2 * c) by omega,
                    ← drop_take_sub stack 2224 (16 * (2 * c)) 512 16 (by omega), hU]; exact poly16VecBytes_chunk16 u (2 * c) (by omega))
            · split at hL
              · rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; cases hL
                exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) (by
                  rw [show 2240 + 32 * c = 2224 + 16 * (2 * c + 1) by omega,
                      ← drop_take_sub stack 2224 (16 * (2 * c + 1)) 512 16 (by omega), hU]; exact poly16VecBytes_chunk16 u (2 * c + 1) (by omega))
              · cases hL
      refine stepBufLog_sound_aux (bases := fun _ => ab 0) (roCells := [])
        hLen (fun _ h => by cases h) rfl (fun _ _ h => by cases h) hLoadOk (fun _ h => by cases h) hStep ?_
      let writes := ser10Writes20 (16560 + 20 * c) (ser10MixStep v0) (ser10MixStep v1)
      let stack' := applyWrites writes stack
      have hWB : ∀ p ∈ writes, p.1 + p.2.1.bytes ≤ stack.length := fun p hp => by
        rw [hLen]; exact stepBufLog_writes_bound hStep (fun _ h => by cases h) p hp
      have hLen' : stack'.length = 16896 := (applyWrites_length hWB).trans hLen
      have hDisj : ∀ off len, off + len ≤ 16560 + 20 * c ∨ 16560 + 20 * c + 20 ≤ off →
          (stack'.drop off).take len = (stack.drop off).take len := fun off len hD =>
        applyWrites_slice_disjoint hWB fun p hp => by
          simp only [writes, ser10Writes20, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [MemW.bytes] <;> omega
      have hPres' : ∀ off len, off + len ≤ 16560 → (stack'.drop off).take len = (stackInit.drop off).take len :=
        fun off len hB => (hDisj off len (Or.inl (by omega))).trans (hPres off len hB)
      have hU' : (stack'.drop 2224).take 512 = poly16VecBytes u := (hDisj 2224 512 (Or.inl (by omega))).trans hU
      have hDone' : ∀ j < c + 1, (stack'.drop (16560 + 20 * j)).take 20 = ser10ChunkAt u j := fun j hj => by
        by_cases hEq : j = c
        · rw [hEq]; dsimp only [stack', writes]
          rw [ser10MixStep_eq v0, ser10MixStep_eq v1, applyWrites_ser10_slice (by omega)]
          dsimp only [ser10ChunkAt, v0, v1]; simp only [Nat.mod_eq_of_lt (show c < 16 by omega)]
        · exact (hDisj (16560 + 20 * j) 20 (Or.inl (by omega))).trans (hDone j (by omega))
      have hTerm234 : mlkemV5Encaps1_l1.blocks[234]!.term =
          .condBr 0 234 [101, 100, 99, 98, 97, 96, 95, 78, 93, 92, 71, 90, 89]
                    235 [101, 100, 99, 98, 97, 96, 95] := rfl
      simp only [evalPromotedOps, hTerm234, evalPromotedTerm, envGet_map_symVal, hCondEq,
        SymVal.eval, Val.asBool, envGetList_map_symVal]
      by_cases hMore : c + 1 < 16
      · simp only [decide_eq_true hMore, ↓reduceIte, hLoopArgs]
        exact BufFuncMReaches.ret (ih (c + 1) (by omega) (by omega) stack' hInitLen hLen' hPres' hU' hDone')
      · simp only [decide_eq_false hMore, Bool.false_eq_true, ↓reduceIte, hExitArgs]
        have hOut : (stack'.drop 16560).take 320 = ser10Poly u := ser10Poly_eq_of_chunks20 (by simp; omega) fun j hj => by
          rw [drop_take_sub stack' 16560 (20 * j) 320 20 (by omega)]; exact hDone' j (by omega)
        exact BufFuncMReaches.ret (BufReaches.done _ _ _ _ (hExit stack' hLen' hPres' hOut))

private def HasSer10Consts (stack : List (BitVec 8)) : Prop :=
  (stack.drop 2208).take 16 = leBytes128 (dup8x16 3329#16) ∧
  (stack.drop 2192).take 16 = leBytes128 (dup4x32 67107840#32) ∧
  (stack.drop 2176).take 16 = leBytes128 (dup4x32 1664#32) ∧
  (stack.drop 2160).take 16 = leBytes128 (dup4x32 10321340#32)

private def b233LoadFn : Nat → MemW → Nat → Option SymVal
  | 0, .w128, off =>
      if off == 2208 then some (.val (.v128 (dup8x16 3329#16)))
      else if off == 2192 then some (.val (.v128 (dup4x32 67107840#32)))
      else if off == 2176 then some (.val (.v128 (dup4x32 1664#32)))
      else if off == 2160 then some (.val (.v128 (dup4x32 10321340#32)))
      else none
  | _, _, _ => none

private def b233ZeroWrites : List (Nat × MemW × Val) :=
  (List.range 20).map fun j => (16560 + 16 * j, .w128, .v128 0#128)

private theorem b233_step_rfl (p1Val p5Val : BitVec 64) :
    ∃ senv', stepBufLog b233LoadFn mlkemV5Encaps1_l1.blocks[233]!.ops (b235SArgs p1Val p5Val).reverse [] =
      some (senv', b233ZeroWrites) ∧
      [38, 37, 36, 35, 34, 33, 32, 22, 29, 25, 20, 27, 23].map (symEnvGet senv') = b234SArgs p1Val p5Val 0 :=
  ⟨_, rfl, rfl⟩

private theorem step_b233_to_b235 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack : List (BitVec 8)} {F : SepProp} (p1Val p5Val : BitVec 64) (u : Poly16)
    (hLen : stack.length = 16896) (hCst : HasSer10Consts stack) (hU : (stack.drop 2224).take 512 = poly16VecBytes u)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (∀ off len, off + len ≤ 16560 → (stack'.drop off).take len = (stack.drop off).take len) →
      (stack'.drop 16560).take 320 = ser10Poly u →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
        (keptAllocaPlan 16896) post tailPost 235 ((b235SArgs p1Val p5Val).map (SymVal.eval (fun _ => ab 0))) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
      (keptAllocaPlan 16896) post tailPost 233 ((b235SArgs p1Val p5Val).map (SymVal.eval (fun _ => ab 0))) [] := by
  let Stop : StepOutcome → BufMem → Prop := fun out m => ∃ stack' : List (BitVec 8),
    out = .jump 235 ((b235SArgs p1Val p5Val).map (SymVal.eval (fun _ => ab 0))) [] ∧
    m = [.init (ab 0) .full stack'] ∧ stack'.length = 16896 ∧
    (∀ off len, off + len ≤ 16560 → (stack'.drop off).take len = (stack.drop off).take len) ∧
    (stack'.drop 16560).take 320 = ser10Poly u
  have hReach : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
      233 ((b235SArgs p1Val p5Val).map (SymVal.eval (fun _ => ab 0))) [] [.init (ab 0) .full stack] arm64BufRawSem := by
    rcases b233_step_rfl p1Val p5Val with ⟨senv', hStep, hBrArgs⟩
    refine BufReaches.step_blk_eq (b := 233) (blk := mlkemV5Encaps1_l1.blocks[233]!) rfl
      (promoteBlock_ops_empty Mem2RegPlan.empty 233 _ rfl rfl) ?_
    rw [← List.append_nil (mlkemV5Encaps1_l1.blocks[233]!.ops.map PromotedOp.orig), ← List.map_reverse]
    have hLoadOk : ∀ i w off sv, b233LoadFn i w off = some sv →
        ([BufCell.init (ab 0) .full stack][i]?).bind (fun c => c.read (ab 0 + BitVec.ofNat 64 off) w) =
          some (sv.eval (fun _ => ab 0)) := fun i w off sv hL => by
      rcases hCst with ⟨h0, h1, h2, h3⟩
      cases i with
      | succ _ => simp [b233LoadFn] at hL
      | zero =>
          cases w <;> simp only [b233LoadFn] at hL <;> try cases hL
          split at hL
          · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL; exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) h0
          · split at hL
            · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL; exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) h1
            · split at hL
              · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL; exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) h2
              · split at hL
                · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL; exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) h3
                · cases hL
    refine stepBufLog_sound_aux (bases := fun _ => ab 0) (roCells := [])
      hLen (fun _ h => by cases h) rfl (fun _ _ h => by cases h) hLoadOk (fun _ h => by cases h) hStep ?_
    have hWB : ∀ p ∈ b233ZeroWrites, p.1 + p.2.1.bytes ≤ stack.length := fun p hp => by
      rw [hLen]; exact stepBufLog_writes_bound hStep (fun _ h => by cases h) p hp
    have hLen1 : (applyWrites b233ZeroWrites stack).length = 16896 := (applyWrites_length hWB).trans hLen
    have hPres1 : ∀ off len, off + len ≤ 16560 → ((applyWrites b233ZeroWrites stack).drop off).take len = (stack.drop off).take len :=
      fun off len hB => applyWrites_slice_disjoint hWB fun p hp => by
        simp only [b233ZeroWrites, List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, _, rfl⟩; left; omega
    have hTerm233 : mlkemV5Encaps1_l1.blocks[233]!.term = .br 234 [38, 37, 36, 35, 34, 33, 32, 22, 29, 25, 20, 27, 23] := rfl
    simp only [evalPromotedOps, hTerm233, evalPromotedTerm, envGetList_map_symVal, hBrArgs]
    exact BufFuncMReaches.ret (step_b234_loop p1Val p5Val u stack
      (fun stack' hL' hP' hOut => ⟨stack', rfl, rfl, hL', hP', hOut⟩)
      16 0 rfl (by omega) (applyWrites b233ZeroWrites stack) hLen hLen1 hPres1
      ((hPres1 2224 512 (by omega)).trans hU) (fun _ hj => by omega))
  have hPre : (ptsTo (ab 0) .full stack ∗ F) ⊢ (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) := by
    rw [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.refl _
  refine hPre.trans (arm64WpPromotedBlock_of_bufReaches (F := F) checkMem2Reg_encaps1Plan (bufReaches_keptAllocaPlan hReach) ?_ ?_)
  · intro nb nvs nrs m' ⟨stack', hOut, hm', hL', hP', hSer⟩
    cases hOut; subst hm'; rw [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    exact hCont stack' hL' hP' hSer
  · intro _ _ _ ⟨_, hOut, _⟩; cases hOut

/-! ## 6. Outer `b231..b235` Loop, `b236..b237` `EncapsState::to_bytes`, & `b239..b240` Output -/

private def b232SArgs (i : Nat) : List SymVal :=
  [ .ptr 0 2224, .val (.int .w64 (BitVec.ofNat 64 i)), .ptr 0 15712, .ptr 0 16560, .ptr 0 4320, .ptr 0 11472 ]

private theorem b232_step_rfl (i : Fin 3) :
    let ops := mlkemV5Encaps1_l1.blocks[232]!.ops
    ∃ s1 s2 s3 s4,
      stepBufLog (fun _ _ _ => none) (ops.take 11) (b232SArgs i.val).reverse [] = some (s1, []) ∧
      [6, 8, 4].map (symEnvGet s1) = [.ptr 0 2232, .ptr 0 (4320 + 512 * i.val), .val (.int .w64 512#64)] ∧
      stepBufLog (fun _ _ _ => none) ((ops.drop 12).take 6) (.ptr 0 2232 :: s1) [] = some (s2, []) ∧
      [0, 4, 2].map (symEnvGet s2) = [.ptr 0 15712, .ptr 0 2224, .val (.int .w64 520#64)] ∧
      stepBufLog (fun _ _ _ => none) ((ops.drop 19).take 5) (.ptr 0 15712 :: s2) [] = some (s3, []) ∧
      [4, 2, 0].map (symEnvGet s3) = [.ptr 0 2224, .ptr 0 15720, .val (.int .w64 512#64)] ∧
      stepBufLog (fun _ _ _ => none) (ops.drop 25) (.ptr 0 2224 :: s3) [] = some (s4, []) ∧
      symEnvGet s4 4 = .val (.bool false) ∧
      [42, 26, 40, 39, 38, 0, 37].map (symEnvGet s4) =
        b235SArgs (BitVec.ofNat 64 (i.val + 1)) (BitVec.ofNat 64 (320 * i.val)) := by
  fin_cases i <;> exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b235_step_rfl (i : Fin 3) :
    let ops := mlkemV5Encaps1_l1.blocks[235]!.ops
    ∃ s1 s2 s3,
      stepBufLog (fun _ _ _ => none) (ops.take 8)
        (b235SArgs (BitVec.ofNat 64 (i.val + 1)) (BitVec.ofNat 64 (320 * i.val))).reverse [] = some (s1, []) ∧
      [2, 0, 4].map (symEnvGet s1) = [.ptr 0 16240, .ptr 0 16560, .val (.int .w64 320#64)] ∧
      stepBufLog (fun _ _ _ => none) ((ops.drop 9).take 6) (.ptr 0 16240 :: s1) [] = some (s2, []) ∧
      [4, 0, 2].map (symEnvGet s2) = [.ptr 0 (11472 + 320 * i.val), .ptr 0 16240, .val (.int .w64 320#64)] ∧
      stepBufLog (fun _ _ _ => none) (ops.drop 16) (.ptr 0 (11472 + 320 * i.val) :: s2) [] = some (s3, []) ∧
      symEnvGet s3 0 = .val (.bool (decide (i.val + 1 < 3))) ∧
      [30, 29, 28, 27, 26, 24].map (symEnvGet s3) = b232SArgs (i.val + 1) := by
  fin_cases i <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_b232_iter {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack : List (BitVec 8)} {F : SepProp} (i : Fin 3) (u : Poly16)
    (hMemcpy : Encaps1MemcpyFullOk envCtx) (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hLen : stack.length = 16896) (hCst : HasSer10Consts stack)
    (hUi : (stack.drop (4320 + 512 * i.val)).take 512 = poly16VecBytes u)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (∀ off len, off + len ≤ 2224 ∨ (4320 ≤ off ∧ off + len ≤ 11472 + 320 * i.val) ∨
        (11472 + 320 * (i.val + 1) ≤ off ∧ off + len ≤ 15712) →
        (stack'.drop off).take len = (stack.drop off).take len) →
      (stack'.drop (11472 + 320 * i.val)).take 320 = ser10Poly u →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
        (keptAllocaPlan 16896) post tailPost
        (if i.val + 1 < 3 then 232 else 236)
        (if i.val + 1 < 3 then (b232SArgs (i.val + 1)).map (SymVal.eval (fun _ => ab 0)) else []) []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
      (keptAllocaPlan 16896) post tailPost 232 ((b232SArgs i.val).map (SymVal.eval (fun _ => ab 0))) [] := by
  rcases b232_step_rfl i with ⟨s1, s2, s3, s4, hs1, ha1, hs2, ha2, hs3, ha3, hs4, hcond4, h233args⟩
  refine arm64WpBlock_enter (bid := 232) rfl ?_
  have hSplit232 : mlkemV5Encaps1_l1.blocks[232]!.ops.map .orig =
      (mlkemV5Encaps1_l1.blocks[232]!.ops.take 11).map .orig ++
      PromotedOp.orig (.call 2 1 [6, 8, 4]) ::
      (((mlkemV5Encaps1_l1.blocks[232]!.ops.drop 12).take 6).map .orig ++
      PromotedOp.orig (.call 2 1 [0, 4, 2]) ::
      (((mlkemV5Encaps1_l1.blocks[232]!.ops.drop 19).take 5).map .orig ++
      PromotedOp.orig (.call 2 1 [4, 2, 0]) ::
      ((mlkemV5Encaps1_l1.blocks[232]!.ops.drop 25).map .orig ++ []))) := rfl
  rw [hSplit232, ← List.map_reverse]
  refine step_bufLog_stack_memcpy hMemcpy hab hLen (fun _ _ _ _ h => by cases h) hs1 ha1
    (by omega) (by omega) (Or.inl (by omega)) ?_
  dsimp only [applyWrites, List.foldr_nil]
  let st1 := stackMemcpy stack 2232 (4320 + 512 * i.val) 512
  have hL1 : st1.length = 16896 := stackMemcpy_length hLen (by omega) (by omega)
  refine step_bufLog_stack_memcpy hMemcpy hab hL1 (fun _ _ _ _ h => by cases h) hs2 ha2
    (by omega) (by omega) (Or.inr (by omega)) ?_
  dsimp only [applyWrites, List.foldr_nil]
  let st2 := stackMemcpy st1 15712 2224 520
  have hL2 : st2.length = 16896 := stackMemcpy_length hL1 (by omega) (by omega)
  refine step_bufLog_stack_memcpy hMemcpy hab hL2 (fun _ _ _ _ h => by cases h) hs3 ha3
    (by omega) (by omega) (Or.inl (by omega)) ?_
  dsimp only [applyWrites, List.foldr_nil]
  let st3 := stackMemcpy st2 2224 15720 512
  have hL3 : st3.length = 16896 := stackMemcpy_length hL2 (by omega) (by omega)
  refine arm64WpFuncM_of_stepBufLog_stack hL3 (fun _ _ _ _ h => by cases h) hs4 ?_
  dsimp only [applyWrites, List.foldr_nil]
  have hTerm232 : mlkemV5Encaps1_l1.blocks[232]!.term = .condBr 4 245 [] 233 [42, 26, 40, 39, 38, 0, 37] := rfl
  simp only [evalPromotedOps, hTerm232, evalPromotedTerm, envGet_map_symVal, hcond4,
    SymVal.eval, Val.asBool, Bool.false_eq_true, ↓reduceIte, envGetList_map_symVal, h233args, arm64WpFuncM_ret]
  have hPres3 : ∀ off len, off + len ≤ 2224 ∨ (4320 ≤ off ∧ off + len ≤ 15712) →
      (st3.drop off).take len = (stack.drop off).take len := fun off len hD => by
    have hA : (st3.drop off).take len = (st2.drop off).take len := stackMemcpy_disjoint hL2 (by omega) (by omega) (by omega)
    have hB : (st2.drop off).take len = (st1.drop off).take len := stackMemcpy_disjoint hL1 (by omega) (by omega) (by omega)
    exact hA.trans (hB.trans (stackMemcpy_disjoint hLen (by omega) (by omega) (by omega)))
  have hCst3 : HasSer10Consts st3 := ⟨(hPres3 2208 16 (Or.inl (by omega))).trans hCst.1,
    (hPres3 2192 16 (Or.inl (by omega))).trans hCst.2.1, (hPres3 2176 16 (Or.inl (by omega))).trans hCst.2.2.1,
    (hPres3 2160 16 (Or.inl (by omega))).trans hCst.2.2.2⟩
  have hU3 : (st3.drop 2224).take 512 = poly16VecBytes u := by
    have h1 : (st3.drop 2224).take 512 = (st2.drop 15720).take 512 := stackMemcpy_dst hL2 (by omega) (by omega)
    have h2 : (st2.drop 15720).take 512 = (st1.drop 2232).take 512 := by
      rw [show (15720 : Nat) = 15712 + 8 by omega, ← drop_take_sub st2 15712 8 520 512 (by omega),
          stackMemcpy_dst hL1 (by omega) (by omega), drop_take_sub st1 2224 8 520 512 (by omega)]
    exact h1.trans (h2.trans ((stackMemcpy_dst hLen (by omega) (by omega)).trans hUi))
  refine step_b233_to_b235 _ _ u hL3 hCst3 hU3 fun st4 hL4 hP4 hSer4 => ?_
  rcases b235_step_rfl i with ⟨t1, t2, t3, ht1, hta1, ht2, hta2, ht3, htcond, ht232⟩
  refine arm64WpBlock_enter (bid := 235) rfl ?_
  have hSplit235 : mlkemV5Encaps1_l1.blocks[235]!.ops.map .orig =
      (mlkemV5Encaps1_l1.blocks[235]!.ops.take 8).map .orig ++
      PromotedOp.orig (.call 2 1 [2, 0, 4]) ::
      (((mlkemV5Encaps1_l1.blocks[235]!.ops.drop 9).take 6).map .orig ++
      PromotedOp.orig (.call 2 1 [4, 0, 2]) ::
      ((mlkemV5Encaps1_l1.blocks[235]!.ops.drop 16).map .orig ++ [])) := rfl
  rw [hSplit235, ← List.map_reverse]
  refine step_bufLog_stack_memcpy hMemcpy hab hL4 (fun _ _ _ _ h => by cases h) ht1 hta1
    (by omega) (by omega) (Or.inl (by omega)) ?_
  dsimp only [applyWrites, List.foldr_nil]
  let st5 := stackMemcpy st4 16240 16560 320
  have hL5 : st5.length = 16896 := stackMemcpy_length hL4 (by omega) (by omega)
  refine step_bufLog_stack_memcpy hMemcpy hab hL5 (fun _ _ _ _ h => by cases h) ht2 hta2
    (by omega) (by omega) (Or.inl (by omega)) ?_
  dsimp only [applyWrites, List.foldr_nil]
  let st6 := stackMemcpy st5 (11472 + 320 * i.val) 16240 320
  have hL6 : st6.length = 16896 := stackMemcpy_length hL5 (by omega) (by omega)
  refine arm64WpFuncM_of_stepBufLog_stack hL6 (fun _ _ _ _ h => by cases h) ht3 ?_
  dsimp only [applyWrites, List.foldr_nil]
  have hTerm235 : mlkemV5Encaps1_l1.blocks[235]!.term = .condBr 0 232 [30, 29, 28, 27, 26, 24] 236 [] := rfl
  simp only [evalPromotedOps, hTerm235, evalPromotedTerm, envGet_map_symVal, htcond,
    SymVal.eval, Val.asBool, envGetList_map_symVal, ht232]
  have hP6 : ∀ off len, off + len ≤ 2224 ∨ (4320 ≤ off ∧ off + len ≤ 11472 + 320 * i.val) ∨
      (11472 + 320 * (i.val + 1) ≤ off ∧ off + len ≤ 15712) →
      (st6.drop off).take len = (stack.drop off).take len := fun off len hD =>
    (stackMemcpy_disjoint hL5 (by omega) (by omega) (by omega)).trans <|
      (stackMemcpy_disjoint hL4 (by omega) (by omega) (by omega)).trans <|
        (hP4 off len (by omega)).trans (hPres3 off len (by omega))
  have hOut6 : (st6.drop (11472 + 320 * i.val)).take 320 = ser10Poly u :=
    (stackMemcpy_dst hL5 (by omega) (by omega)).trans ((stackMemcpy_dst hL4 (by omega) (by omega)).trans hSer4)
  have hFin := hCont st6 hL6 hP6 hOut6
  by_cases hMore : i.val + 1 < 3
  · simp only [hMore, ↓reduceIte] at hFin ⊢; exact hFin
  · simp only [hMore, ↓reduceIte, List.map_nil] at hFin ⊢; exact hFin

private def b231Writes : List (Nat × MemW × Val) :=
  [ (2160, .w128, .v128 (dup4x32 10321340#32)), (2176, .w128, .v128 (dup4x32 1664#32)),
    (2192, .w128, .v128 (dup4x32 67107840#32)), (5856, .w64, .int .w64 0#64),
    (2208, .w128, .v128 (dup8x16 3329#16)) ]

private theorem b231_step_rfl :
    let ops := mlkemV5Encaps1_l1.blocks[231]!.ops
    ∃ s1 s2,
      stepBufLog (fun _ _ _ => none) (ops.take 11) [] [] = some (s1, []) ∧
      [0, 9, 7].map (symEnvGet s1) = [.ptr 0 4320, .ptr 0 2224, .val (.int .w64 1536#64)] ∧
      stepBufLog (fun _ _ _ => none) (ops.drop 12) (.ptr 0 4320 :: s1) [] = some (s2, b231Writes) ∧
      [41, 15, 13, 11, 39, 7].map (symEnvGet s2) = b232SArgs 0 :=
  ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem step_b231_to_b236 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack0 : List (BitVec 8)} {F : SepProp} (u0 u1 u2 : Poly16)
    (hMemcpy : Encaps1MemcpyFullOk envCtx) (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hLen : stack0.length = 16896)
    (hU0 : (stack0.drop 2224).take 512 = poly16VecBytes u0)
    (hU1 : (stack0.drop 2736).take 512 = poly16VecBytes u1)
    (hU2 : (stack0.drop 3248).take 512 = poly16VecBytes u2)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (∀ off len, off + len ≤ 2160 → (stack'.drop off).take len = (stack0.drop off).take len) →
      (stack'.drop 6800).take 32 = (stack0.drop 6800).take 32 →
      (stack'.drop 12480).take 1536 = (stack0.drop 12480).take 1536 →
      (stack'.drop 11472).take 960 = ser10Poly u0 ++ ser10Poly u1 ++ ser10Poly u2 →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
        (keptAllocaPlan 16896) post tailPost 236 [] []) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
      (keptAllocaPlan 16896) post tailPost 231 [] [] := by
  rcases b231_step_rfl with ⟨s1, s2, hs1, ha1, hs2, h232args⟩
  refine arm64WpBlock_enter (bid := 231) rfl ?_
  have hSplit231 : mlkemV5Encaps1_l1.blocks[231]!.ops.map .orig =
      (mlkemV5Encaps1_l1.blocks[231]!.ops.take 11).map .orig ++
      PromotedOp.orig (.call 2 1 [0, 9, 7]) :: ((mlkemV5Encaps1_l1.blocks[231]!.ops.drop 12).map .orig ++ []) := rfl
  rw [hSplit231, show ([] : List Val).reverse = ([] : List SymVal).map (SymVal.eval (fun _ => ab 0)) from rfl]
  refine step_bufLog_stack_memcpy hMemcpy hab hLen (fun _ _ _ _ h => by cases h) hs1 ha1
    (by omega) (by omega) (Or.inr (by omega)) ?_
  dsimp only [applyWrites, List.foldr_nil]
  let st1 := stackMemcpy stack0 4320 2224 1536
  have hL1 : st1.length = 16896 := stackMemcpy_length hLen (by omega) (by omega)
  refine arm64WpFuncM_of_stepBufLog_stack hL1 (fun _ _ _ _ h => by cases h) hs2 ?_
  let st2 := applyWrites b231Writes st1
  have hWB2 : ∀ p ∈ b231Writes, p.1 + p.2.1.bytes ≤ st1.length := fun p hp => by
    rw [hL1]; exact stepBufLog_writes_bound hs2 (fun _ h => by cases h) p hp
  have hL2 : st2.length = 16896 := (applyWrites_length hWB2).trans hL1
  have hDisj2 : ∀ off len, off + len ≤ 2160 ∨ (4320 ≤ off ∧ off + len ≤ 5856) ∨ 5864 ≤ off →
      (st2.drop off).take len = (st1.drop off).take len := fun off len hD =>
    applyWrites_slice_disjoint hWB2 fun p hp => by
      simp only [b231Writes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have hCst2 : HasSer10Consts st2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (applyWrites_slice_at (k := 4) hWB2 rfl fun q hq => by
        simp only [b231Writes, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl <;> dsimp [MemW.bytes] <;> omega).trans (val_encodeLE_w128_eq _)
    · exact (applyWrites_slice_at (k := 2) hWB2 rfl fun q hq => by
        simp only [b231Writes, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl|rfl <;> dsimp [MemW.bytes] <;> omega).trans (val_encodeLE_w128_eq _)
    · exact (applyWrites_slice_at (k := 1) hWB2 rfl fun q hq => by
        simp only [b231Writes, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl; dsimp [MemW.bytes]; omega).trans (val_encodeLE_w128_eq _)
    · exact (applyWrites_slice_at (k := 0) hWB2 rfl fun _ hq => by simp [List.take] at hq).trans (val_encodeLE_w128_eq _)
  have hUcopy : ∀ (k : Nat), k < 3 → (st2.drop (4320 + 512 * k)).take 512 = (stack0.drop (2224 + 512 * k)).take 512 :=
    fun k hk => by
      rw [hDisj2 (4320 + 512 * k) 512 (Or.inr (Or.inl (by omega))),
          ← drop_take_sub st1 4320 (512 * k) 1536 512 (by omega), stackMemcpy_dst hLen (by omega) (by omega),
          drop_take_sub stack0 2224 (512 * k) 1536 512 (by omega)]
  have hTerm231 : mlkemV5Encaps1_l1.blocks[231]!.term = .br 232 [41, 15, 13, 11, 39, 7] := rfl
  simp only [evalPromotedOps, hTerm231, evalPromotedTerm, envGetList_map_symVal, h232args, arm64WpFuncM_ret]
  refine step_b232_iter 0 u0 hMemcpy hab hL2 hCst2 ((hUcopy 0 (by omega)).trans hU0) fun st3 hL3 hP3 hCt0 => ?_
  have hCst3 : HasSer10Consts st3 := ⟨(hP3 2208 16 (Or.inl (by omega))).trans hCst2.1,
    (hP3 2192 16 (Or.inl (by omega))).trans hCst2.2.1, (hP3 2176 16 (Or.inl (by omega))).trans hCst2.2.2.1,
    (hP3 2160 16 (Or.inl (by omega))).trans hCst2.2.2.2⟩
  refine step_b232_iter 1 u1 hMemcpy hab hL3 hCst3
    ((hP3 4832 512 (Or.inr (Or.inl (by omega)))).trans ((hUcopy 1 (by omega)).trans hU1)) fun st4 hL4 hP4 hCt1 => ?_
  have hCst4 : HasSer10Consts st4 := ⟨(hP4 2208 16 (Or.inl (by omega))).trans hCst3.1,
    (hP4 2192 16 (Or.inl (by omega))).trans hCst3.2.1, (hP4 2176 16 (Or.inl (by omega))).trans hCst3.2.2.1,
    (hP4 2160 16 (Or.inl (by omega))).trans hCst3.2.2.2⟩
  refine step_b232_iter 2 u2 hMemcpy hab hL4 hCst4
    ((hP4 5344 512 (Or.inr (Or.inl (by omega)))).trans ((hP3 5344 512 (Or.inr (Or.inl (by omega)))).trans ((hUcopy 2 (by omega)).trans hU2)))
    fun st5 hL5 hP5 hCt2 => ?_
  dsimp only [Fin.val_two]; simp only [show ¬(2 + 1 < 3) by decide, ↓reduceIte]
  refine hCont st5 hL5
    (fun off len hB => (hP5 off len (Or.inl (by omega))).trans <| (hP4 off len (Or.inl (by omega))).trans <|
      (hP3 off len (Or.inl (by omega))).trans <| (hDisj2 off len (Or.inl (by omega))).trans
        (stackMemcpy_disjoint hLen (by omega) (by omega) (Or.inl (by omega))))
    ((hP5 6800 32 (Or.inr (Or.inl (by omega)))).trans <| (hP4 6800 32 (Or.inr (Or.inl (by omega)))).trans <|
      (hP3 6800 32 (Or.inr (Or.inl (by omega)))).trans <| (hDisj2 6800 32 (Or.inr (Or.inr (by omega)))).trans
        (stackMemcpy_disjoint hLen (by omega) (by omega) (Or.inr (by omega))))
    ((hP5 12480 1536 (Or.inr (Or.inr (by omega)))).trans <| (hP4 12480 1536 (Or.inr (Or.inr (by omega)))).trans <|
      (hP3 12480 1536 (Or.inr (Or.inr (by omega)))).trans <| (hDisj2 12480 1536 (Or.inr (Or.inr (by omega)))).trans
        (stackMemcpy_disjoint hLen (by omega) (by omega) (Or.inr (by omega)))) ?_
  rw [show (960 : Nat) = (320 + 320) + 320 by omega, slice_append_split, slice_append_split]
  rw [show (st5.drop 11472).take 320 = ser10Poly u0 from
        (hP5 11472 320 (Or.inr (Or.inl (by omega)))).trans ((hP4 11472 320 (Or.inr (Or.inl (by omega)))).trans hCt0),
      show (st5.drop (11472 + 320)).take 320 = ser10Poly u1 from
        (hP5 11792 320 (Or.inr (Or.inl (by omega)))).trans hCt1,
      show (st5.drop (11472 + (320 + 320))).take 320 = ser10Poly u2 from hCt2]

private def e2Writes (vecs : Fin 32 → BitVec 128) (start : Nat) : Nat → List (Nat × MemW × Val)
  | 0 => []
  | n + 1 => (3760 + 16 * (start + n), .w128, .v128 (vecs ⟨(start + n) % 32, Nat.mod_lt _ (by decide)⟩)) ::
      e2Writes vecs start n

private theorem e2Writes_mem (vecs : Fin 32 → BitVec 128) (start : Nat) :
    ∀ n p, p ∈ e2Writes vecs start n → 3760 + 16 * start ≤ p.1 ∧ p.1 + p.2.1.bytes ≤ 3760 + 16 * (start + n)
  | 0, _, hp => by cases hp
  | n + 1, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hR
      · dsimp [MemW.bytes]; omega
      · have h := e2Writes_mem vecs start n p hR; omega

private theorem e2Writes_hit (vecs : Fin 32 → BitVec 128) (start : Nat) :
    ∀ (n j : Nat) (bs : List (BitVec 8)) (h32 : start + n ≤ 32) (_hLen : 3760 + 16 * (start + n) ≤ bs.length)
      (_hGe : start ≤ j) (hLt : j < start + n),
      ((applyWrites (e2Writes vecs start n) bs).drop (3760 + 16 * j)).take 16 = leBytes128 (vecs ⟨j, by omega⟩)
  | 0, _, _, _, _, _, hj => by omega
  | n + 1, j, bs, h32, hLen, hGe, hLt => by
      have hWB : ∀ q ∈ e2Writes vecs start (n + 1), q.1 + q.2.1.bytes ≤ bs.length := fun q hq => by
        have := e2Writes_mem vecs start (n + 1) q hq; omega
      by_cases hEq : j = start + n
      · subst hEq
        have hH := applyWrites_slice_head (bs := bs) hWB
        simpa [e2Writes, val_encodeLE_w128_eq, Nat.mod_eq_of_lt (show start + n < 32 by omega)] using hH
      · have hRestLen : (applyWrites (e2Writes vecs start n) bs).length = bs.length :=
          applyWrites_length fun q hq => hWB q (List.mem_cons_of_mem _ hq)
        have hD := updateBytes_slice_disjoint (bs := applyWrites (e2Writes vecs start n) bs)
          (off := 3760 + 16 * (start + n)) (patch := Val.encodeLE .w128 (.v128 (vecs ⟨(start + n) % 32, Nat.mod_lt _ (by decide)⟩)))
          (off' := 3760 + 16 * j) (len' := 16)
          (by rw [Val.encodeLE_length, hRestLen]; dsimp [MemW.bytes]; omega) (Or.inl (by omega))
        exact hD.trans (e2Writes_hit vecs start n j bs (by omega) (by omega) hGe (by omega))

private def b236RandLoadFn (randLo randHi : BitVec 128) : Nat → MemW → Nat → Option SymVal
  | 0, .w64, off => if off == 16 then some (.ptr 1 0) else none
  | 1, .w128, off => if off == 0 then some (.val (.v128 randLo)) else if off == 16 then some (.val (.v128 randHi)) else none
  | _, _, _ => none

private def b236SsLoadFn (ssLo ssHi : BitVec 128) : Nat → MemW → Nat → Option SymVal
  | 0, .w128, off => if off == 6800 then some (.val (.v128 ssLo)) else if off == 6816 then some (.val (.v128 ssHi)) else none
  | _, _, _ => none

private def e2LoadFn (esPtr esLen : BitVec 64) (vecs : Fin 32 → BitVec 128) : Nat → MemW → Nat → Option SymVal
  | 0, .w64, off => if off == 24 then some (.val (.int .w64 esPtr)) else if off == 32 then some (.val (.int .w64 esLen)) else none
  | 0, .w128, off =>
      if off == 1808 then some (.val (.v128 (vecs ⟨0, by decide⟩)))
      else if off == 1776 then some (.val (.v128 (vecs ⟨1, by decide⟩)))
      else if off == 1744 then some (.val (.v128 (vecs ⟨2, by decide⟩)))
      else if 1280 ≤ off ∧ off < 1744 ∧ off % 16 == 0 then
        some (.val (.v128 (vecs ⟨(31 - (off - 1280) / 16) % 32, Nat.mod_lt _ (by decide)⟩)))
      else none
  | _, _, _ => none

private theorem b236_step_rfl (randLo randHi ssLo ssHi : BitVec 128) (esPtr esLen : BitVec 64)
    (vecs : Fin 32 → BitVec 128) :
    let ops := mlkemV5Encaps1_l1.blocks[236]!.ops
    ∃ s1 s2 s3 s4 s5,
      stepBufLog (fun _ _ _ => none) (ops.take 10) [] [] = some (s1, []) ∧
      [0, 2, 6].map (symEnvGet s1) = [.ptr 0 5264, .ptr 0 12480, .val (.int .w64 1536#64)] ∧
      stepBufLog (b236RandLoadFn randLo randHi) ((ops.drop 11).take 18) (.ptr 0 5264 :: s1) [] =
        some (s2, [(4288, .w128, .v128 randHi), (4272, .w128, .v128 randLo)]) ∧
      [10, 8, 6].map (symEnvGet s2) = [.ptr 0 4304, .ptr 0 11472, .val (.int .w64 960#64)] ∧
      stepBufLog (b236SsLoadFn ssLo ssHi) ((ops.drop 30).take 16) (.ptr 0 4304 :: s2) [] =
        some (s3, [(14032, .w128, .v128 ssHi), (14016, .w128, .v128 ssLo)]) ∧
      [6, 2, 4].map (symEnvGet s3) = [.ptr 0 6864, .ptr 0 4304, .val (.int .w64 960#64)] ∧
      stepBufLog (fun _ _ _ => none) ((ops.drop 47).take 5) (.ptr 0 6864 :: s3) [] = some (s4, []) ∧
      [4, 2, 0].map (symEnvGet s4) = [.ptr 0 2224, .ptr 0 5264, .val (.int .w64 1536#64)] ∧
      stepBufLog (e2LoadFn esPtr esLen vecs) (ops.drop 53) (.ptr 0 2224 :: s4) [] =
        some (s5, e2Writes vecs 0 15) ∧
      [45, 49, 46, 0].map (symEnvGet s5) =
        [.ptr 0 2224, .val (.int .w64 esPtr), .val (.int .w64 esLen), .val (.v128 (vecs ⟨15, by decide⟩))] :=
  ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b237_step_rfl (esPtr esLen : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    let ops := mlkemV5Encaps1_l1.blocks[237]!.ops
    let args237 : List SymVal := [.ptr 0 2224, .val (.int .w64 esPtr), .val (.int .w64 esLen), .val (.v128 (vecs ⟨15, by decide⟩))]
    ∃ t1 t2,
      stepBufLog (e2LoadFn esPtr esLen vecs) (ops.take 66) args237.reverse [] = some (t1, e2Writes vecs 15 17) ∧
      [52, 51, 50].map (symEnvGet t1) = [.ptr 0 2224, .val (.int .w64 esPtr), .val (.int .w64 esLen)] ∧
      stepBufLog (fun _ _ _ => none) (ops.drop 67) (.val (.int .w64 0xff#64) :: t1) [] = some (t2, []) ∧
      symEnvGet t2 1 = .val (.bool true) :=
  ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem e2LoadFn_ok {ab : AllocaId → BitVec 64} {bases : Nat → BitVec 64} {roCells : List BufCell}
    {stack : List (BitVec 8)} {esPtr esLen : BitVec 64} {vecs : Fin 32 → BitVec 128}
    (hB0 : bases 0 = ab 0) (hLen : stack.length = 16896)
    (hEsP : (stack.drop 24).take 8 = leBytes64 esPtr) (hEsL : (stack.drop 32).take 8 = leBytes64 esLen)
    (hRev : (stack.drop 1280).take 464 = e2RevBytesFrom vecs 29)
    (hV2 : (stack.drop 1744).take 16 = leBytes128 (vecs ⟨2, by decide⟩))
    (hV1 : (stack.drop 1776).take 16 = leBytes128 (vecs ⟨1, by decide⟩))
    (hV0 : (stack.drop 1808).take 16 = leBytes128 (vecs ⟨0, by decide⟩)) :
    ∀ i w off sv, e2LoadFn esPtr esLen vecs i w off = some sv →
      ((BufCell.init (ab 0) .full stack :: roCells)[i]?).bind
        (fun c => c.read (bases i + BitVec.ofNat 64 off) w) = some (sv.eval bases) := fun i w off sv hL => by
  cases i with
  | succ _ => simp [e2LoadFn] at hL
  | zero =>
      rw [hB0]; cases w <;> simp only [e2LoadFn] at hL <;> try cases hL
      · split at hL
        · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL; exact read_init_w64_of_slice (dq := .full) (by omega) (by omega) hEsP
        · split at hL
          · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL; exact read_init_w64_of_slice (dq := .full) (by omega) (by omega) hEsL
          · cases hL
      · split at hL
        · rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; cases hL
          exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) hV0
        · split at hL
          · rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; cases hL
            exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) hV1
          · split at hL
            · rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; cases hL
              exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) hV2
            · split at hL
              · rename_i hRng; cases hL
                simp only [beq_iff_eq] at hRng
                have hJ : (off - 1280) / 16 < 29 := by omega
                have hOff : off = 1280 + 16 * ((off - 1280) / 16) := by omega
                have hSl : (stack.drop off).take 16 =
                    leBytes128 (vecs ⟨(31 - (off - 1280) / 16) % 32, Nat.mod_lt _ (by decide)⟩) := by
                  rw [hOff, ← drop_take_sub stack 1280 (16 * ((off - 1280) / 16)) 464 16 (by omega), hRev]
                  have hc := e2RevBytesFrom_chunk16 vecs 29 ((off - 1280) / 16) hJ
                  simpa [show 3 + (29 - 1 - (off - 1280) / 16) = 31 - (off - 1280) / 16 by omega] using hc
                exact read_init_w128_of_slice (dq := .full) (by omega) (by omega) hSl
              · cases hL

private theorem b236_ops_split :
    mlkemV5Encaps1_l1.blocks[236]!.ops.map .orig =
      (mlkemV5Encaps1_l1.blocks[236]!.ops.take 10).map .orig ++
      PromotedOp.orig (.call 2 1 [0, 2, 6]) ::
      (((mlkemV5Encaps1_l1.blocks[236]!.ops.drop 11).take 18).map .orig ++
      PromotedOp.orig (.call 2 1 [10, 8, 6]) ::
      (((mlkemV5Encaps1_l1.blocks[236]!.ops.drop 30).take 16).map .orig ++
      PromotedOp.orig (.call 2 1 [6, 2, 4]) ::
      (((mlkemV5Encaps1_l1.blocks[236]!.ops.drop 47).take 5).map .orig ++
      PromotedOp.orig (.call 2 1 [4, 2, 0]) ::
      ((mlkemV5Encaps1_l1.blocks[236]!.ops.drop 53).map .orig ++ [])))) := rfl

private theorem b237_ops_split :
    mlkemV5Encaps1_l1.blocks[237]!.ops.map .orig =
      (mlkemV5Encaps1_l1.blocks[237]!.ops.take 66).map .orig ++
      PromotedOp.orig (.call 36 1 [52, 51, 50]) :: ((mlkemV5Encaps1_l1.blocks[237]!.ops.drop 67).map .orig ++ []) := rfl

private theorem step_b236_to_b237 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack0 ct1 ssBytes randBytes : List (BitVec 8)} {randPtr esPtr esLen : BitVec 64}
    {dqRand : Dfrac} {r0 r1 r2 e2 : Poly16} {F : SepProp}
    (hMemcpy : Encaps1MemcpyFullOk envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hLen : stack0.length = 16896)
    (hSsLen : ssBytes.length = 32) (hRandLen : randBytes.length = 32)
    (hRandP : (stack0.drop 16).take 8 = leBytes64 randPtr)
    (hEsP : (stack0.drop 24).take 8 = leBytes64 esPtr) (hEsL : (stack0.drop 32).take 8 = leBytes64 esLen)
    (hE2Rev : (stack0.drop 1280).take 464 = e2RevBytesFrom (PolyVec128 e2) 29)
    (hE2_2 : (stack0.drop 1744).take 16 = leBytes128 (PolyVec128 e2 ⟨2, by decide⟩))
    (hE2_1 : (stack0.drop 1776).take 16 = leBytes128 (PolyVec128 e2 ⟨1, by decide⟩))
    (hE2_0 : (stack0.drop 1808).take 16 = leBytes128 (PolyVec128 e2 ⟨0, by decide⟩))
    (hSs : (stack0.drop 6800).take 32 = ssBytes) (hCt1 : (stack0.drop 11472).take 960 = ct1)
    (hRHat : (stack0.drop 12480).take 1536 = poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (∀ off len, off + len ≤ 2224 → (stack'.drop off).take len = (stack0.drop off).take len) →
      (stack'.drop 2224).take 1536 = poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 →
      (∀ j (hj : j < 15), (stack'.drop (3760 + 16 * j)).take 16 = leBytes128 (PolyVec128 e2 ⟨j, by omega⟩)) →
      (stack'.drop 4272).take 32 = randBytes →
      (stack'.drop 6864).take 960 = ct1 →
      (stack'.drop 14016).take 32 = ssBytes →
      (ptsTo (ab 0) .full stack' ∗ ptsTo randPtr dqRand randBytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost 237
          [.int .w64 (ab 0 + 2224#64), .int .w64 esPtr, .int .w64 esLen, .v128 (PolyVec128 e2 ⟨15, by decide⟩)] []) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo randPtr dqRand randBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost 236 [] [] := by
  let randLo := word128OfBytesLE randBytes 0; let randHi := word128OfBytesLE randBytes 16
  let ssLo := word128OfBytesLE ssBytes 0; let ssHi := word128OfBytesLE ssBytes 16
  let bases : Nat → BitVec 64 | 0 => ab 0 | 1 => randPtr | _ => 0
  let roCells : List BufCell := [.init randPtr dqRand randBytes]
  have hRoInit : ∀ c ∈ roCells, ∃ base dq bs, c = .init base dq bs ∧ bs.length ≤ 2 ^ 64 := fun c hc => by
    simp only [roCells, List.mem_singleton] at hc; subst hc; exact ⟨randPtr, dqRand, randBytes, rfl, by omega⟩
  have hRoBases : ∀ j c, roCells[j]? = some c → ∃ base dq bs, c = .init base dq bs ∧ base = bases (j + 1) := fun j c hc => by
    cases j with
    | zero => simp [roCells] at hc; subst hc; exact ⟨randPtr, dqRand, randBytes, rfl, rfl⟩
    | succ _ => simp [roCells] at hc
  have hEvalPtr : ∀ off, (SymVal.ptr 0 off).eval bases = .int .w64 (ab 0 + BitVec.ofNat 64 off) := fun off => by
    cases off with | zero => simp [SymVal.eval, bases] | succ _ => rfl
  rcases b236_step_rfl randLo randHi ssLo ssHi esPtr esLen (PolyVec128 e2) with
    ⟨s1, s2, s3, s4, s5, hs1, ha1, hs2, ha2, hs3, ha3, hs4, ha4, hs5, h237args⟩
  refine arm64WpBlock_enter (bid := 236) rfl ?_
  rw [b236_ops_split, show ([] : List Val).reverse = ([] : List SymVal).map (SymVal.eval bases) from rfl]
  refine Entails.trans (Q := ptsTo (ab 0) .full stack0 ∗ interpBufMem arm64V4Arch.logic roCells ∗ F)
    (by simp only [roCells, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.refl _) ?_
  -- Seg 1 + memcpy(5264, 12480, 1536)
  refine arm64WpFuncM_of_stepBufLog hLen hRoInit rfl hRoBases (fun _ _ _ _ h => by cases h) hs1 ?_
  dsimp only [applyWrites, List.foldr_nil]
  rw [evalPromotedOps, envGetList_map_symVal, ha1]; simp only [List.map_cons, List.map_nil, SymVal.eval]
  refine step_stack_memcpy_abs hMemcpy hab hLen (by omega) (by omega) (Or.inl (by omega)) fun st1 hL1 hDst1 hDisj1 => ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, ← hEvalPtr, ← List.map_cons]
  -- Seg 2 (rand) + memcpy(4304, 11472, 960)
  have hLoad2 : ∀ i w off sv, b236RandLoadFn randLo randHi i w off = some sv →
      ((BufCell.init (ab 0) .full st1 :: roCells)[i]?).bind (fun c => c.read (bases i + BitVec.ofNat 64 off) w) = some (sv.eval bases) :=
    fun i w off sv hL => by
      cases i with
      | zero =>
          cases w <;> simp only [b236RandLoadFn] at hL <;> try cases hL
          split at hL
          · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL
            simpa [bases, SymVal.eval] using read_init_w64_of_slice (dq := .full) (by omega) (by omega)
              ((hDisj1 16 8 (Or.inl (by omega))).trans hRandP)
          · cases hL
      | succ j =>
          cases j with
          | succ _ => simp [b236RandLoadFn] at hL
          | zero =>
              cases w <;> simp only [b236RandLoadFn] at hL <;> try cases hL
              split at hL
              · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL
                exact read_init_w128_of_slice (dq := dqRand) (by omega) (by omega) (leBytes128_word128OfBytesLE (by omega)).symm
              · split at hL
                · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL
                  exact read_init_w128_of_slice (dq := dqRand) (by omega) (by omega) (leBytes128_word128OfBytesLE (by omega)).symm
                · cases hL
  refine arm64WpFuncM_of_stepBufLog hL1 hRoInit rfl hRoBases hLoad2 hs2 ?_
  let ws2 : List (Nat × MemW × Val) := [(4288, .w128, .v128 randHi), (4272, .w128, .v128 randLo)]
  let st2a := applyWrites ws2 st1
  have hWB2 : ∀ p ∈ ws2, p.1 + p.2.1.bytes ≤ st1.length := fun p hp => by rw [hL1]; exact stepBufLog_writes_bound hs2 (fun _ h => by cases h) p hp
  have hL2a : st2a.length = 16896 := (applyWrites_length hWB2).trans hL1
  have hDisj2a : ∀ off len, off + len ≤ 4272 ∨ 4304 ≤ off → (st2a.drop off).take len = (st1.drop off).take len := fun off len hD =>
    applyWrites_slice_disjoint hWB2 fun p hp => by
      simp only [ws2, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have hRand2a : (st2a.drop 4272).take 32 = randBytes := by
    rw [show (32 : Nat) = 16 + 16 by omega, slice_append_split]
    have hRLo : (st2a.drop 4272).take 16 = leBytes128 randLo :=
      (applyWrites_slice_at (k := 1) hWB2 rfl fun q hq => by
        simp only [ws2, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; dsimp [MemW.bytes]; omega).trans (val_encodeLE_w128_eq _)
    have hRHi : (st2a.drop 4288).take 16 = leBytes128 randHi :=
      (applyWrites_slice_at (k := 0) hWB2 rfl fun _ hq => by simp [List.take] at hq).trans (val_encodeLE_w128_eq _)
    rw [hRLo, hRHi]; exact leBytes128_pair_eq_32 hRandLen
  rw [evalPromotedOps, envGetList_map_symVal, ha2]; simp only [List.map_cons, List.map_nil, SymVal.eval]
  refine step_stack_memcpy_abs hMemcpy hab hL2a (by omega) (by omega) (Or.inl (by omega)) fun st2 hL2 hDst2 hDisj2 => ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, ← hEvalPtr, ← List.map_cons]
  have hRand2 : (st2.drop 4272).take 32 = randBytes := (hDisj2 4272 32 (Or.inl (by omega))).trans hRand2a
  have hCt1_2 : (st2.drop 4304).take 960 = ct1 :=
    hDst2.trans ((hDisj2a 11472 960 (Or.inr (by omega))).trans ((hDisj1 11472 960 (Or.inr (by omega))).trans hCt1))
  have hRHat2 : (st2.drop 5264).take 1536 = poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 :=
    (hDisj2 5264 1536 (Or.inr (by omega))).trans ((hDisj2a 5264 1536 (Or.inr (by omega))).trans (hDst1.trans hRHat))
  have hSs2 : (st2.drop 6800).take 32 = ssBytes :=
    (hDisj2 6800 32 (Or.inr (by omega))).trans ((hDisj2a 6800 32 (Or.inr (by omega))).trans ((hDisj1 6800 32 (Or.inr (by omega))).trans hSs))
  have hPres2 : ∀ off len, off + len ≤ 2224 → (st2.drop off).take len = (stack0.drop off).take len := fun off len hB =>
    (hDisj2 off len (Or.inl (by omega))).trans ((hDisj2a off len (Or.inl (by omega))).trans (hDisj1 off len (Or.inl (by omega))))
  -- Seg 3 (ss) + memcpy(6864, 4304, 960)
  have hLoad3 : ∀ i w off sv, b236SsLoadFn ssLo ssHi i w off = some sv →
      ((BufCell.init (ab 0) .full st2 :: roCells)[i]?).bind (fun c => c.read (bases i + BitVec.ofNat 64 off) w) = some (sv.eval bases) :=
    fun i w off sv hL => by
      cases i with
      | succ _ => simp [b236SsLoadFn] at hL
      | zero =>
          cases w <;> simp only [b236SsLoadFn] at hL <;> try cases hL
          split at hL
          · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL
            refine read_init_w128_of_slice (dq := .full) (by omega) (by omega) ?_
            rw [← drop_take_sub st2 6800 0 32 16 (by omega), hSs2]; exact (leBytes128_word128OfBytesLE (by omega)).symm
          · split at hL
            · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL
              refine read_init_w128_of_slice (dq := .full) (by omega) (by omega) ?_
              rw [show (6816 : Nat) = 6800 + 16 by omega, ← drop_take_sub st2 6800 16 32 16 (by omega), hSs2]
              exact (leBytes128_word128OfBytesLE (by omega)).symm
            · cases hL
  refine arm64WpFuncM_of_stepBufLog hL2 hRoInit rfl hRoBases hLoad3 hs3 ?_
  let ws3 : List (Nat × MemW × Val) := [(14032, .w128, .v128 ssHi), (14016, .w128, .v128 ssLo)]
  let st3a := applyWrites ws3 st2
  have hWB3 : ∀ p ∈ ws3, p.1 + p.2.1.bytes ≤ st2.length := fun p hp => by rw [hL2]; exact stepBufLog_writes_bound hs3 (fun _ h => by cases h) p hp
  have hL3a : st3a.length = 16896 := (applyWrites_length hWB3).trans hL2
  have hDisj3a : ∀ off len, off + len ≤ 14016 ∨ 14048 ≤ off → (st3a.drop off).take len = (st2.drop off).take len := fun off len hD =>
    applyWrites_slice_disjoint hWB3 fun p hp => by
      simp only [ws3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> dsimp [MemW.bytes] <;> omega
  have hSs3a : (st3a.drop 14016).take 32 = ssBytes := by
    rw [show (32 : Nat) = 16 + 16 by omega, slice_append_split]
    have hSLo : (st3a.drop 14016).take 16 = leBytes128 ssLo :=
      (applyWrites_slice_at (k := 1) hWB3 rfl fun q hq => by
        simp only [ws3, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; dsimp [MemW.bytes]; omega).trans (val_encodeLE_w128_eq _)
    have hSHi : (st3a.drop 14032).take 16 = leBytes128 ssHi :=
      (applyWrites_slice_at (k := 0) hWB3 rfl fun _ hq => by simp [List.take] at hq).trans (val_encodeLE_w128_eq _)
    rw [hSLo, hSHi]; exact leBytes128_pair_eq_32 hSsLen
  rw [evalPromotedOps, envGetList_map_symVal, ha3]; simp only [List.map_cons, List.map_nil, SymVal.eval]
  refine step_stack_memcpy_abs hMemcpy hab hL3a (by omega) (by omega) (Or.inr (by omega)) fun st3 hL3 hDst3 hDisj3 => ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, ← hEvalPtr, ← List.map_cons]
  have hSs3 : (st3.drop 14016).take 32 = ssBytes := (hDisj3 14016 32 (Or.inr (by omega))).trans hSs3a
  have hCt1_3 : (st3.drop 6864).take 960 = ct1 := hDst3.trans ((hDisj3a 4304 960 (Or.inl (by omega))).trans hCt1_2)
  have hRHat3 : (st3.drop 5264).take 1536 = poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 :=
    (hDisj3 5264 1536 (Or.inl (by omega))).trans ((hDisj3a 5264 1536 (Or.inl (by omega))).trans hRHat2)
  have hRand3 : (st3.drop 4272).take 32 = randBytes :=
    (hDisj3 4272 32 (Or.inl (by omega))).trans ((hDisj3a 4272 32 (Or.inl (by omega))).trans hRand2)
  have hPres3 : ∀ off len, off + len ≤ 2224 → (st3.drop off).take len = (stack0.drop off).take len := fun off len hB =>
    (hDisj3 off len (Or.inl (by omega))).trans ((hDisj3a off len (Or.inl (by omega))).trans (hPres2 off len hB))
  -- Seg 4 + memcpy(2224, 5264, 1536)
  refine arm64WpFuncM_of_stepBufLog hL3 hRoInit rfl hRoBases (fun _ _ _ _ h => by cases h) hs4 ?_
  dsimp only [applyWrites, List.foldr_nil]
  rw [evalPromotedOps, envGetList_map_symVal, ha4]; simp only [List.map_cons, List.map_nil, SymVal.eval]
  refine step_stack_memcpy_abs hMemcpy hab hL3 (by omega) (by omega) (Or.inl (by omega)) fun st4 hL4 hDst4 hDisj4 => ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, ← hEvalPtr, ← List.map_cons]
  have hRHat4 : (st4.drop 2224).take 1536 = poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 := hDst4.trans hRHat3
  have hRand4 : (st4.drop 4272).take 32 = randBytes := (hDisj4 4272 32 (Or.inr (by omega))).trans hRand3
  have hCt1_4 : (st4.drop 6864).take 960 = ct1 := (hDisj4 6864 960 (Or.inr (by omega))).trans hCt1_3
  have hSs4 : (st4.drop 14016).take 32 = ssBytes := (hDisj4 14016 32 (Or.inr (by omega))).trans hSs3
  have hPres4 : ∀ off len, off + len ≤ 2224 → (st4.drop off).take len = (stack0.drop off).take len := fun off len hB =>
    (hDisj4 off len (Or.inl (by omega))).trans (hPres3 off len hB)
  -- Seg 5 (e2 vecs 0..14)
  have hLoad5 := e2LoadFn_ok (roCells := roCells) (bases := bases) rfl hL4
    ((hPres4 24 8 (by omega)).trans hEsP) ((hPres4 32 8 (by omega)).trans hEsL)
    ((hPres4 1280 464 (by omega)).trans hE2Rev) ((hPres4 1744 16 (by omega)).trans hE2_2)
    ((hPres4 1776 16 (by omega)).trans hE2_1) ((hPres4 1808 16 (by omega)).trans hE2_0)
  refine arm64WpFuncM_of_stepBufLog hL4 hRoInit rfl hRoBases hLoad5 hs5 ?_
  let st5 := applyWrites (e2Writes (PolyVec128 e2) 0 15) st4
  have hWB5 : ∀ p ∈ e2Writes (PolyVec128 e2) 0 15, p.1 + p.2.1.bytes ≤ st4.length := fun p hp => by
    have := e2Writes_mem (PolyVec128 e2) 0 15 p hp; omega
  have hL5 : st5.length = 16896 := (applyWrites_length hWB5).trans hL4
  have hDisj5 : ∀ off len, off + len ≤ 3760 ∨ 4000 ≤ off → (st5.drop off).take len = (st4.drop off).take len := fun off len hD =>
    applyWrites_slice_disjoint hWB5 fun p hp => by have := e2Writes_mem (PolyVec128 e2) 0 15 p hp; omega
  have hTerm236 : mlkemV5Encaps1_l1.blocks[236]!.term = .br 237 [45, 49, 46, 0] := rfl
  rw [evalPromotedOps, hTerm236, evalPromotedTerm, envGetList_map_symVal, h237args]
  simp only [List.map_cons, List.map_nil, SymVal.eval, bases, arm64WpFuncM_ret]
  refine Entails.trans ?_ (hCont st5 hL5
    (fun off len hB => (hDisj5 off len (Or.inl (by omega))).trans (hPres4 off len hB))
    ((hDisj5 2224 1536 (Or.inl (by omega))).trans hRHat4)
    (fun j hj => e2Writes_hit (PolyVec128 e2) 0 15 j st4 (by omega) (by omega) (by omega) hj)
    ((hDisj5 4272 32 (Or.inr (by omega))).trans hRand4)
    ((hDisj5 6864 960 (Or.inr (by omega))).trans hCt1_4)
    ((hDisj5 14016 32 (Or.inr (by omega))).trans hSs4))
  simp only [roCells, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.refl _

private theorem step_b237_to_b239 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack randBytes : List (BitVec 8)} {esPtr esLen : BitVec 64}
    {r0 r1 r2 e2 : Poly16} {F : SepProp}
    (hToBytes : Encaps1ToBytesOk envCtx)
    (hLen : stack.length = 16896)
    (hRandLen : randBytes.length = 32) (hEsLen : 2080 ≤ esLen.toNat)
    (hEsP : (stack.drop 24).take 8 = leBytes64 esPtr) (hEsL : (stack.drop 32).take 8 = leBytes64 esLen)
    (hE2Rev : (stack.drop 1280).take 464 = e2RevBytesFrom (PolyVec128 e2) 29)
    (hE2_2 : (stack.drop 1744).take 16 = leBytes128 (PolyVec128 e2 ⟨2, by decide⟩))
    (hE2_1 : (stack.drop 1776).take 16 = leBytes128 (PolyVec128 e2 ⟨1, by decide⟩))
    (hE2_0 : (stack.drop 1808).take 16 = leBytes128 (PolyVec128 e2 ⟨0, by decide⟩))
    (hRHat : (stack.drop 2224).take 1536 = poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2)
    (hE2Lo : ∀ j (hj : j < 15), (stack.drop (3760 + 16 * j)).take 16 = leBytes128 (PolyVec128 e2 ⟨j, by omega⟩))
    (hRand : (stack.drop 4272).take 32 = randBytes)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (∀ off len, off + len ≤ 4000 ∨ 4272 ≤ off → (stack'.drop off).take len = (stack.drop off).take len) →
      (ptsTo (ab 0) .full stack' ∗
       ptsTo esPtr .full ((poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2) ++ poly16VecBytes e2 ++ randBytes) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost 239 [] []) :
    (ptsTo (ab 0) .full stack ∗ ptsToUninit esPtr 2080 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost 237
        [.int .w64 (ab 0 + 2224#64), .int .w64 esPtr, .int .w64 esLen, .v128 (PolyVec128 e2 ⟨15, by decide⟩)] [] := by
  rcases b237_step_rfl esPtr esLen (PolyVec128 e2) with ⟨t1, t2, ht1, hta1, ht2, htcond⟩
  refine arm64WpBlock_enter (bid := 237) rfl ?_
  let args237 : List SymVal := [.ptr 0 2224, .val (.int .w64 esPtr), .val (.int .w64 esLen), .val (.v128 (PolyVec128 e2 ⟨15, by decide⟩))]
  have hArgs237Eq : ([.int .w64 (ab 0 + 2224#64), .int .w64 esPtr, .int .w64 esLen, .v128 (PolyVec128 e2 ⟨15, by decide⟩)] : List Val).reverse =
      args237.reverse.map (SymVal.eval (fun _ => ab 0)) := rfl
  rw [b237_ops_split, hArgs237Eq]
  have hLoad6 := e2LoadFn_ok (roCells := []) (bases := fun _ => ab 0) rfl hLen hEsP hEsL hE2Rev hE2_2 hE2_1 hE2_0
  refine arm64WpFuncM_of_stepBufLog_stack hLen hLoad6 ht1 ?_
  have hWB6 : ∀ p ∈ e2Writes (PolyVec128 e2) 15 17, p.1 + p.2.1.bytes ≤ stack.length := fun p hp => by
    have := e2Writes_mem (PolyVec128 e2) 15 17 p hp; omega
  have hL6 : (applyWrites (e2Writes (PolyVec128 e2) 15 17) stack).length = 16896 := (applyWrites_length hWB6).trans hLen
  have hDisj6 : ∀ off len, off + len ≤ 4000 ∨ 4272 ≤ off →
      ((applyWrites (e2Writes (PolyVec128 e2) 15 17) stack).drop off).take len = (stack.drop off).take len := fun off len hD =>
    applyWrites_slice_disjoint hWB6 fun p hp => by have := e2Writes_mem (PolyVec128 e2) 15 17 p hp; omega
  let es : List (BitVec 8) := (poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2) ++ poly16VecBytes e2 ++ randBytes
  have hEsByteLen : es.length = 2080 := by simp [es, poly16VecBytes_length, hRandLen]
  have hEsSlice : ((applyWrites (e2Writes (PolyVec128 e2) 15 17) stack).drop 2224).take 2080 = es := by
    rw [show (2080 : Nat) = (1536 + 512) + 32 by omega, slice_append_split, slice_append_split]
    have hPart1 : ((applyWrites (e2Writes (PolyVec128 e2) 15 17) stack).drop 2224).take 1536 =
        poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 := (hDisj6 2224 1536 (Or.inl (by omega))).trans hRHat
    have hPart2 : ((applyWrites (e2Writes (PolyVec128 e2) 15 17) stack).drop (2224 + 1536)).take 512 = poly16VecBytes e2 := by
      refine poly16VecBytes_eq_of_chunks16 (by simp [hL6]) fun j hj => ?_
      rw [drop_take_sub _ (2224 + 1536) (16 * j) 512 16 (by omega), show 2224 + 1536 + 16 * j = 3760 + 16 * j by omega]
      by_cases hj15 : j < 15
      · exact (hDisj6 (3760 + 16 * j) 16 (Or.inl (by omega))).trans (hE2Lo j hj15)
      · exact e2Writes_hit (PolyVec128 e2) 15 17 j stack (by omega) (by omega) (by omega) (by omega)
    have hPart3 : ((applyWrites (e2Writes (PolyVec128 e2) 15 17) stack).drop (2224 + (1536 + 512))).take 32 = randBytes :=
      (hDisj6 4272 32 (Or.inr (by omega))).trans hRand
    rw [hPart1, hPart2, hPart3]
  generalize hSt6 : applyWrites (e2Writes (PolyVec128 e2) 15 17) stack = st6 at hL6 hDisj6 hEsSlice ⊢
  clear hSt6
  -- Call sym 36 (EncapsState::to_bytes)
  rw [evalPromotedOps, envGetList_map_symVal, hta1]; simp only [List.map_cons, List.map_nil, SymVal.eval]
  rcases hToBytes es hEsByteLen with ⟨spec36, hCall36, hPre36, hPost36⟩
  refine arm64WpFuncM_call spec36
    (F := ptsTo (ab 0) .full (st6.take 2224) ∗ ptsTo (ab 0 + 4304#64) .full (st6.drop 4304) ∗ F) hCall36 ?_ fun rets => ?_
  · rw [ptsTo_split3 (bs := st6) (a := 2224) (b := 2080) (by omega) (by omega), hEsSlice]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (hPre36 _ _ _ hEsLen))
  · refine (sepConj_mono_right _ (hPost36 _ _ _ rets)).trans <|
      Entails.trans (Q := ⌜rets = [.int .w64 0xff#64]⌝ ∗ (ptsTo (ab 0) .full st6 ∗ ptsTo esPtr .full es ∗ F))
        ?_ (sep_pure_elim_l fun hRet => ?_)
    · rw [ptsTo_split3 (bs := st6) (a := 2224) (b := 2080) (by omega) (by omega), hEsSlice]; sep_perm
    · subst hRet
      have hEnv237 : ([.int .w64 0xff#64] : List Val).reverse ++ t1.map (SymVal.eval (fun _ => ab 0)) =
          (.val (.int .w64 0xff#64) :: t1).map (SymVal.eval (fun _ => ab 0)) := rfl
      rw [hEnv237]
      refine arm64WpFuncM_of_stepBufLog_stack hL6 (fun _ _ _ _ h => by cases h) ht2 ?_
      dsimp only [applyWrites, List.foldr_nil]
      have hTerm237 : mlkemV5Encaps1_l1.blocks[237]!.term = .condBr 1 239 [] 238 [10] := rfl
      simp only [evalPromotedOps, hTerm237, evalPromotedTerm, envGet_map_symVal, htcond,
        SymVal.eval, Val.asBool, ↓reduceIte, List.map_nil, arm64WpFuncM_ret]
      exact hCont st6 hL6 hDisj6

private def b239LoadFn (ssPtr sretPtr : BitVec 64) (ssLo ssHi : BitVec 128) : Nat → MemW → Nat → Option SymVal
  | 0, .w64, off => if off == 0 then some (.val (.int .w64 ssPtr)) else if off == 8 then some (.val (.int .w64 sretPtr)) else none
  | 0, .w128, off => if off == 14016 then some (.val (.v128 ssLo)) else if off == 14032 then some (.val (.v128 ssHi)) else none
  | _, _, _ => none

private theorem b239_step_rfl (ssPtr sretPtr : BitVec 64) (ssLo ssHi : BitVec 128) :
    ∃ u1,
      stepBufLog (b239LoadFn ssPtr sretPtr ssLo ssHi) (mlkemV5Encaps1_l1.blocks[239]!.ops.take 16) [] [] = some (u1, []) ∧
      symEnvGet u1 14 = .val (.int .w64 ssPtr) ∧ symEnvGet u1 8 = .val (.v128 ssLo) ∧
      symEnvGet u1 6 = .val (.v128 ssHi) ∧ symEnvGet u1 0 = .val (.int .w64 (sretPtr + 1#64)) ∧
      symEnvGet u1 4 = .ptr 0 6864 ∧ symEnvGet u1 2 = .val (.int .w64 960#64) ∧
      symEnvGet u1 11 = .val (.int .w64 sretPtr) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_b239_to_ret {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack ct1 ssBytes : List (BitVec 8)} {ssPtr sretPtr : BitVec 64} {F : SepProp}
    (hMemcpy960 : Encaps1MemcpyUninit960Ok envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hsretBnd : sretPtr.toNat + 961 ≤ 2 ^ 64)
    (hLen : stack.length = 16896) (hCt1Len : ct1.length = 960) (hSsLen : ssBytes.length = 32)
    (hSsP : (stack.drop 0).take 8 = leBytes64 ssPtr) (hSretP : (stack.drop 8).take 8 = leBytes64 sretPtr)
    (hCt1 : (stack.drop 6864).take 960 = ct1) (hSs : (stack.drop 14016).take 32 = ssBytes)
    (hPost : (ptsTo sretPtr .full ([0#8] ++ ct1) ∗ ptsTo ssPtr .full ssBytes ∗ F) ⊢ post [.int .w64 (sretPtr + 1#64)]) :
    (ptsTo (ab 0) .full stack ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit ssPtr 32 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost 239 [] [] := by
  let ssLo := word128OfBytesLE ssBytes 0; let ssHi := word128OfBytesLE ssBytes 16
  rcases b239_step_rfl ssPtr sretPtr ssLo ssHi with ⟨u1, hu1, h14, h8, h6, h0, h4, h2, h11⟩
  refine arm64WpBlock_enter (bid := 239) rfl ?_
  have hSplit239 : mlkemV5Encaps1_l1.blocks[239]!.ops.map .orig =
      (mlkemV5Encaps1_l1.blocks[239]!.ops.take 16).map .orig ++
      (((mlkemV5Encaps1_l1.blocks[239]!.ops.drop 16).take 4).map .orig ++
      PromotedOp.orig (.call 2 1 [2, 6, 4]) ::
      ((mlkemV5Encaps1_l1.blocks[239]!.ops.drop 21).map .orig ++ [])) := rfl
  rw [hSplit239, show ([] : List Val).reverse = ([] : List SymVal).map (SymVal.eval (fun _ => ab 0)) from rfl]
  have hLoad1 : ∀ i w off sv, b239LoadFn ssPtr sretPtr ssLo ssHi i w off = some sv →
      ([BufCell.init (ab 0) .full stack][i]?).bind (fun c => c.read (ab 0 + BitVec.ofNat 64 off) w) = some (sv.eval (fun _ => ab 0)) :=
    fun i w off sv hL => by
      cases i with
      | succ _ => simp [b239LoadFn] at hL
      | zero =>
          cases w <;> simp only [b239LoadFn] at hL <;> try cases hL
          · split at hL
            · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL; exact read_init_w64_of_slice (dq := .full) (by omega) (by omega) hSsP
            · split at hL
              · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL; exact read_init_w64_of_slice (dq := .full) (by omega) (by omega) hSretP
              · cases hL
          · split at hL
            · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL
              refine read_init_w128_of_slice (dq := .full) (by omega) (by omega) ?_
              rw [← drop_take_sub stack 14016 0 32 16 (by omega), hSs]; exact (leBytes128_word128OfBytesLE (by omega)).symm
            · split at hL
              · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hL
                refine read_init_w128_of_slice (dq := .full) (by omega) (by omega) ?_
                rw [show (14032 : Nat) = 14016 + 16 by omega, ← drop_take_sub stack 14016 16 32 16 (by omega), hSs]
                exact (leBytes128_word128OfBytesLE (by omega)).symm
              · cases hL
  refine arm64WpFuncM_of_stepBufLog_stack hLen hLoad1 hu1 ?_
  dsimp only [applyWrites, List.foldr_nil]
  -- Write ss (32B) into ptsToUninit ssPtr 32 via ops 16..19
  let env1 := u1.map (SymVal.eval (fun _ => ab 0))
  let env2 := .int .w64 (ssPtr + 16#64) :: .int .w64 16#64 :: env1
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]; rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hOps16 : (mlkemV5Encaps1_l1.blocks[239]!.ops.drop 16).take 4 =
      [.store .w128 14 8, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [15, 0], .store .w128 0 8] := rfl
  have hSsReach : BufFuncMReaches [.uninit ssPtr 32]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((mlkemV5Encaps1_l1.blocks[239]!.ops.drop 16).take 4).map .orig) env1 [] (fun e r => .ret (e, r)))
      (fun p m' => p = (env2, []) ∧ m' = [.init ssPtr .full (leBytes128 ssLo), .init (ssPtr + 16#64) .full (leBytes128 ssHi)]) arm64BufRawSem := by
    have h14' : (u1.map (SymVal.eval (fun _ => ab 0)))[14]?.getD (.int .w64 0#64) = .int .w64 ssPtr := by
      change envGet (u1.map (SymVal.eval (fun _ => ab 0))) 14 = _; rw [envGet_map_symVal, h14]; rfl
    have h6' : (u1.map (SymVal.eval (fun _ => ab 0)))[6]?.getD (.int .w64 0#64) = .v128 ssHi := by
      change envGet (u1.map (SymVal.eval (fun _ => ab 0))) 6 = _; rw [envGet_map_symVal, h6]; rfl
    rw [hOps16]; simp only [List.map_cons, List.map_nil, evalPromotedOps, env1, envGet_map_symVal, h14, h8, SymVal.eval, Val.as64]
    refine BufFuncMReaches.store_at (idx := 0) rfl (BufCell.write_uninit_zero_gt ssPtr 32 .w128 (.v128 ssLo) (by omega) (by decide)) ?_
    simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, h14', h6', Val.asInt, ↓reduceDIte]
    refine BufFuncMReaches.store_at (idx := 1) rfl (BufCell.write_uninit_zero_eq (ssPtr + 16#64) .w128 (.v128 ssHi)) ?_
    exact BufFuncMReaches.ret ⟨rfl, by simp [val_encodeLE_w128_eq]⟩
  have hPreSs : (ptsTo (ab 0) .full stack ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit ssPtr 32 ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.uninit ssPtr 32] ∗ (ptsTo (ab 0) .full stack ∗ ptsToUninit sretPtr 961 ∗ F)) := by
    rw [interpBufMem_arm64_uninit, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine hPreSs.trans (wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hSsReach fun _ _ ⟨hp, hm⟩ => ?_)
  subst hp; subst hm; change ((interpBufMem arm64V4Arch.logic _ ) ∗ _) ⊢ _
  rw [interpBufMem_arm64_init, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
  have hMergeSs : (ptsTo ssPtr .full (leBytes128 ssLo) ∗ ptsTo (ssPtr + 16#64) .full (leBytes128 ssHi)) = ptsTo ssPtr .full ssBytes := by
    rw [← leBytes128_pair_eq_32 hSsLen, ptsTo_append (by rw [leBytes128_length, leBytes128_length]; omega), leBytes128_length]
  rw [hMergeSs]
  -- Call memcpy(sretPtr + 1, ab 0 + 6864, 960) at op 20
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ _
  have hArgs20 : envGetList env2 [2, 6, 4] = [.int .w64 (sretPtr + 1#64), .int .w64 (ab 0 + 6864#64), .int .w64 960#64] := by
    have hE2 : ∀ k, envGet env2 (k + 2) = (symEnvGet u1 k).eval (fun _ => ab 0) := fun k => by
      change envGet env1 k = _; exact envGet_map_symVal _ _ _
    simp only [envGetList, List.map_cons, List.map_nil, hE2 0, hE2 4, hE2 2, h0, h4, h2, SymVal.eval]
  rw [evalPromotedOps, hArgs20]
  rcases hMemcpy960 ct1 hCt1Len with ⟨spec960, hCall960, hPre960, hPost960⟩
  have hSret1Va : (sretPtr + 1#64).toNat + 960 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hSrc6864Va : (ab 0 + 6864#64).toNat + 960 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine arm64WpFuncM_call spec960
    (F := ptsTo (ab 0) .full (stack.take 6864) ∗ ptsTo (ab 0 + 7824#64) .full (stack.drop 7824) ∗
          ptsToUninit sretPtr 1 ∗ ptsTo ssPtr .full ssBytes ∗ F) hCall960 ?_ fun rets => ?_
  · rw [show (961 : Nat) = 1 + 960 by omega, ptsToUninit_split sretPtr 1 960 (by omega),
        ptsTo_split3 (bs := stack) (a := 6864) (b := 960) (by omega) (by omega), hCt1]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (hPre960 _ _ hSret1Va hSrc6864Va))
  · refine (sepConj_mono_right _ (hPost960 _ _ rets)).trans <|
      Entails.trans (Q := ⌜rets = [.int .w64 (sretPtr + 1#64)]⌝ ∗
        (interpBufMem arm64V4Arch.logic [.uninit sretPtr 1] ∗
         (ptsTo (ab 0) .full stack ∗ ptsTo (sretPtr + 1#64) .full ct1 ∗ ptsTo ssPtr .full ssBytes ∗ F)))
        ?_ (sep_pure_elim_l fun hRet => ?_)
    · rw [ptsTo_split3 (bs := stack) (a := 6864) (b := 960) (by omega) (by omega), hCt1,
          interpBufMem_arm64_uninit, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
    · subst hRet
      -- Write tag 0#8 into ptsToUninit sretPtr 1 via ops 21..23, jump to b240, ret!
      rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]; rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
      let env3 := .int .w64 (sretPtr + 1#64) :: env2
      let env4 := .int .w8 0#8 :: .int .w64 0#64 :: env3
      have hOps21 : mlkemV5Encaps1_l1.blocks[239]!.ops.drop 21 =
          [.pure (.const .w64 0#64) [], .pure (.trunc .w64 .w8) [0], .store .w8 16 0] := rfl
      have hTagReach : BufFuncMReaches [.uninit sretPtr 1]
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((mlkemV5Encaps1_l1.blocks[239]!.ops.drop 21).map .orig)
            (([.int .w64 (sretPtr + 1#64)] : List Val).reverse ++ env2) [] (fun e r => .ret (e, r)))
          (fun p m' => p = (env4, []) ∧ m' = [.init sretPtr .full [0#8]]) arm64BufRawSem := by
        have h16' : envGet env4 16 = .int .w64 sretPtr := by
          change envGet env1 11 = _; rw [envGet_map_symVal, h11]; rfl
        rw [hOps21]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, evalPromotedOps, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt,
          envGetList, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
        change BufFuncMReaches _ (.store .w8 (envGet env4 16).as64 (envGet env4 0) _) _ _
        rw [h16', show envGet env4 0 = .int .w8 0#8 from rfl]
        refine BufFuncMReaches.store_at (idx := 0) rfl (BufCell.write_uninit_zero_eq sretPtr .w8 (.int .w8 0#8)) ?_
        exact BufFuncMReaches.ret ⟨rfl, rfl⟩
      refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hTagReach fun _ _ ⟨hp4, hm4⟩ => ?_
      subst hp4; subst hm4; change ((interpBufMem arm64V4Arch.logic _) ∗ _) ⊢ _
      rw [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
      change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ _
      have hTerm239 : mlkemV5Encaps1_l1.blocks[239]!.term = .br 240 [2] := rfl
      simp only [evalPromotedOps, hTerm239, evalPromotedTerm, envGetList, env4, env3,
        arm64WpFuncM_ret]
      -- Block 240: Term.ret [0]
      refine arm64WpBlock_enter (bid := 240) rfl ?_
      have hOps240 : mlkemV5Encaps1_l1.blocks[240]!.ops = [] := rfl
      have hTerm240 : mlkemV5Encaps1_l1.blocks[240]!.term = .ret [0] := rfl
      simp only [hOps240, List.map_nil, evalPromotedOps, hTerm240, evalPromotedTerm, envGetList, 
        arm64WpFuncM_ret]
      rw [planKeptRes_encaps1Plan]
      have hMergeSret : (ptsTo sretPtr .full [0#8] ∗ ptsTo (sretPtr + 1#64) .full ct1) =
          ptsTo sretPtr .full ([0#8] ++ ct1) := by
        rw [ptsTo_append (bs1 := [0#8]) (bs2 := ct1) (by simp [hCt1Len])]; rfl
      refine (Entails.trans (Q := ptsTo (ab 0) .full stack ∗
          (ptsTo sretPtr .full ([0#8] ++ ct1) ∗ ptsTo ssPtr .full ssBytes ∗ F))
        (by rw [← hMergeSret]; sep_perm) ?_)
      refine (sepConj_mono_left _ (ptsTo_uninit_of_full (ab 0) stack)).trans ?_
      rw [hLen]
      exact (bupd_frame_r _ _).trans (AtomSep.bupd_mono (sepConj_mono_right _ hPost))

/-! ## 7. Public Phase 6 Theorem (`b231..b240` → `ret`) -/

/-- Phase 6 (`b231..b240` → `ret`) of `mlkem768::incremental::encapsulate1_serialized` on ProofLib V5
    (`keptAllocaPlan 16896`): compresses and serializes `u[0..2]` (`ct1`, `960` B), assembles and
    serializes `EncapsState` (`rHat[0..2] ++ e2 ++ randBytes`, `2080` B) via `sym 36`, writes `ss`
    (`32` B) and `0#8 ++ ct1` (`961` B), returns `sretPtr + 1`, and reclaims the `16896`-byte stack alloca. -/
theorem encaps1V5_phase6_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp)
    (stack0 ssBytes randBytes : List (BitVec 8))
    (ssPtr sretPtr randPtr esPtr esLen : BitVec 64) (dqRand : Dfrac)
    (Bu Br Be : Int) (u0 u1 u2 r0 r1 r2 e2 : Poly16)
    (uVec rHat : Array Poly) (e2Spec : Poly) (F : SepProp)
    (hMemcpy : Encaps1MemcpyFullOk envCtx) (hMemcpy960 : Encaps1MemcpyUninit960Ok envCtx)
    (hToBytes : Encaps1ToBytesOk envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hsretBnd : sretPtr.toNat + 961 ≤ 2 ^ 64)
    (hEsLen : 2080 ≤ esLen.toNat) (hLen : stack0.length = 16896)
    (hSsLen : ssBytes.length = 32) (hRandLen : randBytes.length = 32)
    (hBu : Bu < 3329) (hBr : Br ≤ 1664) (hBe : Be ≤ 1664)
    (hBndU0 : PolyBounded16 Bu u0) (hBndU1 : PolyBounded16 Bu u1) (hBndU2 : PolyBounded16 Bu u2)
    (hRepU0 : PolyRepresents u0 (uVec.getD 0 zeroPoly))
    (hRepU1 : PolyRepresents u1 (uVec.getD 1 zeroPoly))
    (hRepU2 : PolyRepresents u2 (uVec.getD 2 zeroPoly))
    (hBndR0 : PolyBounded16 Br r0) (hBndR1 : PolyBounded16 Br r1) (hBndR2 : PolyBounded16 Br r2)
    (hRepR0 : PolyRepresents r0 (rHat.getD 0 zeroPoly))
    (hRepR1 : PolyRepresents r1 (rHat.getD 1 zeroPoly))
    (hRepR2 : PolyRepresents r2 (rHat.getD 2 zeroPoly))
    (hBndE2 : PolyBounded16 Be e2) (hRepE2 : PolyRepresents e2 e2Spec)
    (hSsP : (stack0.drop 0).take 8 = leBytes64 ssPtr)
    (hSretP : (stack0.drop 8).take 8 = leBytes64 sretPtr)
    (hRandP : (stack0.drop 16).take 8 = leBytes64 randPtr)
    (hEsP : (stack0.drop 24).take 8 = leBytes64 esPtr)
    (hEsL : (stack0.drop 32).take 8 = leBytes64 esLen)
    (hE2Rev : (stack0.drop 1280).take 464 = e2RevBytesFrom (PolyVec128 e2) 29)
    (hE2_2 : (stack0.drop 1744).take 16 = leBytes128 (PolyVec128 e2 ⟨2, by decide⟩))
    (hE2_1 : (stack0.drop 1776).take 16 = leBytes128 (PolyVec128 e2 ⟨1, by decide⟩))
    (hE2_0 : (stack0.drop 1808).take 16 = leBytes128 (PolyVec128 e2 ⟨0, by decide⟩))
    (hU0 : (stack0.drop 2224).take 512 = poly16VecBytes u0)
    (hU1 : (stack0.drop 2736).take 512 = poly16VecBytes u1)
    (hU2 : (stack0.drop 3248).take 512 = poly16VecBytes u2)
    (hSs : (stack0.drop 6800).take 32 = ssBytes)
    (hR0 : (stack0.drop 12480).take 512 = poly16VecBytes r0)
    (hR1 : (stack0.drop 12992).take 512 = poly16VecBytes r1)
    (hR2 : (stack0.drop 13504).take 512 = poly16VecBytes r2)
    (hPost :
      (ptsTo sretPtr .full ([0#8] ++ ((List.range 3).map fun i => compressAndEncode 10 (uVec.getD i zeroPoly)).flatten) ∗
       ptsTo esPtr .full (encapsStateBytes rHat e2Spec randBytes) ∗
       ptsTo ssPtr .full ssBytes ∗
       ptsTo randPtr dqRand randBytes ∗ F) ⊢
        post [.int .w64 (sretPtr + 1#64)]) :
    (ptsTo (ab 0) .full stack0 ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
     ptsToUninit ssPtr 32 ∗ ptsTo randPtr dqRand randBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost 231 [] [] := by
  have hCt1Eq : ser10Poly u0 ++ ser10Poly u1 ++ ser10Poly u2 =
      ((List.range 3).map fun i => compressAndEncode 10 (uVec.getD i zeroPoly)).flatten := by
    rw [ser10Poly_eq_compressAndEncode hBu hBndU0 hRepU0,
        ser10Poly_eq_compressAndEncode hBu hBndU1 hRepU1,
        ser10Poly_eq_compressAndEncode hBu hBndU2 hRepU2]
    have h3 : List.range 3 = [0, 1, 2] := by decide
    simp [h3, List.append_assoc]
  have hCt1Len : (ser10Poly u0 ++ ser10Poly u1 ++ ser10Poly u2).length = 960 := by
    simp [ser10Poly_length]
  have hEsEq : (poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2) ++ poly16VecBytes e2 ++ randBytes =
      encapsStateBytes rHat e2Spec randBytes := by
    rw [encapsStateBytes_eq_append,
        poly16VecBytes_eq_centered (polyBounded16_mono hBr hBndR0) hRepR0,
        poly16VecBytes_eq_centered (polyBounded16_mono hBr hBndR1) hRepR1,
        poly16VecBytes_eq_centered (polyBounded16_mono hBr hBndR2) hRepR2,
        poly16VecBytes_eq_centered (polyBounded16_mono hBe hBndE2) hRepE2]
  have hRHat0 : (stack0.drop 12480).take 1536 = poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 := by
    rw [show (1536 : Nat) = (512 + 512) + 512 by omega, slice_append_split, slice_append_split, hR0, hR1, hR2]
  refine step_b231_to_b236 u0 u1 u2 hMemcpy hab hLen hU0 hU1 hU2 fun st1 hL1 hP1 hSs1 hR1' hCt1' => ?_
  have h236 := step_b236_to_b237 (cfg := cfg) (onExit := onExit) (post := post) (tailPost := tailPost)
    (dqRand := dqRand) (F := ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗ F)
    hMemcpy hab hL1 hSsLen hRandLen
    ((hP1 16 8 (by omega)).trans hRandP) ((hP1 24 8 (by omega)).trans hEsP) ((hP1 32 8 (by omega)).trans hEsL)
    ((hP1 1280 464 (by omega)).trans hE2Rev) ((hP1 1744 16 (by omega)).trans hE2_2)
    ((hP1 1776 16 (by omega)).trans hE2_1) ((hP1 1808 16 (by omega)).trans hE2_0)
    (hSs1.trans hSs) hCt1' (hR1'.trans hRHat0) fun st2 hL2 hP2 hRHat2 hE2Lo2 hRand2 hCt2 hSs2 => by
      have h237 := step_b237_to_b239 (cfg := cfg) (onExit := onExit) (post := post) (tailPost := tailPost)
        (F := ptsToUninit sretPtr 961 ∗ ptsToUninit ssPtr 32 ∗ ptsTo randPtr dqRand randBytes ∗ F)
        hToBytes hL2 hRandLen hEsLen
        ((hP2 24 8 (by omega)).trans ((hP1 24 8 (by omega)).trans hEsP))
        ((hP2 32 8 (by omega)).trans ((hP1 32 8 (by omega)).trans hEsL))
        ((hP2 1280 464 (by omega)).trans ((hP1 1280 464 (by omega)).trans hE2Rev))
        ((hP2 1744 16 (by omega)).trans ((hP1 1744 16 (by omega)).trans hE2_2))
        ((hP2 1776 16 (by omega)).trans ((hP1 1776 16 (by omega)).trans hE2_1))
        ((hP2 1808 16 (by omega)).trans ((hP1 1808 16 (by omega)).trans hE2_0))
        hRHat2 hE2Lo2 hRand2 fun st3 hL3 hP3 => by
          have hSsP3 : (st3.drop 0).take 8 = leBytes64 ssPtr :=
            (hP3 0 8 (Or.inl (by omega))).trans ((hP2 0 8 (by omega)).trans ((hP1 0 8 (by omega)).trans hSsP))
          have hSretP3 : (st3.drop 8).take 8 = leBytes64 sretPtr :=
            (hP3 8 8 (Or.inl (by omega))).trans ((hP2 8 8 (by omega)).trans ((hP1 8 8 (by omega)).trans hSretP))
          have hCt3 : (st3.drop 6864).take 960 = ser10Poly u0 ++ ser10Poly u1 ++ ser10Poly u2 :=
            (hP3 6864 960 (Or.inr (by omega))).trans hCt2
          have hSs3 : (st3.drop 14016).take 32 = ssBytes :=
            (hP3 14016 32 (Or.inr (by omega))).trans hSs2
          have h239 := step_b239_to_ret (cfg := cfg) (onExit := onExit) (post := post) (tailPost := tailPost)
            (F := ptsTo esPtr .full ((poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2) ++ poly16VecBytes e2 ++ randBytes) ∗
                  ptsTo randPtr dqRand randBytes ∗ F)
            hMemcpy960 hab hsretBnd hL3 hCt1Len hSsLen hSsP3 hSretP3 hCt3 hSs3 (by
              rw [hCt1Eq, hEsEq]; exact Entails.trans (by sep_perm) hPost)
          exact Entails.trans (by sep_perm) h239
      exact Entails.trans (by sep_perm) h237
  exact Entails.trans (by sep_perm) h236

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Compress
