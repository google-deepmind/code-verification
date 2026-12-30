/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps2DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Phase 1 for `mlkem768::incremental::encapsulate2` (`b0`..`b10` post-`memcpy`)

Steps `mlkemV5Encaps2_l1` (`Mem2RegPlan.empty`) from block `0` through:
- `b0..b4`: copying `es` (`2080` B) into `stack[0xd0..0x8f0]`, zero-initializing `stack[0x8f0..0x970]`
  (`128` B), loading `cst3b70Vec`, and setting up deserialize loop 0;
- `b5` / `b7` / `b9`: the three 16-iteration 12-bit NEON deserialize loops unpacking
  `ek[0..384]`, `ek[384..768]`, and `ek[768..1152]` into `stack[0x1570..0x1770]`;
- `b6`, `b8`, and `b10` ops `0..11`: the three 512-byte `memcpy` calls copying each deserialized
  polynomial `tHat_i` to `stack[0xf70]`, `stack[0x1170]`, and `stack[0x1370]`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5Deser

open Arm64
open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append ptsToUninit ptsToUninit_split)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.MLKEM (Poly16 byteDecodeRaw)
open GeneratedLean.VDec.MlKemV5Encaps2Decomp (mlkemV5Encaps2_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3b70Vec poly16ToBytes poly16ToBytes_length deser12HalfVec
  deser12_chunk_eq_polyVec128 word128_eq_polyVec128 polyVec128_bytesToPoly16_poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBuf.Matches SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons lookupNat symEnvGet stepMlKemOp stepMlKemOps
  bufFuncMReaches_of_stepMlKemOps bufReaches_br_of_stepMlKemOps bufReaches_condBr_of_stepMlKemOps
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  dup4x32 simdIns32 lane32_simdIns32 pure_lane32_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdTbl16b simdUshl8h)

/-! ## 1. Public Interface Contracts -/

/-- External `memcpy` contract at `(sym := 1, ccId := 1)` for 512-byte full-ownership copies. -/
@[expose] def Encaps2Memcpy512Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dstBs srcBs : List (BitVec 8)),
    dstBs.length = 512 → srcBs.length = 512 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + 512 ≤ 2 ^ 64 → src.toNat + 512 ≤ 2 ^ 64 →
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 512#64]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 512#64] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝)

/-- Exact post-`Op.call 1 1` De Bruijn environment in block `10` (immediately before op `12`). -/
@[expose] def b10PostMemcpyEnv (ab0 sretPtr : BitVec 64) : List Val :=
  [.int .w64 (ab0 + 4976#64), .int .w64 (ab0 + 5488#64), .int .w64 1392#64, .int .w64 (ab0 + 4096#64),
   .int .w64 (ab0 + 5488#64), .int .w64 1392#64, .int .w64 (ab0 + 4976#64), .int .w64 1024#64,
   .int .w64 512#64, .int .w32 512#32, .int .w64 (ab0 + 4096#64), .int .w64 (ab0 + 3952#64), .int .w64 sretPtr]

/-- `Mem2RegPlan` keeping the full 6000-byte stack frame (slot 0) in memory (`planPadsRes = emp`). -/
@[expose] def encaps2Plan : Mem2RegPlan :=
  { kept := [{ slot := 0, off := 0, len := 6000 }] }

/-! ## 2. Pure Byte-Slice & NEON Deserialize Lemmas -/

private theorem chunk16_of_bytes (bs : List (BitVec 8)) (k : Nat) (hk : 16 * k + 16 ≤ bs.length) :
    (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs (16 * k))) := by
  have hLen : ((bs.drop (16 * k)).take 16).length = 16 := by simp; omega
  rw [← ProofLib.Core.V5.val_decodeLE_w128_slice bs (16 * k)]
  exact (Val.encodeLE_decodeLE .w128 hLen).symm

private theorem slice_eq_of_chunks16 {bs₁ bs₂ : List (BitVec 8)} {off n : Nat}
    (hEq : ∀ j < n, (bs₁.drop (off + 16 * j)).take 16 = (bs₂.drop (off + 16 * j)).take 16) :
    (bs₁.drop off).take (16 * n) = (bs₂.drop off).take (16 * n) := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hSplit : ∀ bs : List (BitVec 8), (bs.drop off).take (16 * (m + 1)) =
          (bs.drop off).take (16 * m) ++ (bs.drop (off + 16 * m)).take 16 := fun bs => by
        rw [show 16 * (m + 1) = 16 * m + 16 by omega, List.take_add, List.drop_drop]
      rw [hSplit bs₁, hSplit bs₂, ih (fun j hj => hEq j (by omega)), hEq m (by omega)]

private theorem slice_eq_of_pres_chunks {bs₁ bs₂ : List (BitVec 8)} {lim k0 n : Nat}
    (hPres : ∀ k < lim, (bs₁.drop (16 * k)).take 16 = (bs₂.drop (16 * k)).take 16)
    (hBnd : k0 + n ≤ lim) :
    (bs₁.drop (16 * k0)).take (16 * n) = (bs₂.drop (16 * k0)).take (16 * n) := by
  refine slice_eq_of_chunks16 fun j hj => ?_
  rw [show 16 * k0 + 16 * j = 16 * (k0 + j) by omega]
  exact hPres (k0 + j) (by omega)

private theorem slice_eq_of_pres_lt {bs₁ bs₂ : List (BitVec 8)} {dstOff k0 n : Nat}
    (hPres : ∀ k < 343, 16 * k + 16 ≤ dstOff → k ≠ 12 → (bs₁.drop (16 * k)).take 16 = (bs₂.drop (16 * k)).take 16)
    (hLo : 13 ≤ k0) (hBnd : k0 + n ≤ 343) (hDst : 16 * (k0 + n) ≤ dstOff) :
    (bs₁.drop (16 * k0)).take (16 * n) = (bs₂.drop (16 * k0)).take (16 * n) :=
  slice_eq_of_chunks16 fun j hj => by
    rw [show 16 * k0 + 16 * j = 16 * (k0 + j) by omega]
    exact hPres (k0 + j) (by omega) (by omega) (by omega)

private theorem slice_eq_list_of_chunks16 {bs target : List (BitVec 8)} {off n : Nat}
    (hT : target.length = 16 * n)
    (hEq : ∀ j < n, (bs.drop (off + 16 * j)).take 16 = (target.drop (16 * j)).take 16) :
    (bs.drop off).take (16 * n) = target := by
  have h := slice_eq_of_chunks16 (bs₁ := bs.drop off) (bs₂ := target) (off := 0) (n := n)
    (by simpa [List.drop_drop] using hEq)
  simpa [← hT] using h

private theorem zero_encodeLE_w128 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide +kernel

private theorem dup4x32_fffc0000_eq :
    (340261597812727650982291982701393870848#128 : BitVec 128) = dup4x32 0xfffc0000#32 := by decide +kernel

private theorem simdIns32_2_eq_setSimdLane (w64 : BitVec 64) (w32 : BitVec 32) :
    simdIns32 (w64.zeroExtend 128) 2 w32 =
      AsmCore.setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128) := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [pure_lane32_eq _ ⟨i, hi⟩, lane32_simdIns32]
  have hL : ∀ j < 4, AtomSep.Pure.lane32 (AsmCore.setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)) j =
      if j = 2 then w32 else AtomSep.Pure.lane32 (w64.zeroExtend 128) j := by
    intro j hj; unfold AtomSep.Pure.lane32 AsmCore.setSimdLane
    rcases j with _ | _ | _ | _ | j <;> try omega
    all_goals bv_solve
  rw [hL i hi, pure_lane32_eq _ ⟨i, hi⟩]

private theorem poly16ToBytes_chunk16 (p : Poly16) (k : Nat) (hk : k < 32) :
    ((poly16ToBytes p).drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨k, hk⟩)) := by
  rw [chunk16_of_bytes (poly16ToBytes p) k (by rw [poly16ToBytes_length]; omega),
      word128_eq_polyVec128 (poly16ToBytes p) ⟨k, hk⟩,
      polyVec128_bytesToPoly16_poly16ToBytes p ⟨k, hk⟩]

private def deser12OutVec (ek : List (BitVec 8)) (off : Nat) : BitVec 128 :=
  let w64 := word64OfBytesLE ((ek.drop off).take 8) 0
  let w32 := word32OfBytesLE ((ek.drop (off + 8)).take 4) 0
  simdUshl8h (simdTbl16b (simdIns32 (w64.zeroExtend 128) 2 w32) cst3b70Vec)
    (340261597812727650982291982701393870848#128) &&& dup8x16 0x0fff#16

private theorem deser12OutVec_pair_eq (ek : List (BitVec 8)) (polyIdx c : Nat)
    (hek : ek.length = 1152) (hpi : polyIdx < 3) (hc : c < 16) :
    let tHat : Poly16 := (byteDecodeRaw 12 ((ek.drop (384 * polyIdx)).take 384)).map (BitVec.ofNat 16 ·)
    deser12OutVec ek (384 * polyIdx + 24 * c) = PolyVec128 tHat ⟨2 * c, by omega⟩ ∧
    deser12OutVec ek (384 * polyIdx + 24 * c + 12) = PolyVec128 tHat ⟨2 * c + 1, by omega⟩ := by
  dsimp only [deser12OutVec]
  have hMain := deser12_chunk_eq_polyVec128 ((ek.drop (384 * polyIdx)).take 384) c hc (by simp [hek]; omega)
  dsimp only [deser12HalfVec] at hMain
  have hRead : ∀ off len, off + len ≤ 384 →
      AtomSep.Pure.readSlice ((ek.drop (384 * polyIdx)).take 384) off len =
        (ek.drop (384 * polyIdx + off)).take len := fun off len hBnd => by
    simp only [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]; congr 1; omega
  rw [dup4x32_fffc0000_eq, simdIns32_2_eq_setSimdLane, simdIns32_2_eq_setSimdLane]
  rw [show 384 * polyIdx + 24 * c + 8 = 384 * polyIdx + (24 * c + 8) by omega,
      show 384 * polyIdx + 24 * c + 12 = 384 * polyIdx + (24 * c + 12) by omega,
      show 384 * polyIdx + (24 * c + 12) + 8 = 384 * polyIdx + (24 * c + 20) by omega]
  rw [← hRead (24 * c) 8 (by omega), ← hRead (24 * c + 8) 4 (by omega),
      ← hRead (24 * c + 12) 8 (by omega), ← hRead (24 * c + 20) 4 (by omega)]
  exact hMain

private theorem list_range_map_get {α : Type} {n : Nat} {f g : Nat → α}
    (h : (List.range n).map f = (List.range n).map g) (k : Nat) (hk : k < n) : f k = g k := by
  have h1 := congrArg (·[k]?) h; simp [List.getElem?_range hk] at h1; exact h1

/-! ## 3. Private 4-Cell `BufMem`, `stepMlKemOpsFast`, & `FuncM` Bridges -/

private def encaps2SymMap : SymId → Option SymVal | 0 => some (.ptr 3 0) | _ => none
private def encaps2AllocaMap : AllocaId → Option SymVal | 0 => some (.ptr 2 0) | _ => none

private def mk4Mem (esPtr ekPtr ab0 ro3b70 : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek stack : List (BitVec 8)) : BufMem :=
  [.init esPtr dqEs es, .init ekPtr dqEk ek, .init ab0 .full stack,
   .init ro3b70 .discarded (leBytes128 cst3b70Vec)]

private def mk4Bases (esPtr ekPtr ab0 ro3b70 : BitVec 64) : Nat → BitVec 64
  | 0 => esPtr | 1 => ekPtr | 2 => ab0 | 3 => ro3b70 | _ => 0#64

private theorem interp_mk4Mem (esPtr ekPtr ab0 ro3b70 : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek stack : List (BitVec 8)) (F : SepProp) :
    (ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ ptsTo ab0 .full stack ∗
      ptsTo ro3b70 .discarded (leBytes128 cst3b70Vec) ∗ F) =
    (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek stack) ∗ F) := by
  dsimp only [mk4Mem, interpBufMem, interpBufCell]
  simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_emp]
  sep_perm

private theorem encaps2SymMap_sound (envCtx : Arm64EnvCtx) (esPtr ekPtr ab0 : BitVec 64) :
    ∀ s sv, encaps2SymMap s = some sv →
      sv.eval (mk4Bases esPtr ekPtr ab0 (envCtx.symAddr 0)) = .int .w64 (envCtx.symAddr s) := by
  intro s sv h; cases s with | zero => cases h; rfl | succ _ => cases h

private theorem encaps2AllocaMap_sound (ab : AllocaId → BitVec 64) (esPtr ekPtr ro3b70 : BitVec 64) :
    ∀ slot sv, encaps2AllocaMap slot = some sv →
      sv.eval (mk4Bases esPtr ekPtr (ab 0) ro3b70) = .int .w64 (ab slot) := by
  intro slot sv h; cases slot with | zero => cases h; rfl | succ _ => cases h

private def sbEs (esPtr : BitVec 64) (dqEs : Dfrac) (es : List (BitVec 8)) (fEs : Nat → BitVec 128) : SymBuf :=
  { base := esPtr, len := 2080, dq := dqEs, constBytes := some es, chunk16 := some fEs }
private def sbEk (ekPtr : BitVec 64) (dqEk : Dfrac) (ek : List (BitVec 8)) : SymBuf :=
  { base := ekPtr, len := 1152, dq := dqEk, constBytes := some ek }
private def sbRo (ro3b70 : BitVec 64) : SymBuf :=
  { base := ro3b70, len := 16, dq := .discarded, constBytes := some (leBytes128 cst3b70Vec), chunk16 := some (fun _ => cst3b70Vec) }

private def mkInit4SBufs (esPtr ekPtr ro3b70 : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) (fEs : Nat → BitVec 128) (sbStack : SymBuf) : List SymBuf :=
  [sbEs esPtr dqEs es fEs, sbEk ekPtr dqEk ek, sbStack, sbRo ro3b70]

private def sbufsMeta (m : List SymBuf) (sb : SymBuf) :=
  (m.length, m[0]?, m[1]?, m[3]?, sb.base, sb.len, sb.dq)

private def expMeta (esPtr ekPtr ab0 ro3b70 : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) (fEs : Nat → BitVec 128) :=
  (4, some (sbEs esPtr dqEs es fEs), some (sbEk ekPtr dqEk ek), some (sbRo ro3b70), ab0, 6000, Dfrac.full)

private theorem mkInit4SBufs_bases (esPtr ekPtr ab0 ro3b70 : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) (fEs : Nat → BitVec 128) (sbStack : SymBuf) (hSb : sbStack.base = ab0) :
    ∀ i sb, (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs sbStack)[i]? = some sb →
      sb.base = mk4Bases esPtr ekPtr ab0 ro3b70 i := by
  intro i sb hi; rcases i with _ | _ | _ | _ | i <;> simp [mkInit4SBufs] at hi <;> subst hi <;> first | exact hSb | rfl

private theorem mkInit4SBufs_match (esPtr ekPtr ab0 ro3b70 : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek stack : List (BitVec 8)) (hes : es.length = 2080) (hek : ek.length = 1152)
    (sbStack : SymBuf) (hStack : sbStack.Matches (.init ab0 .full stack)) :
    SymBufsMatch
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek (fun k => word128OfBytesLE es (16 * k)) sbStack)
      (mk4Mem esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek stack) := by
  refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ (symBufsMatch_cons hStack (symBufsMatch_cons ?_ symBufsMatch_nil)))
  · refine ⟨es, rfl, hes, by dsimp [sbEs]; omega, fun _ h => (by cases h; rfl),
      fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun f k hCh _ hLt => ?_⟩
    cases hCh; exact chunk16_of_bytes es k (by dsimp [sbEs] at hLt; omega)
  · exact ⟨ek, rfl, hek, by dsimp [sbEk]; omega, fun _ h => (by cases h; rfl),
      fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · refine ⟨leBytes128 cst3b70Vec, rfl, by simp [sbRo], by dsimp [sbRo]; omega, fun _ h => (by cases h; rfl),
      fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun f k hCh _ hLt => ?_⟩
    cases hCh; have hk0 : k = 0 := by dsimp [sbRo] at hLt; omega
    subst hk0; simp [ProofLib.V4.Tactics.val_encodeLE_w128]

private def mkStackChunk16 (ab0 : BitVec 64) (stack : List (BitVec 8))
    (c16 : List (Nat × BitVec 128) := []) : SymBuf :=
  { base := ab0, len := 6000, dq := .full, chunk16 := some (fun k => word128OfBytesLE stack (16 * k)), cache16 := c16 }

private theorem mkStackChunk16_matches (ab0 : BitVec 64) (stack : List (BitVec 8)) (hLen : stack.length = 6000) :
    (mkStackChunk16 ab0 stack).Matches (.init ab0 .full stack) :=
  ⟨stack, rfl, hLen, by dsimp [mkStackChunk16]; omega, fun _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ k hCh _ hLt => by cases hCh; exact chunk16_of_bytes stack k (by dsimp [mkStackChunk16] at hLt; omega)⟩

private theorem mkStackChunk16_cst_matches (ab0 : BitVec 64) (stack : List (BitVec 8))
    (hLen : stack.length = 6000) (hCst : (stack.drop 192).take 16 = leBytes128 cst3b70Vec) :
    (mkStackChunk16 ab0 stack [(192, cst3b70Vec)]).Matches (.init ab0 .full stack) := by
  refine ⟨stack, rfl, hLen, by dsimp [mkStackChunk16]; omega, fun _ h => (by cases h), ?_, fun _ _ h => (by cases h),
    fun _ k hCh _ hLt => by cases hCh; exact chunk16_of_bytes stack k (by dsimp [mkStackChunk16] at hLt; omega)⟩
  intro off v hLk; dsimp only [mkStackChunk16, lookupNat] at hLk; split_ifs at hLk with hEq; cases hLk
  have hOff : off = 192 := ((Nat.beq_eq_true_eq 192 off).mp hEq).symm; subst hOff
  exact ⟨by omega, by dsimp [mkStackChunk16]; omega, by rw [hCst, ProofLib.V4.Tactics.val_encodeLE_w128]⟩

private theorem unpack_4mem_match {esPtr ekPtr ab0 ro3b70 : BitVec 64} {dqEs dqEk : Dfrac}
    {es ek : List (BitVec 8)} {sbufs' : List SymBuf} {sbStack : SymBuf} {m' : BufMem}
    (hMatch : SymBufsMatch sbufs' m') (h2 : sbufs'[2]? = some sbStack)
    (hMeta : sbufsMeta sbufs' sbStack = expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek (fun k => word128OfBytesLE es (16 * k))) :
    ∃ stack' : List (BitVec 8),
      m' = mk4Mem esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek stack' ∧
      stack'.length = 6000 ∧ sbStack.len = 6000 ∧ sbStack.Matches (.init ab0 .full stack') := by
  dsimp only [sbufsMeta, expMeta] at hMeta; simp only [Prod.mk.injEq] at hMeta
  rcases hMeta with ⟨hLen, h0, h1, h3, hSbBase, hSbLen, hSbDq⟩
  rcases hMatch with ⟨hmLen, hAt⟩
  match m', hmLen.trans hLen with
  | [c0, c1, c2, c3], _ =>
      have ⟨_, hc0', hM0⟩ := hAt 0 _ h0; simp at hc0'; subst hc0'
      have ⟨_, hc1', hM1⟩ := hAt 1 _ h1; simp at hc1'; subst hc1'
      have ⟨_, hc2', hM2⟩ := hAt 2 _ h2; simp at hc2'; subst hc2'
      have ⟨_, hc3', hM3⟩ := hAt 3 _ h3; simp at hc3'; subst hc3'
      rcases hM0 with ⟨_, rfl, _, _, hC0, _⟩; have := hC0 es rfl; subst this
      rcases hM1 with ⟨_, rfl, _, _, hC1, _⟩; have := hC1 ek rfl; subst this
      rcases hM3 with ⟨_, rfl, _, _, hC3, _⟩; have := hC3 _ rfl; subst this
      rcases hM2 with ⟨stack', rfl, hStLen, hStBnd, hC2, hC16, hC8, hCh2⟩
      exact ⟨stack', by simp [mk4Mem, sbEs, sbEk, sbRo, hSbBase, hSbDq], by rw [← hSbLen]; exact hStLen, hSbLen,
        stack', by rw [hSbBase, hSbDq], hStLen, hStBnd, hC2, hC16, hC8, hCh2⟩

/-! ### CPS-Strict Linear-Time `stepMlKemOpsFast` -/

private def strictList {α β : Type} : List α → (List α → β) → β
  | [], k => k [] | x :: xs, k => strictList xs fun xs' => k (x :: xs')
private theorem strictList_eq {α β : Type} (l : List α) (k : List α → β) : strictList l k = k l := by
  induction l generalizing k with | nil => rfl | cons x xs ih => exact ih (fun xs' => k (x :: xs'))

private def strictSymBuf {β : Type} (sb : SymBuf) (k : SymBuf → β) : β :=
  match sb with
  | ⟨base, len, dq, cb, ch, c16, c8⟩ =>
      strictList c16 fun c16' => strictList c8 fun c8' => k ⟨base, len, dq, cb, ch, c16', c8'⟩
private theorem strictSymBuf_eq {β : Type} (sb : SymBuf) (k : SymBuf → β) : strictSymBuf sb k = k sb := by
  cases sb; simp [strictSymBuf, strictList_eq]

private def strictSymBufs {β : Type} : List SymBuf → (List SymBuf → β) → β
  | [], k => k [] | sb :: rest, k => strictSymBuf sb fun sb' => strictSymBufs rest fun rest' => k (sb' :: rest')
private theorem strictSymBufs_eq {β : Type} (sbufs : List SymBuf) (k : List SymBuf → β) :
    strictSymBufs sbufs k = k sbufs := by
  induction sbufs generalizing k with
  | nil => rfl | cons _ _ ih => dsimp only [strictSymBufs]; rw [strictSymBuf_eq, ih]

private def strictHead {β : Type} (senv : List SymVal) (k : List SymVal → β) : β :=
  match senv with
  | [] => k []
  | .val v :: rest => k (.val v :: rest)
  | .ptr i off :: rest => k (.ptr i off :: rest)
  | .ptrPage i off :: rest => k (.ptrPage i off :: rest)
  | .ptrPageOff i off :: rest => k (.ptrPageOff i off :: rest)
private theorem strictHead_eq {β : Type} (senv : List SymVal) (k : List SymVal → β) :
    strictHead senv k = k senv := by
  cases senv with | nil => rfl | cons sv _ => cases sv <;> rfl

private def stepMlKemOpsFast (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match stepMlKemOp symMap allocaMap op senv sbufs with
      | none => none
      | some (senv', sbufs') =>
          match op with
          | .store _ _ _ => strictSymBufs sbufs' fun sbufs'' => stepMlKemOpsFast symMap allocaMap rest senv' sbufs''
          | _ => strictHead senv' fun senv'' => stepMlKemOpsFast symMap allocaMap rest senv'' sbufs'

private theorem stepMlKemOpsFast_eq (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOpsFast symMap allocaMap ops senv sbufs = stepMlKemOps symMap allocaMap ops senv sbufs := by
  induction ops generalizing senv sbufs with
  | nil => rfl
  | cons op rest ih =>
      dsimp only [stepMlKemOpsFast, stepMlKemOps]
      cases h : stepMlKemOp symMap allocaMap op senv sbufs with
      | none => rfl
      | some p =>
          rcases p with ⟨senv', sbufs'⟩; dsimp only [Option.bind]
          cases op <;> simp only [strictSymBufs_eq, strictHead_eq] <;> exact ih _ _

private def stepBlockBrFast (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) :
    Option (BlockId × List SymVal × List SymBuf) :=
  match mlkemV5Encaps2_l1.blocks[b]? with
  | some blk =>
      match blk.term with
      | .br nextBlk nextArgs =>
          match stepMlKemOpsFast encaps2SymMap encaps2AllocaMap blk.ops sargs.reverse sbufs with
          | some (senv', sbufs') => some (nextBlk, nextArgs.map (symEnvGet senv'), sbufs')
          | none => none
      | _ => none
  | none => none

private def runBrChain : Nat → BlockId → List SymVal → List SymBuf → Option (BlockId × List SymVal × List SymBuf)
  | 0, b, sargs, sbufs => some (b, sargs, sbufs)
  | n + 1, b, sargs, sbufs =>
      (stepBlockBrFast b sargs sbufs).bind fun (b', sargs', sbufs') => runBrChain n b' sargs' sbufs'

private theorem symBufStore_base {sb0 sb1 : SymBuf} {w : MemW} {off : Nat} {sv : SymVal}
    (h : MlKemV5BufSim.symBufStore sb0 w off sv = some sb1) : sb1.base = sb0.base := by
  unfold MlKemV5BufSim.symBufStore at h
  split at h
  · cases w <;> cases sv <;> (dsimp only at h; try (cases h; rfl))
    all_goals rename_i v; cases v <;> (try dsimp only at h; try (cases h; rfl))
    all_goals try (rename_i iw _; cases iw <;> (dsimp only at h; try (cases h; rfl)))
    all_goals split_ifs at h <;> (cases h; rfl)
  · cases h

private theorem stepMlKemOp_preserves_bases {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {op : Op} {senv senv' : List SymVal}
    {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepMlKemOp symMap allocaMap op senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  cases op with
  | store w addrVar valVar =>
      dsimp only [stepMlKemOp] at hStep
      cases hA : symEnvGet senv addrVar <;> rw [hA] at hStep <;> dsimp only at hStep <;> try cases hStep
      rename_i idx off; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨sb0, hGet, sb1, hSt, hEq⟩; cases hEq
      intro i sb hi; by_cases hEq : i = idx
      · subst hEq; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hGet).1] at hi; cases hi
        exact (symBufStore_base hSt).trans (hBases i sb0 hGet)
      · rw [List.getElem?_set_ne (Ne.symm hEq)] at hi; exact hBases i sb hi
  | pure p argVars =>
      dsimp only [stepMlKemOp] at hStep
      cases hP : MlKemV5BufSim.stepMlKemPure symMap allocaMap p (argVars.map (symEnvGet senv)) <;>
        rw [hP] at hStep <;> cases hStep; exact hBases
  | assert condVar =>
      dsimp only [stepMlKemOp] at hStep
      cases hC : symEnvGet senv condVar with
      | val v => rw [hC] at hStep; cases v with | bool b => cases b <;> cases hStep; exact hBases | _ => cases hStep
      | _ => rw [hC] at hStep; cases hStep
  | isaRaw id argVars =>
      dsimp only [stepMlKemOp] at hStep; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨_, _, _, _, hEq⟩; cases hEq; exact hBases
  | load w addrVar =>
      dsimp only [stepMlKemOp] at hStep
      cases hA : symEnvGet senv addrVar with
      | ptr idx off =>
          rw [hA] at hStep; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨_, _, _, _, hEq⟩; cases hEq; exact hBases
      | _ => rw [hA] at hStep; cases hStep
  | _ => cases hStep

private theorem stepMlKemOps_preserves_bases {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {ops : List Op} {senv senv' : List SymVal}
    {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepMlKemOps symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  induction ops generalizing senv sbufs with
  | nil => cases hStep; exact hBases
  | cons op rest ih =>
      simp only [stepMlKemOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨e1, b1⟩, h1, h2⟩; exact ih h2 (stepMlKemOp_preserves_bases h1 hBases)

private theorem bufReaches_runBrChain {Stop : StepOutcome → BufMem → Prop}
    {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64} {rs : RegEnv} :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List SymVal} {sbufs sbufsEnd : List SymBuf} {m : BufMem},
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      (∀ s sv, encaps2SymMap s = some sv → sv.eval bases = .int .w64 (symAddr s)) →
      (∀ slot sv, encaps2AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot)) →
      runBrChain n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) → SymBufsMatch sbufs m →
      (∀ m', SymBufsMatch sbufsEnd m' →
        BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          bEnd (sargsEnd.map (SymVal.eval bases)) rs m' arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem
  | 0, _, _, _, _, _, _, m, _, _, _, hRun, hMatch, hNext => by cases hRun; exact hNext m hMatch
  | n + 1, b, _, sargs, _, sbufs, _, m, hBases, hSym, hAlloca, hRun, hMatch, hNext => by
      simp only [runBrChain, Option.bind_eq_some_iff] at hRun
      rcases hRun with ⟨⟨b1, sargs1, sbufs1⟩, hStep, hRest⟩
      dsimp only [stepBlockBrFast] at hStep
      cases hBlk : mlkemV5Encaps2_l1.blocks[b]? with
      | none => rw [hBlk] at hStep; cases hStep
      | some blk =>
          rw [hBlk] at hStep; dsimp only at hStep
          cases hTerm : blk.term <;> rw [hTerm] at hStep <;> dsimp only at hStep <;> try cases hStep
          rename_i nextBlk nextArgs
          cases hOps : stepMlKemOpsFast encaps2SymMap encaps2AllocaMap blk.ops sargs.reverse sbufs with
          | none => rw [hOps] at hStep; cases hStep
          | some q =>
              rcases q with ⟨senv', sbufs'⟩; rw [hOps] at hStep; cases hStep; rw [stepMlKemOpsFast_eq] at hOps
              exact bufReaches_br_of_stepMlKemOps hBlk hTerm hBases hSym hAlloca hOps hMatch
                fun m1 hM1 => bufReaches_runBrChain n (stepMlKemOps_preserves_bases hOps hBases) hSym hAlloca hRest hM1 hNext

/-! ### `arm64WpFuncM` Helpers & Reusable `step_stack_memcpy512` -/

private theorem evalPromotedOps_append_bind {α : Type}
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ops : List Op) (rest : List PromotedOp) (env : List Val) (regs : RegEnv)
    (k : List Val → RegEnv → FuncM α) :
    evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) env regs k =
      (evalPromotedOps symAddr ab tls (ops.map .orig) env regs (fun e r => .ret (e, r))).bind
        (fun p => evalPromotedOps symAddr ab tls rest p.1 p.2 k) := by
  induction ops generalizing env regs with
  | nil => rfl
  | cons op tl ih =>
      simp only [List.map_cons, List.cons_append, evalPromotedOps]
      cases op <;> simp only [FuncM.bind] <;> first | exact ih _ _ | (congr 1; funext _; exact ih _ _)

private theorem checkMem2Reg_encaps2Plan :
    checkMem2Reg mlkemV5Encaps2_l1 encaps2Plan = true := by decide

private theorem promoteFn_encaps2Plan_blocks :
    (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty).blocks =
      (promoteFn mlkemV5Encaps2_l1 encaps2Plan).blocks := by
  simp only [promoteFn, promoteBlock, entryAbsAt, encaps2Plan, Mem2RegPlan.empty]

private theorem bufReaches_of_blocks_eq {pfn₁ pfn₂ : PromotedFn}
    (hBlocks : pfn₁.blocks = pfn₂.blocks)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val}
    {rs : RegEnv} {m : BufMem}
    (h : BufReaches pfn₁ symAddr ab tls Stop b vs rs m arm64BufRawSem) :
    BufReaches pfn₂ symAddr ab tls Stop b vs rs m arm64BufRawSem := by
  induction h with
  | done b vs rs m h => exact .done b vs rs m h
  | stepMid b vs rs m Mid hStep hRet _ ih =>
      refine .stepMid b vs rs m Mid ?_ hRet ih
      simpa [evalPromotedBlockStep, hBlocks] using hStep

private theorem stepMlKemOps_append {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} (ops₁ ops₂ : List Op)
    (senv : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOps symMap allocaMap (ops₁ ++ ops₂) senv sbufs =
      (stepMlKemOps symMap allocaMap ops₁ senv sbufs).bind fun (e₁, b₁) =>
        stepMlKemOps symMap allocaMap ops₂ e₁ b₁ := by
  induction ops₁ generalizing senv sbufs with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, stepMlKemOps]
      cases stepMlKemOp symMap allocaMap op senv sbufs with
      | none => rfl
      | some p => exact ih p.1 p.2

private theorem stepMlKemOpsFast_append {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} (ops₁ ops₂ : List Op)
    (senv : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOpsFast symMap allocaMap (ops₁ ++ ops₂) senv sbufs =
      (stepMlKemOpsFast symMap allocaMap ops₁ senv sbufs).bind fun (e₁, b₁) =>
        stepMlKemOpsFast symMap allocaMap ops₂ e₁ b₁ := by
  simp only [stepMlKemOpsFast_eq, stepMlKemOps_append]

private theorem stepMlKemOpsFast_split_eq {ops ops₁ ops₂ : List Op}
    {senv senv₁ senv₂ : List SymVal} {sbufs sbufs₁ sbufs₂ : List SymBuf}
    (hSplit : ops = ops₁ ++ ops₂)
    (hAll : stepMlKemOpsFast encaps2SymMap encaps2AllocaMap ops senv sbufs = some (senv₂, sbufs₂))
    (hPre : stepMlKemOpsFast encaps2SymMap encaps2AllocaMap ops₁ senv sbufs = some (senv₁, sbufs₁)) :
    stepMlKemOpsFast encaps2SymMap encaps2AllocaMap ops₂ senv₁ sbufs₁ = some (senv₂, sbufs₂) := by
  rw [hSplit, stepMlKemOpsFast_append, hPre] at hAll; exact hAll

private theorem runBrChain_succ (n : Nat) (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) :
    runBrChain (n + 1) b sargs sbufs =
      (stepBlockBrFast b sargs sbufs).bind fun (b', sargs', sbufs') => runBrChain n b' sargs' sbufs' := rfl

private abbrev encaps2WpStep (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp) (m : FuncM StepOutcome) : SepProp :=
  arm64WpFuncM envCtx cfg onExit
    (fun out => match out with
      | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost nb nvs nrs
      | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ post vals))
    (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ tailPost vals)) m

private theorem arm64WpPromotedBlock_step_blk_empty {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {blk : V4Block} (hBlk : mlkemV5Encaps2_l1.blocks[blkId]? = some blk) (args : List Val) :
    encaps2WpStep envCtx cfg ab onExit post tailPost
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) args.reverse []
        (fun env' regs' => evalPromotedTerm blk.term env' regs')) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost blkId args [] :=
  wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg _) mlkemV5Encaps2_l1 encaps2Plan
    checkMem2Reg_encaps2Plan post tailPost blkId hBlk
    (promoteBlock_ops_empty encaps2Plan blkId blk rfl rfl) args []

private theorem arm64WpFuncM_of_stepMlKemOps {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64} {m : BufMem} {F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, encaps2SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, encaps2AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast encaps2SymMap encaps2AllocaMap ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  rw [stepMlKemOpsFast_eq] at hStep
  have hReach : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ SymBufsMatch sbufs' m') arm64BufRawSem :=
    bufFuncMReaches_of_stepMlKemOps hBases hSym hAlloca hStep hMatch fun m' hM' =>
      BufFuncMReachesAux.ret ⟨rfl, hM'⟩
  rw [List.append_nil] at hReach
  exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun _ m' ⟨hp, hM'⟩ => by subst hp; exact hCont m' hM'

private def stackAfterMemcpy512 (stack : List (BitVec 8)) (dstOff : Nat) : List (BitVec 8) :=
  stack.take dstOff ++ (stack.drop 5488).take 512 ++
    (stack.drop (dstOff + 512)).take (5488 - (dstOff + 512)) ++ stack.drop 5488

private theorem stackAfterMemcpy512_props (stack : List (BitVec 8)) (dstOff : Nat)
    (hLen : stack.length = 6000) (hDst : dstOff + 512 ≤ 5488) :
    let st' := stackAfterMemcpy512 stack dstOff
    st'.length = 6000 ∧ st'.take dstOff = stack.take dstOff ∧
    (st'.drop dstOff).take 512 = (stack.drop 5488).take 512 := by
  dsimp only [stackAfterMemcpy512]
  have hl0 : (stack.take dstOff).length = dstOff := by simp [hLen]; omega
  have hl1 : ((stack.drop 5488).take 512).length = 512 := by simp [hLen]
  have hl2 : ((stack.drop (dstOff + 512)).take (5488 - (dstOff + 512))).length = 5488 - (dstOff + 512) := by
    simp [hLen]; omega
  have hl3 : (stack.drop 5488).length = 512 := by simp [hLen]
  refine ⟨by simp [hl0, hl1, hl3]; omega, ?_, ?_⟩
  · simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · simp only [List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl0,
        Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem stackAfterMemcpy512_slice_lt {stack : List (BitVec 8)} {dstOff off len : Nat}
    (hLen : stack.length = 6000) (hDst : dstOff + 512 ≤ 5488) (hBnd : off + len ≤ dstOff) :
    ((stackAfterMemcpy512 stack dstOff).drop off).take len = (stack.drop off).take len := by
  have hTake := (stackAfterMemcpy512_props stack dstOff hLen hDst).2.1
  have h1 : ∀ l : List (BitVec 8), (l.drop off).take len = ((l.take dstOff).drop off).take len := fun l => by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [h1 _, hTake, ← h1 _]

private theorem step_stack_memcpy512 {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stack : List (BitVec 8)} {dstOff : Nat} {R : SepProp} {k : List Val → FuncM α}
    (hMemcpy : Encaps2Memcpy512Ok envCtx) (hab : ab0.toNat + 6000 ≤ 2 ^ 64)
    (hLen : stack.length = 6000) (hDst : dstOff + 512 ≤ 5488)
    (hCont : (ptsTo ab0 .full (stackAfterMemcpy512 stack dstOff) ∗ R) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo ab0 .full stack ∗ R) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 1 1 [.int .w64 (ab0 + BitVec.ofNat 64 dstOff), .int .w64 (ab0 + 5488#64), .int .w64 512#64] k) := by
  let s0 := stack.take dstOff
  let sDst := (stack.drop dstOff).take 512
  let sMid := (stack.drop (dstOff + 512)).take (5488 - (dstOff + 512))
  let sSrc := stack.drop 5488
  have hl0 : s0.length = dstOff := by simp [s0, hLen]; omega
  have hlDst : sDst.length = 512 := by simp [sDst, hLen]; omega
  have hlMid : sMid.length = 5488 - (dstOff + 512) := by simp [sMid, hLen]; omega
  have hlSrc : sSrc.length = 512 := by simp [sSrc, hLen]
  have hSrcEq : (stack.drop 5488).take 512 = sSrc := by dsimp only [sSrc]; rw [← hlSrc, List.take_length]
  have hStackEq : stack = s0 ++ sDst ++ sMid ++ sSrc := by
    have h1 : sMid ++ sSrc = stack.drop (dstOff + 512) := by
      dsimp only [sMid, sSrc]
      rw [show stack.drop 5488 = (stack.drop (dstOff + 512)).drop (5488 - (dstOff + 512)) by
        rw [List.drop_drop, show dstOff + 512 + (5488 - (dstOff + 512)) = 5488 by omega], List.take_append_drop]
    have h2 : sDst ++ (sMid ++ sSrc) = stack.drop dstOff := by
      rw [h1]; dsimp only [sDst]; rw [← List.drop_drop, List.take_append_drop]
    simp only [List.append_assoc, h2]; exact (List.take_append_drop dstOff stack).symm
  have hBndDst : (ab0 + BitVec.ofNat 64 dstOff).toNat + 512 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hBndSrc : (ab0 + 5488#64).toNat + 512 ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; simp; omega
  have hSplit : ∀ bs : List (BitVec 8), bs.length = 512 →
      ptsTo ab0 .full (s0 ++ bs ++ sMid ++ sSrc) =
        ptsTo ab0 .full s0 ∗ ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full bs ∗
        ptsTo (ab0 + BitVec.ofNat 64 (dstOff + 512)) .full sMid ∗ ptsTo (ab0 + 5488#64) .full sSrc := fun bs hBs => by
    simp only [List.append_assoc]
    have hBnd64 : ∀ d, d + 512 ≤ 5488 →
        d + (512 + (5488 - (d + 512) + 512)) ≤ 2 ^ 64 ∧ 512 + (5488 - (d + 512) + 512) ≤ 2 ^ 64 := by intro d hd; omega
    rw [ptsTo_append (bs1 := s0) (bs2 := bs ++ (sMid ++ sSrc)) (by rw [List.length_append, List.length_append, hl0, hBs, hlMid, hlSrc]; exact (hBnd64 dstOff hDst).1),
        ptsTo_append (bs1 := bs) (bs2 := sMid ++ sSrc) (by rw [List.length_append, hBs, hlMid, hlSrc]; exact (hBnd64 dstOff hDst).2),
        ptsTo_append (bs1 := sMid) (bs2 := sSrc) (by rw [hlMid, hlSrc]; omega), hl0, hBs, hlMid]
    rw [show ab0 + BitVec.ofNat 64 dstOff + BitVec.ofNat 64 512 = ab0 + BitVec.ofNat 64 (dstOff + 512) by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        show ab0 + BitVec.ofNat 64 (dstOff + 512) + BitVec.ofNat 64 (5488 - (dstOff + 512)) = ab0 + 5488#64 by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show dstOff + 512 + (5488 - (dstOff + 512)) = 5488 by omega]]
  rcases hMemcpy sDst sSrc hlDst hlSrc with ⟨spec, hCall, hPreSpec, hPostSpec⟩
  refine arm64WpFuncM_call spec hCall (F := ptsTo ab0 .full s0 ∗ ptsTo (ab0 + BitVec.ofNat 64 (dstOff + 512)) .full sMid ∗ R) ?_ ?_
  · rw [hStackEq, hSplit sDst hlDst]
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ (hPreSpec _ _ hBndDst hBndSrc))
  · intro rets
    refine Entails.trans (AtomSep.sepConj_mono_right _ (hPostSpec _ _ rets))
      (Entails.trans (Q := ⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝ ∗
        (ptsTo ab0 .full s0 ∗ ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full sSrc ∗
         ptsTo (ab0 + BitVec.ofNat 64 (dstOff + 512)) .full sMid ∗ ptsTo (ab0 + 5488#64) .full sSrc ∗ R))
        (by sep_perm) (AtomSep.pure_sepConj_elim_left fun hRets => ?_))
    subst hRets; refine Entails.trans ?_ hCont
    rw [show stackAfterMemcpy512 stack dstOff = s0 ++ sSrc ++ sMid ++ sSrc by dsimp only [stackAfterMemcpy512]; rw [hSrcEq],
        hSplit sSrc hlSrc]; sep_perm

/-! ## 4. Phase 1A: `b0..b4` Prologue & `es` Copy (`step_b0_to_b5`) -/

private def maskVec128 : BitVec 128 := 340261597812727650982291982701393870848#128

private def b5LoopSArgs (sretPtr : BitVec 64) (c : Nat) : List SymVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 1 (24 * c), .ptr 2 5488,
   .val (.int .w64 sretPtr), .ptr 1 384, .ptr 2 3952, .ptr 1 384, .val (.v128 cst3b70Vec), .val (.v128 maskVec128)]

private def b6EntrySArgs (sretPtr : BitVec 64) : List SymVal :=
  [.val (.int .w64 sretPtr), .ptr 1 384, .ptr 2 3952, .ptr 1 384, .val (.v128 cst3b70Vec)]

private def b7LoopSArgs (sretPtr : BitVec 64) (c : Nat) : List SymVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .val (.int .w64 sretPtr), .ptr 1 384, .ptr 2 3952,
   .ptr 1 (384 + 24 * c), .val (.v128 cst3b70Vec), .val (.v128 maskVec128), .ptr 2 5488]

private def b8EntrySArgs (sretPtr : BitVec 64) : List SymVal :=
  [.val (.int .w64 sretPtr), .ptr 1 384, .ptr 2 3952]

private def b9LoopSArgs (sretPtr : BitVec 64) (c : Nat) : List SymVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 1 (768 + 24 * c), .val (.int .w64 sretPtr),
   .ptr 2 5488, .val (.v128 cst3b70Vec), .val (.v128 maskVec128)]

private def b04Summary (o : Option (BlockId × List SymVal × List SymBuf)) :=
  o.bind fun (b, a, m) => m[2]?.map fun (sb : SymBuf) =>
    (b, a, sbufsMeta m sb,
     (List.range 130).map (fun k => lookupNat sb.cache16 (208 + 16 * k)),
     (List.range 8).map (fun k => lookupNat sb.cache16 (2288 + 16 * k)))

private def loopStepSummary (blkId : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) :=
  match mlkemV5Encaps2_l1.blocks[blkId]? with
  | some blk => match blk.term with
      | .condBr cVar _ tArgs _ eArgs =>
          (stepMlKemOpsFast encaps2SymMap encaps2AllocaMap blk.ops sargs.reverse sbufs).bind fun (senv', m') =>
            m'[2]?.map fun (sb : SymBuf) =>
              (symEnvGet senv' cVar, tArgs.map (symEnvGet senv'), eArgs.map (symEnvGet senv'),
               sbufsMeta m' sb, sb.chunk16, sb.cache16)
      | _ => none
  | none => none

private def preCallSummary (blkId : BlockId) (nTake : Nat) (callArgs : List VarId)
    (sargs : List SymVal) (sbufs : List SymBuf) :=
  (stepMlKemOpsFast encaps2SymMap encaps2AllocaMap
    (mlkemV5Encaps2_l1.blocks[blkId]!.ops.take nTake) sargs.reverse sbufs).bind fun (senv', m') =>
    m'[2]?.map fun (sb : SymBuf) =>
      (callArgs.map (symEnvGet senv'), senv', sbufsMeta m' sb, sb.chunk16, sb.cache16)

private def postCallBrSummary (blkId : BlockId) (nDrop : Nat) (senvAfterCall : List SymVal) (sbufs : List SymBuf) :=
  match mlkemV5Encaps2_l1.blocks[blkId]? with
  | some blk => match blk.term with
      | .br nextBlk nextArgs =>
          (stepMlKemOpsFast encaps2SymMap encaps2AllocaMap (blk.ops.drop nDrop) senvAfterCall sbufs).bind fun (senv', m') =>
            m'[2]?.map fun (sb : SymBuf) =>
              (nextBlk, nextArgs.map (symEnvGet senv'), sbufsMeta m' sb, sb.chunk16,
               (List.range 343).map (fun k => lookupNat sb.cache16 (16 * k)))
      | _ => none
  | none => none

private def b6PreSenv (sretPtr : BitVec 64) : List SymVal :=
  [.ptr 2 5488, .val (.int .w64 1392#64), .ptr 2 192, .ptr 2 4096, .ptr 2 5488, .val (.int .w64 1392#64),
   .val (.int .w64 512#64), .val (.int .w32 512#32), .ptr 2 3952, .ptr 2 4096,
   .val (.v128 cst3b70Vec), .ptr 1 384, .ptr 2 3952, .ptr 1 384, .val (.int .w64 sretPtr)]

private def b8PreSenv (sretPtr : BitVec 64) : List SymVal :=
  [.ptr 2 5488, .val (.int .w64 1392#64), .ptr 2 4096, .ptr 2 5488, .val (.int .w64 1392#64),
   .val (.int .w64 512#64), .val (.int .w32 512#32), .ptr 2 4464, .val (.int .w64 512#64),
   .ptr 2 4096, .ptr 2 3952, .ptr 1 384, .val (.int .w64 sretPtr)]

private def b10PreSenv (sretPtr : BitVec 64) : List SymVal :=
  [.ptr 2 5488, .val (.int .w64 1392#64), .ptr 2 4096, .ptr 2 5488, .val (.int .w64 1392#64), .ptr 2 4976,
   .val (.int .w64 1024#64), .val (.int .w64 512#64), .val (.int .w32 512#32),
   .ptr 2 4096, .ptr 2 3952, .val (.int .w64 sretPtr)]

private def b0Env14 (sretPtr : BitVec 64) : List SymVal :=
  [.ptr 0 2048, .val (.int .w64 2048#64), .val (.int .w64 (0#64 ||| sretPtr)),
   .val (.int .w64 0#64), .ptrPage 3 0, .val (.int .w64 18446744073709547520#64),
   .ptr 3 0, .val (.int .w64 0#64), .ptr 2 0, .val (.int .w64 0#64),
   .ptr 2 1904, .ptr 2 6064, .ptr 1 0, .ptr 0 0, .val (.int .w64 sretPtr)]

section RflSummaries
variable (esPtr ekPtr ab0 ro3b70 sretPtr : BitVec 64) (dqEs dqEk : Dfrac) (es ek : List (BitVec 8)) (fEs : Nat → BitVec 128)

private theorem b0_take14_rfl :
    stepMlKemOpsFast encaps2SymMap encaps2AllocaMap (mlkemV5Encaps2_l1.blocks[0]!.ops.take 14)
      [.ptr 1 0, .ptr 0 0, .val (.int .w64 sretPtr)]
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs { base := ab0, len := 6000 }) =
      some (b0Env14 sretPtr,
        mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs
          { base := ab0, len := 6000, cache8 := [(0, 0#64), (1904, 0#64)] }) := by rfl

set_option maxRecDepth 32768 in
private theorem b04_eval_summary :
    b04Summary (runBrChain 5 0 [.val (.int .w64 sretPtr), .ptr 0 0, .ptr 1 0]
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs { base := ab0, len := 6000 })) =
      some (5, b5LoopSArgs (0#64 ||| sretPtr) 0, expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs,
            (List.range 130).map (fun k => some (fEs k)), (List.range 8).map (fun _ => some 0#128)) := by rfl

variable (fStack : Nat → BitVec 128)

private theorem b5_iter_rfl (c : Nat) (hc : c < 16) :
    loopStepSummary 5 (b5LoopSArgs sretPtr c)
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs { base := ab0, len := 6000, dq := .full, chunk16 := some fStack }) =
      some (.val (.bool (decide (c + 1 < 16))), b5LoopSArgs sretPtr (c + 1), b6EntrySArgs sretPtr,
            expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs, some fStack,
            [(5488 + 32 * c + 16, deser12OutVec ek (384 * 0 + 24 * c + 12)),
             (5488 + 32 * c, deser12OutVec ek (384 * 0 + 24 * c))]) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> try omega
  all_goals rfl

private theorem b7_iter_rfl (c : Nat) (hc : c < 16) :
    loopStepSummary 7 (b7LoopSArgs sretPtr c)
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs { base := ab0, len := 6000, dq := .full, chunk16 := some fStack }) =
      some (.val (.bool (decide (c + 1 < 16))), b7LoopSArgs sretPtr (c + 1), b8EntrySArgs sretPtr,
            expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs, some fStack,
            [(5488 + 32 * c + 16, deser12OutVec ek (384 * 1 + 24 * c + 12)),
             (5488 + 32 * c, deser12OutVec ek (384 * 1 + 24 * c))]) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> try omega
  all_goals rfl

private theorem b9_iter_rfl (c : Nat) (hc : c < 16) :
    loopStepSummary 9 (b9LoopSArgs sretPtr c)
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs { base := ab0, len := 6000, dq := .full, chunk16 := some fStack }) =
      some (.val (.bool (decide (c + 1 < 16))), b9LoopSArgs sretPtr (c + 1), [.val (.int .w64 sretPtr)],
            expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs, some fStack,
            [(5488 + 32 * c + 16, deser12OutVec ek (384 * 2 + 24 * c + 12)),
             (5488 + 32 * c, deser12OutVec ek (384 * 2 + 24 * c))]) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> try omega
  all_goals rfl

private theorem b6_pre_rfl :
    preCallSummary 6 11 [8, 4, 6] (b6EntrySArgs sretPtr)
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs { base := ab0, len := 6000, dq := .full, chunk16 := some fStack }) =
      some ([.ptr 2 3952, .ptr 2 5488, .val (.int .w64 512#64)], b6PreSenv sretPtr,
            expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs, some fStack, [(192, cst3b70Vec)]) := by rfl

set_option maxRecDepth 16384 in
private theorem b6_post_rfl :
    postCallBrSummary 6 12 (.ptr 2 3952 :: b6PreSenv sretPtr)
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs
        { base := ab0, len := 6000, dq := .full, chunk16 := some fStack, cache16 := [(192, cst3b70Vec)] }) =
      some (7, b7LoopSArgs sretPtr 0, expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs, some fStack,
            (List.range 343).map (fun k => if k == 12 then some cst3b70Vec else none)) := by rfl

private theorem b8_pre_rfl :
    preCallSummary 8 10 [7, 3, 5] (b8EntrySArgs sretPtr)
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs
        { base := ab0, len := 6000, dq := .full, chunk16 := some fStack, cache16 := [(192, cst3b70Vec)] }) =
      some ([.ptr 2 4464, .ptr 2 5488, .val (.int .w64 512#64)], b8PreSenv sretPtr,
            expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs, some fStack, [(192, cst3b70Vec)]) := by rfl

set_option maxRecDepth 16384 in
private theorem b8_post_rfl :
    postCallBrSummary 8 11 (.ptr 2 4464 :: b8PreSenv sretPtr)
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs
        { base := ab0, len := 6000, dq := .full, chunk16 := some fStack, cache16 := [(192, cst3b70Vec)] }) =
      some (9, b9LoopSArgs sretPtr 0, expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs, some fStack,
            (List.range 343).map (fun k => if k == 12 then some cst3b70Vec else none)) := by rfl

private theorem b10_pre_rfl :
    preCallSummary 10 11 [5, 3, 7] [.val (.int .w64 sretPtr)]
      (mkInit4SBufs esPtr ekPtr ro3b70 dqEs dqEk es ek fEs { base := ab0, len := 6000, dq := .full, chunk16 := some fStack }) =
      some ([.ptr 2 4976, .ptr 2 5488, .val (.int .w64 512#64)], b10PreSenv sretPtr,
            expMeta esPtr ekPtr ab0 ro3b70 dqEs dqEk es ek fEs, some fStack, []) := by rfl

end RflSummaries

/-! ## 5. Reusable Phase Drivers (`b0..b4`, Deserialize Loops, `memcpy` Split/Join) -/

private theorem envGetList_map_symVal (senv : List SymVal) (bases : Nat → BitVec 64) (vars : List VarId) :
    envGetList (senv.map (SymVal.eval bases)) vars = (vars.map (symEnvGet senv)).map (SymVal.eval bases) := by
  rw [List.map_map]; dsimp only [envGetList]
  exact List.map_congr_left fun v _ => by
    simp only [envGet, symEnvGet, List.getD, Function.comp, List.getElem?_map]; cases senv[v]? <;> rfl

private theorem preserve_below_5488_of_cst_lookup {ab0 : BitVec 64} {stack stack' : List (BitVec 8)}
    {sb' : SymBuf} (hStLen : stack.length = 6000) (hCst : (stack.drop 192).take 16 = leBytes128 cst3b70Vec)
    (hMatch : sb'.Matches (.init ab0 .full stack')) (hSbLen : sb'.len = 6000)
    (hSbCh : sb'.chunk16 = some (fun k => word128OfBytesLE stack (16 * k)))
    (hLkAll : (List.range 343).map (fun k => lookupNat sb'.cache16 (16 * k)) =
              (List.range 343).map (fun k => if k == 12 then some cst3b70Vec else none)) :
    ∀ k < 343, (stack'.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := by
  intro k hk; have hLk := list_range_map_get hLkAll k hk
  by_cases hk12 : k = 12
  · subst hk12; simp only [beq_self_eq_true, ↓reduceIte] at hLk
    have ⟨_, _, hCh⟩ := hMatch.get_cache16 hLk
    rw [show 16 * 12 = 192 by omega, hCh, ProofLib.V4.Tactics.val_encodeLE_w128, hCst]
  · simp only [beq_false_of_ne hk12, Bool.false_eq_true, ↓reduceIte] at hLk
    rw [hMatch.get_chunk16 hSbCh hLk (by rw [hSbLen]; omega), ← chunk16_of_bytes stack k (by omega)]

section Drivers
variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
  {esPtr ekPtr : BitVec 64} {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)} {F : SepProp}

private theorem planFieldsRes_encaps2Plan (ab : AllocaId → BitVec 64) :
    planFieldsRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab [] = emp := by
  have hPart : ProofLib.Core.V5.allSlotPartitions mlkemV5Encaps2_l1.allocas encaps2Plan =
      [(0, [.kept 0 0 6000])] := rfl
  rw [planFieldsRes, hPart]
  simp [ProofLib.Core.V5.slotFieldsRes, AtomSep.sepConj_emp]

private theorem planPadsRes_encaps2Plan (ab : AllocaId → BitVec 64) :
    planPadsRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab =
      (⌜(ab 0).toNat + 6000 ≤ 2 ^ 64⌝ ∗ emp) := by
  have hPart : (mlkemV5Encaps2_l1.allocas.zipIdx).map
      (fun (d, s) => (d, s, (ProofLib.Core.V5.buildSlotPartition s d.size encaps2Plan).getD [])) =
      [({ size := 6000, align := 16 }, 0, [.kept 0 0 6000])] := rfl
  rw [planPadsRes, hPart]
  simp [ProofLib.Core.V5.slotPadsRes, AtomSep.sepConj_emp]

private theorem unpack_stepBlockBrFast {b b1 : BlockId} {blk : V4Block}
    {sargs sargs1 : List SymVal} {sbufs sbufs1 : List SymBuf}
    (hBlk : mlkemV5Encaps2_l1.blocks[b]? = some blk)
    (hStep : stepBlockBrFast b sargs sbufs = some (b1, sargs1, sbufs1)) :
    ∃ nextArgs senv', blk.term = .br b1 nextArgs ∧
      stepMlKemOpsFast encaps2SymMap encaps2AllocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs1) ∧
      sargs1 = nextArgs.map (symEnvGet senv') := by
  dsimp only [stepBlockBrFast] at hStep
  rw [hBlk] at hStep; dsimp only at hStep
  cases hT : blk.term <;> rw [hT] at hStep <;> dsimp only at hStep <;> try cases hStep
  rename_i nb na
  cases hO : stepMlKemOpsFast encaps2SymMap encaps2AllocaMap blk.ops sargs.reverse sbufs with
  | none => rw [hO] at hStep; cases hStep
  | some q =>
      rcases q with ⟨se, sb⟩; rw [hO] at hStep; cases hStep
      exact ⟨na, se, rfl, rfl, rfl⟩

private theorem stack14_matches (ab0 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 1896) (h2 : bs2.length = 4088) :
    let z8 := Val.encodeLE .w64 (.int .w64 0#64)
    let stack14 := z8 ++ bs1 ++ z8 ++ bs2
    stack14.length = 6000 ∧
    SymBuf.Matches { base := ab0, len := 6000, cache8 := [(0, 0#64), (1904, 0#64)] }
      (.init ab0 .full stack14) := by
  intro z8 stack14
  have hz : z8.length = 8 := Val.encodeLE_length .w64 (.int .w64 0#64)
  have hLen : stack14.length = 6000 := by simp [stack14, hz, h1, h2]
  refine ⟨hLen, stack14, rfl, hLen, (by dsimp; omega), (fun _ h => by cases h), (fun _ _ h => by cases h), ?_, (fun _ _ h => by cases h)⟩
  intro off v hLk
  dsimp only [lookupNat] at hLk
  split_ifs at hLk with h0 h1904
  · cases hLk
    have hOff : off = 0 := ((Nat.beq_eq_true_eq 0 off).mp h0).symm
    subst hOff
    refine ⟨by omega, by dsimp; omega, ?_⟩
    simp only [stack14, List.drop_zero, List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · cases hLk
    have hOff : off = 1904 := ((Nat.beq_eq_true_eq 1904 off).mp h1904).symm
    subst hOff
    refine ⟨by omega, by dsimp; omega, ?_⟩
    have hPre : (z8 ++ bs1).length = 1904 := by simp [hz, h1]
    rw [show stack14 = (z8 ++ bs1) ++ (z8 ++ bs2) by simp [stack14, List.append_assoc],
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hPre,
        Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]

private theorem wpOps_cons_pure_arm64 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {op : CorePureOp} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure op argVars :: rest) env k := by
  dsimp only [wpOps, wpOp]
  cases op with
  | bin bop w =>
      by_cases hd : bop.isDiv
      · simp only [hd, ↓reduceIte, arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]; exact h
      · simp only [hd]; exact h
  | _ => exact h

private theorem wpOps_cons_pure_val_arm64 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {op : CorePureOp} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} (v : Val)
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = v)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure op argVars :: rest) env k := by
  rw [← hv] at h; exact wpOps_cons_pure_arm64 h

private theorem wpOps_cons_load_materialize_arm64 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {uAddr : BitVec 64} {uLen : Nat} {R : SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = uLen →
      (ptsTo uAddr .full bs ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) :
    (ptsToUninit uAddr uLen ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  wpOp_load_materialize_uninit arm64V4Arch envCtx cfg ab onExit w addrVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) uAddr uLen R h

private theorem wpOps_cons_store_uninit_arm64 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {addr : BitVec 64} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v)
    (hK : (P ∗ ptsTo addr .full (Val.encodeLE w v)) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have h := wpOp_store_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) (P := P)
    (by rw [hAddr, hVal]; exact hK)
  dsimp only at h
  rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj, hAddr] at h
  exact h

private theorem step_b0_prefix_uninit_bridge
    {sretPtr : BitVec 64} {blk0 : V4Block} {opsRest ops15 : List Op}
    {nextBlk0 : BlockId} {nextArgs0 : List VarId}
    (hBlk0 : mlkemV5Encaps2_l1.blocks[0]? = some blk0)
    (hTerm0 : blk0.term = .br nextBlk0 nextArgs0)
    (hOpsSplit : blk0.ops =
      [ .pure (.allocaAddr 0 6064) [], .pure (.allocaAddr 0 1904) [], .pure (.const .w64 0#64) [],
        .store .w64 1 0, .pure (.allocaAddr 0 0) [], .pure (.const .w64 0#64) [], .store .w64 1 0,
        .pure (.symAddr 0 0) [], .pure (.const .w64 18446744073709547520#64) [],
        .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 11],
        .pure (.const .w64 2048#64) [], .pure (.bin .add .w64) [12, 0] ] ++ opsRest)
    (hRestHead : opsRest = .load .w128 0 :: ops15)
    (hCont : ∀ (bs1 bs2 : List (BitVec 8)), bs1.length = 1896 → bs2.length = 4088 →
      let z8 := Val.encodeLE .w64 (.int .w64 0#64)
      let stack14 := z8 ++ bs1 ++ z8 ++ bs2
      (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack14) ∗ F) ⊢
        encaps2WpStep envCtx cfg ab onExit post tailPost
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (opsRest.map .orig)
            ((b0Env14 sretPtr).map (SymVal.eval (mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)))) []
            (fun env' regs' => evalPromotedTerm blk0.term env' regs'))) :
    (ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit (ab 0) 6000 ∗
      ptsTo (envCtx.symAddr 0) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost 0
        [.int .w64 sretPtr, .int .w64 esPtr, .int .w64 ekPtr] [] := by
  let bases := mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)
  unfold arm64WpPromotedBlock wpPromotedBlock
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_comm]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _⟩ => AtomSep.sepImp_intro (AtomSep.sepImp_intro ?_)
  rw [planFieldsRes_encaps2Plan, planPadsRes_encaps2Plan, AtomSep.sepConj_emp, AtomSep.sepConj_emp]
  rw [AtomSep.sepConj_comm _ ⌜_⌝]
  refine AtomSep.pure_sepConj_elim_left fun hAb6000 => ?_
  refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg mlkemV5Encaps2_l1 ab _ _ (fun o _ => onExit o) 0 _)
  dsimp only [wpBlockStep]
  rw [hBlk0]; dsimp only
  rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]
  rw [hOpsSplit]; simp only [List.cons_append, List.nil_append]
  have hUninitSplit : ptsToUninit (ab 0) 6000 =
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1896 ∗
      ptsToUninit (ab 0 + 1904#64) 8 ∗ ptsToUninit (ab 0 + 1912#64) 4088 := by
    rw [show (6000 : Nat) = 8 + 5992 by omega, ptsToUninit_split (ab 0) 8 5992 (by omega),
        show (5992 : Nat) = 1896 + 4096 by omega, ptsToUninit_split (ab 0 + 8#64) 1896 4096 (by omega),
        show (4096 : Nat) = 8 + 4088 by omega, ptsToUninit_split (ab 0 + 8#64 + BitVec.ofNat 64 1896) 8 4088 (by omega)]
    rw [show ab 0 + 8#64 + BitVec.ofNat 64 1896 = ab 0 + 1904#64 by bv_solve,
        show ab 0 + 1904#64 + BitVec.ofNat 64 8 = ab 0 + 1912#64 by bv_solve]
  rw [hUninitSplit]
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ab 0 + 6064#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ab 0 + 1904#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 0#64) rfl ?_
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_arm64 (addr := ab 0 + 1904#64) (v := .int .w64 0#64) rfl rfl ?_)
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ab 0))
    (by change Val.int .w64 (ab 0 + 0#64) = _; rw [BitVec.add_zero]) ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 0#64) rfl ?_
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_arm64 (addr := ab 0) (v := .int .w64 0#64) rfl rfl ?_)
  refine wpOps_cons_pure_val_arm64 (.int .w64 (envCtx.symAddr 0))
    (by change Val.int .w64 (envCtx.symAddr 0 + 0#64) = _; rw [BitVec.add_zero]) ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 18446744073709547520#64) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 ((envCtx.symAddr 0 + 0#64) &&& 18446744073709547520#64))
    (by change Val.int .w64 (envCtx.symAddr 0 &&& 18446744073709547520#64) = _; rw [BitVec.add_zero]) ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 0#64) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 (0#64 ||| sretPtr)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 2048#64) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 (esPtr + 2048#64)) rfl ?_
  rw [hRestHead]
  refine Entails.trans (by sep_perm)
    (wpOps_cons_load_materialize_arm64 (uAddr := ab 0 + 8#64) (uLen := 1896)
      (R := ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit (ab 0 + 1912#64) 4088 ∗
        ptsTo (envCtx.symAddr 0) .discarded (leBytes128 cst3b70Vec) ∗ F ∗
        ptsTo (ab 0 + 1904#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
        ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64))) fun bs1 hBs1 => ?_)
  refine Entails.trans (by sep_perm)
    (wpOps_cons_load_materialize_arm64 (uAddr := ab 0 + 1912#64) (uLen := 4088)
      (R := ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ ptsTo (ab 0 + 8#64) .full bs1 ∗
        ptsTo (envCtx.symAddr 0) .discarded (leBytes128 cst3b70Vec) ∗ F ∗
        ptsTo (ab 0 + 1904#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
        ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64))) fun bs2 hBs2 => ?_)
  rw [← hRestHead]
  let z8 := Val.encodeLE .w64 (.int .w64 0#64)
  let stack14 := z8 ++ bs1 ++ z8 ++ bs2
  have hzLen : z8.length = 8 := Val.encodeLE_length .w64 (.int .w64 0#64)
  have hJoinStack : (ptsTo (ab 0) .full z8 ∗ ptsTo (ab 0 + 8#64) .full bs1 ∗
      ptsTo (ab 0 + 1904#64) .full z8 ∗ ptsTo (ab 0 + 1912#64) .full bs2) =
      ptsTo (ab 0) .full stack14 := by
    simp only [stack14, List.append_assoc]
    rw [ptsTo_append (bs1 := z8) (bs2 := bs1 ++ (z8 ++ bs2)) (by simp [hzLen, hBs1, hBs2]),
        ptsTo_append (bs1 := bs1) (bs2 := z8 ++ bs2) (by simp [hzLen, hBs1, hBs2]),
        ptsTo_append (bs1 := z8) (bs2 := bs2) (by simp [hzLen, hBs2]), hzLen, hBs1]
    rw [show ab 0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 1896 = ab 0 + 1904#64 by bv_solve,
        show ab 0 + 1904#64 + BitVec.ofNat 64 8 = ab 0 + 1912#64 by bv_solve]
  have hSound := evalPromotedOps_sound arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg _) mlkemV5Encaps2_l1.allocas encaps2Plan
    (by decide)
    (fun out : StepOutcome => match out with
      | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost nb nvs nrs
      | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ post vals))
    (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ tailPost vals))
    (fun env' => wpTerm arm64V4Arch .erased envCtx 0
      (wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Encaps2_l1 ab
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Encaps2_l1.allocas ab ∗ post rets))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Encaps2_l1.allocas ab ∗ tailPost rets))
        (fun o _ => onExit o))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Encaps2_l1.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Encaps2_l1.allocas ab ∗ tailPost rets))
      blk0.term env')
    (fun env' regs' => evalPromotedTerm blk0.term env' regs')
    opsRest [] ((b0Env14 sretPtr).map (SymVal.eval bases)) []
    (fun _ => by simp [absEnvGet, AbsPtr.matches]) (by simp [RegEnvWf, encaps2Plan])
    (fun env' regs' _ hWf' => by
      rw [hTerm0]; dsimp only [evalPromotedTerm, wpTerm, wpFuncM, arm64WpPromotedBlock, wpPromotedBlock]
      have hAbsNext : AbsEnvMatches ab (entryAbsAt encaps2Plan nextBlk0).reverse (envGetList env' nextArgs0).reverse :=
        fun _ => by simp [entryAbsAt, encaps2Plan, absEnvGet, AbsPtr.matches]
      have hImpPure : ∀ {φ : Prop} {Q : SepProp}, φ → (⌜φ⌝ -∗ Q) ⊢ Q := fun hφ =>
        Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl)
          (by rw [AtomSep.sepConj_comm]; exact AtomSep.sepImp_elim Entails.rfl)
      refine Entails.trans (AtomSep.sepConj_mono_right _ (hImpPure ⟨hWf', hAbsNext⟩)) ?_
      refine Entails.trans (by rw [AtomSep.sepConj_comm]; exact AtomSep.sepImp_elim Entails.rfl) ?_
      rw [planPadsRes_encaps2Plan, AtomSep.sepConj_emp]
      exact hImpPure hAb6000)
  rw [show encaps2Plan.fields = [] from rfl, show encaps2Plan.retArities = [] from rfl,
      promoteOps_empty, planFieldsRes_encaps2Plan] at hSound
  change (emp ∗ _) ⊢ _ at hSound
  rw [AtomSep.emp_sepConj] at hSound
  have hEnvEq : ((b0Env14 sretPtr).map (SymVal.eval bases)) =
      Val.int .w64 (esPtr + 2048#64) :: Val.int .w64 2048#64 :: Val.int .w64 (0#64 ||| sretPtr) ::
      Val.int .w64 0#64 :: Val.int .w64 ((envCtx.symAddr 0 + 0#64) &&& 18446744073709547520#64) ::
      Val.int .w64 18446744073709547520#64 :: Val.int .w64 (envCtx.symAddr 0) :: Val.int .w64 0#64 ::
      Val.int .w64 (ab 0) :: Val.int .w64 0#64 :: Val.int .w64 (ab 0 + 1904#64) ::
      Val.int .w64 (ab 0 + 6064#64) :: [Val.int .w64 sretPtr, Val.int .w64 esPtr, Val.int .w64 ekPtr].reverse := rfl
  rw [hEnvEq] at hSound
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic
    (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack14) ∗ F) ?_
    (Entails.trans (by rw [← hEnvEq]; exact hCont bs1 bs2 hBs1 hBs2) hSound)
  rw [← interp_mk4Mem, ← hJoinStack]; sep_perm

private theorem step_b0_uninit_to_b5 {sretPtr : BitVec 64}
    (hes : es.length = 2080) (hek : ek.length = 1152)
    (hCont : ∀ stack : List (BitVec 8),
      stack.length = 6000 → (stack.drop 0xd0).take 2080 = es → (stack.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost 5
          ((b5LoopSArgs sretPtr 0).map (SymVal.eval (mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)))) []) :
    (ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit (ab 0) 6000 ∗
      ptsTo (envCtx.symAddr 0) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost 0
        [.int .w64 sretPtr, .int .w64 esPtr, .int .w64 ekPtr] [] := by
  let bases := mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)
  let fEs := fun k => word128OfBytesLE es (16 * k)
  let sbufs0 := mkInit4SBufs esPtr ekPtr (envCtx.symAddr 0) dqEs dqEk es ek fEs { base := ab 0, len := 6000 }
  let sbufs14 := mkInit4SBufs esPtr ekPtr (envCtx.symAddr 0) dqEs dqEk es ek fEs
    { base := ab 0, len := 6000, cache8 := [(0, 0#64), (1904, 0#64)] }
  have hSum := b04_eval_summary esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek fEs
  dsimp only [b04Summary] at hSum
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hSum
  rcases hSum with ⟨⟨bEnd, sargsEnd, sbufsEnd⟩, hRun, sbStack, h2, rfl, hArgsEq, hMeta, hEsLk, hZeroLk⟩
  rw [BitVec.zero_or] at hArgsEq; subst hArgsEq
  rw [runBrChain_succ, Option.bind_eq_some_iff] at hRun
  rcases hRun with ⟨⟨b1, sargs1, sbufsB0⟩, hStep0, hRun4⟩
  have hBlk0 : mlkemV5Encaps2_l1.blocks[0]? = some (mlkemV5Encaps2_l1.blocks[0]!) := rfl
  rcases unpack_stepBlockBrFast hBlk0 hStep0 with ⟨nextArgs0, senvB0, hTerm0, hOps0, hSargs1⟩
  subst hSargs1
  have hOps0Split : mlkemV5Encaps2_l1.blocks[0]!.ops =
      mlkemV5Encaps2_l1.blocks[0]!.ops.take 14 ++ mlkemV5Encaps2_l1.blocks[0]!.ops.drop 14 :=
    (List.take_append_drop 14 _).symm
  have hOps0Fast : stepMlKemOpsFast encaps2SymMap encaps2AllocaMap
      (mlkemV5Encaps2_l1.blocks[0]!.ops.drop 14) (b0Env14 sretPtr) sbufs14 = some (senvB0, sbufsB0) :=
    stepMlKemOpsFast_split_eq hOps0Split hOps0
      (b0_take14_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek fEs)
  have hTake14Ops : mlkemV5Encaps2_l1.blocks[0]!.ops.take 14 =
      [ .pure (.allocaAddr 0 6064) [], .pure (.allocaAddr 0 1904) [], .pure (.const .w64 0#64) [],
        .store .w64 1 0, .pure (.allocaAddr 0 0) [], .pure (.const .w64 0#64) [], .store .w64 1 0,
        .pure (.symAddr 0 0) [], .pure (.const .w64 18446744073709547520#64) [],
        .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 11],
        .pure (.const .w64 2048#64) [], .pure (.bin .add .w64) [12, 0] ] := rfl
  refine step_b0_prefix_uninit_bridge
    (opsRest := mlkemV5Encaps2_l1.blocks[0]!.ops.drop 14)
    (ops15 := mlkemV5Encaps2_l1.blocks[0]!.ops.drop 15)
    hBlk0 hTerm0 (by rw [← hTake14Ops]; exact hOps0Split) rfl
    fun bs1 bs2 hBs1 hBs2 => ?_
  dsimp only
  let z8 := Val.encodeLE .w64 (.int .w64 0#64)
  let stack14 := z8 ++ bs1 ++ z8 ++ bs2
  have hAppNil : (mlkemV5Encaps2_l1.blocks[0]!.ops.drop 14).map PromotedOp.orig =
      (mlkemV5Encaps2_l1.blocks[0]!.ops.drop 14).map .orig ++ [] := (List.append_nil _).symm
  rw [hAppNil]
  have ⟨_, hSt14Match⟩ := stack14_matches (ab 0) bs1 bs2 hBs1 hBs2
  have hSbufs14Bases : ∀ i sb, sbufs14[i]? = some sb → sb.base = bases i :=
    mkInit4SBufs_bases esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek fEs _ rfl
  refine arm64WpFuncM_of_stepMlKemOps hSbufs14Bases
    (encaps2SymMap_sound envCtx esPtr ekPtr (ab 0))
    (encaps2AllocaMap_sound ab esPtr ekPtr (envCtx.symAddr 0))
    hOps0Fast
    (mkInit4SBufs_match esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack14 hes hek _ hSt14Match)
    fun m1 hM1 => ?_
  dsimp only [evalPromotedOps]; rw [hTerm0]; dsimp only [evalPromotedTerm]
  rw [arm64WpFuncM_ret, envGetList_map_symVal]
  have hReach4 := bufReaches_of_blocks_eq promoteFn_encaps2Plan_blocks
    (bufReaches_runBrChain (tls := cfg.tlsBase) 4
      (stepMlKemOps_preserves_bases ((stepMlKemOpsFast_eq ..).symm.trans hOps0Fast) hSbufs14Bases)
      (encaps2SymMap_sound envCtx esPtr ekPtr (ab 0))
      (encaps2AllocaMap_sound ab esPtr ekPtr (envCtx.symAddr 0))
      hRun4 hM1
      (Stop := fun out m' => out = .jump 5 ((b5LoopSArgs sretPtr 0).map (SymVal.eval bases)) [] ∧ SymBufsMatch sbufsEnd m')
      (fun m' hM' => BufReaches.done _ _ _ _ ⟨rfl, hM'⟩))
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps2Plan hReach4 ?_ (fun _ _ _ h => by cases h.1)
  intro _ _ _ m' ⟨hJump, hM'⟩; cases hJump
  rcases unpack_4mem_match hM' h2 hMeta with ⟨stack, rfl, hStLen, _, hStMatch⟩
  refine hCont stack hStLen ?_ ?_
  · refine slice_eq_list_of_chunks16 (off := 208) (n := 130) (by omega) fun j hj => ?_
    have ⟨_, _, hCh⟩ := hStMatch.get_cache16 (list_range_map_get hEsLk j hj)
    rw [hCh, chunk16_of_bytes es j (by omega)]
  · refine slice_eq_list_of_chunks16 (off := 2288) (n := 8) (by simp) fun j hj => ?_
    have ⟨_, _, hCh⟩ := hStMatch.get_cache16 (list_range_map_get hZeroLk j hj)
    rw [hCh, zero_encodeLE_w128, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]

private theorem step_deser12_loop {stack0 : List (BitVec 8)}
    (loopBlk exitBlk : BlockId) (polyIdx : Nat) (loopArgs : Nat → List SymVal) (exitArgs : List SymVal)
    (hBlk : ∃ blk cVar tArgs eArgs, mlkemV5Encaps2_l1.blocks[loopBlk]? = some blk ∧
      blk.term = .condBr cVar loopBlk tArgs exitBlk eArgs)
    (hIter : ∀ (fStack : Nat → BitVec 128) (c : Nat), c < 16 →
      loopStepSummary loopBlk (loopArgs c)
        (mkInit4SBufs esPtr ekPtr (envCtx.symAddr 0) dqEs dqEk es ek
          (fun k => word128OfBytesLE es (16 * k)) { base := ab 0, len := 6000, dq := .full, chunk16 := some fStack }) =
        some (.val (.bool (decide (c + 1 < 16))), loopArgs (c + 1), exitArgs,
              expMeta esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek (fun k => word128OfBytesLE es (16 * k)),
              some fStack,
              [(5488 + 32 * c + 16, deser12OutVec ek (384 * polyIdx + 24 * c + 12)),
               (5488 + 32 * c, deser12OutVec ek (384 * polyIdx + 24 * c))]))
    (hpi : polyIdx < 3) (hes : es.length = 2080) (hek : ek.length = 1152) (hSt0 : stack0.length = 6000)
    (hCont : ∀ stack : List (BitVec 8), stack.length = 6000 →
      (∀ k < 343, (stack.drop (16 * k)).take 16 = (stack0.drop (16 * k)).take 16) →
      (stack.drop 0x1570).take 512 =
        poly16ToBytes ((byteDecodeRaw 12 ((ek.drop (384 * polyIdx)).take 384)).map (BitVec.ofNat 16 ·)) →
      (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost exitBlk
          (exitArgs.map (SymVal.eval (mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)))) []) :
    (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack0) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost loopBlk
        ((loopArgs 0).map (SymVal.eval (mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)))) [] := by
  let bases := mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)
  let tHat : Poly16 := (byteDecodeRaw 12 ((ek.drop (384 * polyIdx)).take 384)).map (BitVec.ofNat 16 ·)
  rcases hBlk with ⟨blk, cVar, tArgs, eArgs, hBlkEq, hTermEq⟩
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump exitBlk (exitArgs.map (SymVal.eval bases)) [] ∧
    ∃ stack : List (BitVec 8), m' = mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack ∧
      stack.length = 6000 ∧ (∀ k < 343, (stack.drop (16 * k)).take 16 = (stack0.drop (16 * k)).take 16) ∧
      (∀ (j : Nat) (hj : j < 32), (stack.drop (5488 + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 tHat ⟨j, hj⟩)))
  have hLoop : ∀ (rem c : Nat) (stack : List (BitVec 8)), rem = 16 - c → ∀ (hc : c < 16), stack.length = 6000 →
      (∀ k < 343, (stack.drop (16 * k)).take 16 = (stack0.drop (16 * k)).take 16) →
      (∀ (j : Nat) (hj : j < 2 * c), (stack.drop (5488 + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 tHat ⟨j, by omega⟩))) →
      BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
        loopBlk ((loopArgs c).map (SymVal.eval bases)) []
        (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack) arm64BufRawSem := by
    intro rem; induction rem with
    | zero => intro c _ hRem hc; omega
    | succ r ih =>
        intro c stack hRem hc hStLen hPres hDone
        have hSum := hIter (fun k => word128OfBytesLE stack (16 * k)) c hc
        dsimp only [loopStepSummary] at hSum; rw [hBlkEq] at hSum; dsimp only at hSum
        rw [hTermEq] at hSum; dsimp only at hSum
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hSum
        rcases hSum with ⟨⟨senv', sbufs'⟩, hStep, sb', h2, hCondEq, hTArgsEq, hEArgsEq, hMeta, hSbCh, hSbC16⟩
        rw [stepMlKemOpsFast_eq] at hStep
        refine bufReaches_condBr_of_stepMlKemOps hBlkEq hTermEq
          (mkInit4SBufs_bases esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek _ _ rfl)
          (encaps2SymMap_sound envCtx esPtr ekPtr (ab 0)) (encaps2AllocaMap_sound ab esPtr ekPtr (envCtx.symAddr 0))
          hStep (by rw [hCondEq]; rfl)
          (mkInit4SBufs_match esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack hes hek _
            (mkStackChunk16_matches (ab 0) stack hStLen)) fun m' hM' => ?_
        rcases unpack_4mem_match hM' h2 hMeta with ⟨stack', rfl, hSt'Len, hSbLen, hSt'Match⟩
        have ⟨hVecLo, hVecHi⟩ := deser12OutVec_pair_eq ek polyIdx c hek hpi hc
        have hPres' : ∀ k < 343, (stack'.drop (16 * k)).take 16 = (stack0.drop (16 * k)).take 16 := fun k hk => by
          have hMiss : lookupNat sb'.cache16 (16 * k) = none := by
            rw [hSbC16]; dsimp only [lookupNat]; simp only [Nat.beq_eq]; split_ifs <;> first | omega | rfl
          rw [hSt'Match.get_chunk16 hSbCh hMiss (by rw [hSbLen]; omega), ← chunk16_of_bytes stack k (by omega)]
          exact hPres k hk
        have hDone' : ∀ (j : Nat) (hj : j < 2 * (c + 1)),
            (stack'.drop (5488 + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 tHat ⟨j, by omega⟩)) := by
          intro j hj; by_cases hOld : j < 2 * c
          · have hMiss : lookupNat sb'.cache16 (16 * (343 + j)) = none := by
              rw [hSbC16]; dsimp only [lookupNat]; simp only [Nat.beq_eq]; split_ifs <;> first | omega | rfl
            rw [show 5488 + 16 * j = 16 * (343 + j) by omega, hSt'Match.get_chunk16 hSbCh hMiss (by rw [hSbLen]; omega),
                ← chunk16_of_bytes stack (343 + j) (by omega), show 16 * (343 + j) = 5488 + 16 * j by omega]
            exact hDone j hOld
          · by_cases hEqLo : j = 2 * c
            · subst hEqLo
              have hHit : lookupNat sb'.cache16 (5488 + 32 * c) = some (deser12OutVec ek (384 * polyIdx + 24 * c)) := by
                rw [hSbC16]; dsimp only [lookupNat]; simp only [Nat.beq_eq]; split_ifs <;> first | omega | rfl
              have ⟨_, _, hCh⟩ := hSt'Match.get_cache16 hHit
              rw [show 5488 + 16 * (2 * c) = 5488 + 32 * c by omega, hCh, hVecLo]
            · have hEqHi : j = 2 * c + 1 := by omega
              subst hEqHi
              have hHit : lookupNat sb'.cache16 (5488 + 32 * c + 16) = some (deser12OutVec ek (384 * polyIdx + 24 * c + 12)) := by
                rw [hSbC16]; dsimp only [lookupNat]; simp only [Nat.beq_eq]; split_ifs <;> first | omega | rfl
              have ⟨_, _, hCh⟩ := hSt'Match.get_cache16 hHit
              rw [show 5488 + 16 * (2 * c + 1) = 5488 + 32 * c + 16 by omega, hCh, hVecHi]
        split_ifs with hMore
        · rw [hTArgsEq]; exact ih (c + 1) stack' (by omega) (by simpa using hMore) hSt'Len hPres' hDone'
        · have hc15 : c = 15 := by simp at hMore; omega
          subst hc15; rw [hEArgsEq]; exact BufReaches.done _ _ _ _ ⟨rfl, stack', rfl, hSt'Len, hPres', hDone'⟩
  have hReach0 := bufReaches_of_blocks_eq promoteFn_encaps2Plan_blocks
    (hLoop 16 0 stack0 rfl (by omega) hSt0 (fun _ _ => rfl) (fun _ hj => by omega))
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps2Plan hReach0 ?_ (fun _ _ _ h => by cases h.1)
  intro _ _ _ m' hStop; rcases hStop with ⟨hJump, stack, rfl, hStLen, hPres, hDone⟩; cases hJump
  refine hCont stack hStLen hPres (slice_eq_list_of_chunks16 (off := 5488) (n := 32) (by simp) fun j hj => ?_)
  rw [hDone j hj, poly16ToBytes_chunk16 tHat j hj]

private theorem step_block_pre_and_memcpy {stack : List (BitVec 8)}
    (blkId : BlockId) (nTake dstOff : Nat) (callArgs : List VarId)
    (entrySArgs senvPre : List SymVal) (initC16 postC16 : List (Nat × BitVec 128))
    (hBlk : mlkemV5Encaps2_l1.blocks[blkId]? = some mlkemV5Encaps2_l1.blocks[blkId]!)
    (hOpsSplit : mlkemV5Encaps2_l1.blocks[blkId]!.ops.map PromotedOp.orig =
      (mlkemV5Encaps2_l1.blocks[blkId]!.ops.take nTake).map .orig ++
        (.orig (.call 1 1 callArgs) :: (mlkemV5Encaps2_l1.blocks[blkId]!.ops.drop (nTake + 1)).map .orig))
    (hPreSum : preCallSummary blkId nTake callArgs entrySArgs
      (mkInit4SBufs esPtr ekPtr (envCtx.symAddr 0) dqEs dqEk es ek (fun k => word128OfBytesLE es (16 * k))
        (mkStackChunk16 (ab 0) stack initC16)) =
      some ([.ptr 2 dstOff, .ptr 2 5488, .val (.int .w64 512#64)], senvPre,
            expMeta esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek (fun k => word128OfBytesLE es (16 * k)),
            some (fun k => word128OfBytesLE stack (16 * k)), postC16))
    (hStackInit : (mkStackChunk16 (ab 0) stack initC16).Matches (.init (ab 0) .full stack))
    (hPostC16Ok : postC16 = [] ∨ postC16 = [(192, cst3b70Vec)])
    (hMemcpy : Encaps2Memcpy512Ok envCtx) (hab : (ab 0).toNat + 6000 ≤ 2 ^ 64)
    (hes : es.length = 2080) (hek : ek.length = 1152) (hSt : stack.length = 6000)
    (hDst : dstOff + 512 ≤ 5488) (hDstGt : 208 ≤ dstOff)
    (hCont : ∀ stack2 : List (BitVec 8), stack2.length = 6000 →
      (postC16 = [(192, cst3b70Vec)] → (stack2.drop 192).take 16 = leBytes128 cst3b70Vec) →
      (∀ k < 343, 16 * k + 16 ≤ dstOff → k ≠ 12 → (stack2.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16) →
      (stack2.drop dstOff).take 512 = (stack.drop 0x1570).take 512 →
      (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack2) ∗ F) ⊢
        encaps2WpStep envCtx cfg ab onExit post tailPost
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
            ((mlkemV5Encaps2_l1.blocks[blkId]!.ops.drop (nTake + 1)).map .orig)
            ((SymVal.ptr 2 dstOff :: senvPre).map (SymVal.eval (mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)))) []
            (fun env' regs' => evalPromotedTerm mlkemV5Encaps2_l1.blocks[blkId]!.term env' regs'))) :
    (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost blkId
        (entrySArgs.map (SymVal.eval (mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)))) [] := by
  let bases := mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)
  refine Entails.trans ?_ (arm64WpPromotedBlock_step_blk_empty hBlk _)
  rw [hOpsSplit, ← List.map_reverse]; dsimp only [preCallSummary] at hPreSum
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hPreSum
  rcases hPreSum with ⟨⟨senv1, sbufs1⟩, hStep1, sb1, h2, hCallEq, hSenv1, hMeta1, hSbCh1, hSbC161⟩
  refine arm64WpFuncM_of_stepMlKemOps
    (mkInit4SBufs_bases esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek _ _ rfl)
    (encaps2SymMap_sound envCtx esPtr ekPtr (ab 0)) (encaps2AllocaMap_sound ab esPtr ekPtr (envCtx.symAddr 0))
    hStep1 (mkInit4SBufs_match esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack hes hek _ hStackInit) fun m1 hM1 => ?_
  rcases unpack_4mem_match hM1 h2 hMeta1 with ⟨stack1, rfl, hSt1Len, hSbLen1, hSt1Match⟩
  have hPres1 : ∀ k < 375, k ≠ 12 → (stack1.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := fun k hk hne => by
    have hMiss : lookupNat sb1.cache16 (16 * k) = none := by
      rw [hSbC161]; rcases hPostC16Ok with hNil | hOne
      · rw [hNil]; rfl
      · rw [hOne]; dsimp only [lookupNat]; simp only [Nat.beq_eq]; split_ifs <;> first | omega | rfl
    rw [hSt1Match.get_chunk16 hSbCh1 hMiss (by rw [hSbLen1]; omega), ← chunk16_of_bytes stack k (by omega)]
  have hCallArgs : envGetList (senv1.map (SymVal.eval bases)) callArgs =
      [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + 5488#64), .int .w64 512#64] := by
    rw [envGetList_map_symVal, hCallEq]; dsimp only [List.map, SymVal.eval, bases, mk4Bases]
    cases dstOff with | zero => omega | succ _ => rfl
  dsimp only [evalPromotedOps]; rw [hCallArgs, ← interp_mk4Mem]
  refine Entails.trans (by sep_perm) (step_stack_memcpy512 (dstOff := dstOff) hMemcpy hab hSt1Len hDst ?_)
  let stack2 := stackAfterMemcpy512 stack1 dstOff
  have hProps2 := stackAfterMemcpy512_props stack1 dstOff hSt1Len hDst
  have hDstVal : (SymVal.ptr 2 dstOff).eval bases = .int .w64 (ab 0 + BitVec.ofNat 64 dstOff) := by
    cases dstOff with | zero => omega | succ _ => rfl
  refine Entails.trans
    (Q := interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack2) ∗ F)
    (by rw [← interp_mk4Mem]; sep_perm) ?_
  subst hSenv1
  rw [show ([Val.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]).reverse ++ senv1.map (SymVal.eval bases) =
      (SymVal.ptr 2 dstOff :: senv1).map (SymVal.eval bases) by
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, hDstVal]]
  refine hCont stack2 hProps2.1 ?_ ?_ ?_
  · intro hOne; rw [stackAfterMemcpy512_slice_lt hSt1Len hDst (by omega)]
    have ⟨_, _, hCh⟩ := hSt1Match.get_cache16 (show lookupNat sb1.cache16 192 = some cst3b70Vec by rw [hSbC161, hOne]; rfl)
    rw [hCh, ProofLib.V4.Tactics.val_encodeLE_w128]
  · intro k hk hLt hNe; rw [stackAfterMemcpy512_slice_lt hSt1Len hDst hLt]; exact hPres1 k (by omega) hNe
  · rw [hProps2.2.2]
    refine slice_eq_of_chunks16 (off := 5488) (n := 32) fun j hj => ?_
    rw [show 5488 + 16 * j = 16 * (343 + j) by omega]; exact hPres1 (343 + j) (by omega) (by omega)

private theorem step_block_post_br {stack : List (BitVec 8)}
    (blkId nextBlk : BlockId) (nDrop : Nat) (brVars : List VarId) (senvAfter nextSArgs : List SymVal)
    (hBlk : mlkemV5Encaps2_l1.blocks[blkId]? = some mlkemV5Encaps2_l1.blocks[blkId]!)
    (hTerm : mlkemV5Encaps2_l1.blocks[blkId]!.term = .br nextBlk brVars)
    (hPostSum : postCallBrSummary blkId nDrop senvAfter
      (mkInit4SBufs esPtr ekPtr (envCtx.symAddr 0) dqEs dqEk es ek (fun k => word128OfBytesLE es (16 * k))
        (mkStackChunk16 (ab 0) stack [(192, cst3b70Vec)])) =
      some (nextBlk, nextSArgs,
            expMeta esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek (fun k => word128OfBytesLE es (16 * k)),
            some (fun k => word128OfBytesLE stack (16 * k)),
            (List.range 343).map (fun k => if k == 12 then some cst3b70Vec else none)))
    (hes : es.length = 2080) (hek : ek.length = 1152) (hSt : stack.length = 6000)
    (hCst : (stack.drop 192).take 16 = leBytes128 cst3b70Vec)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 6000 →
      (∀ k < 343, (stack'.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16) →
      (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack') ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost nextBlk
          (nextSArgs.map (SymVal.eval (mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)))) []) :
    (interpBufMem arm64V4Arch.logic (mk4Mem esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack) ∗ F) ⊢
      encaps2WpStep envCtx cfg ab onExit post tailPost
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          ((mlkemV5Encaps2_l1.blocks[blkId]!.ops.drop nDrop).map .orig)
          (senvAfter.map (SymVal.eval (mk4Bases esPtr ekPtr (ab 0) (envCtx.symAddr 0)))) []
          (fun env' regs' => evalPromotedTerm mlkemV5Encaps2_l1.blocks[blkId]!.term env' regs')) := by
  dsimp only [postCallBrSummary] at hPostSum; rw [hBlk] at hPostSum; dsimp only at hPostSum
  rw [hTerm] at hPostSum; dsimp only at hPostSum
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hPostSum
  rcases hPostSum with ⟨⟨senv', sbufs'⟩, hStep, sb', h2, _, hNextArgs, hMeta, hSbCh, hLkAll⟩
  rw [show (mlkemV5Encaps2_l1.blocks[blkId]!.ops.drop nDrop).map PromotedOp.orig =
      (mlkemV5Encaps2_l1.blocks[blkId]!.ops.drop nDrop).map .orig ++ [] from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepMlKemOps
    (mkInit4SBufs_bases esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek _ _ rfl)
    (encaps2SymMap_sound envCtx esPtr ekPtr (ab 0)) (encaps2AllocaMap_sound ab esPtr ekPtr (envCtx.symAddr 0))
    hStep (mkInit4SBufs_match esPtr ekPtr (ab 0) (envCtx.symAddr 0) dqEs dqEk es ek stack hes hek _
      (mkStackChunk16_cst_matches (ab 0) stack hSt hCst)) fun m' hM' => ?_
  rcases unpack_4mem_match hM' h2 hMeta with ⟨stack', rfl, hSt'Len, hSbLen, hSt'Match⟩
  dsimp only [evalPromotedOps]; rw [hTerm]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
  rw [envGetList_map_symVal, hNextArgs]
  exact hCont stack' hSt'Len (preserve_below_5488_of_cst_lookup hSt hCst hSt'Match hSbLen hSbCh hLkAll)

end Drivers

/-! ## 6. Public Top-Level Phase 1 Theorem (`encaps2_v5_b0_to_b10_postMemcpy`) -/

/-- Phase 1 of `mlkem768::incremental::encapsulate2`: steps `mlkemV5Encaps2_l1` from entry (`b0`)
through the prologue `es` copy + zero-init (`b0..b4`), all three 12-bit NEON deserialize loops
(`b5`, `b7`, `b9`), and all three 512-byte `memcpy` calls (`b6`, `b8`, `b10` ops `0..11`), handing
off to `hCont` immediately after the 3rd `memcpy` in `b10` (`ops.drop 12`). -/
theorem encaps2_v5_b0_to_b10_postMemcpy
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr esPtr ekPtr : BitVec 64} {dqEs dqEk : Dfrac}
    {es ek : List (BitVec 8)} {F : SepProp}
    (hMemcpy : Encaps2Memcpy512Ok envCtx)
    (hab : (ab 0).toNat + 6000 ≤ 2 ^ 64)
    (hes : es.length = 2080)
    (hek : ek.length = 1152)
    (hCont : ∀ stack : List (BitVec 8),
      stack.length = 6000 →
      (stack.drop 0xd0).take 2080 = es →
      (stack.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (stack.drop 0xf70).take 512 =
        poly16ToBytes ((byteDecodeRaw 12 ((ek.drop 0).take 384)).map (BitVec.ofNat 16 ·)) →
      (stack.drop 0x1170).take 512 =
        poly16ToBytes ((byteDecodeRaw 12 ((ek.drop 384).take 384)).map (BitVec.ofNat 16 ·)) →
      (stack.drop 0x1370).take 512 =
        poly16ToBytes ((byteDecodeRaw 12 ((ek.drop 768).take 384)).map (BitVec.ofNat 16 ·)) →
      (ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ ptsTo (ab 0) .full stack ∗
        ptsTo (envCtx.symAddr 0) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit
          (fun out => match out with
            | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost nb nvs nrs
            | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ post vals))
          (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ tailPost vals))
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
            ((mlkemV5Encaps2_l1.blocks[10]!.ops.drop 12).map .orig)
            (b10PostMemcpyEnv (ab 0) sretPtr) []
            (fun env' regs' => evalPromotedTerm mlkemV5Encaps2_l1.blocks[10]!.term env' regs'))) :
    (ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit (ab 0) 6000 ∗
      ptsTo (envCtx.symAddr 0) .discarded (leBytes128 cst3b70Vec) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost 0
        [.int .w64 sretPtr, .int .w64 esPtr, .int .w64 ekPtr] [] := by
  refine step_b0_uninit_to_b5 hes hek fun st1 hSt1 hEs1 hZero1 => ?_
  refine step_deser12_loop 5 6 0 (b5LoopSArgs sretPtr) (b6EntrySArgs sretPtr)
    ⟨mlkemV5Encaps2_l1.blocks[5]!, _, _, _, rfl, rfl⟩
    (fun fStack c hc => b5_iter_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek _ fStack c hc)
    (by omega) hes hek hSt1 fun st2 hSt2 hPres2 hT0Buf => ?_
  have hEs2 := (slice_eq_of_pres_chunks hPres2 (k0 := 13) (n := 130) (by omega)).trans hEs1
  have hZero2 := (slice_eq_of_pres_chunks hPres2 (k0 := 143) (n := 8) (by omega)).trans hZero1
  refine step_block_pre_and_memcpy 6 11 3952 [8, 4, 6] (b6EntrySArgs sretPtr) _ [] [(192, cst3b70Vec)]
    rfl rfl (b6_pre_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek _ _)
    (mkStackChunk16_matches (ab 0) st2 hSt2) (Or.inr rfl) hMemcpy hab hes hek hSt2 (by omega) (by omega)
    fun st3 hSt3 hCst3 hPres3 hT0_3 => ?_
  have hCst3' := hCst3 rfl
  refine step_block_post_br 6 7 12 [32, 54, 53, 52, 51, 35, 37, 40] _ (b7LoopSArgs sretPtr 0)
    rfl rfl (b6_post_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek _ _)
    hes hek hSt3 hCst3' fun st4 hSt4 hPres4 => ?_
  have hCst4 : (st4.drop 192).take 16 = leBytes128 cst3b70Vec := by
    rw [show (192 : Nat) = 16 * 12 by omega, hPres4 12 (by omega)]; exact hCst3'
  have hEs4 := (slice_eq_of_pres_chunks hPres4 (k0 := 13) (n := 130) (by omega)).trans
    ((slice_eq_of_pres_lt hPres3 (k0 := 13) (n := 130) (by omega) (by omega) (by omega)).trans hEs2)
  have hZero4 := (slice_eq_of_pres_chunks hPres4 (k0 := 143) (n := 8) (by omega)).trans
    ((slice_eq_of_pres_lt hPres3 (k0 := 143) (n := 8) (by omega) (by omega) (by omega)).trans hZero2)
  have hT0_4 := (slice_eq_of_pres_chunks hPres4 (k0 := 247) (n := 32) (by omega)).trans (hT0_3.trans hT0Buf)
  refine step_deser12_loop 7 8 1 (b7LoopSArgs sretPtr) (b8EntrySArgs sretPtr)
    ⟨mlkemV5Encaps2_l1.blocks[7]!, _, _, _, rfl, rfl⟩
    (fun fStack c hc => b7_iter_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek _ fStack c hc)
    (by omega) hes hek hSt4 fun st5 hSt5 hPres5 hT1Buf => ?_
  have hCst5 : (st5.drop 192).take 16 = leBytes128 cst3b70Vec := by
    rw [show (192 : Nat) = 16 * 12 by omega, hPres5 12 (by omega)]; exact hCst4
  have hEs5 := (slice_eq_of_pres_chunks hPres5 (k0 := 13) (n := 130) (by omega)).trans hEs4
  have hZero5 := (slice_eq_of_pres_chunks hPres5 (k0 := 143) (n := 8) (by omega)).trans hZero4
  have hT0_5 := (slice_eq_of_pres_chunks hPres5 (k0 := 247) (n := 32) (by omega)).trans hT0_4
  refine step_block_pre_and_memcpy 8 10 4464 [7, 3, 5] (b8EntrySArgs sretPtr) _ [(192, cst3b70Vec)] [(192, cst3b70Vec)]
    rfl rfl (b8_pre_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek _ _)
    (mkStackChunk16_cst_matches (ab 0) st5 hSt5 hCst5) (Or.inr rfl) hMemcpy hab hes hek hSt5 (by omega) (by omega)
    fun st6 hSt6 hCst6 hPres6 hT1_6 => ?_
  refine step_block_post_br 8 9 11 [34, 32, 54, 42, 37, 39] _ (b9LoopSArgs sretPtr 0)
    rfl rfl (b8_post_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek _ _)
    hes hek hSt6 (hCst6 rfl) fun st7 hSt7 hPres7 => ?_
  have hEs7 := (slice_eq_of_pres_chunks hPres7 (k0 := 13) (n := 130) (by omega)).trans
    ((slice_eq_of_pres_lt hPres6 (k0 := 13) (n := 130) (by omega) (by omega) (by omega)).trans hEs5)
  have hZero7 := (slice_eq_of_pres_chunks hPres7 (k0 := 143) (n := 8) (by omega)).trans
    ((slice_eq_of_pres_lt hPres6 (k0 := 143) (n := 8) (by omega) (by omega) (by omega)).trans hZero5)
  have hT0_7 := (slice_eq_of_pres_chunks hPres7 (k0 := 247) (n := 32) (by omega)).trans
    ((slice_eq_of_pres_lt hPres6 (k0 := 247) (n := 32) (by omega) (by omega) (by omega)).trans hT0_5)
  have hT1_7 := (slice_eq_of_pres_chunks hPres7 (k0 := 279) (n := 32) (by omega)).trans (hT1_6.trans hT1Buf)
  refine step_deser12_loop 9 10 2 (b9LoopSArgs sretPtr) [.val (.int .w64 sretPtr)]
    ⟨mlkemV5Encaps2_l1.blocks[9]!, _, _, _, rfl, rfl⟩
    (fun fStack c hc => b9_iter_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek _ fStack c hc)
    (by omega) hes hek hSt7 fun st8 hSt8 hPres8 hT2Buf => ?_
  have hEs8 := (slice_eq_of_pres_chunks hPres8 (k0 := 13) (n := 130) (by omega)).trans hEs7
  have hZero8 := (slice_eq_of_pres_chunks hPres8 (k0 := 143) (n := 8) (by omega)).trans hZero7
  have hT0_8 := (slice_eq_of_pres_chunks hPres8 (k0 := 247) (n := 32) (by omega)).trans hT0_7
  have hT1_8 := (slice_eq_of_pres_chunks hPres8 (k0 := 279) (n := 32) (by omega)).trans hT1_7
  refine step_block_pre_and_memcpy 10 11 4976 [5, 3, 7] [.val (.int .w64 sretPtr)] _ [] []
    rfl rfl (b10_pre_rfl esPtr ekPtr (ab 0) (envCtx.symAddr 0) sretPtr dqEs dqEk es ek _ _)
    (mkStackChunk16_matches (ab 0) st8 hSt8) (Or.inl rfl) hMemcpy hab hes hek hSt8 (by omega) (by omega)
    fun st9 hSt9 _ hPres9 hT2_9 => ?_
  rw [← interp_mk4Mem]
  exact hCont st9 hSt9
    ((slice_eq_of_pres_lt hPres9 (k0 := 13) (n := 130) (by omega) (by omega) (by omega)).trans hEs8)
    ((slice_eq_of_pres_lt hPres9 (k0 := 143) (n := 8) (by omega) (by omega) (by omega)).trans hZero8)
    ((slice_eq_of_pres_lt hPres9 (k0 := 247) (n := 32) (by omega) (by omega) (by omega)).trans hT0_8)
    ((slice_eq_of_pres_lt hPres9 (k0 := 279) (n := 32) (by omega) (by omega) (by omega)).trans hT1_8)
    (hT2_9.trans hT2Buf)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5Deser
