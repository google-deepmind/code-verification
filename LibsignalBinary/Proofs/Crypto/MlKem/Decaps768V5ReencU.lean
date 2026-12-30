/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.Tier1.Mem2Reg
public import ProofLib.Arm64.V5.Arm64Bridge
-- proof-setup: allow-public-import
public import GeneratedLean.VDec.MlKemV5Decaps768DecompShards.Meta
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem

import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# ProofLib V5 Verification of `decapsulate_compressed_key` Phase 7 (`b273..b316 -> b317`)

Proves re-encryption `u' = InvNTT(A^T · rHat) + e1` (`b273..b311 -> b312`) and
Compress10/Serialize10 `ct1' = ser10(u')` (`b312..b316 -> b317`) for
`mlkemV5Decaps768_l1` under `keptAllocaPlan 25792`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 8192

open AsmCore (leBytes128 leBytes32)
open AsmCore.Process (ProcessOutcome)
open AtomSep (Dfrac Entails SepProp emp ptsTo ptsTo_append ptsTo_nil pure_sepConj_elim_left pure_sepConj_intro_left sepConj)
open CryptoGames.MLKEM (Poly Poly16 compressAndEncode neonBarrettReduce16 neonInvNttMontgomery16 neonInvNttStage16 neonMontgomeryMul16 neonMontgomeryReduce16 neonPolyNttMul16 polyAdd polyInvNtt vecDotNtt)
open GeneratedLean.VDec.MlKemV5Decaps768Decomp (mlkemV5Decaps768_l1)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (bytesToPoly16_vec32ToBytes poly16ToBytes poly16ToBytes_bytesToPoly16 vec32ToBytes vec32ToBytes_length vec32ToBytes_slice16 zetasAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (hwBarrett8h hwInvNttFull_polyVec128 hwInvNttTailVecs hwMontMulTwisted8h hwMontMulVec8h hwMontZeta hwMontZetaTw hwStage3 hwStage4 hwStage5 hwStage6 hwStage7 hwStage8Barrett hwZetaTblLayer2 hwZetaTblLayer4 neonInvNttStage16_size polyVec128_invNttStage2 polyVec128_invNttStage4)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase (ser10PolyLocal ser10PolyLocal_eq_compressAndEncode)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure (nttMulChunkVecs nttMulChunkVecs_eq_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (SymBuf SymBufsMatch SymVal arm64WpFuncM_of_stepMlKemOpsFast bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast bufReaches_keptAllocaPlan bufReaches_of_blocks_eq keptAllocaPlan lookupNat stepMlKemOpsFast stepMlKemOpsFast_preserves_bases symBases symBases_agree symBufsMatch_cons symBufsMatch_cons_elim symBufsMatch_nil symBufsMatch_nil_elim symEnvGet)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (lane16_simdBarrett8h neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec simdBarrett8h simdBarrett8h_eq_mla vecDotNtt_canonical)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16 ext_lane16 lane16 lane16_dup8x16 lane16_polyVec128 lane64 lane8 pack2x64 vec128ToPoly16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonBarrettReducePoly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents neonVecDotNtt3_spec polyAdd16 polyAdd16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (lane16_simdAdd8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h lane16_simdSub8h simdAdd8h simdCmltZero8h simdExt16b simdMla8h simdMul8h simdSli2d simdSli4s simdSmlal4s simdSmull4s simdSqdmulh4s simdSqdmulh8h simdSshr8h simdSub8h simdTrn1_4s simdTrn1_8h simdTrn2_4s simdTrn2_8h)

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencU

open scoped LibsignalBinary.Proofs.Common.FastSep

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
  (ser10ChunkAt ser10PolyBytes ser10PolyBytes_length ser10PolyBytes_eq_compressAndEncode
   ser10_compress_eq ser10_mix_eq ptsTo_ser10_merge20
   pairSlots32 outSlots20 vecs128_eq_pairSlots32 outSlots20_eq_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (dup4x32 simdUshr4s simdAdd4s simdShl4s)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh
  (neonSerialize10Mix neonSerialize10Bytes)

public section

/-- Kept-alloca Mem2Reg plan for `mlkemV5Decaps768_l1` (`alloca 0` = 25792 B). -/
@[expose] def decaps768Plan : Mem2RegPlan := keptAllocaPlan 25792

theorem checkMem2Reg_decaps768 :
    checkMem2Reg mlkemV5Decaps768_l1 decaps768Plan = true := by
  decide +kernel

/-- V4 `memset` specification over initialized destination bytes (matches `sym 1`, `ccId 1`). -/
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

/-- Call environment assumptions needed by Phase 7 (`b273..b316`):
    `sym 0` = `memcpy` (`ccId 1`) and `sym 1` = `memset` (`ccId 1`). -/
structure Decaps768ReencUCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memcpy_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  memset_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 1 1 (decaps768MemsetFullV4Spec 1 dstBs)

/-- Stack offsets in `alloca 0` (`[0, 25792)`) written during Phase 7 (`b273..b316`).
    Every index outside `reencUWritten` is preserved byte-for-byte from `b273` to `b317`. -/
@[expose] def reencUWritten (idx : Nat) : Prop :=
  (1424 ≤ idx ∧ idx < 1904) ∨
  (1920 ≤ idx ∧ idx < 1936) ∨
  (1952 ≤ idx ∧ idx < 1968) ∨
  (1984 ≤ idx ∧ idx < 2384) ∨
  (11984 ≤ idx ∧ idx < 13544) ∨
  (18160 ≤ idx ∧ idx < 19120) ∨
  (22528 ≤ idx ∧ idx < 24064) ∨
  (24576 ≤ idx ∧ idx < 25744)

/-- Pure 3-term NTT dot product (unreduced sum of 3 `neonPolyNttMul16` products). -/
@[expose] def reencUDot3Poly (a0 a1 a2 r0 r1 r2 : Poly16) : Poly16 :=
  polyAdd16 (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1)) (neonPolyNttMul16 a2 r2)

/-- Pure single-row Phase 7 polynomial `u'[i] = Barrett(InvNTT(A^T[i] · rHat) + e1[i])`. -/
@[expose] def reencUPoly (a0 a1 a2 r0 r1 r2 e1 : Poly16) : Poly16 :=
  (polyAdd16 (neonPolyInvNttFromMontInv16 (reencUDot3Poly a0 a1 a2 r0 r1 r2)) e1).map neonBarrettReduce16

theorem reencUPoly_spec
    {a0 a1 a2 r0 r1 r2 e1 : Poly16} {fa0 fa1 fa2 fr0 fr1 fr2 fe1 : Poly}
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1) (ha2_b : PolyBounded16 4095 a2)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1) (hr2_b : PolyBounded16 4095 r2)
    (ha0_r : PolyRepresents a0 fa0) (ha1_r : PolyRepresents a1 fa1) (ha2_r : PolyRepresents a2 fa2)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1) (hr2_r : PolyRepresents r2 fr2)
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 fe1) :
    let fu := polyAdd (polyInvNtt (vecDotNtt 3 #[fa0, fa1, fa2] #[fr0, fr1, fr2])) fe1
    PolyBounded16 1664 (reencUPoly a0 a1 a2 r0 r1 r2 e1) ∧
    PolyRepresents (reencUPoly a0 a1 a2 r0 r1 r2 e1) fu ∧
    ser10PolyLocal (reencUPoly a0 a1 a2 r0 r1 r2 e1) = compressAndEncode 10 fu := by
  intro fu
  have hDot := neonVecDotNtt3_spec (fa := #[fa0, fa1, fa2]) (fb := #[fr0, fr1, fr2])
    ha0_b ha1_b ha2_b hr0_b hr1_b hr2_b
    (by simpa using ha0_r) (by simpa using ha1_r) (by simpa using ha2_r)
    (by simpa using hr0_r) (by simpa using hr1_r) (by simpa using hr2_r)
  have hDotBnd : PolyBounded16 8704 (reencUDot3Poly a0 a1 a2 r0 r1 r2) :=
    ⟨hDot.1.1, fun i hi => by have := hDot.1.2 i hi; dsimp only [reencUDot3Poly]; omega⟩
  have hInv := neonPolyInvNttFromMontInv16_spec hDotBnd hDot.2 (vecDotNtt_canonical 3 _ _)
  have hSum := polyAdd16_spec hInv.2.1 he1_b (by omega) hInv.2.2 he1_r
  have hBar := neonBarrettReducePoly16_spec hSum.2
  exact ⟨hBar.1, hBar.2, ser10PolyLocal_eq_compressAndEncode (by omega) hBar.1 hBar.2⟩

end

/-! ## Section 2: Generic Stack-Slice, `SymBuf`, and Call Helpers -/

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
      List.take_append_of_le_length (by omega), ← hn, List.take_length]

private theorem updateSlice_getElem?_of_outside {bs patch : List (BitVec 8)} {off idx : Nat}
    (h : off + patch.length ≤ bs.length) (hOut : idx < off ∨ off + patch.length ≤ idx) :
    (updateSlice bs off patch)[idx]? = bs[idx]? := by
  have hTake : (bs.take off).length = off := by simp; omega
  unfold updateSlice
  rcases hOut with hLt | hGe
  · rw [List.append_assoc, List.getElem?_append_left (by omega : idx < (bs.take off).length),
        List.getElem?_take_of_lt hLt]
  · have hEq : (bs.take off ++ patch).length = off + patch.length := by simp [hTake]
    rw [List.getElem?_append_right (by omega : (bs.take off ++ patch).length ≤ idx),
        List.getElem?_drop, hEq, show off + patch.length + (idx - (off + patch.length)) = idx by omega]

private theorem slice_eq_of_pointwise {bs₁ bs₂ : List (BitVec 8)} {off len : Nat}
    (h : ∀ i, i < len → bs₁[off + i]? = bs₂[off + i]?) :
    (bs₁.drop off).take len = (bs₂.drop off).take len := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < len
  · simp only [List.getElem?_take_of_lt hi, List.getElem?_drop, h i hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem ptsTo_split_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off n : Nat) (hLen : off + n ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take n) ∗
       ptsTo (base + BitVec.ofNat 64 (off + n)) dq (bs.drop (off + n))) := by
  have hDecomp : bs = bs.take off ++ ((bs.drop off).take n ++ bs.drop (off + n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hL1 : (bs.take off).length = off := by simp; omega
  have hL2 : ((bs.drop off).take n).length = n := by simp; omega
  have hL3 : (bs.drop (off + n)).length = bs.length - (off + n) := by simp
  conv_lhs => rw [hDecomp]
  rw [ptsTo_append (by simp; omega),
      ptsTo_append (by simp; omega), hL1, hL2]
  have hAddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (off + n) := by
    rw [BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]
  rw [hAddr]

private theorem ptsTo_join_updateSlice (base : BitVec 64) (dq : Dfrac) (bs patch : List (BitVec 8))
    (off n : Nat) (hn : patch.length = n) (hLen : off + n ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base dq (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off) dq patch ∗
     ptsTo (base + BitVec.ofNat 64 (off + n)) dq (bs.drop (off + n))) =
    ptsTo base dq (updateSlice bs off patch) := by
  have hUlen : (updateSlice bs off patch).length = bs.length := updateSlice_length (by omega)
  have hTake : (updateSlice bs off patch).take off = bs.take off := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < off
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
      exact updateSlice_getElem?_of_outside (by omega) (Or.inl hi)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hDrop : (updateSlice bs off patch).drop (off + n) = bs.drop (off + n) := by
    apply List.ext_getElem?; intro i
    rw [List.getElem?_drop, List.getElem?_drop]
    exact updateSlice_getElem?_of_outside (by omega) (Or.inr (by omega))
  have hMid : ((updateSlice bs off patch).drop off).take n = patch :=
    updateSlice_slice_eq hn hLen
  rw [ptsTo_split_slice base dq (updateSlice bs off patch) off n (by omega) (by omega), hTake, hMid, hDrop]

private def stackChunk16 (bs : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  (Val.decodeLE .w128 ((bs.drop (16 * k)).take 16)).as128

private theorem stackChunk16_encode (bs : List (BitVec 8)) (k : Nat) (h : 16 * k + 16 ≤ bs.length) :
    (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (stackChunk16 bs k)) := by
  have hLen : ((bs.drop (16 * k)).take 16).length = 16 := by simp; omega
  have hEnc := Val.encodeLE_decodeLE .w128 hLen
  dsimp only [stackChunk16, Val.decodeLE, Val.as128] at hEnc ⊢
  exact hEnc.symm

private theorem stack_matches_chunk16 {base : BitVec 64} {stack : List (BitVec 8)}
    (hLen : stack.length = 25792) :
    LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches
      { base := base, len := 25792, dq := .full,
        constBytes := some stack, chunk16 := some (stackChunk16 stack) }
      (.init base .full stack) := by
  have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16 (base := base) (dq := .full) (bs := stack)
    (f := stackChunk16 stack) (by omega) (fun k hk => stackChunk16_encode stack k hk)
  simpa only [hLen] using h

private theorem stack_preserved_of_matches_chunk16
    {sb : SymBuf} {base : BitVec 64} {stack stack' : List (BitVec 8)} {n : Nat}
    (hLen : stack.length = n) (hSbLen : sb.len = n) (hDiv16 : n % 16 = 0)
    (hCh : sb.chunk16 = some (stackChunk16 stack))
    (hM : sb.Matches (.init base .full stack'))
    {idx : Nat} (hIdx : idx < n)
    (hMiss : lookupNat sb.cache16 (16 * (idx / 16)) = none) :
    stack'[idx]? = stack[idx]? := by
  have hChunk := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.get_chunk16 hM hCh hMiss (by omega)
  have hOrig := stackChunk16_encode stack (idx / 16) (by omega)
  have hEq : (stack'.drop (16 * (idx / 16))).take 16 = (stack.drop (16 * (idx / 16))).take 16 := by
    rw [hChunk, ← hOrig]
  have hMod : idx % 16 < 16 := Nat.mod_lt _ (by omega)
  have hAt := congrArg (fun l => l[idx % 16]?) hEq
  simp only [List.getElem?_take_of_lt hMod, List.getElem?_drop] at hAt
  have hDiv : 16 * (idx / 16) + idx % 16 = idx := by omega
  rwa [hDiv] at hAt

private theorem lookupNat_none_of_forall_ne {α : Type} {l : List (Nat × α)} {k : Nat}
    (h : ∀ p ∈ l, p.1 ≠ k) : lookupNat l k = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      simp only [lookupNat]
      have hne : Nat.beq hd.1 k = false := by
        cases hEq : Nat.beq hd.1 k
        · rfl
        · exfalso; exact h hd (List.mem_cons_self ..) (Nat.eq_of_beq_eq_true hEq)
      rw [hne]
      exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem exec_memset_in_stack
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {stack : List (BitVec 8)} {off n : Nat} {c : BitVec 64}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome}
    {a0 a1 a2 : VarId}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stack.length = 25792) (hRange : off + n ≤ 25792)
    (hMemset : ∀ dstBs, envCtx.calls 1 1 (decaps768MemsetFullV4Spec 1 dstBs))
    (ha0 : envGet env a0 = .int .w64 (ab 0 + BitVec.ofNat 64 off))
    (ha1 : envGet env a1 = .int .w64 c)
    (ha2 : envGet env a2 = .int .w64 (BitVec.ofNat 64 n))
    (hCont :
      (ptsTo (ab 0) .full (updateSlice stack off (List.replicate n (c.truncate 8))) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
            (.int .w64 (ab 0 + BitVec.ofNat 64 off) :: env) regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          (.orig (.call 1 1 [a0, a1, a2]) :: rest) env regs k) := by
  dsimp only [evalPromotedOps, envGetList, List.map]
  rw [ha0, ha1, ha2]
  set dstBs := (stack.drop off).take n
  have hDstLen : dstBs.length = n := by simp [dstBs]; omega
  have hn64 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hDstHi : (ab 0 + BitVec.ofNat 64 off).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hn64, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
    have := Nat.mod_le ((ab 0).toNat + off) (2 ^ 64)
    omega
  refine arm64WpFuncM_call
    (F := ptsTo (ab 0) .full (stack.take off) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (off + n)) .full (stack.drop (off + n)) ∗ F)
    (decaps768MemsetFullV4Spec 1 dstBs) (hMemset dstBs) ?_ ?_
  · rw [ptsTo_split_slice (ab 0) .full stack off n (by omega) (by omega)]
    dsimp only [decaps768MemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    have hP : dstBs.length = (BitVec.ofNat 64 n).toNat ∧
        (ab 0 + BitVec.ofNat 64 off).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := ⟨by rw [hn64]; exact hDstLen, hDstHi⟩
    refine AtomSep.Entails.trans (pure_sepConj_intro_left hP (AtomSep.Entails.refl _)) ?_
    sep_perm
  · intro rets
    dsimp only [decaps768MemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    refine AtomSep.Entails.trans (Q := ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 off)]⌝ ∗
      (ptsTo (ab 0) .full (stack.take off) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 off) .full (List.replicate (BitVec.ofNat 64 n).toNat (c.truncate 8)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (off + n)) .full (stack.drop (off + n))) ∗ F)
      (by sep_perm) (pure_sepConj_elim_left fun hRets => ?_)
    rw [hRets, hn64]
    dsimp only [List.reverse, List.append_nil, List.cons_append, List.nil_append]
    rw [ptsTo_join_updateSlice (ab 0) .full stack (List.replicate n (c.truncate 8)) off n
      (by simp) (by omega) (by omega)]
    exact hCont

private theorem exec_memcpy_in_stack
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {stack : List (BitVec 8)} {dstOff srcOff n : Nat}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome}
    {a0 a1 a2 : VarId}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stack.length = 25792) (hDst : dstOff + n ≤ 25792) (hSrc : srcOff + n ≤ 25792)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (ha0 : envGet env a0 = .int .w64 (ab 0 + BitVec.ofNat 64 dstOff))
    (ha1 : envGet env a1 = .int .w64 (ab 0 + BitVec.ofNat 64 srcOff))
    (ha2 : envGet env a2 = .int .w64 (BitVec.ofNat 64 n))
    (hCont :
      (ptsTo (ab 0) .full (updateSlice stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
            (.int .w64 (ab 0 + BitVec.ofNat 64 dstOff) :: env) regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          (.orig (.call 0 1 [a0, a1, a2]) :: rest) env regs k) := by
  dsimp only [evalPromotedOps, envGetList, List.map]
  rw [ha0, ha1, ha2]
  set dstBs := (stack.drop dstOff).take n
  set srcBs := (stack.drop srcOff).take n
  have hDstLen : dstBs.length = n := by simp [dstBs]; omega
  have hSrcLen : srcBs.length = n := by simp [srcBs]; omega
  have hn64 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hDstHi : (ab 0 + BitVec.ofNat 64 dstOff).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hn64, Nat.mod_eq_of_lt (show dstOff < 2 ^ 64 by omega)]
    have := Nat.mod_le ((ab 0).toNat + dstOff) (2 ^ 64); omega
  have hSrcHi : (ab 0 + BitVec.ofNat 64 srcOff).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hn64, Nat.mod_eq_of_lt (show srcOff < 2 ^ 64 by omega)]
    have := Nat.mod_le ((ab 0).toNat + srcOff) (2 ^ 64); omega
  have hAddrAdd : ∀ a b : Nat,
      ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ab 0 + BitVec.ofNat 64 (a + b) := fun a b => by
    rw [BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]
  rcases hDisj with hLe | hGe
  · -- dstOff + n ≤ srcOff: split stack at dstOff, then split tail at (srcOff - (dstOff + n))
    have hTail : ((stack.drop (dstOff + n)).drop (srcOff - (dstOff + n))).take n = srcBs := by
      rw [List.drop_drop, show dstOff + n + (srcOff - (dstOff + n)) = srcOff by omega]
    have hSplit1 := ptsTo_split_slice (ab 0) .full stack dstOff n (by omega) (by omega)
    have hSplit2 := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 (dstOff + n)) .full
      (stack.drop (dstOff + n)) (srcOff - (dstOff + n)) n (by simp; omega) (by simp; omega)
    rw [hTail, hAddrAdd, show dstOff + n + (srcOff - (dstOff + n)) = srcOff by omega] at hSplit2
    refine arm64WpFuncM_call
      (F := ptsTo (ab 0) .full (stack.take dstOff) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + n)) .full
              ((stack.drop (dstOff + n)).take (srcOff - (dstOff + n))) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + n) + BitVec.ofNat 64 (srcOff - (dstOff + n) + n)) .full
              ((stack.drop (dstOff + n)).drop (srcOff - (dstOff + n) + n)) ∗ F)
      (memcpyFullV4Spec 1 .full dstBs srcBs) (hMemcpy dstBs srcBs) ?_ ?_
    · rw [hSplit1, hSplit2]
      dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      have hP : dstBs.length = (BitVec.ofNat 64 n).toNat ∧ srcBs.length = (BitVec.ofNat 64 n).toNat ∧
          (ab 0 + BitVec.ofNat 64 dstOff).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 ∧
          (ab 0 + BitVec.ofNat 64 srcOff).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 :=
        ⟨by rw [hn64]; exact hDstLen, by rw [hn64]; exact hSrcLen, hDstHi, hSrcHi⟩
      refine AtomSep.Entails.trans (pure_sepConj_intro_left hP (AtomSep.Entails.refl _)) ?_
      sep_perm
    · intro rets
      dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      refine AtomSep.Entails.trans (Q := ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝ ∗
        (ptsTo (ab 0) .full (stack.take dstOff) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
         (ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + n)) .full
           ((stack.drop (dstOff + n)).take (srcOff - (dstOff + n))) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + n) + BitVec.ofNat 64 (srcOff - (dstOff + n) + n)) .full
            ((stack.drop (dstOff + n)).drop (srcOff - (dstOff + n) + n)))) ∗ F)
        (by sep_perm) (pure_sepConj_elim_left fun hRets => ?_)
      rw [hRets]
      dsimp only [List.reverse, List.append_nil, List.cons_append, List.nil_append]
      rw [← hSplit2, ptsTo_join_updateSlice (ab 0) .full stack srcBs dstOff n hSrcLen (by omega) (by omega)]
      exact hCont
  · -- srcOff + n ≤ dstOff: split stack at dstOff, then split prefix at srcOff
    have hPre : ((stack.take dstOff).drop srcOff).take n = srcBs := by
      apply List.ext_getElem?; intro i
      by_cases hi : i < n
      · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_take_of_lt (by omega),
            List.getElem?_take_of_lt hi, List.getElem?_drop]
      · rw [List.getElem?_eq_none (by simp [List.length_take, List.length_drop]; omega),
            List.getElem?_eq_none (by simp [srcBs, List.length_take, List.length_drop]; omega)]
    have hSplit1 := ptsTo_split_slice (ab 0) .full stack dstOff n (by omega) (by omega)
    have hSplit2 := ptsTo_split_slice (ab 0) .full (stack.take dstOff) srcOff n
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
    rw [hPre] at hSplit2
    refine arm64WpFuncM_call
      (F := ptsTo (ab 0) .full ((stack.take dstOff).take srcOff) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (srcOff + n)) .full ((stack.take dstOff).drop (srcOff + n)) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + n)) .full (stack.drop (dstOff + n)) ∗ F)
      (memcpyFullV4Spec 1 .full dstBs srcBs) (hMemcpy dstBs srcBs) ?_ ?_
    · rw [hSplit1, hSplit2]
      dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      have hP : dstBs.length = (BitVec.ofNat 64 n).toNat ∧ srcBs.length = (BitVec.ofNat 64 n).toNat ∧
          (ab 0 + BitVec.ofNat 64 dstOff).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 ∧
          (ab 0 + BitVec.ofNat 64 srcOff).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 :=
        ⟨by rw [hn64]; exact hDstLen, by rw [hn64]; exact hSrcLen, hDstHi, hSrcHi⟩
      refine AtomSep.Entails.trans (pure_sepConj_intro_left hP (AtomSep.Entails.refl _)) ?_
      sep_perm
    · intro rets
      dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      refine AtomSep.Entails.trans (Q := ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝ ∗
        ((ptsTo (ab 0) .full ((stack.take dstOff).take srcOff) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (srcOff + n)) .full ((stack.take dstOff).drop (srcOff + n))) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + n)) .full (stack.drop (dstOff + n))) ∗ F)
        (by sep_perm) (pure_sepConj_elim_left fun hRets => ?_)
      rw [hRets]
      dsimp only [List.reverse, List.append_nil, List.cons_append, List.nil_append]
      rw [← hSplit2, ptsTo_join_updateSlice (ab 0) .full stack srcBs dstOff n hSrcLen (by omega) (by omega)]
      exact hCont

/-! ## Section 3: Part A.1 — `b273..b274 -> b275` (`e2` Copy + `memset(u', 0, 1536)`) -/

private def allocaMap0 : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def emptySymMap : SymId → Option SymVal := fun _ => none

private def cst3f0Vec : BitVec 128 :=
  (Val.decodeLE .w128 libcrux_ml_kem_cst16_off3f0Atom.bytes).as128

private def cst400Vec : BitVec 128 :=
  (Val.decodeLE .w128 libcrux_ml_kem_cst16_off400Atom.bytes).as128

private theorem poly16ToBytes_eq_vec32 (p : Poly16) (hp : p.size = 256) :
    poly16ToBytes p = vec32ToBytes (PolyVec128 p) := by
  have h1 := bytesToPoly16_vec32ToBytes (PolyVec128 p)
  rw [vec128ToPoly16_polyVec128 hp] at h1
  conv_lhs => rw [← h1]
  exact poly16ToBytes_bytesToPoly16 (vec32ToBytes_length (PolyVec128 p))

private theorem poly16ToBytes_chunk16 {bs : List (BitVec 8)} {baseOff : Nat} {p : Poly16}
    (hLen : baseOff + 512 ≤ bs.length) (hMod : baseOff % 16 = 0)
    (hp : p.size = 256) (hSlice : (bs.drop baseOff).take 512 = poly16ToBytes p)
    (j : Nat) (hj : j < 32) :
    stackChunk16 bs (baseOff / 16 + j) = PolyVec128 p ⟨j, hj⟩ := by
  have hOff : 16 * (baseOff / 16 + j) = baseOff + 16 * j := by omega
  have hSub : (bs.drop (16 * (baseOff / 16 + j))).take 16 =
      ((poly16ToBytes p).drop (16 * j)).take 16 := by
    rw [hOff, ← hSlice, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hEnc : ((poly16ToBytes p).drop (16 * j)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨j, hj⟩)) := by
    rw [poly16ToBytes_eq_vec32 p hp]
    exact vec32ToBytes_slice16 (PolyVec128 p) ⟨j, hj⟩
  have hDec := Val.decodeLE_encodeLE .w128 (v := .v128 (PolyVec128 p ⟨j, hj⟩)) rfl
  simp only [stackChunk16, hSub, hEnc, hDec, Val.as128]

private theorem poly16ToBytes_of_chunks {bs : List (BitVec 8)} {p : Poly16}
    (hLen : bs.length = 512) (hp : p.size = 256)
    (hChunks : ∀ j : Fin 32, (bs.drop (16 * j.val)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p j))) :
    bs = poly16ToBytes p := by
  rw [poly16ToBytes_eq_vec32 p hp]
  apply List.ext_getElem?
  intro idx
  by_cases h : idx < 512
  · set j : Fin 32 := ⟨idx / 16, by omega⟩
    have hr : idx % 16 < 16 := Nat.mod_lt _ (by omega)
    have h1 := hChunks j
    have h2 : ((vec32ToBytes (PolyVec128 p)).drop (16 * j.val)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 p j)) := vec32ToBytes_slice16 (PolyVec128 p) j
    have hEq := h1.trans h2.symm
    have hAt := congrArg (fun l => l[idx % 16]?) hEq
    simp only [List.getElem?_take_of_lt hr, List.getElem?_drop, j] at hAt
    rwa [show 16 * (idx / 16) + idx % 16 = idx by omega] at hAt
  · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [vec32ToBytes_length]; omega)]

private theorem slice16_eq_of_chunks {bs₁ bs₂ : List (BitVec 8)} {off₁ off₂ n : Nat}
    (hC : ∀ j < n, (bs₁.drop (off₁ + 16 * j)).take 16 = (bs₂.drop (off₂ + 16 * j)).take 16) :
    (bs₁.drop off₁).take (16 * n) = (bs₂.drop off₂).take (16 * n) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 16 * n
  · have hj : i / 16 < n := by omega
    have hr : i % 16 < 16 := Nat.mod_lt _ (by omega)
    have hAt := congrArg (fun l => l[i % 16]?) (hC (i / 16) hj)
    simp only [List.getElem?_take_of_lt hr, List.getElem?_drop,
      show off₁ + 16 * (i / 16) + i % 16 = off₁ + i by omega,
      show off₂ + 16 * (i / 16) + i % 16 = off₂ + i by omega] at hAt
    simp only [List.getElem?_take_of_lt hi, List.getElem?_drop, hAt]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private def b275Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) :
    List Val :=
  [ .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr,
    .int .w64 1441#64,
    .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64,
    .int .w64 (BitVec.ofNat 64 row),
    .int .w64 31498#64,
    .v128 cst3f0Vec,
    .v128 323002139300386343124531078118684750591#128,
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 (ab 0 + 19296#64),
    .int .w64 62209#64,
    .int .w64 3329#64,
    .int .w64 (ab 0 + 11984#64),
    .int .w64 20159#64 ]

private def polyChunk (p : Poly16) (k : Nat) : BitVec 128 :=
  PolyVec128 p ⟨k % 32, Nat.mod_lt _ (by decide)⟩

private def invStage0 (p : Poly16) : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.ofFn (PolyVec128 p)
private def invStage3 (p : Poly16) : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  hwStage3 (invStage0 p)
private def invStage4 (p : Poly16) : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  hwStage4 (invStage3 p)
private def invStage5 (p : Poly16) : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  hwStage5 (invStage4 p)
private def invStage6 (p : Poly16) : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  hwStage6 (invStage5 p)
private def invStage7 (p : Poly16) : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  hwStage7 (invStage6 p)
private def invStage8 (p : Poly16) : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  hwStage8Barrett (invStage7 p)

private def invStage (stage : Nat) (p : Poly16) :
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  match stage with
  | 0 => invStage0 p
  | 3 => invStage3 p
  | 4 => invStage4 p
  | 5 => invStage5 p
  | 6 => invStage6 p
  | 7 => invStage7 p
  | _ => invStage8 p

private def invV (stage : Nat) (p : Poly16) (idx : Nat) : BitVec 128 :=
  (invStage stage p).get ⟨idx % 32, Nat.mod_lt _ (by decide)⟩

/-! ### Symbolic Buffer Stepper Tactics -/
section BufSimTactics
open Lean Elab Tactic Meta

/-- Reduce a `List α` head-by-head to explicit `::`/`[]`, applying `f` to each element. -/
private meta partial def reduceListWith (f : Expr → MetaM Expr) (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let α := e.getArg! 0
    let hd ← f (e.getArg! 1)
    let tl ← reduceListWith f (e.getArg! 2)
    return mkApp3 (mkConst ``List.cons [Level.zero]) α hd tl
  else return e

private meta def cleanChunkArgs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    if sub.isAppOfArity ``Val.as128 1 then
      let inner ← whnf (sub.getArg! 0)
      if inner.isAppOfArity ``Val.v128 1 then
        return .visit (inner.getArg! 0)
    if sub.isAppOfArity ``BitVec.truncate 3 then
      if !sub.hasFVar && !(sub.getArg! 2).isAppOfArity ``BitVec.ofNat 2 then
        let wE := sub.getArg! 1
        let nE ← whnf (mkApp2 (mkConst ``BitVec.toNat) wE sub)
        if let some n := nE.rawNatLit? then
          return .done (mkApp2 (mkConst ``BitVec.ofNat) wE (mkRawNatLit n))
    if sub.isAppOfArity ``polyChunk 2 || sub.isAppOfArity ``stackChunk16 2 then
      let idxE := sub.getArg! 1
      if !idxE.hasFVar then
        let idxW ← whnf idxE
        if let some k := idxW.rawNatLit? then
          return .done (mkApp sub.appFn! (mkRawNatLit k))
    if sub.isAppOfArity ``invV 3 then
      let idxE := sub.getArg! 2
      if !idxE.hasFVar then
        let idxW ← whnf idxE
        if let some k := idxW.rawNatLit? then
          return .done (mkApp sub.appFn! (mkRawNatLit k))
    return .continue)

private meta def reduceSymVal (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.ptr 2 then
    return mkApp2 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.ptr) (← whnf (e.getArg! 0)) (← whnf (e.getArg! 1))
  else if e.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.val 1 then
    let v ← whnf (e.getArg! 0)
    if v.isAppOfArity ``Val.int 2 then
      let w ← whnf (v.getArg! 0)
      let bv := v.getArg! 1
      let bv' ← if !bv.hasFVar then do
        let wBits ← whnf (mkApp (mkConst ``W.bits) w)
        let nE ← whnf (mkApp2 (mkConst ``BitVec.toNat) wBits bv)
        if let some n := nE.rawNatLit? then
          pure (mkApp2 (mkConst ``BitVec.ofNat) wBits (mkRawNatLit n))
        else whnf bv
      else pure bv
      return mkApp (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.val) (mkApp2 (mkConst ``Val.int) w bv')
    else if v.isAppOfArity ``Val.v128 1 then
      let bv' ← cleanChunkArgs (v.getArg! 0)
      return mkApp (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.val) (mkApp (mkConst ``Val.v128) bv')
    else return mkApp (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.val) v
  else return e

private meta def reduceCacheEntry (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``Prod.mk 4 then
    let v ← cleanChunkArgs (e.getArg! 3)
    return mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (e.getArg! 0) (e.getArg! 1) (← whnf (e.getArg! 2)) v
  else return e

private meta def reduceSymBuf (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.mk 7 then
    let c16 ← reduceListWith reduceCacheEntry (e.getArg! 5)
    let c8 ← reduceListWith reduceCacheEntry (e.getArg! 6)
    return mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.mk) #[← whnf (e.getArg! 0), ← whnf (e.getArg! 1), ← whnf (e.getArg! 2),
      ← whnf (e.getArg! 3), ← whnf (e.getArg! 4), c16, c8]
  else return e

end BufSimTactics

/-! ### Kernel-fast 8-wide chunked `stepMlKemOpsCE` & `evalDecapsRaw` -/

private inductive DChunk8 (α : Type) where
  | mk (a0 a1 a2 a3 a4 a5 a6 a7 : α)

private inductive DChunkEnv (α : Type) where
  | c0 (rest : List (DChunk8 α))
  | c1 (a0 : α) (rest : List (DChunk8 α))
  | c2 (a0 a1 : α) (rest : List (DChunk8 α))
  | c3 (a0 a1 a2 : α) (rest : List (DChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (rest : List (DChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (rest : List (DChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (rest : List (DChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (rest : List (DChunk8 α))

private def dChunk8Get {α : Type} (c : DChunk8 α) (r : Nat) : α :=
  match c with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    match r with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

private def dChunk8ToList {α : Type} : DChunk8 α → List α
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => [a0, a1, a2, a3, a4, a5, a6, a7]

private def dChunkGetFrom {α : Type} (cs : List (DChunk8 α)) (k : Nat) (dflt : α) : α :=
  match cs[k / 8]? with
  | some c => dChunk8Get c (k % 8)
  | none => dflt

private def dEnvGet {α : Type} (e : DChunkEnv α) (v : Nat) (dflt : α) : α :=
  match e with
  | .c0 cs => dChunkGetFrom cs v dflt
  | .c1 a0 cs => match v with | 0 => a0 | v' + 1 => dChunkGetFrom cs v' dflt
  | .c2 a0 a1 cs => match v with | 0 => a0 | 1 => a1 | v' + 2 => dChunkGetFrom cs v' dflt
  | .c3 a0 a1 a2 cs => match v with | 0 => a0 | 1 => a1 | 2 => a2 | v' + 3 => dChunkGetFrom cs v' dflt
  | .c4 a0 a1 a2 a3 cs => match v with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | v' + 4 => dChunkGetFrom cs v' dflt
  | .c5 a0 a1 a2 a3 a4 cs => match v with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | v' + 5 => dChunkGetFrom cs v' dflt
  | .c6 a0 a1 a2 a3 a4 a5 cs => match v with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | v' + 6 => dChunkGetFrom cs v' dflt
  | .c7 a0 a1 a2 a3 a4 a5 a6 cs => match v with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | v' + 7 => dChunkGetFrom cs v' dflt

private def dEnvPush {α : Type} (e : DChunkEnv α) (x : α) : DChunkEnv α :=
  match e with
  | .c0 cs => .c1 x cs
  | .c1 a0 cs => .c2 x a0 cs
  | .c2 a0 a1 cs => .c3 x a0 a1 cs
  | .c3 a0 a1 a2 cs => .c4 x a0 a1 a2 cs
  | .c4 a0 a1 a2 a3 cs => .c5 x a0 a1 a2 a3 cs
  | .c5 a0 a1 a2 a3 a4 cs => .c6 x a0 a1 a2 a3 a4 cs
  | .c6 a0 a1 a2 a3 a4 a5 cs => .c7 x a0 a1 a2 a3 a4 a5 cs
  | .c7 a0 a1 a2 a3 a4 a5 a6 cs => .c0 (.mk x a0 a1 a2 a3 a4 a5 a6 :: cs)

private def dEnvPushOuts (e : DChunkEnv SymVal) : List Val → DChunkEnv SymVal
  | [] => e
  | [v] => dEnvPush e (.val v)
  | v :: vs => dEnvPushOuts (dEnvPush e (.val v)) vs

private def dEnvOfListAux {α : Type} : List α → DChunkEnv α → DChunkEnv α
  | [], acc => acc
  | x :: xs, acc => dEnvOfListAux xs (dEnvPush acc x)

private def dEnvOfList {α : Type} (l : List α) : DChunkEnv α :=
  dEnvOfListAux l.reverse (.c0 [])

private def dChunksToList {α : Type} : List (DChunk8 α) → List α
  | [] => []
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 :: rest => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: dChunksToList rest

private def dEnvToList {α : Type} : DChunkEnv α → List α
  | .c0 cs => dChunksToList cs
  | .c1 a0 cs => a0 :: dChunksToList cs
  | .c2 a0 a1 cs => a0 :: a1 :: dChunksToList cs
  | .c3 a0 a1 a2 cs => a0 :: a1 :: a2 :: dChunksToList cs
  | .c4 a0 a1 a2 a3 cs => a0 :: a1 :: a2 :: a3 :: dChunksToList cs
  | .c5 a0 a1 a2 a3 a4 cs => a0 :: a1 :: a2 :: a3 :: a4 :: dChunksToList cs
  | .c6 a0 a1 a2 a3 a4 a5 cs => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: dChunksToList cs
  | .c7 a0 a1 a2 a3 a4 a5 a6 cs => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: dChunksToList cs

private theorem dEnvToList_push {α : Type} (e : DChunkEnv α) (x : α) :
    dEnvToList (dEnvPush e x) = x :: dEnvToList e := by
  cases e <;> rfl

private theorem dEnvToList_pushOuts :
    ∀ (outs : List Val) (e : DChunkEnv SymVal),
      dEnvToList (dEnvPushOuts e outs) = outs.reverse.map .val ++ dEnvToList e
  | [], _ => rfl
  | [v], e => by simp [dEnvPushOuts, dEnvToList_push]
  | v :: v2 :: vs, e => by
      simp only [dEnvPushOuts, dEnvToList_pushOuts (v2 :: vs), dEnvToList_push,
        List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append]

private theorem dEnvToList_ofListAux {α : Type} :
    ∀ (l : List α) (acc : DChunkEnv α),
      dEnvToList (dEnvOfListAux l acc) = l.reverse ++ dEnvToList acc
  | [], _ => rfl
  | x :: xs, acc => by
      simp only [dEnvOfListAux, dEnvToList_ofListAux xs, dEnvToList_push,
        List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem dEnvToList_ofList {α : Type} (l : List α) : dEnvToList (dEnvOfList l) = l := by
  unfold dEnvOfList; rw [dEnvToList_ofListAux]; simp [dEnvToList, dChunksToList]

private theorem dChunkGetFrom_eq {α : Type} (dflt : α) :
    ∀ (cs : List (DChunk8 α)) (k : Nat),
      dChunkGetFrom cs k dflt = (dChunksToList cs).getD k dflt
  | [], k => by simp [dChunkGetFrom, dChunksToList]
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 :: rest, k => by
      simp only [dChunkGetFrom, dChunksToList]
      by_cases h : k < 8
      · have hDiv : k / 8 = 0 := Nat.div_eq_of_lt h
        have hMod : k % 8 = k := Nat.mod_eq_of_lt h
        rw [hDiv, hMod]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
        | _ + 8 => omega
      · have hDiv : k / 8 = (k - 8) / 8 + 1 := by omega
        have hMod : k % 8 = (k - 8) % 8 := by omega
        rw [hDiv, hMod, List.getElem?_cons_succ]
        have ih := dChunkGetFrom_eq dflt rest (k - 8)
        simp only [dChunkGetFrom] at ih
        rw [ih]
        have hGt : 8 ≤ k := by omega
        simp only [List.getD_eq_getElem?_getD]
        match k, hGt with
        | k' + 8, _ => simp [List.getElem?_cons_succ]

private theorem dEnvGet_eq {α : Type} (e : DChunkEnv α) (v : Nat) (dflt : α) :
    dEnvGet e v dflt = (dEnvToList e).getD v dflt := by
  cases e with
  | c0 cs => exact dChunkGetFrom_eq dflt cs v
  | c1 a0 cs => rcases v with _ | v' <;> first | rfl | exact dChunkGetFrom_eq dflt cs v'
  | c2 a0 a1 cs => rcases v with _ | _ | v' <;> first | rfl | exact dChunkGetFrom_eq dflt cs v'
  | c3 a0 a1 a2 cs => rcases v with _ | _ | _ | v' <;> first | rfl | exact dChunkGetFrom_eq dflt cs v'
  | c4 a0 a1 a2 a3 cs => rcases v with _ | _ | _ | _ | v' <;> first | rfl | exact dChunkGetFrom_eq dflt cs v'
  | c5 a0 a1 a2 a3 a4 cs => rcases v with _ | _ | _ | _ | _ | v' <;> first | rfl | exact dChunkGetFrom_eq dflt cs v'
  | c6 a0 a1 a2 a3 a4 a5 cs => rcases v with _ | _ | _ | _ | _ | _ | v' <;> first | rfl | exact dChunkGetFrom_eq dflt cs v'
  | c7 a0 a1 a2 a3 a4 a5 a6 cs => rcases v with _ | _ | _ | _ | _ | _ | _ | v' <;> first | rfl | exact dChunkGetFrom_eq dflt cs v'

private def dSymEnvGet (e : DChunkEnv SymVal) (v : VarId) : SymVal :=
  dEnvGet e v (.val (.int .w64 0#64))

private theorem dSymEnvGet_eq (e : DChunkEnv SymVal) (v : VarId) :
    dSymEnvGet e v = symEnvGet (dEnvToList e) v :=
  dEnvGet_eq e v (.val (.int .w64 0#64))

private def filterNeKey {α : Type} (key : Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | (k, v) :: rest => if Nat.beq k key then filterNeKey key rest else (k, v) :: filterNeKey key rest

private theorem filterNeKey_eq {α : Type} (key : Nat) :
    ∀ xs : List (Nat × α), filterNeKey key xs = xs.filter (fun p => !Nat.beq p.1 key)
  | [] => rfl
  | (k, v) :: rest => by
      simp only [filterNeKey, List.filter_cons]
      cases Nat.beq k key <;> simp [filterNeKey_eq key rest]

private def symBufStoreCE (sb : SymBuf) (w : MemW) (off : Nat) (sval : SymVal) : Option SymBuf :=
  if MlKemV5BufSim.isDfracFull sb.dq && Nat.ble (off + w.bytes) sb.len then
    match w, sval with
    | .w128, .val (.v128 v) =>
        if Nat.beq (off % 16) 0 then
          let c8 := match sb.cache8 with | [] => [] | _ => sb.cache8.filter (fun p => MlKemV5BufSim.disjointRange p.1 8 off 16)
          some (SymBuf.mk sb.base sb.len sb.dq none sb.chunk16 ((off, v) :: filterNeKey off sb.cache16) c8)
        else
          some (SymBuf.mk sb.base sb.len sb.dq none none
            (sb.cache16.filter (fun p => MlKemV5BufSim.disjointRange p.1 16 off 16))
            (sb.cache8.filter (fun p => MlKemV5BufSim.disjointRange p.1 8 off 16)))
    | .w64, .val (.int .w64 v) =>
        if Nat.beq (off % 8) 0 then
          some (SymBuf.mk sb.base sb.len sb.dq none none
            (sb.cache16.filter (fun p => MlKemV5BufSim.disjointRange p.1 16 off 8))
            ((off, v) :: filterNeKey off sb.cache8))
        else
          some (SymBuf.mk sb.base sb.len sb.dq none none
            (sb.cache16.filter (fun p => MlKemV5BufSim.disjointRange p.1 16 off 8))
            (sb.cache8.filter (fun p => MlKemV5BufSim.disjointRange p.1 8 off 8)))
    | _, _ =>
        some (SymBuf.mk sb.base sb.len sb.dq none none
          (sb.cache16.filter (fun p => MlKemV5BufSim.disjointRange p.1 16 off w.bytes))
          (sb.cache8.filter (fun p => MlKemV5BufSim.disjointRange p.1 8 off w.bytes)))
  else none

private theorem symBufStoreCE_eq (sb : SymBuf) (w : MemW) (off : Nat) (sval : SymVal) :
    symBufStoreCE sb w off sval = MlKemV5BufSim.symBufStore sb w off sval := by
  rcases sb with ⟨base, len, dq, cb, ch, c16, c8⟩
  unfold symBufStoreCE MlKemV5BufSim.symBufStore
  cases MlKemV5BufSim.isDfracFull dq && Nat.ble (off + w.bytes) len with
  | false => rfl
  | true =>
      simp only [↓reduceIte, filterNeKey_eq]
      cases w with
      | w128 =>
          cases sval with
          | val v =>
              cases v with
              | v128 _ => by_cases h16 : Nat.beq (off % 16) 0 = true <;> cases c8 <;> simp [h16, MemW.bytes]
              | _ => rfl
          | _ => rfl
      | w64 =>
          cases sval with
          | val v =>
              cases v with
              | int iw _ => cases iw <;> rfl
              | _ => rfl
          | _ => rfl
      | w8 | w16 | w32 => rfl

private def evalDecapsRaw (id : RawId) (ins : List Val) : Option (List Val) :=
  if Nat.ble 0x0830 id then
    if Nat.ble 0x1440 id then
      match id with
      | 0x1441 => match ins with | [.int .w64 xn] => some [.v128 (dup4x32 (xn.truncate 32))] | _ => none
      | 0x1463 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (Ntt768SimdBase.simdIns16 vd 1 (xn.truncate 16))] | _ => none
      | 0x14a3 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (Ntt768SimdBase.simdIns16 vd 2 (xn.truncate 16))] | _ => none
      | 0x14e3 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (Ntt768SimdBase.simdIns16 vd 3 (xn.truncate 16))] | _ => none
      | 0x62a0 => match ins with | [.v128 vn] => some [.v128 (simdSshr8h vn 11)] | _ => none
      | 0x63e0 => match ins with | [.v128 vn] => some [.v128 (simdSshr8h vn 1)] | _ => none
      | 0x648a => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 4)] | _ => none
      | 0x654a => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 10)] | _ => none
      | 0x754a => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdSli4s vd vn 10)] | _ => none
      | 0x7680 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 12)] | _ => none
      | 0x76c0 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 10)] | _ => none
      | 0x7780 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 4)] | _ => none
      | 0x7a8a => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdSli2d vd vn 20)] | _ => none
      | _ => MlKemV5BufSim.evalMlKemRaw id ins
    else
      match id with
      | 0x0832 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTrn1_4s vn vm)] | _ => none
      | 0x0836 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTrn2_4s vn vm)] | _ => none
      | 0x0858 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdExt16b vn vm 8)] | _ => none
      | 0x0918 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdSmlal4s false vd vn vm)] | _ => none
      | 0x091c => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSmull4s false vn vm)] | _ => none
      | 0x0998 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdSmlal4s true vd vn vm)] | _ => none
      | 0x099c => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSmull4s true vn vm)] | _ => none
      | 0x1421 => match ins with | [.int .w64 xn] => some [.v128 (dup8x16 (xn.truncate 16))] | _ => none
      | _ => MlKemV5BufSim.evalMlKemRaw id ins
  else
    match id with
    | 0x0330 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdAdd8h vn vm)] | _ => none
    | 0x0332 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdMla8h vd vn vm)] | _ => none
    | 0x0333 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdMul8h vn vm)] | _ => none
    | 0x0336 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSqdmulh8h vn vm)] | _ => none
    | 0x0350 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdAdd4s vn vm)] | _ => none
    | 0x0356 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSqdmulh4s vn vm)] | _ => none
    | 0x03b0 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSub8h vn vm)] | _ => none
    | 0x052a => match ins with | [.v128 vn] => some [.v128 (simdCmltZero8h vn)] | _ => none
    | 0x082a => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTrn1_8h vn vm)] | _ => none
    | 0x082e => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTrn2_8h vn vm)] | _ => none
    | _ => MlKemV5BufSim.evalMlKemRaw id ins

private theorem evalDecapsRaw_eq (id : RawId) (ins : List Val) :
    evalDecapsRaw id ins = MlKemV5BufSim.evalMlKemRaw id ins := by
  unfold evalDecapsRaw
  split
  · split <;> split <;> rfl
  · split <;> rfl

private def extractValsCE (e : DChunkEnv SymVal) : List VarId → Option (List Val)
  | [] => some []
  | v :: vs =>
      match dSymEnvGet e v with
      | .val x => match extractValsCE e vs with | some xs => some (x :: xs) | none => none
      | _ => none

private theorem extractValsCE_eq (e : DChunkEnv SymVal) :
    ∀ vs : List VarId, extractValsCE e vs = MlKemV5BufSim.extractVals (vs.map (symEnvGet (dEnvToList e)))
  | [] => rfl
  | v :: vs => by
      simp only [extractValsCE, List.map_cons, dSymEnvGet_eq, extractValsCE_eq e vs]
      cases symEnvGet (dEnvToList e) v with
      | val x =>
          simp only [MlKemV5BufSim.extractVals]
          cases MlKemV5BufSim.extractVals (vs.map (symEnvGet (dEnvToList e))) <;> rfl
      | _ => rfl

private def dStrictList {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => dStrictList xs fun xs' => k (x :: xs')

private theorem dStrictList_eq {α β : Type} (l : List α) (k : List α → β) :
    dStrictList l k = k l := by
  induction l generalizing k with | nil => rfl | cons x xs ih => exact ih (fun xs' => k (x :: xs'))

private def dStrictEnvTop {β : Type} (e : DChunkEnv SymVal) (k : DChunkEnv SymVal → β) : β :=
  match e with
  | .c0 cs => k (.c0 cs)
  | .c1 a0 cs => k (.c1 a0 cs)
  | .c2 a0 a1 cs => k (.c2 a0 a1 cs)
  | .c3 a0 a1 a2 cs => k (.c3 a0 a1 a2 cs)
  | .c4 a0 a1 a2 a3 cs => k (.c4 a0 a1 a2 a3 cs)
  | .c5 a0 a1 a2 a3 a4 cs => k (.c5 a0 a1 a2 a3 a4 cs)
  | .c6 a0 a1 a2 a3 a4 a5 cs => k (.c6 a0 a1 a2 a3 a4 a5 cs)
  | .c7 a0 a1 a2 a3 a4 a5 a6 cs => k (.c7 a0 a1 a2 a3 a4 a5 a6 cs)

private theorem dStrictEnvTop_eq {β : Type} (e : DChunkEnv SymVal) (k : DChunkEnv SymVal → β) :
    dStrictEnvTop e k = k e := by
  cases e <;> rfl

private def dStrictSymBuf {β : Type} (sb : SymBuf) (k : SymBuf → β) : β :=
  match sb with
  | ⟨base, len, dq, cb, ch, c16, c8⟩ =>
      dStrictList c16 fun c16' => dStrictList c8 fun c8' =>
        k ⟨base, len, dq, cb, ch, c16', c8'⟩

private def dStrictSymBufs {β : Type} : List SymBuf → (List SymBuf → β) → β
  | [], k => k []
  | sb :: rest, k => dStrictSymBuf sb fun sb' => dStrictSymBufs rest fun rest' => k (sb' :: rest')

private theorem dStrictSymBuf_eq {β : Type} (sb : SymBuf) (k : SymBuf → β) :
    dStrictSymBuf sb k = k sb := by
  cases sb; simp [dStrictSymBuf, dStrictList_eq]

private theorem dStrictSymBufs_eq {β : Type} (sbufs : List SymBuf) (k : List SymBuf → β) :
    dStrictSymBufs sbufs k = k sbufs := by
  induction sbufs generalizing k with
  | nil => rfl
  | cons _ _ ih => dsimp only [dStrictSymBufs]; rw [dStrictSymBuf_eq, ih]

private def stepMlKemOpCE (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (e : DChunkEnv SymVal) (sbufs : List SymBuf) :
    Option (DChunkEnv SymVal × List SymBuf) :=
  match op with
  | .pure p argVars =>
      match MlKemV5BufSim.stepMlKemPure symMap allocaMap p (argVars.map (dSymEnvGet e)) with
      | some sv => some (dEnvPush e sv, sbufs)
      | none => none
  | .assert condVar =>
      match dSymEnvGet e condVar with
      | .val (.bool true) => some (e, sbufs)
      | _ => none
  | .isaRaw id argVars =>
      match extractValsCE e argVars with
      | some vals =>
          match evalDecapsRaw id vals with
          | some outs => some (dEnvPushOuts e outs, sbufs)
          | none => none
      | none => none
  | .load w addrVar =>
      match dSymEnvGet e addrVar with
      | .ptr i off =>
          match sbufs[i]? with
          | some sb =>
              match MlKemV5BufSim.symBufLoad sb w off with
              | some v => some (dEnvPush e (.val v), sbufs)
              | none => none
          | none => none
      | _ => none
  | .store w addrVar valVar =>
      match dSymEnvGet e addrVar with
      | .ptr i off =>
          match sbufs[i]? with
          | some sb =>
              match symBufStoreCE sb w off (dSymEnvGet e valVar) with
              | some sb' => some (e, sbufs.set i sb')
              | none => none
          | none => none
      | _ => none
  | _ => none

private def stepMlKemOpsCE (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (e : DChunkEnv SymVal) (sbufs : List SymBuf) :
    Option (DChunkEnv SymVal × List SymBuf) :=
  match ops with
  | [] => some (e, sbufs)
  | op :: rest =>
      match stepMlKemOpCE symMap allocaMap op e sbufs with
      | none => none
      | some (e', sbufs') =>
          match op with
          | .store _ _ _ => dStrictSymBufs sbufs' fun sbufs'' => stepMlKemOpsCE symMap allocaMap rest e' sbufs''
          | _ => dStrictEnvTop e' fun e'' => stepMlKemOpsCE symMap allocaMap rest e'' sbufs'
termination_by structural ops

private theorem stepMlKemOpCE_eq (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (e : DChunkEnv SymVal) (sbufs : List SymBuf) :
    match stepMlKemOpCE symMap allocaMap op e sbufs,
          MlKemV5BufSim.stepMlKemOp symMap allocaMap op (dEnvToList e) sbufs with
    | none, none => True
    | some (e1, b1), some (l2, b2) => dEnvToList e1 = l2 ∧ b1 = b2
    | _, _ => False := by
  have hMap : ∀ vs : List VarId, vs.map (dSymEnvGet e) = vs.map (symEnvGet (dEnvToList e)) :=
    fun vs => List.map_congr_left fun v _ => dSymEnvGet_eq e v
  cases op with
  | pure p argVars =>
      simp only [stepMlKemOpCE, MlKemV5BufSim.stepMlKemOp, hMap]
      cases MlKemV5BufSim.stepMlKemPure symMap allocaMap p (argVars.map (symEnvGet (dEnvToList e))) with
      | none => trivial
      | some sv => exact ⟨dEnvToList_push e sv, rfl⟩
  | assert condVar =>
      simp only [stepMlKemOpCE, MlKemV5BufSim.stepMlKemOp, dSymEnvGet_eq]
      cases symEnvGet (dEnvToList e) condVar with
      | val v =>
          cases v with
          | bool b => cases b with | true => exact ⟨rfl, rfl⟩ | false => trivial
          | int _ _ | v128 _ => trivial
      | _ => trivial
  | isaRaw id argVars =>
      simp only [stepMlKemOpCE, MlKemV5BufSim.stepMlKemOp, extractValsCE_eq, evalDecapsRaw_eq]
      cases MlKemV5BufSim.extractVals (argVars.map (symEnvGet (dEnvToList e))) with
      | none => trivial
      | some vals =>
          simp only [Option.bind_some]
          cases MlKemV5BufSim.evalMlKemRaw id vals with
          | none => trivial
          | some outs => exact ⟨dEnvToList_pushOuts outs e, rfl⟩
  | load w addrVar =>
      simp only [stepMlKemOpCE, MlKemV5BufSim.stepMlKemOp, dSymEnvGet_eq]
      cases symEnvGet (dEnvToList e) addrVar with
      | ptr i off =>
          cases hS : sbufs[i]? with
          | none => simp only [hS]; trivial
          | some sb =>
              simp only [hS, Option.bind_some]
              cases hL : MlKemV5BufSim.symBufLoad sb w off with
              | none => trivial
              | some v => exact ⟨dEnvToList_push e (.val v), rfl⟩
      | _ => trivial
  | store w addrVar valVar =>
      simp only [stepMlKemOpCE, MlKemV5BufSim.stepMlKemOp, dSymEnvGet_eq]
      cases symEnvGet (dEnvToList e) addrVar with
      | ptr i off =>
          cases hS : sbufs[i]? with
          | none => simp only [hS]; trivial
          | some sb =>
              simp only [hS, Option.bind_some, symBufStoreCE_eq]
              cases hSt : MlKemV5BufSim.symBufStore sb w off (symEnvGet (dEnvToList e) valVar) with
              | none => trivial
              | some sb' => exact ⟨rfl, rfl⟩
      | _ => trivial
  | _ => trivial

private theorem stepMlKemOpsCE_eq (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    ∀ (ops : List Op) (e : DChunkEnv SymVal) (sbufs : List SymBuf),
      match stepMlKemOpsCE symMap allocaMap ops e sbufs,
            MlKemV5BufSim.stepMlKemOps symMap allocaMap ops (dEnvToList e) sbufs with
      | none, none => True
      | some (e1, b1), some (l2, b2) => dEnvToList e1 = l2 ∧ b1 = b2
      | _, _ => False
  | [], _, _ => ⟨rfl, rfl⟩
  | op :: rest, e, sbufs => by
      simp only [stepMlKemOpsCE, MlKemV5BufSim.stepMlKemOps]
      have h1 := stepMlKemOpCE_eq symMap allocaMap op e sbufs
      cases hA : stepMlKemOpCE symMap allocaMap op e sbufs with
      | none =>
          cases hB : MlKemV5BufSim.stepMlKemOp symMap allocaMap op (dEnvToList e) sbufs with
          | none => trivial
          | some _ => simp only [hA, hB] at h1
      | some p1 =>
          cases hB : MlKemV5BufSim.stepMlKemOp symMap allocaMap op (dEnvToList e) sbufs with
          | none => simp only [hA, hB] at h1
          | some p2 =>
              simp only [hA, hB] at h1
              rcases p1 with ⟨e1, b1⟩; rcases p2 with ⟨l2, b2⟩
              rcases h1 with ⟨rfl, rfl⟩
              cases op <;> simp only [dStrictSymBufs_eq, dStrictEnvTop_eq, Option.bind_some] <;>
                exact stepMlKemOpsCE_eq symMap allocaMap rest e1 b1

private def stepMlKemOpsCEList (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) : Option (List SymVal × List SymBuf) :=
  match stepMlKemOpsCE symMap allocaMap ops (dEnvOfList senv) sbufs with
  | some (e', b') => some (dEnvToList e', b')
  | none => none

private theorem stepMlKemOpsCEList_eq (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOpsCEList symMap allocaMap ops senv sbufs =
      stepMlKemOpsFast symMap allocaMap ops senv sbufs := by
  rw [MlKemV5BufSim.stepMlKemOpsFast_eq]
  unfold stepMlKemOpsCEList
  have h := stepMlKemOpsCE_eq symMap allocaMap ops (dEnvOfList senv) sbufs
  rw [dEnvToList_ofList] at h
  cases hA : stepMlKemOpsCE symMap allocaMap ops (dEnvOfList senv) sbufs with
  | none =>
      cases hB : MlKemV5BufSim.stepMlKemOps symMap allocaMap ops senv sbufs with
      | none => rfl
      | some _ => simp only [hA, hB] at h
  | some p1 =>
      cases hB : MlKemV5BufSim.stepMlKemOps symMap allocaMap ops senv sbufs with
      | none => simp only [hA, hB] at h
      | some p2 =>
          simp only [hA, hB] at h
          rcases p1 with ⟨e1, b1⟩; rcases p2 with ⟨l2, b2⟩
          rcases h with ⟨rfl, rfl⟩; rfl

/-- Evaluate `stepMlKemOpsFast ...` by WHNF (via kernel-fast `stepMlKemOpsCEList`) and bind
    `senvName`, `sbufsName`, and `hName : lhs = some (senvName, sbufsName)`. -/
local elab "eval_step_fast " hName:ident senvName:ident sbufsName:ident " : " e:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let listSymVal := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``SymVal)
    let listSymBuf := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``SymBuf)
    let pairTy := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) listSymVal listSymBuf
    let optTy := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) pairTy
    let lhs ← Lean.Elab.Tactic.elabTerm e (some optTy)
    let lhsClean := lhs.consumeMData
    let (evalTarget, hBridge?) :=
      if lhsClean.isAppOfArity ``stepMlKemOpsFast 5 then
        let args := lhsClean.getAppArgs
        let ceLhs := Lean.mkAppN (Lean.mkConst ``stepMlKemOpsCEList) args
        let hBridge := Lean.mkAppN (Lean.mkConst ``stepMlKemOpsCEList_eq) args
        (ceLhs, some (ceLhs, hBridge))
      else (lhs, none)
    let opt ← Lean.Meta.whnf evalTarget
    unless opt.isAppOfArity ``Option.some 2 do
      throwError "eval_step_fast: reduced to {opt}, expected Option.some"
    let pr ← Lean.Meta.whnf (opt.getArg! 1)
    unless pr.isAppOfArity ``Prod.mk 4 do
      throwError "eval_step_fast: inner pair is {pr}"
    let senv' ← reduceListWith reduceSymVal (pr.getArg! 2)
    let sbufs' ← reduceListWith reduceSymBuf (pr.getArg! 3)
    let mvarId ← Lean.Elab.Tactic.getMainGoal
    let mvarId ← mvarId.define senvName.getId listSymVal senv'
    let (eFvar, mvarId) ← mvarId.intro1P
    let mvarId ← mvarId.define sbufsName.getId listSymBuf sbufs'
    let (bFvar, mvarId) ← mvarId.intro1P
    let rhs := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) pairTy
      (Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero])
        listSymVal listSymBuf (Lean.mkFVar eFvar) (Lean.mkFVar bFvar))
    let eqTy ← Lean.Meta.mkEq lhs rhs
    let pf ← match hBridge? with
      | some (ceLhs, hBridge) =>
          let hSymm ← Lean.Meta.mkEqSymm hBridge
          let hRefl ← Lean.Meta.mkEqRefl rhs
          pure (Lean.mkApp6 (Lean.mkConst ``Eq.trans [Lean.Level.one]) optTy lhs ceLhs rhs hSymm hRefl)
      | none => Lean.Meta.mkEqRefl lhs
    let mvarId ← mvarId.assert hName.getId eqTy pf
    let (_, mvarId) ← mvarId.intro1P
    Lean.Elab.Tactic.replaceMainGoal [mvarId]

private theorem interpBufMem_one (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init a dq bs] = ptsTo a dq bs := by
  apply AtomSep.Entails.antisymm
  · change ptsTo a dq bs ∗ emp ⊢ ptsTo a dq bs; sep_perm
  · change ptsTo a dq bs ⊢ ptsTo a dq bs ∗ emp; sep_perm

private theorem interpBufMem_two (a1 : BitVec 64) (dq1 : Dfrac) (bs1 : List (BitVec 8))
    (a2 : BitVec 64) (dq2 : Dfrac) (bs2 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init a1 dq1 bs1, .init a2 dq2 bs2] =
      ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2 := by
  apply AtomSep.Entails.antisymm
  · change ptsTo a1 dq1 bs1 ∗ (ptsTo a2 dq2 bs2 ∗ emp) ⊢ ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2; sep_perm
  · change ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2 ⊢ ptsTo a1 dq1 bs1 ∗ (ptsTo a2 dq2 bs2 ∗ emp); sep_perm

set_option maxHeartbeats 400000 in
private theorem decaps768_b273_to_b275
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {stack e2Bytes : List (BitVec 8)}
    {zetasPtr x29Val : BitVec 64} {regs : RegEnv}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hSym11 : envCtx.symAddr 11 = zetasPtr + 134#64)
    (hMemset : ∀ dstBs, envCtx.calls 1 1 (decaps768MemsetFullV4Spec 1 dstBs))
    (hStackLen : stack.length = 25792)
    (hE2Len : e2Bytes.length = 512)
    (hStackE2 : (stack.drop 11984).take 512 = e2Bytes)
    (hStack160 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 25792 →
      (stack1.drop 1424).take 480 = e2Bytes.take 480 →
      (stack1.drop 1920).take 16 = (e2Bytes.drop 480).take 16 →
      (stack1.drop 1952).take 16 = (e2Bytes.drop 496).take 16 →
      (stack1.drop 22528).take 1536 = List.replicate 1536 0#8 →
      (∀ idx, idx < 25792 →
        ¬ ((1424 ≤ idx ∧ idx < 1904) ∨ (1920 ≤ idx ∧ idx < 1936) ∨
           (1952 ≤ idx ∧ idx < 1968) ∨ (22528 ≤ idx ∧ idx < 24064)) →
        stack1[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
          275 (b275Args ab zetasPtr x29Val 0) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        273 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  have hBlk273 : mlkemV5Decaps768_l1.blocks[273]? = some (mlkemV5Decaps768_l1.blocks[273]'(by decide +kernel)) := rfl
  let sb0 : SymBuf := { base := ab 0, len := 25792, dq := .full, constBytes := none, chunk16 := some (stackChunk16 stack) }
  have hMatch0 : sb0.Matches (.init (ab 0) .full stack) :=
    ⟨stack, rfl, hStackLen, by dsimp [sb0]; omega,
     fun _ h => by simp [sb0] at h, fun _ _ h => by simp [sb0, lookupNat] at h,
     fun _ _ h => by simp [sb0, lookupNat] at h,
     fun f k h _ hLt => by simp [sb0] at h hLt; subst h; exact stackChunk16_encode stack k (by omega)⟩
  let sargs273 : List SymVal := [.val (.int .w64 zetasPtr), .val (.int .w64 x29Val)]
  eval_step_fast hStep273 senv1 sbufs1 : stepMlKemOpsFast emptySymMap allocaMap0
    (mlkemV5Decaps768_l1.blocks[273]'(by decide +kernel)).ops sargs273.reverse [sb0]
  have hReach273 : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => SymBufsMatch sbufs1 m' ∧
        out = .jump 274 (([91, 93, 89, 83, 101, 100, 0, 81].map (symEnvGet senv1)).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb0]))) regs)
      273 (sargs273.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb0]))) regs [.init (ab 0) .full stack] arm64BufRawSem := by
    refine bufReaches_br_of_stepMlKemOpsFast (bases := symBases [sb0])
      (symMap := emptySymMap) (allocaMap := allocaMap0)
      hBlk273 rfl (symBases_agree [sb0]) (fun _ _ h => nomatch h)
      (fun slot sv h => by cases slot with | zero => cases h; rfl | succ _ => nomatch h)
      hStep273 (symBufsMatch_cons hMatch0 symBufsMatch_nil) ?_
    intro m' hM'
    exact BufReaches.done _ _ _ _ ⟨hM', rfl⟩
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F)
    (by rw [interpBufMem_one]; exact AtomSep.Entails.refl _) ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768
    (bufReaches_keptAllocaPlan hReach273) ?_ (fun _ _ _ h => by cases h.2)
  rintro nb nvs nrs m1 ⟨hM1, hOut⟩
  cases hOut
  -- Step b274: 14 ops -> memset -> 43 ops -> b275
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  let sargs274 : List SymVal :=
    [ .ptr 0 22528, .val (.int .w64 0#64), .val (.int .w64 1536#64), .val (.int .w64 1536#64),
      .val (.int .w64 zetasPtr), .val (.int .w64 x29Val), .val (.v128 (stackChunk16 stack 777)),
      .ptr 0 22528 ]
  have hArgs274 : ([91, 93, 89, 83, 101, 100, 0, 81].map (symEnvGet senv1)).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb0])) =
      sargs274.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb0])) := rfl
  have hStepBlk274 : evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 decaps768Plan)
      envCtx.symAddr ab cfg.tlsBase 274 (sargs274.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb0]))) regs =
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase
        (((mlkemV5Decaps768_l1.blocks[274]'(by decide +kernel)).ops.take 14).map .orig ++
          (.orig (.call 1 1 [17, 16, 15]) ::
            ((mlkemV5Decaps768_l1.blocks[274]'(by decide +kernel)).ops.drop 15).map .orig))
        (sargs274.reverse.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb0]))) regs
        (fun e' r' => .ret (.jump 275 (envGetList e' [20, 28, 58, 57, 4, 0, 26, 56, 21, 24, 54, 9, 2, 30, 6, 33, 8, 22, 18, 16, 14, 12, 10]) r')) := by
    rw [List.map_reverse]; rfl
  rw [hArgs274, hStepBlk274]
  eval_step_fast hStep274a senv2 sbufs2 : stepMlKemOpsFast emptySymMap allocaMap0
    ((mlkemV5Decaps768_l1.blocks[274]'(by decide +kernel)).ops.take 14) sargs274.reverse sbufs1
  have hBases1 : ∀ i sb, sbufs1[i]? = some sb → sb.base = symBases [sb0] i :=
    stepMlKemOpsFast_preserves_bases hStep273 (symBases_agree [sb0])
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sb0])
    (symMap := emptySymMap) (allocaMap := allocaMap0)
    hBases1 (fun _ _ h => nomatch h)
    (fun slot sv h => by cases slot with | zero => cases h; rfl | succ _ => nomatch h)
    hStep274a hM1 ?_
  intro m2 hM2
  rcases symBufsMatch_cons_elim hM2 with ⟨c2, rest2, rfl, hMc2, hRest2⟩
  rcases symBufsMatch_nil_elim hRest2 with rfl
  rcases hMc2 with ⟨stackPre, rfl, hPreLen, _, _, hPreC16, _, hPreCh⟩
  change stackPre.length = 25792 at hPreLen
  -- Execute memset(ab 0 + 22528, 0, 1536)
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full stackPre ∗ F)
    (by rw [interpBufMem_one]; exact AtomSep.Entails.refl _) ?_
  refine exec_memset_in_stack (off := 22528) (n := 1536) (c := 0#64)
    hAb hPreLen (by omega) hMemset rfl rfl rfl ?_
  set stack1 := updateSlice stackPre 22528 (List.replicate 1536 0#8)
  have hStack1Len : stack1.length = 25792 :=
    (updateSlice_length (bs := stackPre) (off := 22528) (patch := List.replicate 1536 0#8)
      (by rw [List.length_replicate]; omega)).trans hPreLen
  have hPrePres : ∀ idx, idx < 25792 →
      ¬ ((1424 ≤ idx ∧ idx < 1904) ∨ (1920 ≤ idx ∧ idx < 1936) ∨ (1952 ≤ idx ∧ idx < 1968)) →
      stackPre[idx]? = stack[idx]? := by
    intro idx hIdx hNot
    have hM2' : (sbufs2[0]'(Nat.zero_lt_succ 0)).Matches (.init (ab 0) .full stackPre) :=
      ⟨stackPre, rfl, hPreLen, (by dsimp only [sbufs2, List.getElem_cons_zero]; decide),
       fun _ h => (by dsimp only [sbufs2, List.getElem_cons_zero] at h; cases h),
       hPreC16,
       fun _ _ h => (by dsimp only [sbufs2, List.getElem_cons_zero, lookupNat] at h; cases h),
       hPreCh⟩
    refine stack_preserved_of_matches_chunk16 hStackLen rfl rfl rfl hM2' hIdx ?_
    refine lookupNat_none_of_forall_ne ?_
    intro p hp
    have hIn : ((sbufs2[0]'(Nat.zero_lt_succ 0)).cache16.map Prod.fst).all (fun k =>
        decide ((1424 ≤ k ∧ k < 1904) ∨ k = 1920 ∨ k = 1952)) = true := by
      dsimp only [sbufs2, List.getElem_cons_zero, List.map]; decide
    have hMem : p.1 ∈ (sbufs2[0]'(Nat.zero_lt_succ 0)).cache16.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    have hQ := of_decide_eq_true (List.all_eq_true.mp hIn p.1 hMem)
    omega
  have hStack1Pres : ∀ idx, idx < 25792 →
      ¬ ((1424 ≤ idx ∧ idx < 1904) ∨ (1920 ≤ idx ∧ idx < 1936) ∨
         (1952 ≤ idx ∧ idx < 1968) ∨ (22528 ≤ idx ∧ idx < 24064)) →
      stack1[idx]? = stack[idx]? := by
    intro idx hIdx hNot
    rw [updateSlice_getElem?_of_outside (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)]
    exact hPrePres idx hIdx (by omega)
  have hStack1_160 : (stack1.drop 160).take 16 = Val.encodeLE .w128 (.v128 cst3f0Vec) := by
    have hEq : (stack1.drop 160).take 16 = (stack.drop 160).take 16 :=
      slice_eq_of_pointwise fun i hi => hStack1Pres (160 + i) (by omega) (by omega)
    rw [hEq, hStack160]
    exact (Val.encodeLE_decodeLE .w128 (bs := libcrux_ml_kem_cst16_off3f0Atom.bytes) rfl).symm
  -- Step remaining 43 ops of b274 (loads ab 0 + 160 -> cst3f0Vec, symAddr 11 -> zetasPtr + 134)
  let sbPost : SymBuf := { base := ab 0, len := 25792, dq := .full, constBytes := some stack1, cache16 := [(160, cst3f0Vec)] }
  have hMatchPost : sbPost.Matches (.init (ab 0) .full stack1) := by
    refine ⟨stack1, rfl, hStack1Len, by dsimp [sbPost]; omega, ?_, ?_, ?_, ?_⟩
    · intro cb h; dsimp [sbPost] at h; cases h; rfl
    · intro off v hLk
      simp only [sbPost, lookupNat] at hLk
      split at hLk
      · next hEq => cases hLk; have := Nat.eq_of_beq_eq_true hEq; subst this; exact ⟨by decide, by dsimp [sbPost]; omega, hStack1_160⟩
      · cases hLk
    · intro _ _ h; simp [sbPost, lookupNat] at h
    · intro _ _ h; simp [sbPost] at h
  let symMap11 : SymId → Option SymVal := fun s => if s == 11 then some (.val (.int .w64 (zetasPtr + 134#64))) else none
  let senv2Post : List SymVal := .ptr 0 22528 :: senv2
  eval_step_fast hStep274b senv3 sbufs3 : stepMlKemOpsFast symMap11 allocaMap0
    ((mlkemV5Decaps768_l1.blocks[274]'(by decide +kernel)).ops.drop 15) senv2Post [sbPost]
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack1] ∗ F)
    (by rw [interpBufMem_one]; exact AtomSep.Entails.refl _) ?_
  have hRestApp : ((mlkemV5Decaps768_l1.blocks[274]'(by decide +kernel)).ops.drop 15).map PromotedOp.orig =
      ((mlkemV5Decaps768_l1.blocks[274]'(by decide +kernel)).ops.drop 15).map PromotedOp.orig ++ [] := by simp
  rw [hRestApp]
  have hEnvPost : (.int .w64 (ab 0 + BitVec.ofNat 64 22528) :: senv2.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb0]))) =
      senv2Post.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sbPost])) := rfl
  rw [hEnvPost]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbPost])
    (symMap := symMap11) (allocaMap := allocaMap0)
    (symBases_agree [sbPost])
    (fun s sv h => by
      dsimp only [symMap11] at h
      split at h
      · next hEq => cases h; simp at hEq; subst hEq; simpa [LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval] using hSym11.symm
      · cases h)
    (fun slot sv h => by cases slot with | zero => cases h; rfl | succ _ => nomatch h)
    hStep274b (symBufsMatch_cons hMatchPost symBufsMatch_nil) ?_
  intro m3 hM3
  rcases symBufsMatch_cons_elim hM3 with ⟨c3, rest3, rfl, hMc3, hRest3⟩
  rcases symBufsMatch_nil_elim hRest3 with rfl
  rcases hMc3 with ⟨stack3, rfl, _, _, hConst3, _, _, _⟩
  have hEq3 : stack3 = stack1 := hConst3 stack1 rfl
  subst hEq3
  dsimp only [evalPromotedOps, arm64WpFuncM_ret]
  have hArgs275 : envGetList (senv3.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sbPost])))
      [20, 28, 58, 57, 4, 0, 26, 56, 21, 24, 54, 9, 2, 30, 6, 33, 8, 22, 18, 16, 14, 12, 10] =
      b275Args ab zetasPtr x29Val 0 := by
    dsimp only [b275Args, senv3, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sbPost]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  rw [hArgs275]
  -- Prove e2 slices and memset slice on stack1
  have hE2Chunk : ∀ j < 32, Val.encodeLE .w128 (.v128 (stackChunk16 stack (749 + j))) =
      (e2Bytes.drop (16 * j)).take 16 := by
    intro j hj
    rw [← stackChunk16_encode stack (749 + j) (by omega), ← hStackE2,
        List.drop_take, List.drop_drop, List.take_take,
        show 11984 + 16 * j = 16 * (749 + j) by omega, Nat.min_eq_left (by omega)]
  have hStack1PreSlice : ∀ off, off + 16 ≤ 22528 →
      (stack1.drop off).take 16 = (stackPre.drop off).take 16 := fun off hOff =>
    slice_eq_of_pointwise fun i hi => updateSlice_getElem?_of_outside (by rw [List.length_replicate]; omega) (Or.inl (by omega))
  have hE2_480 : (stack1.drop 1424).take 480 = e2Bytes.take 480 := by
    have hCov : (List.range 30).map (fun j => some (stackChunk16 stack (749 + j))) =
        (List.range 30).map (fun j => lookupNat (sbufs2[0]'(by simp [sbufs2])).cache16 (1424 + 16 * j)) := rfl
    have h1 := slice16_eq_of_chunks (bs₁ := stack1) (bs₂ := e2Bytes) (off₁ := 1424) (off₂ := 0) (n := 30)
      fun j hj => by
        rw [hStack1PreSlice (1424 + 16 * j) (by omega), show 0 + 16 * j = 16 * j by omega, ← hE2Chunk j (by omega)]
        have hAt := congrArg (fun l => l[j]?) hCov.symm
        simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hAt
        exact (hPreC16 _ _ hAt).2.2
    simpa only [List.drop_zero] using h1
  have hE2_1920 : (stack1.drop 1920).take 16 = (e2Bytes.drop 480).take 16 := by
    rw [hStack1PreSlice 1920 (by omega), ← hE2Chunk 30 (by omega)]
    exact (hPreC16 1920 (stackChunk16 stack 779) rfl).2.2
  have hE2_1952 : (stack1.drop 1952).take 16 = (e2Bytes.drop 496).take 16 := by
    rw [hStack1PreSlice 1952 (by omega), ← hE2Chunk 31 (by omega)]
    exact (hPreC16 1952 (stackChunk16 stack 780) rfl).2.2
  have hZero : (stack1.drop 22528).take 1536 = List.replicate 1536 0#8 :=
    updateSlice_slice_eq List.length_replicate (by omega)
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full stack1 ∗ F)
    (by rw [interpBufMem_one]; exact AtomSep.Entails.refl _) ?_
  exact hCont stack1 hStack1Len hE2_480 hE2_1920 hE2_1952 hZero hStack1Pres

/-! ## Section 4: Part A.2 — Universal `BufReaches` Stepper & Dot Product (`b276..b283 -> b284`) -/

private theorem leBytes128_eq_encodeLE (v : BitVec 128) :
    leBytes128 v = Val.encodeLE .w128 (.v128 v) := rfl

private theorem poly_matches_chunk16 {base : BitVec 64} {dq : Dfrac} {p : Poly16}
    (hp : p.size = 256) :
    LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches
      { base := base, len := 512, dq := dq, constBytes := some (poly16ToBytes p),
        chunk16 := some (polyChunk p) }
      (.init base dq (poly16ToBytes p)) := by
  have hLen : (poly16ToBytes p).length = 512 := by
    rw [poly16ToBytes_eq_vec32 p hp]; exact vec32ToBytes_length _
  have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16 (base := base) (dq := dq) (bs := poly16ToBytes p)
    (f := polyChunk p) (by omega)
    fun k hk => by
      have hk32 : k < 32 := by omega
      rw [poly16ToBytes_eq_vec32 p hp, ← leBytes128_eq_encodeLE]
      have h1 := vec32ToBytes_slice16 (PolyVec128 p) ⟨k, hk32⟩
      simpa only [polyChunk, Nat.mod_eq_of_lt hk32] using h1
  simpa only [hLen] using h

private theorem buf_eq_poly16ToBytes_of_matches {sb : SymBuf}
    {cell : BufCell} {p : Poly16} (hLen : sb.len = 512) (hp : p.size = 256)
    (hM : LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches sb cell)
    (hCov : ∀ j : Fin 32, lookupNat sb.cache16 (16 * j.val) = some (polyChunk p j.val)) :
    ∃ bs', cell = .init sb.base sb.dq bs' ∧ bs' = poly16ToBytes p := by
  rcases hM with ⟨bs', rfl, hBsLen, _, _, h16, _⟩
  refine ⟨bs', rfl, poly16ToBytes_of_chunks (by omega) hp fun j => ?_⟩
  have h1 := (h16 (16 * j.val) (polyChunk p j.val) (hCov j)).2.2
  have hj32 : j.val % 32 = j.val := Nat.mod_eq_of_lt j.isLt
  simpa only [polyChunk, hj32] using h1

private theorem buf_eq_poly16ToBytes_of_list {sb : SymBuf}
    {cell : BufCell} {p : Poly16} (hLen : sb.len = 512) (hp : p.size = 256)
    (hM : LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches sb cell)
    (hCov : (List.range 32).map (fun j => some (polyChunk p j)) =
            (List.range 32).map (fun j => lookupNat sb.cache16 (16 * j))) :
    ∃ bs', cell = .init sb.base sb.dq bs' ∧ bs' = poly16ToBytes p := by
  refine buf_eq_poly16ToBytes_of_matches hLen hp hM fun j => ?_
  have hAt := congrArg (fun l => l[j.val]?) hCov.symm
  simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.some.injEq] at hAt
  exact hAt

private theorem symBuf_matches_zetas {zetasPtr : BitVec 64} {dqZ : Dfrac} :
    LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches
      { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
      (.init zetasPtr dqZ zetasAtom.bytes) := by
  have hLen : zetasAtom.bytes.length = 256 := rfl
  have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_constBytes (base := zetasPtr) (dq := dqZ) (bs := zetasAtom.bytes) (by omega)
  simpa only [hLen] using h

private theorem eval_symVal_map_rev {bases : Nat → BitVec 64} (sargs : List SymVal) :
    sargs.reverse.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) = (sargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)).reverse :=
  List.map_reverse

private theorem list_cons_head_congr {α : Type} {a a' : α} (tl : List α) (h : a = a') :
    a :: tl = a' :: tl := h ▸ rfl

private theorem list_cons_tail_congr {α : Type} (a : α) {tl tl' : List α} (h : tl = tl') :
    a :: tl = a :: tl' := h ▸ rfl

private theorem list_cons_congr {α : Type} {a a' : α} {tl tl' : List α}
    (ha : a = a') (ht : tl = tl') :
    a :: tl = a' :: tl' := ha ▸ ht ▸ rfl

private theorem pair_snd_congr {α β : Type} (a : α) {b b' : β} (h : b = b') :
    (a, b) = (a, b') := h ▸ rfl

private theorem symBuf_cache16_congr (base : BitVec 64) (len : Nat) (dq : Dfrac)
    (constBytes : Option (List (BitVec 8))) (chunk16 : Option (Nat → BitVec 128))
    {c16 c16' : List (Nat × BitVec 128)} (cache8 : List (Nat × BitVec 64))
    (h : c16 = c16') :
    SymBuf.mk base len dq constBytes chunk16 c16 cache8 =
    SymBuf.mk base len dq constBytes chunk16 c16' cache8 := h ▸ rfl

private theorem symVal_v128_congr {v v' : BitVec 128} (h : v = v') :
    SymVal.val (.v128 v) = SymVal.val (.v128 v') := h ▸ rfl

private theorem symVal_int_congr (w : W) {v v' : BitVec w.bits} (h : v = v') :
    SymVal.val (.int w v) = SymVal.val (.int w v') := h ▸ rfl

private def stepMlKemBlockFast (bases : Nat → BitVec 64)
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (blk : V4Block) (sargs : List SymVal) (sbufs : List SymBuf) :
    Option (BlockId × List SymVal × List SymBuf) :=
  match stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | some (senv', sbufs') =>
      match blk.term with
      | .br nextBlk argVars => some (nextBlk, argVars.map (symEnvGet senv'), sbufs')
      | .condBr condVar tb tArgs eb eArgs =>
          match (symEnvGet senv' condVar).eval bases with
          | .bool true => some (tb, tArgs.map (symEnvGet senv'), sbufs')
          | .bool false => some (eb, eArgs.map (symEnvGet senv'), sbufs')
          | _ => none
      | _ => none
  | none => none

private theorem stepMlKemBlockFast_preserves_bases
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {blk : V4Block} {sargs nextSargs : List SymVal} {sbufs sbufs' : List SymBuf} {nextBlk : BlockId}
    (hStep : stepMlKemBlockFast bases symMap allocaMap blk sargs sbufs = some (nextBlk, nextSargs, sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  unfold stepMlKemBlockFast at hStep
  cases hOps : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | none => rw [hOps] at hStep; cases hStep
  | some p =>
      rcases p with ⟨senv', sb'⟩
      rw [hOps] at hStep; dsimp only at hStep
      cases hT : blk.term with
      | br _ _ => rw [hT] at hStep; dsimp only at hStep; cases hStep; exact stepMlKemOpsFast_preserves_bases hOps hBases
      | condBr cv _ _ _ _ =>
          rw [hT] at hStep; dsimp only at hStep
          cases hC : (symEnvGet senv' cv).eval bases with
          | bool b =>
              rw [hC] at hStep
              cases b <;> (cases hStep; exact stepMlKemOpsFast_preserves_bases hOps hBases)
          | _ => rw [hC] at hStep; cases hStep
      | _ => rw [hT] at hStep; cases hStep

private theorem bufReaches_of_stepMlKemBlockFast
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {blkId nextBlk : BlockId} {blk : V4Block} {sargs nextSargs : List SymVal}
    {sbufs sbufs' : List SymBuf} {regs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemBlockFast bases symMap allocaMap blk sargs sbufs = some (nextBlk, nextSargs, sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        (nextSargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop blkId
      (sargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem := by
  unfold stepMlKemBlockFast at hStep
  cases hOps : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | none => rw [hOps] at hStep; cases hStep
  | some p =>
      rcases p with ⟨senv', sb'⟩
      rw [hOps] at hStep; dsimp only at hStep
      cases hT : blk.term with
      | br nb avs =>
          rw [hT] at hStep; dsimp only at hStep; cases hStep
          exact bufReaches_br_of_stepMlKemOpsFast hBlk hT hBases hSym hAlloca hOps hMatch hCont
      | condBr cv tb ta eb ea =>
          rw [hT] at hStep; dsimp only at hStep
          cases hC : (symEnvGet senv' cv).eval bases with
          | bool b =>
              rw [hC] at hStep
              cases b with
              | false =>
                  cases hStep
                  exact bufReaches_condBr_of_stepMlKemOpsFast hBlk hT hBases hSym hAlloca hOps hC hMatch hCont
              | true =>
                  cases hStep
                  exact bufReaches_condBr_of_stepMlKemOpsFast hBlk hT hBases hSym hAlloca hOps hC hMatch hCont
          | _ => rw [hC] at hStep; cases hStep
      | _ => rw [hT] at hStep; cases hStep

private theorem bufReaches_of_stepMlKemBlockFast_cont
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {blkId nextBlk : BlockId} {blk : V4Block} {sargs nextSargs : List SymVal}
    {sbufs sbufs' : List SymBuf} {regs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemBlockFast bases symMap allocaMap blk sargs sbufs = some (nextBlk, nextSargs, sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : (∀ i sb, sbufs'[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch sbufs' m' →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
          (nextSargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop blkId
      (sargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem :=
  bufReaches_of_stepMlKemBlockFast hBlk hBases hSym hAlloca hStep hMatch
    (hCont (stepMlKemBlockFast_preserves_bases hStep hBases))

private theorem bufReaches_of_stepMlKemBlockFast_rw
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {blkId nextBlk : BlockId} {blk : V4Block} {sargs nextSargs nextSargs' : List SymVal}
    {sbufs sbufs' sbufs'' : List SymBuf} {regs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemBlockFast bases symMap allocaMap blk sargs sbufs = some (nextBlk, nextSargs, sbufs'))
    (hBufsEq : sbufs' = sbufs'')
    (hSargsEq : nextSargs = nextSargs')
    (hMatch : SymBufsMatch sbufs m)
    (hCont : (∀ i sb, sbufs''[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch sbufs'' m' →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
          (nextSargs'.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop blkId
      (sargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem := by
  subst hBufsEq hSargsEq
  exact bufReaches_of_stepMlKemBlockFast_cont hBlk hBases hSym hAlloca hStep hMatch hCont

private def stepMlKemBlockCE (bases : Nat → BitVec 64)
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (blk : V4Block) (sargs : List SymVal) (sbufs : List SymBuf) :
    Option (BlockId × List SymVal × List SymBuf) :=
  match stepMlKemOpsCE symMap allocaMap blk.ops (dEnvOfListAux sargs (.c0 [])) sbufs with
  | some (senv', sbufs') =>
      match blk.term with
      | .br nextBlk argVars => some (nextBlk, argVars.map (dSymEnvGet senv'), sbufs')
      | .condBr condVar tb tArgs eb eArgs =>
          match (dSymEnvGet senv' condVar).eval bases with
          | .bool true => some (tb, tArgs.map (dSymEnvGet senv'), sbufs')
          | .bool false => some (eb, eArgs.map (dSymEnvGet senv'), sbufs')
          | _ => none
      | _ => none
  | none => none

private theorem stepMlKemBlockCE_eq (bases : Nat → BitVec 64)
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (blk : V4Block) (sargs : List SymVal) (sbufs : List SymBuf) :
    stepMlKemBlockCE bases symMap allocaMap blk sargs sbufs =
      stepMlKemBlockFast bases symMap allocaMap blk sargs sbufs := by
  unfold stepMlKemBlockCE stepMlKemBlockFast
  rw [MlKemV5BufSim.stepMlKemOpsFast_eq]
  have hL0 : dEnvToList (dEnvOfListAux sargs (.c0 [])) = sargs.reverse := by
    rw [dEnvToList_ofListAux]; simp [dEnvToList, dChunksToList]
  have hOps := stepMlKemOpsCE_eq symMap allocaMap blk.ops (dEnvOfListAux sargs (.c0 [])) sbufs
  rw [hL0] at hOps
  cases hA : stepMlKemOpsCE symMap allocaMap blk.ops (dEnvOfListAux sargs (.c0 [])) sbufs with
  | none =>
      cases hB : MlKemV5BufSim.stepMlKemOps symMap allocaMap blk.ops sargs.reverse sbufs with
      | none => rfl
      | some _ => simp only [hA, hB] at hOps
  | some p1 =>
      cases hB : MlKemV5BufSim.stepMlKemOps symMap allocaMap blk.ops sargs.reverse sbufs with
      | none => simp only [hA, hB] at hOps
      | some p2 =>
          simp only [hA, hB] at hOps
          rcases p1 with ⟨e1, b1⟩; rcases p2 with ⟨l2, b2⟩
          rcases hOps with ⟨rfl, rfl⟩
          have hMap : ∀ vs : List VarId, vs.map (dSymEnvGet e1) = vs.map (symEnvGet (dEnvToList e1)) :=
            fun vs => List.map_congr_left fun v _ => dSymEnvGet_eq e1 v
          cases blk.term with
          | br nb avs => simp only [hMap]
          | condBr cv tb ta eb ea => simp only [dSymEnvGet_eq e1, hMap]
          | _ => rfl

private theorem bufReaches_of_stepMlKemBlockCE_cont
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {blkId nextBlk : BlockId} {blk : V4Block} {sargs nextSargs : List SymVal}
    {sbufs sbufs' : List SymBuf} {regs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemBlockCE bases symMap allocaMap blk sargs sbufs = some (nextBlk, nextSargs, sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : (∀ i sb, sbufs'[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch sbufs' m' →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
          (nextSargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop blkId
      (sargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem :=
  bufReaches_of_stepMlKemBlockFast_cont hBlk hBases hSym hAlloca
    ((stepMlKemBlockCE_eq bases symMap allocaMap blk sargs sbufs).symm.trans hStep) hMatch hCont

private theorem bufReaches_of_stepMlKemBlockCE_rw
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {blkId nextBlk : BlockId} {blk : V4Block} {sargs nextSargs nextSargs' : List SymVal}
    {sbufs sbufs' sbufs'' : List SymBuf} {regs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemBlockCE bases symMap allocaMap blk sargs sbufs = some (nextBlk, nextSargs, sbufs'))
    (hBufsEq : sbufs' = sbufs'')
    (hSargsEq : nextSargs = nextSargs')
    (hMatch : SymBufsMatch sbufs m)
    (hCont : (∀ i sb, sbufs''[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch sbufs'' m' →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
          (nextSargs'.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop blkId
      (sargs.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem :=
  bufReaches_of_stepMlKemBlockFast_rw hBlk hBases hSym hAlloca
    ((stepMlKemBlockCE_eq bases symMap allocaMap blk sargs sbufs).symm.trans hStep) hBufsEq hSargsEq hMatch hCont

/-! Universal 1-block `BufReaches` stepper for `mlkemV5Decaps768_l1` (`Term.br` and `Term.condBr`). -/
section AutoBufStepper
open Lean Elab Tactic Meta

private meta def simpBv128Fast (v : Expr) (ctx : Simp.Context) (skipHeads : Array Name) :
    MetaM (Expr × Option Expr) := do
  let v := v.consumeMData
  let fn := v.getAppFn
  if fn.isConst && skipHeads.contains fn.constName! then
    return (v, none)
  let (r, _) ← Lean.Meta.simp v ctx
  if r.expr == v then
    return (v, none)
  else
    return (r.expr, some (← r.getProof))

private meta partial def simpCache16 (c16 : Expr) (ctx : Simp.Context) (skipHeads : Array Name) :
    MetaM (Expr × Option Expr) := do
  let c16 := c16.consumeMData
  if c16.isAppOfArity ``List.cons 3 then
    let pairTy := c16.getArg! 0
    let hd := (c16.getArg! 1).consumeMData
    let tl := c16.getArg! 2
    let (hd', hdPf?) ←
      if hd.isAppOfArity ``Prod.mk 4 then
        let off := hd.getArg! 2
        let v := hd.getArg! 3
        let (v', vPf?) ← simpBv128Fast v ctx skipHeads
        match vPf? with
        | none => pure (hd, none)
        | some pf =>
            let bv128 := mkApp (mkConst ``BitVec) (mkRawNatLit 128)
            let hd' := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) bv128 off v'
            let pairPf := mkAppN (mkConst ``pair_snd_congr) #[mkConst ``Nat, bv128, off, v, v', pf]
            pure (hd', some pairPf)
      else pure (hd, none)
    let (tl', tlPf?) ← simpCache16 tl ctx skipHeads
    match hdPf?, tlPf? with
    | none, none => return (c16, none)
    | some hPf, none =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy hd' tl
        let pf := mkAppN (mkConst ``list_cons_head_congr) #[pairTy, hd, hd', tl, hPf]
        return (res, some pf)
    | none, some tPf =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy hd tl'
        let pf := mkAppN (mkConst ``list_cons_tail_congr) #[pairTy, hd, tl, tl', tPf]
        return (res, some pf)
    | some hPf, some tPf =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy hd' tl'
        let pf := mkAppN (mkConst ``list_cons_congr) #[pairTy, hd, hd', tl, tl', hPf, tPf]
        return (res, some pf)
  else
    return (c16, none)

private meta partial def simpSymBufs (sbufs : Expr) (ctx : Simp.Context) (skipHeads : Array Name) :
    MetaM (Expr × Option Expr) := do
  let sbufs := sbufs.consumeMData
  if sbufs.isAppOfArity ``List.cons 3 then
    let sbTy := sbufs.getArg! 0
    let hd := (sbufs.getArg! 1).consumeMData
    let tl := sbufs.getArg! 2
    let (hd', hdPf?) ←
      if hd.isAppOfArity ``SymBuf.mk 7 then
        let c16 := hd.getArg! 5
        let (c16', c16Pf?) ← simpCache16 c16 ctx skipHeads
        match c16Pf? with
        | none => pure (hd, none)
        | some pf =>
            let base := hd.getArg! 0; let len := hd.getArg! 1; let dq := hd.getArg! 2
            let cb := hd.getArg! 3; let ch16 := hd.getArg! 4; let c8 := hd.getArg! 6
            let hd' := mkAppN (mkConst ``SymBuf.mk) #[base, len, dq, cb, ch16, c16', c8]
            let sbPf := mkAppN (mkConst ``symBuf_cache16_congr) #[base, len, dq, cb, ch16, c16, c16', c8, pf]
            pure (hd', some sbPf)
      else pure (hd, none)
    let (tl', tlPf?) ← simpSymBufs tl ctx skipHeads
    match hdPf?, tlPf? with
    | none, none => return (sbufs, none)
    | some hPf, none =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) sbTy hd' tl
        let pf := mkAppN (mkConst ``list_cons_head_congr) #[sbTy, hd, hd', tl, hPf]
        return (res, some pf)
    | none, some tPf =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) sbTy hd tl'
        let pf := mkAppN (mkConst ``list_cons_tail_congr) #[sbTy, hd, tl, tl', tPf]
        return (res, some pf)
    | some hPf, some tPf =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) sbTy hd' tl'
        let pf := mkAppN (mkConst ``list_cons_congr) #[sbTy, hd, hd', tl, tl', hPf, tPf]
        return (res, some pf)
  else
    return (sbufs, none)

private meta partial def simpSymVals (sargs : Expr) (ctx : Simp.Context) (skipHeads : Array Name) :
    MetaM (Expr × Option Expr) := do
  let sargs := sargs.consumeMData
  if sargs.isAppOfArity ``List.cons 3 then
    let svTy := sargs.getArg! 0
    let hd := (sargs.getArg! 1).consumeMData
    let tl := sargs.getArg! 2
    let (hd', hdPf?) ←
      if hd.isAppOfArity ``SymVal.val 1 then
        let valE := (hd.getArg! 0).consumeMData
        if valE.isAppOfArity ``Val.v128 1 then
          let v := valE.getArg! 0
          let (v', vPf?) ← simpBv128Fast v ctx skipHeads
          match vPf? with
          | none => pure (hd, none)
          | some pf =>
              let hd' := mkApp (mkConst ``SymVal.val) (mkApp (mkConst ``Val.v128) v')
              let svPf := mkApp3 (mkConst ``symVal_v128_congr) v v' pf
              pure (hd', some svPf)
        else if valE.isAppOfArity ``Val.int 2 then
          let w := valE.getArg! 0
          let v := (valE.getArg! 1).consumeMData
          if v.isFVar || v.isAppOf ``BitVec.ofNat then
            pure (hd, none)
          else
            let (r, _) ← Lean.Meta.simp v ctx
            if r.expr == v then
              pure (hd, none)
            else
              let pf ← r.getProof
              let hd' := mkApp (mkConst ``SymVal.val) (mkApp2 (mkConst ``Val.int) w r.expr)
              let svPf := mkApp4 (mkConst ``symVal_int_congr) w v r.expr pf
              pure (hd', some svPf)
        else pure (hd, none)
      else pure (hd, none)
    let (tl', tlPf?) ← simpSymVals tl ctx skipHeads
    match hdPf?, tlPf? with
    | none, none => return (sargs, none)
    | some hPf, none =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) svTy hd' tl
        let pf := mkAppN (mkConst ``list_cons_head_congr) #[svTy, hd, hd', tl, hPf]
        return (res, some pf)
    | none, some tPf =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) svTy hd tl'
        let pf := mkAppN (mkConst ``list_cons_tail_congr) #[svTy, hd, tl, tl', tPf]
        return (res, some pf)
    | some hPf, some tPf =>
        let res := mkApp3 (mkConst ``List.cons [Level.zero]) svTy hd' tl'
        let pf := mkAppN (mkConst ``list_cons_congr) #[svTy, hd, hd', tl, tl', hPf, tPf]
        return (res, some pf)
  else
    return (sargs, none)

private meta def extractDecapsBlocksArray : MetaM (Array Expr) := do
  let fnVal ← whnf (mkConst ``mlkemV5Decaps768_l1)
  let mut cur ← whnf (fnVal.getArg! 3)
  let mut arr : Array Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    arr := arr.push (cur.getArg! 1).consumeMData
    let tail := (cur.getArg! 2).consumeMData
    cur ← if tail.isAppOfArity ``List.cons 3 || tail.isAppOfArity ``List.nil 1
      then pure tail else whnf tail
  return arr

private meta def mkBasesInvType (sbufsE basesE : Expr) : MetaM Expr :=
  withLocalDeclD `i (mkConst ``Nat) fun i =>
    withLocalDeclD `sb (mkConst ``SymBuf) fun sb => do
      let getE ← mkAppM ``GetElem?.getElem? #[sbufsE, i]
      let hTy ← mkEq getE (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``SymBuf) sb)
      let eqTy ← mkEq (mkApp (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.base) sb) (mkApp basesE i)
      mkForallFVars #[i, sb] (← mkArrow hTy eqTy)

private meta def stepOneDecapsBlock (blocksArr : Array Expr)
    (symMapE allocaMapE hSymE hAllocaE : Expr)
    (simpCtx? : Option (Simp.Context × Array Name) := none) : TacticM Unit := do
  let mvarId0 ← getMainGoal
  let (nextMvar, _) ← mvarId0.withContext do
    let (hBasesFv, mvarId) ← mvarId0.intro1P
    let (mFv, mvarId) ← mvarId.intro1P
    let (hMatchFv, mvarId) ← mvarId.intro1P
    let (newGoalTy, assignFn) ← mvarId.withContext do
      let hBases := mkFVar hBasesFv
      let hMatch := mkFVar hMatchFv
      let hMatchTyClean := (← inferType hMatch).consumeMData
      let sbufsE := hMatchTyClean.getArg! 0
      let reachTy := (← instantiateMVars (← mvarId.getType)).consumeMData
      let bE ← whnf (reachTy.getArg! 5)
      let some bNat := bE.rawNatLit?
        | throwError "stepOneDecapsBlock: block id not nat literal: {bE}"
      let vsE := (reachTy.getArg! 6).consumeMData
      unless vsE.isAppOfArity ``List.map 4 do
        throwError "stepOneDecapsBlock b{bNat}: expected sargs.map (SymVal.eval bases), got {vsE}"
      let basesE := (vsE.getArg! 2).getArg! 0
      let sargsE := vsE.getArg! 3
      let blkE := blocksArr[bNat]!
      let env ← getEnv
      let defName := Lean.mkPrivateName env (Name.mkSimple s!"decapsBlk_{bNat}")
      let eqName := Lean.mkPrivateName env (Name.mkSimple s!"decapsBlkEq_{bNat}")
      let (blkTerm, hBlkPf) ←
        if env.contains defName && env.contains eqName then
          pure (mkConst defName, mkConst eqName)
        else
          pure (blkE, ← mkEqRefl (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``V4Block) blkE))
      let blkWhnf ← if blkE.isAppOfArity ``V4Block.mk 3 then pure blkE else whnf blkE
      let opsE := (blkWhnf.getArg! 1).consumeMData
      let termRaw := (blkWhnf.getArg! 2).consumeMData
      let termE ← if termRaw.isAppOfArity ``Term.br 2 || termRaw.isAppOfArity ``Term.condBr 5
        then pure termRaw else whnf termRaw
      let svTy := mkConst ``SymVal
      let emptyChunkEnv := mkApp2 (mkConst ``DChunkEnv.c0) svTy
        (mkApp (mkConst ``List.nil [Level.zero]) (mkApp (mkConst ``DChunk8) svTy))
      let initEnv := mkApp3 (mkConst ``dEnvOfListAux) svTy sargsE emptyChunkEnv
      let stepCall := mkAppN (mkConst ``stepMlKemOpsCE) #[symMapE, allocaMapE, opsE, initEnv, sbufsE]
      let opt ← whnf stepCall
      unless opt.isAppOfArity ``Option.some 2 do
        throwError "stepOneDecapsBlock b{bNat}: stepMlKemOpsCE returned {opt}"
      let pr ← whnf (opt.getArg! 1)
      let senv' := pr.getArg! 2
      let sbufs' ← reduceListWith reduceSymBuf (pr.getArg! 3)
      let (targetBlkE, targetArgsVars) ←
        if termE.isAppOfArity ``Term.br 2 then
          pure (termE.getArg! 0, termE.getArg! 1)
        else if termE.isAppOfArity ``Term.condBr 5 then
          let condVarE := termE.getArg! 0
          let tbE := termE.getArg! 1
          let tArgsE := termE.getArg! 2
          let ebE := termE.getArg! 3
          let eArgsE := termE.getArg! 4
          let condVal ← whnf (mkApp2 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval) basesE (mkApp2 (mkConst ``dSymEnvGet) senv' condVarE))
          unless condVal.isAppOfArity ``Val.bool 1 do
            throwError "stepOneDecapsBlock b{bNat}: condVal not Val.bool: {condVal}"
          let condBoolE ← whnf (condVal.getArg! 0)
          if condBoolE.isConstOf ``Bool.true then pure (tbE, tArgsE) else pure (ebE, eArgsE)
        else
          throwError "stepOneDecapsBlock b{bNat}: unsupported terminator {termE}"
      let rawNextSargs := mkApp4 (mkConst ``List.map [Level.zero, Level.zero])
        (mkConst ``VarId) (mkConst ``SymVal)
        (mkApp (mkConst ``dSymEnvGet) senv') targetArgsVars
      let nextSargs ← reduceListWith reduceSymVal rawNextSargs
      let (sbufs'', hBufsPf?, nextSargs'', hSargsPf?) ← match simpCtx? with
        | none => pure (sbufs', none, nextSargs, none)
        | some (ctx, skipHeads) =>
            let (sb2, sbPf?) ← simpSymBufs sbufs' ctx skipHeads
            let (sa2, saPf?) ← simpSymVals nextSargs ctx skipHeads
            pure (sb2, sbPf?, sa2, saPf?)
      let hBases''Ty ← mkBasesInvType sbufs'' basesE
      let newGoalTy ← mkArrow hBases''Ty
        (← withLocalDeclD `m' (mkConst ``BufMem) fun m' => do
          let hM'Ty := mkApp2 (mkConst ``SymBufsMatch) sbufs'' m'
          let nextVs := mkApp4 (mkConst ``List.map [Level.zero, Level.zero])
            (mkConst ``SymVal) (mkConst ``Val) (mkApp (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval) basesE) nextSargs''
          let body := mkAppN (mkConst ``BufReaches)
            #[reachTy.getArg! 0, reachTy.getArg! 1, reachTy.getArg! 2, reachTy.getArg! 3,
              reachTy.getArg! 4, targetBlkE, nextVs, reachTy.getArg! 7, m', reachTy.getArg! 9]
          mkForallFVars #[m'] (← mkArrow hM'Ty body))
      let blockCall := mkAppN (mkConst ``stepMlKemBlockCE) #[basesE, symMapE, allocaMapE, blkTerm, sargsE, sbufsE]
      let hStepPf ← mkEqRefl blockCall
      let assignFn := fun (newMvar : Expr) => mvarId.withContext do
        let pf ←
          if hBufsPf?.isNone && hSargsPf?.isNone then
            pure (mkAppN (mkConst ``bufReaches_of_stepMlKemBlockCE_cont)
              #[reachTy.getArg! 1, reachTy.getArg! 2, reachTy.getArg! 3, basesE, symMapE, allocaMapE,
                mkConst ``mlkemV5Decaps768_l1, reachTy.getArg! 4, bE, targetBlkE, blkTerm,
                sargsE, nextSargs, sbufsE, sbufs', reachTy.getArg! 7, mkFVar mFv,
                hBlkPf, hBases, hSymE, hAllocaE, hStepPf, hMatch, newMvar])
          else
            let hBufsPf ← match hBufsPf? with | some p => pure p | none => mkEqRefl sbufs'
            let hSargsPf ← match hSargsPf? with | some p => pure p | none => mkEqRefl nextSargs
            pure (mkAppN (mkConst ``bufReaches_of_stepMlKemBlockCE_rw)
              #[reachTy.getArg! 1, reachTy.getArg! 2, reachTy.getArg! 3, basesE, symMapE, allocaMapE,
                mkConst ``mlkemV5Decaps768_l1, reachTy.getArg! 4, bE, targetBlkE, blkTerm,
                sargsE, nextSargs, nextSargs'', sbufsE, sbufs', sbufs'', reachTy.getArg! 7, mkFVar mFv,
                hBlkPf, hBases, hSymE, hAllocaE, hStepPf, hBufsPf, hSargsPf, hMatch, newMvar])
        mvarId.assign pf
      return (newGoalTy, assignFn)
    let newMvar ← mkFreshExprSyntheticOpaqueMVar newGoalTy
    assignFn newMvar
    return (newMvar.mvarId!, ())
  replaceMainGoal [nextMvar]

end AutoBufStepper

local elab "declare_decaps768_blk_cache " lo:num hi:num : command =>
  Lean.Elab.Command.liftTermElabM do
    let blocksArr ← extractDecapsBlocksArray
    let env0 ← Lean.getEnv
    let fnBlocks := Lean.mkApp (Lean.mkConst ``V4Fn.blocks) (Lean.mkConst ``mlkemV5Decaps768_l1)
    let v4BlkTy := Lean.mkConst ``V4Block
    for b in [lo.getNat : hi.getNat] do
      if h : b < blocksArr.size then
        let blkE := blocksArr[b]
        let defName := Lean.mkPrivateName env0 (Lean.Name.mkSimple s!"decapsBlk_{b}")
        let eqName := Lean.mkPrivateName env0 (Lean.Name.mkSimple s!"decapsBlkEq_{b}")
        Lean.addDecl (.defnDecl {
          name := defName
          levelParams := []
          type := v4BlkTy
          value := blkE
          hints := .abbrev
          safety := .safe
        })
        let blkConst := Lean.mkConst defName
        let lhs ← Lean.Meta.mkAppM ``GetElem?.getElem? #[fnBlocks, Lean.mkNatLit b]
        let rhs := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) v4BlkTy blkConst
        let eqTy ← Lean.Meta.mkEq lhs rhs
        let pf ← Lean.Meta.mkEqRefl rhs
        Lean.addDecl (.thmDecl {
          name := eqName
          levelParams := []
          type := eqTy
          value := pf
        })

declare_decaps768_blk_cache 273 317

local elab "step_decaps_blocks " n:num " with " symMapE:term " , " allocaMapE:term " , "
    hSymE:term " , " hAllocaE:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let blocksArr ← extractDecapsBlocksArray
    let sm ← Lean.Elab.Tactic.elabTerm symMapE none
    let am ← Lean.Elab.Tactic.elabTerm allocaMapE none
    let hs ← Lean.Elab.Tactic.elabTerm hSymE none
    let ha ← Lean.Elab.Tactic.elabTerm hAllocaE none
    for _ in [:n.getNat] do
      stepOneDecapsBlock blocksArr sm am hs ha none

private def emptyAllocaMap : AllocaId → Option SymVal := fun _ => none

/-- Core pure fold for `b281`'s two stored 128-bit outputs into `nttMulChunkVecs`. -/
private theorem fold_b281_lo_v (lhs0 lhs1 rhs0 rhs1 v20 v21 : BitVec 128) (z0 z1 z2 z3 : BitVec 16)
    (hv20 : v20 = Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16
      ((z0.zeroExtend 32).zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2))
    (hv21 : v21 = Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16
      ((z1.zeroExtend 32).zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)) :
    let v17 := dup8x16 (BitVec.truncate 16 62209#64)
    let v18 := dup8x16 (BitVec.truncate 16 3329#64)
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
    let t1 := simdTrn1_8h evRed oddRed
    let t2 := simdTrn2_8h evRed oddRed
    let s1 := simdTrn1_4s t1 t2
    Ntt768SimdBase.simdUzp1_4s s1 (Ntt768SimdBase.simdRev64_4s s1) =
      (nttMulChunkVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3).1 := by
  subst hv20 hv21; rfl

private theorem fold_b281_hi_v (lhs0 lhs1 rhs0 rhs1 v20 v21 : BitVec 128) (z0 z1 z2 z3 : BitVec 16)
    (hv20 : v20 = Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16
      ((z0.zeroExtend 32).zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2))
    (hv21 : v21 = Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16
      ((z1.zeroExtend 32).zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)) :
    let v17 := dup8x16 (BitVec.truncate 16 62209#64)
    let v18 := dup8x16 (BitVec.truncate 16 3329#64)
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
    let t1 := simdTrn1_8h evRed oddRed
    let t2 := simdTrn2_8h evRed oddRed
    let s2 := simdTrn2_4s t1 t2
    Ntt768SimdBase.simdUzp1_4s s2 (Ntt768SimdBase.simdRev64_4s s2) =
      (nttMulChunkVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3).2 := by
  subst hv20 hv21; rfl

private theorem fold_b281_cache_pair (lhs rhs : Poly16) (c off0 off1 k0 k1 : Nat)
    (hc : c < 16) (hoff0 : off0 = 32 * c) (hoff1 : off1 = 32 * c + 16)
    (hk0 : k0 = 2 * c) (hk1 : k1 = 2 * c + 1)
    {v20 v21 : BitVec 128} (rest : List (Nat × BitVec 128))
    (hv20 : v20 = Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16
      (((zetaTableAt (64 + 4 * c)).zeroExtend 32).zeroExtend 128) 1 (zetaTableAt (64 + 4 * c + 2)))
      2 (-zetaTableAt (64 + 4 * c))) 3 (-zetaTableAt (64 + 4 * c + 2)))
    (hv21 : v21 = Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16
      (((zetaTableAt (64 + 4 * c + 1)).zeroExtend 32).zeroExtend 128) 1 (zetaTableAt (64 + 4 * c + 3)))
      2 (-zetaTableAt (64 + 4 * c + 1))) 3 (-zetaTableAt (64 + 4 * c + 3))) :
    let lhs0 := polyChunk lhs k0
    let lhs1 := polyChunk lhs k1
    let rhs0 := polyChunk rhs k0
    let rhs1 := polyChunk rhs k1
    let v17 := dup8x16 (BitVec.truncate 16 62209#64)
    let v18 := dup8x16 (BitVec.truncate 16 3329#64)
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
    let t1 := simdTrn1_8h evRed oddRed
    let t2 := simdTrn2_8h evRed oddRed
    let s1 := simdTrn1_4s t1 t2
    let s2 := simdTrn2_4s t1 t2
    (off1, Ntt768SimdBase.simdUzp1_4s s2 (Ntt768SimdBase.simdRev64_4s s2)) ::
    (off0, Ntt768SimdBase.simdUzp1_4s s1 (Ntt768SimdBase.simdRev64_4s s1)) :: rest =
    (off1, polyChunk (neonPolyNttMul16 lhs rhs) k1) ::
    (off0, polyChunk (neonPolyNttMul16 lhs rhs) k0) :: rest := by
  subst hoff0 hoff1 hk0 hk1
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hMul := nttMulChunkVecs_eq_polyVec128 lhs rhs c hc
  have hLo := (fold_b281_lo_v _ _ _ _ _ _ _ _ _ _ hv20 hv21).trans (congrArg Prod.fst hMul)
  have hHi := (fold_b281_hi_v _ _ _ _ _ _ _ _ _ _ hv20 hv21).trans (congrArg Prod.snd hMul)
  simp only [polyChunk, hm0, hm1]
  rw [hLo, hHi]

private theorem simdIns16_3_zext_congr {x0 y0 : BitVec 32} {x1 y1 x2 y2 x3 y3 : BitVec 16}
    (h0 : x0 = y0) (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) :
    Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (x0.zeroExtend 128) 1 x1) 2 x2) 3 x3 =
    Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (Ntt768SimdBase.simdIns16 (y0.zeroExtend 128) 1 y1) 2 y2) 3 y3 := by
  subst h0 h1 h2 h3; rfl

private def b277Sargs (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (zOff cOff : Nat) : List SymVal :=
  [ .ptr 2 0, .val p1, .val p2, .ptr 1 0, .val p4, .ptr 3 0, .val p6, .val p7, .val p8, .val p9,
    .val p10, .val p11, .val p12, .val p13, .val p14, .val p15, .val p16, .val p17, .val p18,
    .val p19, .val p20, .val p21, .ptr 3 zOff, .val p23, .val (.int .w64 62209#64),
    .val (.int .w64 3329#64), .ptr 0 0, .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 cOff)) ]

private theorem lookupNat_none_of_keys_ge {α : Type} {l : List (Nat × α)} (bound : Nat) {k : Nat}
    (h : (l.map Prod.fst).all (fun x => decide (bound ≤ x)) = true) (hk : k < bound) :
    lookupNat l k = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold lookupNat
    rw [show (hd.1.beq k) = false by
      cases hB : hd.1.beq k
      · rfl
      · have := Nat.eq_of_beq_eq_true hB; omega]
    exact ih h.2

private theorem decaps768_b277_chunk_extract {dstPtr : BitVec 64} {dstBs : List (BitVec 8)}
    {cDst : BufCell} {cache : List (Nat × BitVec 128)} {lhs rhs : Poly16} {q : Nat}
    (hq : q < 8) (hDstLen : dstBs.length = 512)
    (hMDst : LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches
      { base := dstPtr, len := 512, dq := .full,
        chunk16 := some (stackChunk16 dstBs), cache16 := cache } cDst)
    (hKeys : (cache.map Prod.fst).all (fun x => decide (64 * q ≤ x)) = true)
    (hNew : ∀ j : Fin 4, lookupNat cache (16 * (4 * q + j.val)) =
      some (polyChunk (neonPolyNttMul16 lhs rhs) (4 * q + j.val))) :
    ∃ dstBs', cDst = .init dstPtr .full dstBs' ∧ dstBs'.length = 512 ∧
      (∀ idx < 64 * q, dstBs'[idx]? = dstBs[idx]?) ∧
      (∀ j, 4 * q ≤ j → j < 4 * (q + 1) →
        (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) := by
  have ⟨dstBs', hEq, hLen', _, _, hC16, _, _⟩ := hMDst
  refine ⟨dstBs', hEq, hLen', fun idx hIdx => ?_, fun j hj1 hj2 => ?_⟩
  · exact stack_preserved_of_matches_chunk16 hDstLen rfl rfl rfl (hEq ▸ hMDst) (by omega)
      (lookupNat_none_of_keys_ge (64 * q) hKeys (by omega))
  · have hLk := hNew ⟨j - 4 * q, by omega⟩
    rw [show 4 * q + (j - 4 * q) = j by omega] at hLk
    exact (hC16 (16 * j) (polyChunk (neonPolyNttMul16 lhs rhs) j) hLk).2.2

private def b277Sbufs (dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64) (dqLhs dqRhs dqZ : Dfrac)
    (dstBs : List (BitVec 8)) (lhs rhs : Poly16) : List SymBuf :=
  [{ base := dstPtr, len := 512, dq := .full, constBytes := some dstBs, chunk16 := some (stackChunk16 dstBs) },
   { base := lhsPtr, len := 512, dq := dqLhs, constBytes := some (poly16ToBytes lhs), chunk16 := some (polyChunk lhs) },
   { base := rhsPtr, len := 512, dq := dqRhs, constBytes := some (poly16ToBytes rhs), chunk16 := some (polyChunk rhs) },
   { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }]

private theorem b277_match0 {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256) :
    SymBufsMatch (b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs)
      [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
       .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] :=
  symBufsMatch_cons
    (by
      have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16
        (base := dstPtr) (dq := .full) (bs := dstBs) (f := stackChunk16 dstBs) (by omega)
        (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode dstBs k (by omega))
      simpa only [b277Sbufs, hDstLen] using h)
    (symBufsMatch_cons (poly_matches_chunk16 hLhs)
      (symBufsMatch_cons (poly_matches_chunk16 hRhs)
        (symBufsMatch_cons symBuf_matches_zetas symBufsMatch_nil)))

private theorem decaps768_b277_chunk0
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hCont : ∀ dstBs', dstBs'.length = 512 →
      (∀ j < 4, (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
          p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 150#64),
          p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 64#64 ]
        regs [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
          .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 134#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 0#64 ]
      regs [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let sbufs0 := b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs
  let bases := symBases sbufs0
  let sargs0 := b277Sargs p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 134 0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ (b277_match0 hDstLen hLhs hRhs)
  dsimp only [sargs0, b277Sargs, sbufs0, b277Sbufs]
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 0 0 16 0 1 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 1 32 48 2 3 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cDst, r1, rfl, hMDst, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cLhs, r2, rfl, hMLhs, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨cRhs, r3, rfl, hMRhs, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨cZ, r4, rfl, hMZ, hR4⟩
  rcases symBufsMatch_nil_elim hR4 with rfl
  rcases decaps768_b277_chunk_extract (q := 0) (by decide) hDstLen hMDst
    (by simp only [List.map_cons, List.map_nil]; decide) (fun j => by fin_cases j <;> rfl)
    with ⟨dstBs', rfl, hLen', _, hNew⟩
  rcases hMLhs with ⟨lhsBs', rfl, _, _, hCLhs, _, _, _⟩; cases hCLhs _ rfl
  rcases hMRhs with ⟨rhsBs', rfl, _, _, hCRhs, _, _, _⟩; cases hCRhs _ rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  exact hCont dstBs' hLen' (fun j hj => hNew j (Nat.zero_le _) hj)

private theorem decaps768_b277_chunk1
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hCont : ∀ dstBs', dstBs'.length = 512 →
      (∀ idx < 64, dstBs'[idx]? = dstBs[idx]?) →
      (∀ j, 4 ≤ j → j < 8 → (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
          p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 166#64),
          p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 128#64 ]
        regs [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
          .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 150#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 64#64 ]
      regs [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let sbufs0 := b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs
  let bases := symBases sbufs0
  let sargs0 := b277Sargs p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 150 64
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ (b277_match0 hDstLen hLhs hRhs)
  dsimp only [sargs0, b277Sargs, sbufs0, b277Sbufs]
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 2 64 80 4 5 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 3 96 112 6 7 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cDst, r1, rfl, hMDst, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cLhs, r2, rfl, hMLhs, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨cRhs, r3, rfl, hMRhs, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨cZ, r4, rfl, hMZ, hR4⟩
  rcases symBufsMatch_nil_elim hR4 with rfl
  rcases decaps768_b277_chunk_extract (q := 1) (by decide) hDstLen hMDst
    (by simp only [List.map_cons, List.map_nil]; decide) (fun j => by fin_cases j <;> rfl)
    with ⟨dstBs', rfl, hLen', hPres, hNew⟩
  rcases hMLhs with ⟨lhsBs', rfl, _, _, hCLhs, _, _, _⟩; cases hCLhs _ rfl
  rcases hMRhs with ⟨rhsBs', rfl, _, _, hCRhs, _, _, _⟩; cases hCRhs _ rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  exact hCont dstBs' hLen' hPres hNew

private theorem decaps768_b277_chunk2
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hCont : ∀ dstBs', dstBs'.length = 512 →
      (∀ idx < 128, dstBs'[idx]? = dstBs[idx]?) →
      (∀ j, 8 ≤ j → j < 12 → (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
          p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 182#64),
          p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 192#64 ]
        regs [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
          .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 166#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 128#64 ]
      regs [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let sbufs0 := b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs
  let bases := symBases sbufs0
  let sargs0 := b277Sargs p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 166 128
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ (b277_match0 hDstLen hLhs hRhs)
  dsimp only [sargs0, b277Sargs, sbufs0, b277Sbufs]
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 4 128 144 8 9 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 5 160 176 10 11 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cDst, r1, rfl, hMDst, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cLhs, r2, rfl, hMLhs, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨cRhs, r3, rfl, hMRhs, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨cZ, r4, rfl, hMZ, hR4⟩
  rcases symBufsMatch_nil_elim hR4 with rfl
  rcases decaps768_b277_chunk_extract (q := 2) (by decide) hDstLen hMDst
    (by simp only [List.map_cons, List.map_nil]; decide) (fun j => by fin_cases j <;> rfl)
    with ⟨dstBs', rfl, hLen', hPres, hNew⟩
  rcases hMLhs with ⟨lhsBs', rfl, _, _, hCLhs, _, _, _⟩; cases hCLhs _ rfl
  rcases hMRhs with ⟨rhsBs', rfl, _, _, hCRhs, _, _, _⟩; cases hCRhs _ rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  exact hCont dstBs' hLen' hPres hNew

private theorem decaps768_b277_chunk3
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hCont : ∀ dstBs', dstBs'.length = 512 →
      (∀ idx < 192, dstBs'[idx]? = dstBs[idx]?) →
      (∀ j, 12 ≤ j → j < 16 → (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
          p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 198#64),
          p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 256#64 ]
        regs [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
          .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 182#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 192#64 ]
      regs [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let sbufs0 := b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs
  let bases := symBases sbufs0
  let sargs0 := b277Sargs p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 182 192
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ (b277_match0 hDstLen hLhs hRhs)
  dsimp only [sargs0, b277Sargs, sbufs0, b277Sbufs]
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 6 192 208 12 13 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 7 224 240 14 15 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cDst, r1, rfl, hMDst, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cLhs, r2, rfl, hMLhs, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨cRhs, r3, rfl, hMRhs, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨cZ, r4, rfl, hMZ, hR4⟩
  rcases symBufsMatch_nil_elim hR4 with rfl
  rcases decaps768_b277_chunk_extract (q := 3) (by decide) hDstLen hMDst
    (by simp only [List.map_cons, List.map_nil]; decide) (fun j => by fin_cases j <;> rfl)
    with ⟨dstBs', rfl, hLen', hPres, hNew⟩
  rcases hMLhs with ⟨lhsBs', rfl, _, _, hCLhs, _, _, _⟩; cases hCLhs _ rfl
  rcases hMRhs with ⟨rhsBs', rfl, _, _, hCRhs, _, _, _⟩; cases hCRhs _ rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  exact hCont dstBs' hLen' hPres hNew

private theorem decaps768_b277_chunk4
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hCont : ∀ dstBs', dstBs'.length = 512 →
      (∀ idx < 256, dstBs'[idx]? = dstBs[idx]?) →
      (∀ j, 16 ≤ j → j < 20 → (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
          p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 214#64),
          p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 320#64 ]
        regs [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
          .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 198#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 256#64 ]
      regs [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let sbufs0 := b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs
  let bases := symBases sbufs0
  let sargs0 := b277Sargs p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 198 256
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ (b277_match0 hDstLen hLhs hRhs)
  dsimp only [sargs0, b277Sargs, sbufs0, b277Sbufs]
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 8 256 272 16 17 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 9 288 304 18 19 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cDst, r1, rfl, hMDst, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cLhs, r2, rfl, hMLhs, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨cRhs, r3, rfl, hMRhs, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨cZ, r4, rfl, hMZ, hR4⟩
  rcases symBufsMatch_nil_elim hR4 with rfl
  rcases decaps768_b277_chunk_extract (q := 4) (by decide) hDstLen hMDst
    (by simp only [List.map_cons, List.map_nil]; decide) (fun j => by fin_cases j <;> rfl)
    with ⟨dstBs', rfl, hLen', hPres, hNew⟩
  rcases hMLhs with ⟨lhsBs', rfl, _, _, hCLhs, _, _, _⟩; cases hCLhs _ rfl
  rcases hMRhs with ⟨rhsBs', rfl, _, _, hCRhs, _, _, _⟩; cases hCRhs _ rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  exact hCont dstBs' hLen' hPres hNew

private theorem decaps768_b277_chunk5
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hCont : ∀ dstBs', dstBs'.length = 512 →
      (∀ idx < 320, dstBs'[idx]? = dstBs[idx]?) →
      (∀ j, 20 ≤ j → j < 24 → (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
          p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 230#64),
          p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 384#64 ]
        regs [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
          .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 214#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 320#64 ]
      regs [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let sbufs0 := b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs
  let bases := symBases sbufs0
  let sargs0 := b277Sargs p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 214 320
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ (b277_match0 hDstLen hLhs hRhs)
  dsimp only [sargs0, b277Sargs, sbufs0, b277Sbufs]
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 10 320 336 20 21 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 11 352 368 22 23 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cDst, r1, rfl, hMDst, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cLhs, r2, rfl, hMLhs, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨cRhs, r3, rfl, hMRhs, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨cZ, r4, rfl, hMZ, hR4⟩
  rcases symBufsMatch_nil_elim hR4 with rfl
  rcases decaps768_b277_chunk_extract (q := 5) (by decide) hDstLen hMDst
    (by simp only [List.map_cons, List.map_nil]; decide) (fun j => by fin_cases j <;> rfl)
    with ⟨dstBs', rfl, hLen', hPres, hNew⟩
  rcases hMLhs with ⟨lhsBs', rfl, _, _, hCLhs, _, _, _⟩; cases hCLhs _ rfl
  rcases hMRhs with ⟨rhsBs', rfl, _, _, hCRhs, _, _, _⟩; cases hCRhs _ rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  exact hCont dstBs' hLen' hPres hNew

private theorem decaps768_b277_chunk6
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hCont : ∀ dstBs', dstBs'.length = 512 →
      (∀ idx < 384, dstBs'[idx]? = dstBs[idx]?) →
      (∀ j, 24 ≤ j → j < 28 → (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
          p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 246#64),
          p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 448#64 ]
        regs [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
          .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 230#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 384#64 ]
      regs [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let sbufs0 := b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs
  let bases := symBases sbufs0
  let sargs0 := b277Sargs p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 230 384
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ (b277_match0 hDstLen hLhs hRhs)
  dsimp only [sargs0, b277Sargs, sbufs0, b277Sbufs]
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 12 384 400 24 25 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 13 416 432 26 27 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cDst, r1, rfl, hMDst, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cLhs, r2, rfl, hMLhs, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨cRhs, r3, rfl, hMRhs, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨cZ, r4, rfl, hMZ, hR4⟩
  rcases symBufsMatch_nil_elim hR4 with rfl
  rcases decaps768_b277_chunk_extract (q := 6) (by decide) hDstLen hMDst
    (by simp only [List.map_cons, List.map_nil]; decide) (fun j => by fin_cases j <;> rfl)
    with ⟨dstBs', rfl, hLen', hPres, hNew⟩
  rcases hMLhs with ⟨lhsBs', rfl, _, _, hCLhs, _, _, _⟩; cases hCLhs _ rfl
  rcases hMRhs with ⟨rhsBs', rfl, _, _, hCRhs, _, _, _⟩; cases hCRhs _ rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  exact hCont dstBs' hLen' hPres hNew

private theorem decaps768_b277_chunk7
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hDone : ∀ dstBs', dstBs'.length = 512 →
      (∀ idx < 448, dstBs'[idx]? = dstBs[idx]?) →
      (∀ j, 28 ≤ j → j < 32 → (dstBs'.drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j))) →
      Stop (.jump 282
        [ p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10, p11, p12, p13, p14,
          p15, p16, p17, p18, .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          p19, p20, p21, p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64 ] regs)
        [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
         .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 246#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 448#64 ]
      regs [.init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] arm64BufRawSem := by
  let sbufs0 := b277Sbufs dstPtr lhsPtr rhsPtr zetasPtr dqLhs dqRhs dqZ dstBs lhs rhs
  let bases := symBases sbufs0
  let sargs0 := b277Sargs p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 246 448
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ (b277_match0 hDstLen hLhs hRhs)
  dsimp only [sargs0, b277Sargs, sbufs0, b277Sbufs]
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 14 448 464 28 29 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  step_decaps_blocks 5 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b281_cache_pair lhs rhs 15 480 496 30 31 (by decide) rfl rfl rfl rfl]; rotate_left
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  · exact simdIns16_3_zext_congr (by decide) (by decide) (by decide) (by decide)
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cDst, r1, rfl, hMDst, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cLhs, r2, rfl, hMLhs, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨cRhs, r3, rfl, hMRhs, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨cZ, r4, rfl, hMZ, hR4⟩
  rcases symBufsMatch_nil_elim hR4 with rfl
  rcases decaps768_b277_chunk_extract (q := 7) (by decide) hDstLen hMDst
    (by simp only [List.map_cons, List.map_nil]; decide) (fun j => by fin_cases j <;> rfl)
    with ⟨dstBs', rfl, hLen', hPres, hNew⟩
  rcases hMLhs with ⟨lhsBs', rfl, _, _, hCLhs, _, _, _⟩; cases hCLhs _ rfl
  rcases hMRhs with ⟨rhsBs', rfl, _, _, hCRhs, _, _, _⟩; cases hCRhs _ rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  exact BufReaches.done _ _ _ _ (hDone dstBs' hLen' hPres hNew)

private theorem slice16_eq_of_prefix_getElem? {a b : List (BitVec 8)} {off bound : Nat}
    (hPres : ∀ idx < bound, a[idx]? = b[idx]?) (hEnd : off + 16 ≤ bound) :
    (a.drop off).take 16 = (b.drop off).take 16 := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact hPres (off + i) (by omega)
  · rfl

private theorem decaps768_b277_to_b282
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {dstPtr lhsPtr rhsPtr zetasPtr : BitVec 64} {dqLhs dqRhs dqZ : Dfrac}
    {dstBs : List (BitVec 8)} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hDstLen : dstBs.length = 512) (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hDone : ∀ m',
      (∃ dstBs', m' = [.init dstPtr .full dstBs', .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes] ∧
        dstBs' = poly16ToBytes (neonPolyNttMul16 lhs rhs)) →
      Stop (.jump 282
        [ p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10, p11, p12, p13, p14,
          p15, p16, p17, p18, .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          p19, p20, p21, p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64 ] regs) m') :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 277
      [ .int .w64 rhsPtr, p1, p2, .int .w64 lhsPtr, p4, .int .w64 zetasPtr, p6, p7, p8, p9, p10,
        p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, .int .w64 (zetasPtr + 134#64),
        p23, .int .w64 62209#64, .int .w64 3329#64, .int .w64 dstPtr, .int .w64 20159#64, .int .w64 0#64 ]
      regs
      [ .init dstPtr .full dstBs, .init lhsPtr dqLhs (poly16ToBytes lhs),
        .init rhsPtr dqRhs (poly16ToBytes rhs), .init zetasPtr dqZ zetasAtom.bytes ]
      arm64BufRawSem := by
  refine decaps768_b277_chunk0 p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
    hDstLen hLhs hRhs fun dst1 hL1 h0 => ?_
  refine decaps768_b277_chunk1 p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
    hL1 hLhs hRhs fun dst2 hL2 hP1 h1 => ?_
  refine decaps768_b277_chunk2 p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
    hL2 hLhs hRhs fun dst3 hL3 hP2 h2 => ?_
  refine decaps768_b277_chunk3 p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
    hL3 hLhs hRhs fun dst4 hL4 hP3 h3 => ?_
  refine decaps768_b277_chunk4 p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
    hL4 hLhs hRhs fun dst5 hL5 hP4 h4 => ?_
  refine decaps768_b277_chunk5 p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
    hL5 hLhs hRhs fun dst6 hL6 hP5 h5 => ?_
  refine decaps768_b277_chunk6 p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
    hL6 hLhs hRhs fun dst7 hL7 hP6 h6 => ?_
  refine decaps768_b277_chunk7 p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
    hL7 hLhs hRhs fun dst8 hL8 hP7 h7 => ?_
  have hDstVal : dst8 = poly16ToBytes (neonPolyNttMul16 lhs rhs) := by
    refine poly16ToBytes_of_chunks hL8 (by simp [neonPolyNttMul16]) fun j => ?_
    have hm : j.val % 32 = j.val := Nat.mod_eq_of_lt j.isLt
    have hTarget : Val.encodeLE .w128 (.v128 (polyChunk (neonPolyNttMul16 lhs rhs) j.val)) =
        Val.encodeLE .w128 (.v128 (PolyVec128 (neonPolyNttMul16 lhs rhs) j)) := by
      simp only [polyChunk, hm]
    rw [← hTarget]
    by_cases h0c : j.val < 4
    · rw [slice16_eq_of_prefix_getElem? hP7 (by omega), slice16_eq_of_prefix_getElem? hP6 (by omega),
          slice16_eq_of_prefix_getElem? hP5 (by omega), slice16_eq_of_prefix_getElem? hP4 (by omega),
          slice16_eq_of_prefix_getElem? hP3 (by omega), slice16_eq_of_prefix_getElem? hP2 (by omega),
          slice16_eq_of_prefix_getElem? hP1 (by omega)]
      exact h0 j.val h0c
    · by_cases h1c : j.val < 8
      · rw [slice16_eq_of_prefix_getElem? hP7 (by omega), slice16_eq_of_prefix_getElem? hP6 (by omega),
            slice16_eq_of_prefix_getElem? hP5 (by omega), slice16_eq_of_prefix_getElem? hP4 (by omega),
            slice16_eq_of_prefix_getElem? hP3 (by omega), slice16_eq_of_prefix_getElem? hP2 (by omega)]
        exact h1 j.val (by omega) h1c
      · by_cases h2c : j.val < 12
        · rw [slice16_eq_of_prefix_getElem? hP7 (by omega), slice16_eq_of_prefix_getElem? hP6 (by omega),
              slice16_eq_of_prefix_getElem? hP5 (by omega), slice16_eq_of_prefix_getElem? hP4 (by omega),
              slice16_eq_of_prefix_getElem? hP3 (by omega)]
          exact h2 j.val (by omega) h2c
        · by_cases h3c : j.val < 16
          · rw [slice16_eq_of_prefix_getElem? hP7 (by omega), slice16_eq_of_prefix_getElem? hP6 (by omega),
                slice16_eq_of_prefix_getElem? hP5 (by omega), slice16_eq_of_prefix_getElem? hP4 (by omega)]
            exact h3 j.val (by omega) h3c
          · by_cases h4c : j.val < 20
            · rw [slice16_eq_of_prefix_getElem? hP7 (by omega), slice16_eq_of_prefix_getElem? hP6 (by omega),
                  slice16_eq_of_prefix_getElem? hP5 (by omega)]
              exact h4 j.val (by omega) h4c
            · by_cases h5c : j.val < 24
              · rw [slice16_eq_of_prefix_getElem? hP7 (by omega), slice16_eq_of_prefix_getElem? hP6 (by omega)]
                exact h5 j.val (by omega) h5c
              · by_cases h6c : j.val < 28
                · rw [slice16_eq_of_prefix_getElem? hP7 (by omega)]
                  exact h6 j.val (by omega) h6c
                · exact h7 j.val (by omega) j.isLt
  exact hDone _ ⟨dst8, rfl, hDstVal⟩

private theorem allocaMap0_ok {ab : AllocaId → BitVec 64} {sbufs : List SymBuf}
    (h0 : sbufs[0]?.map LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.base = some (ab 0)) :
    ∀ slot sv, allocaMap0 slot = some sv → sv.eval (symBases sbufs) = .int .w64 (ab slot) := by
  intro slot sv h
  cases slot with
  | zero =>
      cases h
      cases sbufs with
      | nil => simp at h0
      | cons b _ =>
          simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h0
          simp [LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, h0]
  | succ _ => nomatch h

private def zeroPoly16 : Poly16 := Array.replicate 256 0#16

private theorem zeroPoly16_size : zeroPoly16.size = 256 := rfl

private theorem zeroPoly16_bytes : poly16ToBytes zeroPoly16 = List.replicate 512 0#8 := by
  refine (poly16ToBytes_of_chunks (bs := List.replicate 512 0#8) List.length_replicate zeroPoly16_size fun j => ?_).symm
  have hSl : ((List.replicate 512 (0#8 : BitVec 8)).drop (16 * j.val)).take 16 = List.replicate 16 0#8 := by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  have hZero : PolyVec128 zeroPoly16 j = 0#128 := by
    apply ext_lane16; intro l
    rw [lane16_polyVec128]
    have hG : zeroPoly16.getD (8 * j.val + l.val) 0#16 = 0#16 := by
      simp [zeroPoly16, Array.getD, show 8 * j.val + l.val < 256 by omega]
    rw [hG]; fin_cases l <;> rfl
  rw [hSl, hZero]; decide

private theorem polyAdd16_size (a b : Poly16) : (polyAdd16 a b).size = 256 := by
  simp [polyAdd16]

private theorem polyAdd16_zero_left {p : Poly16} (hp : p.size = 256) :
    polyAdd16 zeroPoly16 p = p := by
  apply Array.ext
  · simp [polyAdd16, hp]
  · intro i hi1 hi2
    simp [polyAdd16, zeroPoly16, Array.getD, hi2]

private theorem simdAdd8h_polyChunk (a b : Poly16) (k : Nat) (hk : k < 32) :
    simdAdd8h (polyChunk a k) (polyChunk b k) = polyChunk (polyAdd16 a b) k := by
  apply ext_lane16
  intro l
  have hm : k % 32 = k := Nat.mod_eq_of_lt hk
  have hlt : 8 * k + l.val < 256 := by omega
  simp [polyChunk, hm, lane16_simdAdd8h, lane16_polyVec128, polyAdd16, Array.getD, hlt]

private theorem simdAdd8h_polyChunk_comm (a b : Poly16) (k : Nat) (hk : k < 32) :
    simdAdd8h (polyChunk b k) (polyChunk a k) = polyChunk (polyAdd16 a b) k := by
  rw [← simdAdd8h_polyChunk a b k hk]
  apply ext_lane16
  intro l
  simp only [lane16_simdAdd8h, BitVec.add_comm]

private theorem stackChunk16_eq_polyChunk {bs : List (BitVec 8)} {off : Nat} {p : Poly16}
    (hp : p.size = 256) (hSlice : (bs.drop (16 * off)).take 512 = poly16ToBytes p)
    (hLen : 16 * off + 512 ≤ bs.length) (k : Nat) (hk : k < 32) :
    stackChunk16 bs (off + k) = polyChunk p k := by
  have h1 := stackChunk16_encode bs (off + k) (by omega)
  have h2 : (bs.drop (16 * (off + k))).take 16 = ((poly16ToBytes p).drop (16 * k)).take 16 := by
    rw [← hSlice, List.drop_take, List.drop_drop, List.take_take,
        show 16 * off + 16 * k = 16 * (off + k) by omega, Nat.min_eq_left (by omega)]
  have h3 : ((poly16ToBytes p).drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (polyChunk p k)) := by
    rw [poly16ToBytes_eq_vec32 p hp, ← leBytes128_eq_encodeLE]
    have hm : k % 32 = k := Nat.mod_eq_of_lt hk
    simpa only [polyChunk, hm] using vec32ToBytes_slice16 (PolyVec128 p) ⟨k, hk⟩
  have hEnc : Val.encodeLE .w128 (.v128 (stackChunk16 bs (off + k))) =
      Val.encodeLE .w128 (.v128 (polyChunk p k)) := h1.symm.trans (h2.trans h3)
  have hDec := congrArg (Val.decodeLE .w128) hEnc
  rw [Val.decodeLE_encodeLE .w128 rfl, Val.decodeLE_encodeLE .w128 rfl] at hDec
  exact Val.v128.inj hDec

private theorem interpBufMem_four (a1 : BitVec 64) (dq1 : Dfrac) (bs1 : List (BitVec 8))
    (a2 : BitVec 64) (dq2 : Dfrac) (bs2 : List (BitVec 8))
    (a3 : BitVec 64) (dq3 : Dfrac) (bs3 : List (BitVec 8))
    (a4 : BitVec 64) (dq4 : Dfrac) (bs4 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic
        [.init a1 dq1 bs1, .init a2 dq2 bs2, .init a3 dq3 bs3, .init a4 dq4 bs4] =
      ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2 ∗ ptsTo a3 dq3 bs3 ∗ ptsTo a4 dq4 bs4 := by
  apply AtomSep.Entails.antisymm
  · change ptsTo a1 dq1 bs1 ∗ (ptsTo a2 dq2 bs2 ∗ (ptsTo a3 dq3 bs3 ∗ (ptsTo a4 dq4 bs4 ∗ emp))) ⊢ _; sep_perm
  · change _ ⊢ ptsTo a1 dq1 bs1 ∗ (ptsTo a2 dq2 bs2 ∗ (ptsTo a3 dq3 bs3 ∗ (ptsTo a4 dq4 bs4 ∗ emp))); sep_perm

private theorem decaps768_blocks_eq :
    (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty).blocks =
      (promoteFn mlkemV5Decaps768_l1 decaps768Plan).blocks := rfl

/-- Lift `decaps768_b277_to_b282` onto a single full stack slice `ptsTo (ab 0) .full stack`,
    given disjoint `lhsOff + 512 ≤ 11984` (`A^T`) and `12496 ≤ rhsOff` (`r_hat`). -/
private theorem decaps768_b277_on_stack
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {zetasPtr : BitVec 64} {dqZ : Dfrac} {regs : RegEnv}
    {lhsOff rhsOff : Nat} {lhs rhs : Poly16}
    (p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23 : Val)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (hLhsBnd : lhsOff + 512 ≤ 11984) (hRhsBnd : 12496 ≤ rhsOff ∧ rhsOff + 512 ≤ 25792)
    (hLhs : lhs.size = 256) (hRhs : rhs.size = 256)
    (hLhsSlice : (stack.drop lhsOff).take 512 = poly16ToBytes lhs)
    (hRhsSlice : (stack.drop rhsOff).take 512 = poly16ToBytes rhs)
    (hCont :
      ptsTo (ab 0) .full (updateSlice stack 11984 (poly16ToBytes (neonPolyNttMul16 lhs rhs))) ∗
        ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost 282
        [ p1, p2, .int .w64 (ab 0 + BitVec.ofNat 64 lhsOff), p4, .int .w64 zetasPtr,
          p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18,
          .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          p19, p20, p21, p23, .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ] regs) :
    ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost 277
        [ .int .w64 (ab 0 + BitVec.ofNat 64 rhsOff), p1, p2,
          .int .w64 (ab 0 + BitVec.ofNat 64 lhsOff), p4, .int .w64 zetasPtr,
          p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21,
          .int .w64 (zetasPtr + 134#64), p23, .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 11984#64), .int .w64 20159#64, .int .w64 0#64 ] regs := by
  have hS1 := ptsTo_split_slice (ab 0) .full stack 11984 512 (by omega) (by omega)
  set pre := stack.take 11984
  set mid := (stack.drop 11984).take 512
  set suf := stack.drop 12496
  have hPreLen : pre.length = 11984 := by simp [pre, hStackLen]
  have hMidLen : mid.length = 512 := by simp [mid, hStackLen]
  have hSufLen : suf.length = 13296 := by simp [suf, hStackLen]
  have hS2 := ptsTo_split_slice (ab 0) .full pre lhsOff 512 (by omega) (by omega)
  have hS3 := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 12496) .full suf (rhsOff - 12496) 512 (by omega) (by omega)
  have hPreLhs : (pre.drop lhsOff).take 512 = poly16ToBytes lhs := by
    rw [← hLhsSlice]
    dsimp only [pre]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hSufRhs : (suf.drop (rhsOff - 12496)).take 512 = poly16ToBytes rhs := by
    rw [← hRhsSlice]; simp only [suf, List.drop_drop, show 12496 + (rhsOff - 12496) = rhsOff by omega]
  have hAddrRhs : (ab 0 + BitVec.ofNat 64 12496) + BitVec.ofNat 64 (rhsOff - 12496) =
      ab 0 + BitVec.ofNat 64 rhsOff := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 12496 + (rhsOff - 12496) = rhsOff by omega]
  rw [hPreLhs] at hS2
  rw [hSufRhs, hAddrRhs] at hS3
  set F' := ptsTo (ab 0) .full (pre.take lhsOff) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (lhsOff + 512)) .full (pre.drop (lhsOff + 512)) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 12496) .full (suf.take (rhsOff - 12496)) ∗
    ptsTo ((ab 0 + BitVec.ofNat 64 12496) + BitVec.ofNat 64 (rhsOff - 12496 + 512)) .full
      (suf.drop (rhsOff - 12496 + 512)) ∗ F
  have hPack : ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      interpBufMem arm64V4Arch.logic
        [.init (ab 0 + 11984#64) .full mid,
         .init (ab 0 + BitVec.ofNat 64 lhsOff) .full (poly16ToBytes lhs),
         .init (ab 0 + BitVec.ofNat 64 rhsOff) .full (poly16ToBytes rhs),
         .init zetasPtr dqZ zetasAtom.bytes] ∗ F' := by
    rw [hS1, hS2, hS3, interpBufMem_four]
    dsimp only [F', show BitVec.ofNat 64 11984 = 11984#64 from rfl,
      show 11984 + 512 = 12496 from rfl]
    sep_perm
  refine AtomSep.Entails.trans hPack ?_
  let Stop282 : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump 282
      [ p1, p2, .int .w64 (ab 0 + BitVec.ofNat 64 lhsOff), p4, .int .w64 zetasPtr,
        p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18,
        .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        p19, p20, p21, p23, .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ] regs ∧
    ∃ dstBs', m' = [.init (ab 0 + 11984#64) .full dstBs',
      .init (ab 0 + BitVec.ofNat 64 lhsOff) .full (poly16ToBytes lhs),
      .init (ab 0 + BitVec.ofNat 64 rhsOff) .full (poly16ToBytes rhs),
      .init zetasPtr dqZ zetasAtom.bytes] ∧
      dstBs' = poly16ToBytes (neonPolyNttMul16 lhs rhs)
  have hReach282 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop282 277
      [ .int .w64 (ab 0 + BitVec.ofNat 64 rhsOff), p1, p2,
        .int .w64 (ab 0 + BitVec.ofNat 64 lhsOff), p4, .int .w64 zetasPtr,
        p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21,
        .int .w64 (zetasPtr + 134#64), p23, .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 11984#64), .int .w64 20159#64, .int .w64 0#64 ]
      regs
      [ .init (ab 0 + 11984#64) .full mid,
        .init (ab 0 + BitVec.ofNat 64 lhsOff) .full (poly16ToBytes lhs),
        .init (ab 0 + BitVec.ofNat 64 rhsOff) .full (poly16ToBytes rhs),
        .init zetasPtr dqZ zetasAtom.bytes ] arm64BufRawSem :=
    bufReaches_of_blocks_eq decaps768_blocks_eq (decaps768_b277_to_b282
      p1 p2 p4 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p23
      hMidLen hLhs hRhs fun m' hm' => ⟨rfl, hm'⟩)
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop282) (F := F')
    hReach282
    (fun nb nvs nrs m' hStop => ?_)
    (fun _ _ _ hStop => nomatch hStop.1)
  rcases hStop with ⟨hEq, dstBs', rfl, hDstVal⟩
  cases hEq
  refine AtomSep.Entails.trans ?_ hCont
  have hProdLen : (poly16ToBytes (neonPolyNttMul16 lhs rhs)).length = 512 := by
    rw [poly16ToBytes_eq_vec32 _ (by simp [neonPolyNttMul16])]; exact vec32ToBytes_length _
  have hJoin := ptsTo_join_updateSlice (ab 0) .full stack (poly16ToBytes (neonPolyNttMul16 lhs rhs))
    11984 512 hProdLen (by omega) (by omega)
  rw [← hJoin, hS2, hS3, interpBufMem_four, hDstVal]
  dsimp only [F', pre, suf, show BitVec.ofNat 64 11984 = 11984#64 from rfl,
    show 11984 + 512 = 12496 from rfl]
  sep_perm

private def b276Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row j : Nat) :
    List Val :=
  [ .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row + 512 * j)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr,
    .int .w64 1441#64,
    .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (512 * j)),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64,
    .int .w64 (BitVec.ofNat 64 (row + 1)),
    .int .w64 31498#64,
    .v128 cst3f0Vec,
    .v128 323002139300386343124531078118684750591#128,
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 (ab 0 + 19296#64),
    .int .w64 62209#64,
    .int .w64 3329#64,
    .int .w64 (ab 0 + 11984#64),
    .int .w64 20159#64 ]

private def b284Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) :
    List Val :=
  [ .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr,
    .int .w64 1441#64,
    .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row)),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64,
    .int .w64 (BitVec.ofNat 64 (row + 1)),
    .int .w64 31498#64,
    .v128 (dup8x16 3329#16),
    .v128 (dup8x16 62209#16),
    .v128 cst3f0Vec,
    .v128 323002139300386343124531078118684750591#128,
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 (ab 0 + 19296#64),
    .int .w64 62209#64,
    .int .w64 3329#64,
    .int .w64 (ab 0 + 11984#64),
    .int .w64 20159#64 ]

/-- Step `b275 -> b276` (pure register arithmetic for `row ∈ {0, 1, 2}`). -/
private theorem decaps768_b275_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {row : Fin 3}
    (hDone : Stop (.jump 276 (b276Args ab zetasPtr x29Val row.val 0) regs) []) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 275
      (b275Args ab zetasPtr x29Val row.val) regs [] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun _ => 0#64
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  let mkSargs (r : Nat) : List SymVal := (b275Args ab zetasPtr x29Val r).map LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.val
  have hEqArgs : b275Args ab zetasPtr x29Val row.val = (mkSargs row.val).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp [mkSargs, List.map_map, Function.comp_def, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval]
  rw [hEqArgs]
  fin_cases row <;> (
    suffices hStep : (∀ i sb, ([] : List SymBuf)[i]? = some sb → sb.base = bases i) →
        ∀ m, SymBufsMatch [] m →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 275
          ((mkSargs _).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
      hStep (fun _ _ h => nomatch h) [] symBufsMatch_nil
    dsimp only [mkSargs, b275Args]
    step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
    intro _ m' hM'
    rcases symBufsMatch_nil_elim hM' with rfl
    refine BufReaches.done _ _ _ _ ?_
    dsimp only [b276Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, evalCorePureOp, argAt, Val.asInt, evalBinOp] at hDone ⊢
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, BitVec.zero_or, BitVec.add_assoc] at hDone ⊢
    exact hDone)

/-- Step `b276 -> b277`: zeroes `[11984..12496)` on `ab 0` while preserving `[0..11984)`. -/
private theorem decaps768_b276_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {row j : Fin 3} {stackLo : List (BitVec 8)}
    (hLen : stackLo.length = 12496)
    (hDone : ∀ stackLo', stackLo'.length = 12496 →
      (∀ idx < 11984, stackLo'[idx]? = stackLo[idx]?) →
      Stop (.jump 277
        [ .int .w64 (ab 0 + BitVec.ofNat 64 (19296 + 512 * j.val)),
          .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row.val)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val + 512 * j.val)),
          .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row.val)),
          .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val)),
          .int .w64 x29Val, .v128 0#128,
          .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row.val)),
          .int .w64 (ab 0 + 22528#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val)),
          .int .w64 (BitVec.ofNat 64 (512 * (j.val + 1))),
          .v128 5316993114016037027336470557871834112#128,
          .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row.val + 1)), .int .w64 31498#64,
          .v128 cst3f0Vec, .v128 323002139300386343124531078118684750591#128,
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row.val)),
          .int .w64 (zetasPtr + 134#64), .int .w64 (ab 0 + 19296#64),
          .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 11984#64),
          .int .w64 20159#64, .int .w64 0#64 ] regs) [.init (ab 0) .full stackLo']) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 276
      (b276Args ab zetasPtr x29Val row.val j.val) regs [.init (ab 0) .full stackLo] arm64BufRawSem := by
  let sb0 : SymBuf := { base := ab 0, len := 12496, dq := .full, constBytes := some stackLo, chunk16 := some (stackChunk16 stackLo) }
  let sbufs0 := [sb0]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
    allocaMap0_ok (by simp [sbufs0, sb0])
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stackLo] :=
    symBufsMatch_cons
      (by
        have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16 (base := ab 0) (dq := .full) (bs := stackLo)
          (f := stackChunk16 stackLo) (by omega)
          (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode stackLo k (by omega))
        simpa only [sb0, hLen] using h)
      symBufsMatch_nil
  let mkSargs (jv : Nat) : List SymVal :=
    [ .val (.int .w64 (zetasPtr + 134#64)),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row.val))),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val + 512 * jv))),
      .val (.int .w64 (BitVec.ofNat 64 (1536 + 1536 * row.val))),
      .val (.int .w64 zetasPtr), .val (.int .w64 1441#64), .val (.int .w64 6144#64),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val))),
      .val (.int .w64 x29Val), .val (.v128 0#128),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row.val))),
      .ptr 0 22528,
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val))),
      .val (.int .w64 (BitVec.ofNat 64 (512 * jv))),
      .val (.v128 5316993114016037027336470557871834112#128),
      .val (.int .w64 55457#64), .val (.int .w64 (BitVec.ofNat 64 (row.val + 1))),
      .val (.int .w64 31498#64), .val (.v128 cst3f0Vec),
      .val (.v128 323002139300386343124531078118684750591#128),
      .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row.val))),
      .ptr 0 19296, .val (.int .w64 62209#64), .val (.int .w64 3329#64),
      .ptr 0 11984, .val (.int .w64 20159#64) ]
  have hEq0 : b276Args ab zetasPtr x29Val row.val j.val = (mkSargs j.val).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp [b276Args, mkSargs, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sb0]
  rw [hEq0]
  fin_cases j <;> (
    suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
        ∀ m, SymBufsMatch sbufs0 m →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 276
          ((mkSargs _).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
      hMain (symBases_agree sbufs0) _ hMatch0
    dsimp only [mkSargs]
    step_decaps_blocks 1 with emptySymMap , allocaMap0 , hSym , hAll
    intro _ m' hM'
    rcases symBufsMatch_cons_elim hM' with ⟨c0, r0, rfl, hM0, hR0⟩
    rcases symBufsMatch_nil_elim hR0 with rfl
    have ⟨stackLo', hC0Eq, hLen', _⟩ := hM0
    subst hC0Eq
    have hPres : ∀ idx < 11984, stackLo'[idx]? = stackLo[idx]? := fun idx hIdx =>
      stack_preserved_of_matches_chunk16 hLen rfl rfl rfl hM0 (by omega) (lookupNat_none_of_forall_ne fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    refine BufReaches.done _ _ _ _ ?_
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sb0, List.map,
      evalCorePureOp, argAt, Val.asInt, evalBinOp]
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      ↓reduceDIte, BitVec.zero_or]
    exact hDone stackLo' hLen' hPres)

private theorem buf_eq_polyAdd16_of_list {sb : SymBuf} {cell : BufCell}
    {stackLo : List (BitVec 8)} {acc prod : Poly16}
    (hLen : sb.len = 512)
    (hProdChunk : ∀ idx, 749 ≤ idx → idx < 781 → stackChunk16 stackLo idx = polyChunk prod (idx - 749))
    (hM : LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches sb cell)
    (hCov : (List.range 32).map (fun k => some (simdAdd8h (stackChunk16 stackLo (749 + k)) (polyChunk acc k))) =
            (List.range 32).map (fun k => lookupNat sb.cache16 (16 * k))) :
    ∃ bs', cell = .init sb.base sb.dq bs' ∧ bs' = poly16ToBytes (polyAdd16 acc prod) := by
  refine buf_eq_poly16ToBytes_of_matches hLen (polyAdd16_size acc prod) hM fun k => ?_
  have hAt := congrArg (fun l => l[k.val]?) hCov.symm
  simp only [List.getElem?_map, List.getElem?_range k.isLt, Option.map_some, Option.some.injEq] at hAt
  rw [hAt, hProdChunk (749 + k.val) (by omega) (by omega),
      show 749 + k.val - 749 = k.val by omega, simdAdd8h_polyChunk_comm acc prod k.val k.isLt]

/-- Step `b282 -> b283 -> (b276 if j < 2 else b284)`: accumulates `prod` (`ab 0 + 11984..12496`)
    into `acc` (`uPtr = ab 0 + 22528 + 512 * row`). -/
private theorem decaps768_b282_b283
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {row j : Fin 3}
    {stackLo : List (BitVec 8)} {acc prod : Poly16}
    (hLoLen : stackLo.length = 12496) (hAcc : acc.size = 256) (hProd : prod.size = 256)
    (hProdSlice : (stackLo.drop 11984).take 512 = poly16ToBytes prod)
    (hDone :
      if hLt : j.val < 2 then
        Stop (.jump 276 (b276Args ab zetasPtr x29Val row.val (j.val + 1)) regs)
          [.init (ab 0) .full stackLo,
           .init (ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val)) .full (poly16ToBytes (polyAdd16 acc prod))]
      else
        Stop (.jump 284 (b284Args ab zetasPtr x29Val row.val) regs)
          [.init (ab 0) .full stackLo,
           .init (ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val)) .full (poly16ToBytes (polyAdd16 acc prod))]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 282
      [ .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row.val)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val + 512 * j.val)),
        .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row.val)),
        .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val)),
        .int .w64 x29Val, .v128 0#128,
        .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row.val)),
        .int .w64 (ab 0 + 22528#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val)),
        .int .w64 (BitVec.ofNat 64 (512 * (j.val + 1))),
        .v128 5316993114016037027336470557871834112#128,
        .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row.val + 1)), .int .w64 31498#64,
        .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .v128 cst3f0Vec, .v128 323002139300386343124531078118684750591#128,
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row.val)),
        .int .w64 (ab 0 + 19296#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ]
      regs
      [.init (ab 0) .full stackLo,
       .init (ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val)) .full (poly16ToBytes acc)]
      arm64BufRawSem := by
  let uPtr := ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val)
  let sb0 : SymBuf := { base := ab 0, len := 12496, dq := .full, constBytes := some stackLo, chunk16 := some (stackChunk16 stackLo) }
  let sb1 : SymBuf := { base := uPtr, len := 512, dq := .full, constBytes := some (poly16ToBytes acc), chunk16 := some (polyChunk acc) }
  let sbufs0 := [sb0, sb1]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
    allocaMap0_ok (by simp [sbufs0, sb0])
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stackLo, .init uPtr .full (poly16ToBytes acc)] :=
    symBufsMatch_cons
      (by
        have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16 (base := ab 0) (dq := .full) (bs := stackLo)
          (f := stackChunk16 stackLo) (by omega)
          (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode stackLo k (by omega))
        simpa only [sb0, hLoLen] using h)
      (symBufsMatch_cons (poly_matches_chunk16 hAcc) symBufsMatch_nil)
  have hProdChunk : ∀ idx, 749 ≤ idx → idx < 781 → stackChunk16 stackLo idx = polyChunk prod (idx - 749) := by
    intro idx h1 h2
    have h := stackChunk16_eq_polyChunk (off := 749) hProd
      (by simpa only [show 16 * 749 = 11984 from rfl] using hProdSlice)
      (by omega) (idx - 749) (by omega)
    simpa only [show 749 + (idx - 749) = idx by omega] using h
  let mkSargs (jv : Nat) : List SymVal :=
    [ .val (.int .w64 (zetasPtr + 134#64)),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row.val))),
      .ptr 0 (7344 + 1536 * row.val + 512 * jv),
      .val (.int .w64 (BitVec.ofNat 64 (1536 + 1536 * row.val))),
      .val (.int .w64 zetasPtr), .val (.int .w64 1441#64), .val (.int .w64 6144#64),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val))),
      .val (.int .w64 x29Val), .val (.v128 0#128),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row.val))),
      .ptr 0 22528,
      .ptr 1 0,
      .val (.int .w64 (BitVec.ofNat 64 (512 * (jv + 1)))),
      .val (.v128 5316993114016037027336470557871834112#128),
      .val (.int .w64 55457#64), .val (.int .w64 (BitVec.ofNat 64 (row.val + 1))), .val (.int .w64 31498#64),
      .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 62209#16)),
      .val (.v128 cst3f0Vec), .val (.v128 323002139300386343124531078118684750591#128),
      .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row.val))),
      .ptr 0 19296, .val (.int .w64 62209#64), .val (.int .w64 3329#64),
      .ptr 0 11984, .val (.int .w64 20159#64) ]
  have hEq0 :
    [ .int .w64 (zetasPtr + 134#64),
      .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row.val)),
      .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val + 512 * j.val)),
      .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row.val)),
      .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
      .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val)),
      .int .w64 x29Val, .v128 0#128,
      .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row.val)),
      .int .w64 (ab 0 + 22528#64),
      .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val)),
      .int .w64 (BitVec.ofNat 64 (512 * (j.val + 1))),
      .v128 5316993114016037027336470557871834112#128,
      .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row.val + 1)), .int .w64 31498#64,
      .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
      .v128 cst3f0Vec, .v128 323002139300386343124531078118684750591#128,
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row.val)),
      .int .w64 (ab 0 + 19296#64), .int .w64 62209#64, .int .w64 3329#64,
      .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ] = (mkSargs j.val).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp [mkSargs, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sb0, sb1, uPtr]
  rw [hEq0]
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 282
        ((mkSargs j.val).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ hMatch0
  dsimp only [mkSargs]
  step_decaps_blocks 1 with emptySymMap , allocaMap0 , hSym , hAll
  rcases j with ⟨vj, hvj⟩
  match vj, hvj with
  | 0, _ | 1, _ | 2, _ =>
    step_decaps_blocks 1 with emptySymMap , allocaMap0 , hSym , hAll
    intro _ m' hM'
    rcases symBufsMatch_cons_elim hM' with ⟨c0', r1', rfl, hM0', hR1'⟩
    rcases symBufsMatch_cons_elim hR1' with ⟨c1', r2', rfl, hM1'', hR2'⟩
    rcases symBufsMatch_nil_elim hR2' with rfl
    rcases hM0' with ⟨lo'', rfl, _, _, hC0', _, _, _⟩; cases hC0' _ rfl
    have ⟨uBs', hUEq, hUVal⟩ := buf_eq_polyAdd16_of_list rfl hProdChunk hM1'' rfl
    subst hUEq hUVal
    refine BufReaches.done _ _ _ _ ?_
    split at hDone
    · next hLt =>
        dsimp only at hLt
        first
        | omega
        | (dsimp only [b276Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sb0, sb1, uPtr,
            List.map, List.getElem?_cons_zero, List.getElem?_cons_succ] at hDone ⊢
           simp only [Nat.add_eq, Nat.succ_eq_add_one, Nat.add_assoc] at hDone ⊢
           exact hDone)
    · next hGe =>
        dsimp only at hGe
        first
        | omega
        | (dsimp only [b284Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sb0, sb1, uPtr,
            List.map, List.getElem?_cons_zero, List.getElem?_cons_succ] at hDone ⊢
           exact hDone)
  | _ + 3, h => exact absurd h (by omega)

/-- One inner dot iteration `b276 -> b277..b281 -> b282..b283` on a single `ptsTo (ab 0) .full stack`. -/
private theorem decaps768_dot_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {regs : RegEnv}
    {row j : Fin 3} {a_j r_j acc : Poly16}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (hA : a_j.size = 256) (hR : r_j.size = 256) (hAcc : acc.size = 256)
    (hASlice : (stack.drop (7344 + 1536 * row.val + 512 * j.val)).take 512 = poly16ToBytes a_j)
    (hRSlice : (stack.drop (19296 + 512 * j.val)).take 512 = poly16ToBytes r_j)
    (hAccSlice : (stack.drop (22528 + 512 * row.val)).take 512 = poly16ToBytes acc)
    (hCont :
      let stack' := updateSlice (updateSlice stack 11984 (poly16ToBytes (neonPolyNttMul16 a_j r_j)))
        (22528 + 512 * row.val) (poly16ToBytes (polyAdd16 acc (neonPolyNttMul16 a_j r_j)))
      ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
        if j.val < 2 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost 276
            (b276Args ab zetasPtr x29Val row.val (j.val + 1)) regs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost 284
            (b284Args ab zetasPtr x29Val row.val) regs) :
    ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost 276
        (b276Args ab zetasPtr x29Val row.val j.val) regs := by
  have hRowLt := row.isLt
  have hJLt := j.isLt
  -- Step 1: b276 zeroes [11984..12496) on stack.take 12496
  set stackLo0 := stack.take 12496
  set stackHi0 := stack.drop 12496
  have hLo0Len : stackLo0.length = 12496 := by simp [stackLo0, hStackLen]
  have hSplitLo : ptsTo (ab 0) .full stack =
      ptsTo (ab 0) .full stackLo0 ∗ ptsTo (ab 0 + 12496#64) .full stackHi0 := by
    conv_lhs => rw [← List.take_append_drop 12496 stack]
    rw [ptsTo_append (by simp [hStackLen])]
    simp only [stackLo0, stackHi0, hLo0Len]
  have hPack1 : ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackLo0] ∗
        (ptsTo (ab 0 + 12496#64) .full stackHi0 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) := by
    rw [hSplitLo, interpBufMem_one]; sep_perm
  refine AtomSep.Entails.trans hPack1 ?_
  let Stop277 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ stackLo1, stackLo1.length = 12496 ∧ (∀ idx < 11984, stackLo1[idx]? = stackLo0[idx]?) ∧
      m' = [.init (ab 0) .full stackLo1] ∧
      out = .jump 277
        [ .int .w64 (ab 0 + BitVec.ofNat 64 (19296 + 512 * j.val)),
          .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row.val)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val + 512 * j.val)),
          .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row.val)),
          .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row.val)),
          .int .w64 x29Val, .v128 0#128,
          .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row.val)),
          .int .w64 (ab 0 + 22528#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row.val)),
          .int .w64 (BitVec.ofNat 64 (512 * (j.val + 1))),
          .v128 5316993114016037027336470557871834112#128,
          .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row.val + 1)), .int .w64 31498#64,
          .v128 cst3f0Vec, .v128 323002139300386343124531078118684750591#128,
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row.val)),
          .int .w64 (zetasPtr + 134#64), .int .w64 (ab 0 + 19296#64),
          .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 11984#64),
          .int .w64 20159#64, .int .w64 0#64 ] regs
  have hReach276 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop277 276
      (b276Args ab zetasPtr x29Val row.val j.val) regs [.init (ab 0) .full stackLo0] arm64BufRawSem :=
    bufReaches_of_blocks_eq decaps768_blocks_eq (decaps768_b276_step (row := row) (j := j) hLo0Len
      fun sLo1 hL1 hP1 => ⟨sLo1, hL1, hP1, rfl, rfl⟩)
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop277)
    hReach276
    (fun nb nvs nrs m' hStop => ?_)
    (fun _ _ _ hStop => by rcases hStop with ⟨_, _, _, _, hEq⟩; nomatch hEq)
  rcases hStop with ⟨stackLo1, hLo1Len, hLo1Pres, rfl, hEq⟩
  cases hEq
  -- Rejoin stack1 = stackLo1 ++ stackHi0
  set stack1 := stackLo1 ++ stackHi0
  have hS1Len : stack1.length = 25792 := by simp [stack1, hLo1Len, stackHi0, hStackLen]
  have hRejoin1 : interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackLo1] ∗
      (ptsTo (ab 0 + 12496#64) .full stackHi0 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
      ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F := by
    rw [interpBufMem_one, show stack1 = stackLo1 ++ stackHi0 from rfl,
        ptsTo_append (by simp [hLo1Len, stackHi0, hStackLen]), hLo1Len]
    sep_perm
  refine AtomSep.Entails.trans hRejoin1 ?_
  have hS1Eq : ∀ idx < 25792, ¬ (11984 ≤ idx ∧ idx < 12496) → stack1[idx]? = stack[idx]? := by
    intro idx hIdx hNot
    by_cases hLt : idx < 11984
    · rw [show stack1 = stackLo1 ++ stackHi0 from rfl, List.getElem?_append_left (by omega),
          hLo1Pres idx hLt, show stackLo0 = stack.take 12496 from rfl, List.getElem?_take_of_lt (by omega)]
    · have hGe : 12496 ≤ idx := by omega
      rw [show stack1 = stackLo1 ++ stackHi0 from rfl, List.getElem?_append_right (by omega),
          hLo1Len, show stackHi0 = stack.drop 12496 from rfl, List.getElem?_drop,
          show 12496 + (idx - 12496) = idx by omega]
  have hS1A : (stack1.drop (7344 + 1536 * row.val + 512 * j.val)).take 512 = poly16ToBytes a_j := by
    rw [← hASlice]; exact slice_eq_of_pointwise fun i hi => hS1Eq _ (by omega) (by omega)
  have hS1R : (stack1.drop (19296 + 512 * j.val)).take 512 = poly16ToBytes r_j := by
    rw [← hRSlice]; exact slice_eq_of_pointwise fun i hi => hS1Eq _ (by omega) (by omega)
  -- Step 2: b277..b281 via decaps768_b277_on_stack!
  refine decaps768_b277_on_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hAb hS1Len (by omega) ⟨by omega, by omega⟩ hA hR hS1A hS1R ?_
  set prod := neonPolyNttMul16 a_j r_j
  have hProdSize : prod.size = 256 := by simp [prod, neonPolyNttMul16]
  have hProdLen : (poly16ToBytes prod).length = 512 := by
    rw [poly16ToBytes_eq_vec32 prod hProdSize]; exact vec32ToBytes_length _
  have hS2Eq : updateSlice stack1 11984 (poly16ToBytes prod) =
      updateSlice stack 11984 (poly16ToBytes prod) := by
    apply List.ext_getElem?
    intro idx
    by_cases hIn : 11984 ≤ idx ∧ idx < 12496
    · have h1 := congrArg (fun l => l[idx - 11984]?) (updateSlice_slice_eq (bs := stack1) (off := 11984) (n := 512) hProdLen (by omega))
      have h2 := congrArg (fun l => l[idx - 11984]?) (updateSlice_slice_eq (bs := stack) (off := 11984) (n := 512) hProdLen (by omega))
      simp only [List.getElem?_take_of_lt (show idx - 11984 < 512 by omega), List.getElem?_drop,
        show 11984 + (idx - 11984) = idx by omega] at h1 h2
      exact h1.trans h2.symm
    · rw [updateSlice_getElem?_of_outside (by omega) (by omega),
          updateSlice_getElem?_of_outside (by omega) (by omega)]
      by_cases hLt : idx < 25792
      · exact hS1Eq idx hLt hIn
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [hS2Eq]
  set stack2 := updateSlice stack 11984 (poly16ToBytes prod)
  have hS2Len : stack2.length = 25792 := (updateSlice_length (by rw [hProdLen]; omega)).trans hStackLen
  -- Step 3: b282..b283 accumulates prod into u_row = stack2[22528 + 512 * row .. +512)
  set uOff := 22528 + 512 * row.val
  set stack2Lo := stack2.take 12496
  set stack2Hi := stack2.drop 12496
  have hS2LoLen : stack2Lo.length = 12496 := by simp [stack2Lo, hS2Len]
  have hS2HiLen : stack2Hi.length = 13296 := by simp [stack2Hi, hS2Len]
  have hSplitA : ptsTo (ab 0) .full stack2 =
      ptsTo (ab 0) .full stack2Lo ∗ ptsTo (ab 0 + 12496#64) .full stack2Hi := by
    conv_lhs => rw [← List.take_append_drop 12496 stack2]
    rw [ptsTo_append (by simp [hS2Len])]
    simp only [stack2Lo, stack2Hi, hS2LoLen]
  have hSplitB := ptsTo_split_slice (ab 0 + 12496#64) .full stack2Hi (uOff - 12496) 512 (by omega) (by omega)
  have hUAddr : (ab 0 + 12496#64) + BitVec.ofNat 64 (uOff - 12496) = ab 0 + BitVec.ofNat 64 uOff := by
    rw [BitVec.add_assoc, show (12496#64 : BitVec 64) = BitVec.ofNat 64 12496 from rfl,
        ← BitVec.ofNat_add, show 12496 + (uOff - 12496) = uOff by omega]
  have hS2U : (stack2Hi.drop (uOff - 12496)).take 512 = poly16ToBytes acc := by
    rw [← hAccSlice]; dsimp only [stack2Hi]; rw [List.drop_drop, show 12496 + (uOff - 12496) = uOff by omega]
    exact slice_eq_of_pointwise fun i hi => updateSlice_getElem?_of_outside (by omega) (Or.inr (by omega))
  have hS2Prod : (stack2Lo.drop 11984).take 512 = poly16ToBytes prod := by
    dsimp only [stack2Lo]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    exact updateSlice_slice_eq hProdLen (by omega)
  rw [hUAddr, hS2U] at hSplitB
  set F3 := ptsTo (ab 0 + 12496#64) .full (stack2Hi.take (uOff - 12496)) ∗
    ptsTo ((ab 0 + 12496#64) + BitVec.ofNat 64 (uOff - 12496 + 512)) .full (stack2Hi.drop (uOff - 12496 + 512)) ∗
    ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F
  have hPack3 : ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2Lo,
        .init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes acc)] ∗ F3 := by
    rw [hSplitA, hSplitB, interpBufMem_two]; dsimp only [F3, stack2Lo, stack2Hi]; sep_perm
  refine AtomSep.Entails.trans hPack3 ?_
  let StopNext : StepOutcome → BufMem → Prop := fun out m' =>
    m' = [.init (ab 0) .full stack2Lo,
      .init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes (polyAdd16 acc prod))] ∧
    out = if j.val < 2 then .jump 276 (b276Args ab zetasPtr x29Val row.val (j.val + 1)) regs
          else .jump 284 (b284Args ab zetasPtr x29Val row.val) regs
  have hReach282 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase StopNext 282
      _ regs [.init (ab 0) .full stack2Lo, .init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes acc)] arm64BufRawSem :=
    bufReaches_of_blocks_eq decaps768_blocks_eq
      (decaps768_b282_b283 (zetasPtr := zetasPtr) (x29Val := x29Val) (row := row) (j := j)
        hS2LoLen hAcc hProdSize hS2Prod
        (by
          split
          · next hLt => exact ⟨rfl, by simp [hLt]⟩
          · next hGe => exact ⟨rfl, by simp [hGe]⟩))
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := StopNext) (F := F3)
    hReach282
    (fun nb nvs nrs m' hStop => ?_)
    (fun _ _ _ hStop => by rcases hStop with ⟨_, hEq⟩; split at hEq <;> nomatch hEq)
  rcases hStop with ⟨rfl, hEq⟩
  have hAccProdLen : (poly16ToBytes (polyAdd16 acc prod)).length = 512 := by
    rw [poly16ToBytes_eq_vec32 _ (polyAdd16_size acc prod)]; exact vec32ToBytes_length _
  have hRejoin3 : interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2Lo,
        .init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes (polyAdd16 acc prod))] ∗ F3 ⊢
      ptsTo (ab 0) .full (updateSlice stack2 uOff (poly16ToBytes (polyAdd16 acc prod))) ∗
        ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F := by
    have hJHi := ptsTo_join_updateSlice (ab 0 + 12496#64) .full stack2Hi
      (poly16ToBytes (polyAdd16 acc prod)) (uOff - 12496) 512 hAccProdLen (by omega) (by omega)
    rw [hUAddr] at hJHi
    have hEqFull : stack2Lo ++ updateSlice stack2Hi (uOff - 12496) (poly16ToBytes (polyAdd16 acc prod)) =
        updateSlice stack2 uOff (poly16ToBytes (polyAdd16 acc prod)) := by
      have h1 : stack2.take 12496 ++ (stack2.drop 12496).take (uOff - 12496) = stack2.take uOff := by
        rw [← List.take_append_drop 12496 (stack2.take uOff), List.take_take, Nat.min_eq_left (by omega),
            List.drop_take]
      simp only [updateSlice, stack2Lo, stack2Hi, List.drop_drop,
        show 12496 + (uOff - 12496 + (poly16ToBytes (polyAdd16 acc prod)).length) =
          uOff + (poly16ToBytes (polyAdd16 acc prod)).length by omega]
      rw [← List.append_assoc, ← List.append_assoc, h1]
    rw [interpBufMem_two, ← hEqFull, ptsTo_append (by rw [hS2LoLen, updateSlice_length (by rw [hAccProdLen]; omega)]; omega),
        hS2LoLen, ← hJHi]
    dsimp only [F3]
    sep_perm
  split at hEq
  · next hLt =>
      cases hEq
      exact AtomSep.Entails.trans hRejoin3 (by simpa [hLt] using hCont)
  · next hGe =>
      cases hEq
      exact AtomSep.Entails.trans hRejoin3 (by simpa [hGe] using hCont)

/-- Full single-row dot product `b275..b283 -> b284` on `ptsTo (ab 0) .full stack`. -/
private theorem decaps768_b275_to_b284
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {regs : RegEnv}
    {row : Fin 3} {a0 a1 a2 r0 r1 r2 : Poly16}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (ha0 : a0.size = 256) (ha1 : a1.size = 256) (ha2 : a2.size = 256)
    (hr0 : r0.size = 256) (hr1 : r1.size = 256) (hr2 : r2.size = 256)
    (hA0 : (stack.drop (7344 + 1536 * row.val)).take 512 = poly16ToBytes a0)
    (hA1 : (stack.drop (7344 + 1536 * row.val + 512)).take 512 = poly16ToBytes a1)
    (hA2 : (stack.drop (7344 + 1536 * row.val + 1024)).take 512 = poly16ToBytes a2)
    (hR0 : (stack.drop 19296).take 512 = poly16ToBytes r0)
    (hR1 : (stack.drop 19808).take 512 = poly16ToBytes r1)
    (hR2 : (stack.drop 20320).take 512 = poly16ToBytes r2)
    (hUZero : (stack.drop (22528 + 512 * row.val)).take 512 = List.replicate 512 0#8)
    (hCont :
      ∀ stack', stack'.length = 25792 →
        (stack'.drop (22528 + 512 * row.val)).take 512 = poly16ToBytes (reencUDot3Poly a0 a1 a2 r0 r1 r2) →
        (∀ idx < 25792, ¬ (11984 ≤ idx ∧ idx < 12496) →
          ¬ (22528 + 512 * row.val ≤ idx ∧ idx < 22528 + 512 * row.val + 512) →
          stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost 284
            (b284Args ab zetasPtr x29Val row.val) regs) :
    ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost 275
        (b275Args ab zetasPtr x29Val row.val) regs := by
  have hRowLt := row.isLt
  -- b275 -> b276 (j = 0)
  have hPack0 : ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) := by
    change _ ⊢ emp ∗ _; sep_perm
  refine AtomSep.Entails.trans hPack0 ?_
  let Stop276 : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump 276 (b276Args ab zetasPtr x29Val row.val 0) regs ∧ m' = []
  have hReach275 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop276 275
      (b275Args ab zetasPtr x29Val row.val) regs [] arm64BufRawSem :=
    bufReaches_of_blocks_eq decaps768_blocks_eq (decaps768_b275_step (row := row) ⟨rfl, rfl⟩)
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop276)
    hReach275
    (fun nb nvs nrs m' hStop => ?_)
    (fun _ _ _ hStop => nomatch hStop.1)
  rcases hStop with ⟨hEq, rfl⟩; cases hEq
  refine AtomSep.Entails.trans (by change emp ∗ _ ⊢ _; sep_perm) ?_
  -- j = 0
  have hU0 : (stack.drop (22528 + 512 * row.val)).take 512 = poly16ToBytes zeroPoly16 :=
    hUZero.trans zeroPoly16_bytes.symm
  refine decaps768_dot_iter (row := row) (j := ⟨0, by decide⟩) (a_j := a0) (r_j := r0) (acc := zeroPoly16)
    hAb hStackLen ha0 hr0 zeroPoly16_size (by simpa using hA0) (by simpa using hR0) hU0 ?_
  dsimp only [show (0 : Nat) < 2 by decide, ↓reduceIte]
  set p0 := neonPolyNttMul16 a0 r0
  have hp0Size : p0.size = 256 := by simp [p0, neonPolyNttMul16]
  have hAcc0 : polyAdd16 zeroPoly16 p0 = p0 := polyAdd16_zero_left hp0Size
  rw [hAcc0]
  have hp0Len : (poly16ToBytes p0).length = 512 := by
    rw [poly16ToBytes_eq_vec32 p0 hp0Size]; exact vec32ToBytes_length _
  set s1a := updateSlice stack 11984 (poly16ToBytes p0)
  have hs1aLen : s1a.length = 25792 := (updateSlice_length (by rw [hp0Len]; omega)).trans hStackLen
  set s1 := updateSlice s1a (22528 + 512 * row.val) (poly16ToBytes p0)
  have hs1Len : s1.length = 25792 := (updateSlice_length (by rw [hp0Len]; omega)).trans hs1aLen
  have hs1Pres : ∀ idx < 25792, ¬ (11984 ≤ idx ∧ idx < 12496) →
      ¬ (22528 + 512 * row.val ≤ idx ∧ idx < 22528 + 512 * row.val + 512) → s1[idx]? = stack[idx]? := by
    intro idx hIdx hN1 hN2
    dsimp only [s1, s1a]
    rw [updateSlice_getElem?_of_outside (by rw [hs1aLen, hp0Len]; omega) (by rw [hp0Len]; omega),
        updateSlice_getElem?_of_outside (by rw [hp0Len]; omega) (by rw [hp0Len]; omega)]
  -- j = 1
  refine decaps768_dot_iter (row := row) (j := ⟨1, by decide⟩) (a_j := a1) (r_j := r1) (acc := p0)
    hAb hs1Len ha1 hr1 hp0Size
    (by rw [← hA1]; exact slice_eq_of_pointwise fun i hi => hs1Pres _ (by omega) (by omega) (by omega))
    (by rw [← hR1]; exact slice_eq_of_pointwise fun i hi => hs1Pres _ (by omega) (by omega) (by omega))
    (by dsimp only [s1]; exact updateSlice_slice_eq hp0Len (by rw [hs1aLen]; omega)) ?_
  dsimp only [show (1 : Nat) < 2 by decide, ↓reduceIte]
  set p1 := neonPolyNttMul16 a1 r1
  set acc1 := polyAdd16 p0 p1
  have hp1Size : p1.size = 256 := by simp [p1, neonPolyNttMul16]
  have hAcc1Size : acc1.size = 256 := polyAdd16_size p0 p1
  have hp1Len : (poly16ToBytes p1).length = 512 := by
    rw [poly16ToBytes_eq_vec32 p1 hp1Size]; exact vec32ToBytes_length _
  have hAcc1Len : (poly16ToBytes acc1).length = 512 := by
    rw [poly16ToBytes_eq_vec32 acc1 hAcc1Size]; exact vec32ToBytes_length _
  set s2a := updateSlice s1 11984 (poly16ToBytes p1)
  have hs2aLen : s2a.length = 25792 := (updateSlice_length (by rw [hp1Len]; omega)).trans hs1Len
  set s2 := updateSlice s2a (22528 + 512 * row.val) (poly16ToBytes acc1)
  have hs2Len : s2.length = 25792 := (updateSlice_length (by rw [hAcc1Len]; omega)).trans hs2aLen
  have hs2Pres : ∀ idx < 25792, ¬ (11984 ≤ idx ∧ idx < 12496) →
      ¬ (22528 + 512 * row.val ≤ idx ∧ idx < 22528 + 512 * row.val + 512) → s2[idx]? = stack[idx]? := by
    intro idx hIdx hN1 hN2
    dsimp only [s2, s2a]
    rw [updateSlice_getElem?_of_outside (by rw [hs2aLen, hAcc1Len]; omega) (by rw [hAcc1Len]; omega),
        updateSlice_getElem?_of_outside (by rw [hp1Len]; omega) (by rw [hp1Len]; omega)]
    exact hs1Pres idx hIdx hN1 hN2
  -- j = 2
  refine decaps768_dot_iter (row := row) (j := ⟨2, by decide⟩) (a_j := a2) (r_j := r2) (acc := acc1)
    hAb hs2Len ha2 hr2 hAcc1Size
    (by rw [← hA2]; exact slice_eq_of_pointwise fun i hi => hs2Pres _ (by omega) (by omega) (by omega))
    (by rw [← hR2]; exact slice_eq_of_pointwise fun i hi => hs2Pres _ (by omega) (by omega) (by omega))
    (by dsimp only [s2]; exact updateSlice_slice_eq hAcc1Len (by rw [hs2aLen]; omega)) ?_
  dsimp only [show ¬ ((2 : Nat) < 2) by decide, ↓reduceIte]
  set p2 := neonPolyNttMul16 a2 r2
  have hp2Len : (poly16ToBytes p2).length = 512 := by
    rw [poly16ToBytes_eq_vec32 p2 (by simp [p2, neonPolyNttMul16])]; exact vec32ToBytes_length _
  have hDotEq : polyAdd16 acc1 p2 = reencUDot3Poly a0 a1 a2 r0 r1 r2 := rfl
  have hDotLen : (poly16ToBytes (polyAdd16 acc1 p2)).length = 512 := by
    rw [poly16ToBytes_eq_vec32 _ (polyAdd16_size _ _)]; exact vec32ToBytes_length _
  set s3a := updateSlice s2 11984 (poly16ToBytes p2)
  have hs3aLen : s3a.length = 25792 := (updateSlice_length (by rw [hp2Len]; omega)).trans hs2Len
  refine hCont (updateSlice s3a (22528 + 512 * row.val) (poly16ToBytes (polyAdd16 acc1 p2))) ?_ ?_ ?_
  · exact (updateSlice_length (by rw [hDotLen]; omega)).trans hs3aLen
  · rw [← hDotEq]; exact updateSlice_slice_eq hDotLen (by rw [hs3aLen]; omega)
  · intro idx hIdx hN1 hN2
    rw [updateSlice_getElem?_of_outside (by rw [hs3aLen, hDotLen]; omega) (by rw [hDotLen]; omega)]
    dsimp only [s3a]
    rw [updateSlice_getElem?_of_outside (by rw [hp2Len]; omega) (by rw [hp2Len]; omega)]
    exact hs2Pres idx hIdx hN1 hN2

/-! ## Section 5: Part A.3 — InvNTT (`b284..b309`), Add-`e1`/Barrett (`b310..b311`), & 3-Row Loop (`b275 -> b312`) -/

private theorem barrett_c1024_eq :
    5316993114016037027336470557871834112#128 = dup8x16 1024#16 := by decide +kernel

private theorem barrett_cf2ff_eq :
    323002139300386343124531078118684750591#128 = dup8x16 0xf2ff#16 := by decide +kernel

private theorem hwBarrett_mla_lit (v : BitVec 128) :
    simdMla8h v
      (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 (BitVec.truncate 16 20159#64)))
        5316993114016037027336470557871834112#128) 11)
      323002139300386343124531078118684750591#128 = hwBarrett8h v := by
  rw [barrett_c1024_eq, barrett_cf2ff_eq]; rfl

private theorem bvInsertBits_64_64_or_self_eq_zip1 (a b : BitVec 128) :
    bvInsertBits 64 64 (a ||| a) b = Ntt768SimdBase.simdZip1_2d a b := by
  rw [BitVec.or_self]
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [← BitVec.getLsbD_eq_getElem, bvInsertBits, Ntt768SimdBase.simdZip1_2d, pack2x64, lane64,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h64 : i < 64
  · simp [h64]
  · have hLt : i - 64 < 64 := by omega
    simp [h64, hLt]

private def b285Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) :
    List Val :=
  [ .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val, .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row)),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row + 1)), .int .w64 31498#64,
    .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
    .v128 cst3f0Vec, .v128 323002139300386343124531078118684750591#128,
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 248#64, .int .w64 (ab 0 + 19296#64),
    .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ]

private def b286Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) :
    List Val :=
  [ .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val, .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row)),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row + 1)), .int .w64 31498#64,
    .v128 (dup8x16 3329#16), .v128 (dup8x16 (BitVec.truncate 16 20159#64)),
    .v128 (dup8x16 62209#16),
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 (ab 0 + 19296#64), .int .w64 62209#64, .int .w64 3329#64,
    .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ]

private def b287Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) :
    List Val :=
  [ .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val, .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row)),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row + 1)),
    .v128 cst400Vec, .int .w64 31498#64,
    .v128 (dup8x16 3329#16), .v128 (dup8x16 (BitVec.truncate 16 20159#64)),
    .v128 (dup8x16 62209#16),
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 124#64, .int .w64 (ab 0 + 19296#64),
    .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ]

private def b288Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) :
    List Val :=
  [ .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val, .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 512 * row)),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row + 1)), .int .w64 31498#64,
    .v128 (dup8x16 3329#16), .v128 (dup8x16 (BitVec.truncate 16 20159#64)),
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 (ab 0 + 19296#64), .int .w64 62209#64, .int .w64 3329#64,
    .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ]

/-- Step `b284 -> b285` (4 pure ops, zero memory accesses). -/
private theorem decaps768_b284_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {row : Nat}
    (hDone : Stop (.jump 285 (b285Args ab zetasPtr x29Val row) regs) []) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 284
      (b284Args ab zetasPtr x29Val row) regs [] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun _ => 0#64
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  let sargs0 : List SymVal := (b284Args ab zetasPtr x29Val row).map LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.val
  have hEq : b284Args ab zetasPtr x29Val row = sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp [sargs0, List.map_map, Function.comp_def, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval]
  rw [hEq]
  suffices hMain : (∀ i sb, ([] : List SymBuf)[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch [] m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 284
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (fun _ _ h => nomatch h) [] symBufsMatch_nil
  dsimp only [sargs0, b284Args]
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  intro _ m' hM'
  rcases symBufsMatch_nil_elim hM' with rfl
  refine BufReaches.done _ _ _ _ ?_
  dsimp only [b285Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, evalCorePureOp, argAt, Val.asInt, evalBinOp]
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    ↓reduceDIte, BitVec.zero_or]
  exact hDone

/-- Fold 1 iteration of `b285` (InvNTT layer 2) cache16 pair into `neonInvNttStage16 2 127 true p`. -/
private theorem fold_b285_cache_pair (p : Poly16) (hp : p.size = 256) (c off0 off1 k0 k1 : Nat)
    (hc : c < 16) (hoff0 : off0 = 32 * c) (hoff1 : off1 = 32 * c + 16)
    (hk0 : k0 = 2 * c) (hk1 : k1 = 2 * c + 1)
    {zTbl : BitVec 128} (rest : List (Nat × BitVec 128))
    (hz : zTbl = hwZetaTblLayer2 c) :
    let vLo := polyChunk p k0
    let vHi := polyChunk p k1
    let a := simdTrn1_4s vLo vHi
    let b := simdTrn2_4s vLo vHi
    let sum := simdAdd8h b a
    let diff := simdSub8h b a
    let a' := simdMla8h sum
      (simdSshr8h (simdAdd8h (simdSqdmulh8h sum (dup8x16 (BitVec.truncate 16 20159#64)))
        5316993114016037027336470557871834112#128) 11)
      323002139300386343124531078118684750591#128
    let b' := simdSub8h (simdSshr8h (simdSqdmulh8h diff zTbl) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h diff (simdMul8h zTbl (dup8x16 62209#16))) (dup8x16 3329#16)) 1)
    (off1, simdTrn2_4s a' b') :: (off0, simdTrn1_4s a' b') :: rest =
    (off1, polyChunk (neonInvNttStage16 2 127 true p).1 k1) ::
    (off0, polyChunk (neonInvNttStage16 2 127 true p).1 k0) :: rest := by
  subst hoff0 hoff1 hk0 hk1 hz
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hPair := polyVec128_invNttStage2 hp hc
  simp only [polyChunk, hm0, hm1]
  rw [hwBarrett_mla_lit]
  have hLo : simdTrn1_4s (hwBarrett8h (simdAdd8h (simdTrn2_4s (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))
      (simdTrn1_4s (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))))
      (hwMontMulVec8h (simdSub8h (simdTrn2_4s (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))
      (simdTrn1_4s (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))) (hwZetaTblLayer2 c)) =
      PolyVec128 (neonInvNttStage16 2 127 true p).1 ⟨2 * c, by omega⟩ := (congrArg Prod.fst hPair).symm
  have hHi : simdTrn2_4s (hwBarrett8h (simdAdd8h (simdTrn2_4s (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))
      (simdTrn1_4s (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))))
      (hwMontMulVec8h (simdSub8h (simdTrn2_4s (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))
      (simdTrn1_4s (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))) (hwZetaTblLayer2 c)) =
      PolyVec128 (neonInvNttStage16 2 127 true p).1 ⟨2 * c + 1, by omega⟩ := (congrArg Prod.snd hPair).symm
  dsimp only [hwMontMulVec8h] at hLo hHi
  rw [hLo, hHi]

set_option maxHeartbeats 400000 in
/-- InvNTT Layer 2 (`b285` × 16 iterations -> `b286`), row-independent on `[uPtr (512 B), zetasPtr (256 B)]`. -/
private theorem decaps768_b285_to_b286
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {row : Nat} {p0 : Poly16}
    (hp0 : p0.size = 256)
    (hU : uPtr = ab 0 + BitVec.ofNat 64 (22528 + 512 * row))
    (hDone : Stop (.jump 286 (b286Args ab zetasPtr x29Val row) regs)
      [.init uPtr .full (poly16ToBytes (neonInvNttStage16 2 127 true p0).1),
       .init zetasPtr dqZ zetasAtom.bytes]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 285
      (b285Args ab zetasPtr x29Val row) regs
      [.init uPtr .full (poly16ToBytes p0), .init zetasPtr dqZ zetasAtom.bytes]
      arm64BufRawSem := by
  let sbU : SymBuf := { base := uPtr, len := 512, dq := .full, constBytes := some (poly16ToBytes p0), chunk16 := some (polyChunk p0) }
  let sbZ : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
  let sbufs0 := [sbU, sbZ]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  have hMatch0 : SymBufsMatch sbufs0 [.init uPtr .full (poly16ToBytes p0), .init zetasPtr dqZ zetasAtom.bytes] :=
    symBufsMatch_cons (poly_matches_chunk16 hp0) (symBufsMatch_cons symBuf_matches_zetas symBufsMatch_nil)
  have hU16 : ab 0 + BitVec.ofNat 64 (22528 + 512 * row) + 16#64 = ab 0 + BitVec.ofNat 64 (22544 + 512 * row) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 22528 + 512 * row + 16 = 22544 + 512 * row by omega]
  let sargs0 : List SymVal :=
    [ .ptr 1 134, .ptr 0 16, .ptr 0 16, .val (.int .w64 (BitVec.ofNat 64 (1536 + 1536 * row))),
      .ptr 1 0, .val (.int .w64 1441#64), .val (.int .w64 6144#64),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row))),
      .val (.int .w64 x29Val), .val (.v128 0#128),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
      .val (.int .w64 (ab 0 + 22528#64)), .ptr 0 0,
      .val (.v128 5316993114016037027336470557871834112#128),
      .val (.int .w64 55457#64), .val (.int .w64 (BitVec.ofNat 64 (row + 1))), .val (.int .w64 31498#64),
      .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 62209#16)),
      .val (.v128 cst3f0Vec), .val (.v128 323002139300386343124531078118684750591#128),
      .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
      .val (.int .w64 248#64), .val (.int .w64 (ab 0 + 19296#64)),
      .val (.int .w64 62209#64), .val (.int .w64 3329#64),
      .val (.int .w64 (ab 0 + 11984#64)), .val (.int .w64 20159#64) ]
  have hEq0 : b285Args ab zetasPtr x29Val row = sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp only [b285Args, sargs0, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbZ,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hU, hU16]
  rw [hEq0]
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 285
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ hMatch0
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 0 0 16 0 1 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 1 32 48 2 3 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 2 64 80 4 5 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 3 96 112 6 7 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 4 128 144 8 9 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 5 160 176 10 11 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 6 192 208 12 13 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 7 224 240 14 15 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 8 256 272 16 17 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 9 288 304 18 19 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 10 320 336 20 21 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 11 352 368 22 23 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 12 384 400 24 25 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 13 416 432 26 27 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 14 448 464 28 29 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b285_cache_pair p0 hp0 15 480 496 30 31 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cU, r1, rfl, hMU, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cZ, r2, rfl, hMZ, hR2⟩
  rcases symBufsMatch_nil_elim hR2 with rfl
  have hp1Size : (neonInvNttStage16 2 127 true p0).1.size = 256 :=
    neonInvNttStage16_size hp0 (by decide) (by decide)
  have ⟨uBs', hUEq, hUVal⟩ := buf_eq_poly16ToBytes_of_list (p := (neonInvNttStage16 2 127 true p0).1)
    rfl hp1Size hMU rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  subst hUEq hUVal
  refine BufReaches.done _ _ _ _ ?_
  simp only [b286Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbZ, List.map,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hU, hU16] at hDone ⊢
  exact hDone

/-- Step `b286 -> b287`: loads `cst400Vec` from `ab 0 + 144`. -/
private theorem decaps768_b286_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {row : Nat} {stackHdr : List (BitVec 8)}
    (hLen : stackHdr.length = 160)
    (h144 : (stackHdr.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (hDone : Stop (.jump 287 (b287Args ab zetasPtr x29Val row) regs) [.init (ab 0) .full stackHdr]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 286
      (b286Args ab zetasPtr x29Val row) regs [.init (ab 0) .full stackHdr] arm64BufRawSem := by
  let sb0 : SymBuf := { base := ab 0, len := 160, dq := .full, constBytes := some stackHdr, chunk16 := some (stackChunk16 stackHdr) }
  let sbufs0 := [sb0]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
    allocaMap0_ok (by simp [sbufs0, sb0])
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stackHdr] :=
    symBufsMatch_cons
      (by
        have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16 (base := ab 0) (dq := .full) (bs := stackHdr)
          (f := stackChunk16 stackHdr) (by omega)
          (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode stackHdr k (by omega))
        simpa only [sb0, hLen] using h)
      symBufsMatch_nil
  have hCst400 : stackChunk16 stackHdr 9 = cst400Vec := by
    have hEnc := stackChunk16_encode stackHdr 9 (by omega)
    rw [show 16 * 9 = 144 from rfl, h144] at hEnc
    have hC4 : libcrux_ml_kem_cst16_off400Atom.bytes = Val.encodeLE .w128 (.v128 cst400Vec) := by decide +kernel
    rw [hC4] at hEnc
    have hDec := congrArg (Val.decodeLE .w128) hEnc
    rw [Val.decodeLE_encodeLE .w128 rfl, Val.decodeLE_encodeLE .w128 rfl] at hDec
    exact (Val.v128.inj hDec).symm
  let sargs0 : List SymVal := (b286Args ab zetasPtr x29Val row).map LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.val
  have hEq : b286Args ab zetasPtr x29Val row = sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp [sargs0, List.map_map, Function.comp_def, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval]
  rw [hEq]
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 286
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ hMatch0
  dsimp only [sargs0, b286Args]
  step_decaps_blocks 1 with emptySymMap , allocaMap0 , hSym , hAll
  intro _ m' hM'
  rcases symBufsMatch_cons_elim hM' with ⟨c0, r0, rfl, hM0, hR0⟩
  rcases symBufsMatch_nil_elim hR0 with rfl
  rcases hM0 with ⟨hdr', rfl, _, _, hC0, _, _, _⟩; cases hC0 _ rfl
  refine BufReaches.done _ _ _ _ ?_
  dsimp only [b287Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, evalCorePureOp, argAt, Val.asInt, evalBinOp]
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    ↓reduceDIte, BitVec.zero_or, hCst400]
  exact hDone

/-- Fold 1 iteration of `b287` (InvNTT layer 4) cache16 pair into `neonInvNttStage16 4 63 false p`. -/
private theorem fold_b287_cache_pair (p : Poly16) (hp : p.size = 256) (c off0 off1 k0 k1 : Nat)
    (hc : c < 16) (hoff0 : off0 = 32 * c) (hoff1 : off1 = 32 * c + 16)
    (hk0 : k0 = 2 * c) (hk1 : k1 = 2 * c + 1)
    {zTbl : BitVec 128} (rest : List (Nat × BitVec 128))
    (hz : zTbl = hwZetaTblLayer4 c) :
    let vLo := polyChunk p k0
    let vHi := polyChunk p k1
    let a := Ntt768SimdBase.simdZip1_2d vLo vHi
    let b := Ntt768SimdBase.simdZip2_2d vLo vHi
    let a' := simdAdd8h b a
    let b' := simdSub8h (simdSshr8h (simdSqdmulh8h (simdSub8h b a) zTbl) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h b a) (simdMul8h zTbl (dup8x16 62209#16))) (dup8x16 3329#16)) 1)
    (off1, Ntt768SimdBase.simdZip2_2d a' b') :: (off0, bvInsertBits 64 64 (a' ||| a') b') :: rest =
    (off1, polyChunk (neonInvNttStage16 4 63 false p).1 k1) ::
    (off0, polyChunk (neonInvNttStage16 4 63 false p).1 k0) :: rest := by
  subst hoff0 hoff1 hk0 hk1 hz
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hPair := polyVec128_invNttStage4 hp hc
  simp only [polyChunk, hm0, hm1]
  rw [bvInsertBits_64_64_or_self_eq_zip1]
  have hLo : Ntt768SimdBase.simdZip1_2d (simdAdd8h (Ntt768SimdBase.simdZip2_2d (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))
      (Ntt768SimdBase.simdZip1_2d (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩)))
      (hwMontMulVec8h (simdSub8h (Ntt768SimdBase.simdZip2_2d (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))
      (Ntt768SimdBase.simdZip1_2d (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))) (hwZetaTblLayer4 c)) =
      PolyVec128 (neonInvNttStage16 4 63 false p).1 ⟨2 * c, by omega⟩ := (congrArg Prod.fst hPair).symm
  have hHi : Ntt768SimdBase.simdZip2_2d (simdAdd8h (Ntt768SimdBase.simdZip2_2d (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))
      (Ntt768SimdBase.simdZip1_2d (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩)))
      (hwMontMulVec8h (simdSub8h (Ntt768SimdBase.simdZip2_2d (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))
      (Ntt768SimdBase.simdZip1_2d (PolyVec128 p ⟨2 * c, by omega⟩) (PolyVec128 p ⟨2 * c + 1, by omega⟩))) (hwZetaTblLayer4 c)) =
      PolyVec128 (neonInvNttStage16 4 63 false p).1 ⟨2 * c + 1, by omega⟩ := (congrArg Prod.snd hPair).symm
  dsimp only [hwMontMulVec8h] at hLo hHi
  rw [hLo, hHi]

set_option maxHeartbeats 400000 in
/-- InvNTT Layer 4 (`b287` × 16 iterations -> `b288`), row-independent on `[uPtr (512 B), zetasPtr (256 B)]`. -/
private theorem decaps768_b287_to_b288
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {row : Nat} {p1 : Poly16}
    (hp1 : p1.size = 256)
    (hU : uPtr = ab 0 + BitVec.ofNat 64 (22528 + 512 * row))
    (hDone : Stop (.jump 288 (b288Args ab zetasPtr x29Val row) regs)
      [.init uPtr .full (poly16ToBytes (neonInvNttStage16 4 63 false p1).1),
       .init zetasPtr dqZ zetasAtom.bytes]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 287
      (b287Args ab zetasPtr x29Val row) regs
      [.init uPtr .full (poly16ToBytes p1), .init zetasPtr dqZ zetasAtom.bytes]
      arm64BufRawSem := by
  let sbU : SymBuf := { base := uPtr, len := 512, dq := .full, constBytes := some (poly16ToBytes p1), chunk16 := some (polyChunk p1) }
  let sbZ : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
  let sbufs0 := [sbU, sbZ]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  have hMatch0 : SymBufsMatch sbufs0 [.init uPtr .full (poly16ToBytes p1), .init zetasPtr dqZ zetasAtom.bytes] :=
    symBufsMatch_cons (poly_matches_chunk16 hp1) (symBufsMatch_cons symBuf_matches_zetas symBufsMatch_nil)
  have hU16 : ab 0 + BitVec.ofNat 64 (22528 + 512 * row) + 16#64 = ab 0 + BitVec.ofNat 64 (22544 + 512 * row) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 22528 + 512 * row + 16 = 22544 + 512 * row by omega]
  let sargs0 : List SymVal :=
    [ .ptr 1 134, .ptr 0 16, .ptr 0 16, .val (.int .w64 (BitVec.ofNat 64 (1536 + 1536 * row))),
      .ptr 1 0, .val (.int .w64 1441#64), .val (.int .w64 6144#64),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row))),
      .val (.int .w64 x29Val), .val (.v128 0#128),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
      .val (.int .w64 (ab 0 + 22528#64)), .ptr 0 0,
      .val (.v128 5316993114016037027336470557871834112#128),
      .val (.int .w64 55457#64), .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
      .val (.v128 cst400Vec), .val (.int .w64 31498#64),
      .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 (BitVec.truncate 16 20159#64))),
      .val (.v128 (dup8x16 62209#16)),
      .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
      .val (.int .w64 124#64), .val (.int .w64 (ab 0 + 19296#64)),
      .val (.int .w64 62209#64), .val (.int .w64 3329#64),
      .val (.int .w64 (ab 0 + 11984#64)), .val (.int .w64 20159#64) ]
  have hEq0 : b287Args ab zetasPtr x29Val row = sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp only [b287Args, sargs0, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbZ,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hU, hU16]
  rw [hEq0]
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 287
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ hMatch0
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 0 0 16 0 1 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 1 32 48 2 3 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 2 64 80 4 5 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 3 96 112 6 7 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 4 128 144 8 9 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 5 160 176 10 11 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 6 192 208 12 13 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 7 224 240 14 15 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 8 256 272 16 17 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 9 288 304 18 19 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 10 320 336 20 21 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 11 352 368 22 23 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 12 384 400 24 25 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 13 416 432 26 27 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 14 448 464 28 29 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  step_decaps_blocks 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  rw [fold_b287_cache_pair p1 hp1 15 480 496 30 31 (by decide) rfl rfl rfl rfl]; rotate_left; decide +kernel
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cU, r1, rfl, hMU, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cZ, r2, rfl, hMZ, hR2⟩
  rcases symBufsMatch_nil_elim hR2 with rfl
  have hp2Size : (neonInvNttStage16 4 63 false p1).1.size = 256 :=
    neonInvNttStage16_size hp1 (by decide) (by decide)
  have ⟨uBs', hUEq, hUVal⟩ := buf_eq_poly16ToBytes_of_list (p := (neonInvNttStage16 4 63 false p1).1)
    rfl hp2Size hMU rfl
  rcases hMZ with ⟨zBs', rfl, _, _, hCZ, _, _, _⟩; cases hCZ _ rfl
  subst hUEq hUVal
  refine BufReaches.done _ _ _ _ ?_
  simp only [b288Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbZ, List.map,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hU, hU16] at hDone ⊢
  exact hDone

/-! ### InvNTT Stages 3..8 (`b288..b309 -> b310`, 22 straight-line blocks) -/

private theorem invV0_eq_polyChunk (p : Poly16) (k : Nat) : invV 0 p k = polyChunk p k := by
  simp only [invV, invStage, invStage0, polyChunk, LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.get_ofFn]

private theorem invV_8_eq_polyChunk {p0 : Poly16} (hp0 : p0.size = 256) (k : Nat) (hk : k < 32) :
    let p1 := (neonInvNttStage16 2 127 true p0).1
    let p2 := (neonInvNttStage16 4 63 false p1).1
    invV 8 p2 k = polyChunk (neonInvNttMontgomery16 p0) k := by
  intro p1 p2
  have hp1 : p1.size = 256 := neonInvNttStage16_size hp0 (by decide) (by decide)
  have hFull := hwInvNttFull_polyVec128 hp0
    (v1 := PolyVec128 p1) (v2 := PolyVec128 p2)
    (fun c hc => polyVec128_invNttStage2 hp0 hc)
    (fun c hc => polyVec128_invNttStage4 hp1 hc)
  have hAt := congrFun hFull ⟨k, hk⟩
  have hm : k % 32 = k := Nat.mod_eq_of_lt hk
  simpa only [invV, invStage, invStage0, invStage3, invStage4, invStage5, invStage6, invStage7, invStage8,
    polyChunk, hm, hwInvNttTailVecs] using hAt

private theorem hwStage3_add_rule (blk : Fin 16) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    simdAdd8h (s.get ⟨(2 * blk.val) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨(2 * blk.val + 1) % 32, Nat.mod_lt _ (by decide)⟩) =
    (hwStage3 s).get ⟨(2 * blk.val) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases blk with ⟨b, hb⟩
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

private theorem hwStage3_sub_rule (blk : Fin 16) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwMontMulTwisted8h (simdSub8h (s.get ⟨(2 * blk.val + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨(2 * blk.val) % 32, Nat.mod_lt _ (by decide)⟩)) (31 - blk.val) =
    (hwStage3 s).get ⟨(2 * blk.val + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases blk with ⟨b, hb⟩
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

private theorem hwStage4_add_rule (blk : Fin 8) (off : Fin 2) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwBarrett8h (simdAdd8h (s.get ⟨(4 * blk.val + off.val + 2) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨(4 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩)) =
    (hwStage4 s).get ⟨(4 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases blk with ⟨b, hb⟩; rcases off with ⟨o, ho⟩
  match b, hb, o, ho with
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ | 3, _, 0, _ | 3, _, 1, _
  | 4, _, 0, _ | 4, _, 1, _ | 5, _, 0, _ | 5, _, 1, _ | 6, _, 0, _ | 6, _, 1, _ | 7, _, 0, _ | 7, _, 1, _ => rfl
  | _ + 8, h, _, _ => exact absurd h (by omega)
  | _, _, _ + 2, h => exact absurd h (by omega)

private theorem hwStage4_sub_rule (blk : Fin 8) (off : Fin 2) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwMontMulTwisted8h (simdSub8h (s.get ⟨(4 * blk.val + off.val + 2) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨(4 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩)) (15 - blk.val) =
    (hwStage4 s).get ⟨(4 * blk.val + off.val + 2) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases blk with ⟨b, hb⟩; rcases off with ⟨o, ho⟩
  match b, hb, o, ho with
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ | 3, _, 0, _ | 3, _, 1, _
  | 4, _, 0, _ | 4, _, 1, _ | 5, _, 0, _ | 5, _, 1, _ | 6, _, 0, _ | 6, _, 1, _ | 7, _, 0, _ | 7, _, 1, _ => rfl
  | _ + 8, h, _, _ => exact absurd h (by omega)
  | _, _, _ + 2, h => exact absurd h (by omega)

private theorem hwStage5_add_rule (blk : Fin 4) (off : Fin 4) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwBarrett8h (simdAdd8h (s.get ⟨(8 * blk.val + off.val + 4) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨(8 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩)) =
    (hwStage5 s).get ⟨(8 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases blk with ⟨b, hb⟩; rcases off with ⟨o, ho⟩
  match b, hb, o, ho with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  | _ + 4, h, _, _ => exact absurd h (by omega)
  | _, _, _ + 4, h => exact absurd h (by omega)

private theorem hwStage5_sub_rule (blk : Fin 4) (off : Fin 4) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwMontMulTwisted8h (simdSub8h (s.get ⟨(8 * blk.val + off.val + 4) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨(8 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩)) (7 - blk.val) =
    (hwStage5 s).get ⟨(8 * blk.val + off.val + 4) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases blk with ⟨b, hb⟩; rcases off with ⟨o, ho⟩
  match b, hb, o, ho with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  | _ + 4, h, _, _ => exact absurd h (by omega)
  | _, _, _ + 4, h => exact absurd h (by omega)

private theorem hwStage6_add_rule (blk : Fin 2) (off : Fin 8) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwBarrett8h (simdAdd8h (s.get ⟨(16 * blk.val + off.val + 8) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨(16 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩)) =
    (hwStage6 s).get ⟨(16 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases blk with ⟨b, hb⟩; rcases off with ⟨o, ho⟩
  match b, hb, o, ho with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _ => rfl
  | _ + 2, h, _, _ => exact absurd h (by omega)
  | _, _, _ + 8, h => exact absurd h (by omega)

private theorem hwStage6_sub_rule (blk : Fin 2) (off : Fin 8) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwMontMulTwisted8h (simdSub8h (s.get ⟨(16 * blk.val + off.val + 8) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨(16 * blk.val + off.val) % 32, Nat.mod_lt _ (by decide)⟩)) (3 - blk.val) =
    (hwStage6 s).get ⟨(16 * blk.val + off.val + 8) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases blk with ⟨b, hb⟩; rcases off with ⟨o, ho⟩
  match b, hb, o, ho with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _ => rfl
  | _ + 2, h, _, _ => exact absurd h (by omega)
  | _, _, _ + 8, h => exact absurd h (by omega)

private theorem hwStage7_add_rule (off : Fin 16) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwBarrett8h (simdAdd8h (s.get ⟨(off.val + 16) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨off.val % 32, Nat.mod_lt _ (by decide)⟩)) =
    (hwStage7 s).get ⟨off.val % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases off with ⟨o, ho⟩
  match o, ho with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

private theorem hwStage7_sub_rule (off : Fin 16) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwMontMulTwisted8h (simdSub8h (s.get ⟨(off.val + 16) % 32, Nat.mod_lt _ (by decide)⟩)
      (s.get ⟨off.val % 32, Nat.mod_lt _ (by decide)⟩)) 1 =
    (hwStage7 s).get ⟨(off.val + 16) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases off with ⟨o, ho⟩
  match o, ho with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

private theorem hwStage8_get_rule (i : Fin 32) (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwBarrett8h (s.get ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩) =
    (hwStage8Barrett s).get ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩ := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
  | _ + 32, h => exact absurd h (by omega)

private theorem inv_const128_202 : 1048859969757069804220670949892686026#128 = dup8x16 202#16 := by decide +kernel
private theorem inv_const128_182 : 945012447998944081030505509309251766#128 = dup8x16 182#16 := by decide +kernel
private theorem inv_const128_65406 : 339612550405598552548798040340005060478#128 = dup8x16 65406#16 := by decide +kernel
private theorem inv_const128_65331 : 339223122199005581086834919937817182003#128 = dup8x16 65331#16 := by decide +kernel
private theorem inv_const128_65365 : 339399662985994394816258201186809020245#128 = dup8x16 65365#16 := by decide +kernel

private theorem fold_hwBarrett8h_norm (v : BitVec 128) :
    simdMla8h v
      (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
      (dup8x16 0xf2ff#16) = hwBarrett8h v := rfl

private theorem fold_invMont_rule (k : Nat) (z tw : BitVec 16)
    (hz : z = hwMontZeta k) (htw : tw = hwMontZetaTw k) :
    ∀ v : BitVec 128,
      simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 z)) 1)
        (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 tw)) (dup8x16 3329#16)) 1) =
      hwMontMulTwisted8h v k := by
  subst hz htw; intro v; rfl

private theorem simdAdd8h_comm_local (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro l; simp only [lane16_simdAdd8h, BitVec.add_comm]

private theorem fold_invSt_add_comm {a b c : BitVec 128} (h : simdAdd8h a b = c) :
    simdAdd8h b a = c := (simdAdd8h_comm_local b a).trans h

private theorem fold_invSt_barrett_comm {a b c : BitVec 128} (h : hwBarrett8h (simdAdd8h a b) = c) :
    hwBarrett8h (simdAdd8h b a) = c := (congrArg hwBarrett8h (simdAdd8h_comm_local b a)).trans h

section InvNttSimpBuilder
open Lean Elab Tactic Meta

private meta def mkInvNttSimpCtx (pExpr : Expr) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for nm in #[``barrett_c1024_eq, ``barrett_cf2ff_eq, ``inv_const128_202, ``inv_const128_182,
      ``inv_const128_65406, ``inv_const128_65331, ``inv_const128_65365,
      ``BitVec.or_self, ``fold_hwBarrett8h_norm] do
    thms ← thms.addConst nm
  let addTrunc16 (thms : SimpTheorems) (tag : String) (v : Nat) : MetaM SimpTheorems := do
    let lhs := mkApp3 (mkConst ``BitVec.truncate) (mkRawNatLit 64) (mkRawNatLit 16)
      (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit v))
    let rhs := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 16) (mkRawNatLit (v % 65536))
    let pf ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
    thms.add (.other (Name.mkSimple tag)) #[] pf
  for v in #[20159, 3329, 62209, 1441, 55457] do
    thms ← addTrunc16 thms s!"tr16_c_{v}" v
  -- 31 hwMontMulTwisted8h rules (k = 1..31)
  let montTbl : Array (Nat × Nat × Nat) := #[
    (1, 64778, 31498), (2, 65177, 14745), (3, 64019, 787), (4, 1493, 13525),
    (5, 1422, 53134), (6, 287, 28191), (7, 202, 48842), (8, 65365, 44629),
    (9, 622, 27758), (10, 1577, 61737), (11, 182, 49846), (12, 962, 10690),
    (13, 64334, 1358), (14, 64062, 54334), (15, 1468, 31164), (16, 573, 59709),
    (17, 64211, 17363), (18, 264, 39176), (19, 383, 36479), (20, 64707, 5571),
    (21, 1458, 64434), (22, 63934, 21438), (23, 65406, 39294), (24, 64855, 37463),
    (25, 1017, 24313), (26, 732, 55004), (27, 608, 8800), (28, 63994, 18426),
    (29, 411, 8859), (30, 65331, 26675), (31, 63965, 49373)]
  for (k, z, tw) in montTbl do
    thms ← addTrunc16 thms s!"tr16_z_{k}" z
    thms ← addTrunc16 thms s!"tr16_tw_{k}" tw
    let kE := mkRawNatLit k
    let zE := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 16) (mkRawNatLit z)
    let twE := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 16) (mkRawNatLit tw)
    let pf := mkAppN (mkConst ``fold_invMont_rule) #[kE, zE, twE, ← mkEqRefl zE, ← mkEqRefl twE]
    thms ← thms.add (.other (Name.mkSimple s!"invMont_{k}")) #[] pf
  let mkInvV (s i : Nat) : Expr := mkApp3 (mkConst ``invV) (mkRawNatLit s) pExpr (mkRawNatLit i)
  let mkInvSt (s : Nat) : Expr := mkApp2 (mkConst ``invStage) (mkRawNatLit s) pExpr
  let mkFinLit (n v : Nat) : MetaM Expr := do
    let vE := mkRawNatLit v
    let nE := mkRawNatLit n
    let hLt ← mkDecideProof (← mkAppM ``LT.lt #[vE, nE])
    return mkApp3 (mkConst ``Fin.mk) nE vE hLt
  let addEq (thms : SimpTheorems) (tag : String) (lhs rhs : Expr) (pf : Expr) : MetaM SimpTheorems := do
    let ty ← mkEq lhs rhs
    let pfTyped ← mkExpectedTypeHint pf ty
    thms.add (.other (Name.mkSimple tag)) #[] pfTyped
  -- Stage 3 (step=1, no Barrett, s0=0 -> s1=3)
  let st0E := mkInvSt 0
  for blk in [:16] do
    let lo := 2 * blk; let hi := lo + 1; let k := 31 - blk
    let vLo := mkInvV 0 lo; let vHi := mkInvV 0 hi
    let blkF ← mkFinLit 16 blk
    let lhsA := mkApp2 (mkConst ``simdAdd8h) vLo vHi
    let rhsA := mkInvV 3 lo
    let pfA := mkApp2 (mkConst ``hwStage3_add_rule) blkF st0E
    thms ← addEq thms s!"st3_a_{lo}" lhsA rhsA pfA
    let pfATyped ← mkExpectedTypeHint pfA (← mkEq lhsA rhsA)
    thms ← addEq thms s!"st3_ac_{lo}" (mkApp2 (mkConst ``simdAdd8h) vHi vLo) rhsA
      (mkAppN (mkConst ``fold_invSt_add_comm) #[vLo, vHi, rhsA, pfATyped])
    let lhsS := mkApp2 (mkConst ``hwMontMulTwisted8h) (mkApp2 (mkConst ``simdSub8h) vHi vLo) (mkRawNatLit k)
    let rhsS := mkInvV 3 hi
    let pfS := mkApp2 (mkConst ``hwStage3_sub_rule) blkF st0E
    thms ← addEq thms s!"st3_s_{hi}" lhsS rhsS pfS
  -- Stage 4 (step=2, s0=3 -> s1=4)
  let st3E := mkInvSt 3
  for blk in [:8] do
    let blkF ← mkFinLit 8 blk; let k := 15 - blk
    for off in [:2] do
      let offF ← mkFinLit 2 off; let lo := 4 * blk + off; let hi := lo + 2
      let vLo := mkInvV 3 lo; let vHi := mkInvV 3 hi
      let lhsA := mkApp (mkConst ``hwBarrett8h) (mkApp2 (mkConst ``simdAdd8h) vHi vLo)
      let rhsA := mkInvV 4 lo
      let pfA := mkApp3 (mkConst ``hwStage4_add_rule) blkF offF st3E
      thms ← addEq thms s!"st4_a_{lo}" lhsA rhsA pfA
      let pfATyped ← mkExpectedTypeHint pfA (← mkEq lhsA rhsA)
      thms ← addEq thms s!"st4_ac_{lo}" (mkApp (mkConst ``hwBarrett8h) (mkApp2 (mkConst ``simdAdd8h) vLo vHi)) rhsA
        (mkAppN (mkConst ``fold_invSt_barrett_comm) #[vHi, vLo, rhsA, pfATyped])
      let lhsS := mkApp2 (mkConst ``hwMontMulTwisted8h) (mkApp2 (mkConst ``simdSub8h) vHi vLo) (mkRawNatLit k)
      let rhsS := mkInvV 4 hi
      thms ← addEq thms s!"st4_s_{hi}" lhsS rhsS (mkApp3 (mkConst ``hwStage4_sub_rule) blkF offF st3E)
  -- Stage 5 (step=4, s0=4 -> s1=5)
  let st4E := mkInvSt 4
  for blk in [:4] do
    let blkF ← mkFinLit 4 blk; let k := 7 - blk
    for off in [:4] do
      let offF ← mkFinLit 4 off; let lo := 8 * blk + off; let hi := lo + 4
      let vLo := mkInvV 4 lo; let vHi := mkInvV 4 hi
      let lhsA := mkApp (mkConst ``hwBarrett8h) (mkApp2 (mkConst ``simdAdd8h) vHi vLo)
      let rhsA := mkInvV 5 lo
      let pfA := mkApp3 (mkConst ``hwStage5_add_rule) blkF offF st4E
      thms ← addEq thms s!"st5_a_{lo}" lhsA rhsA pfA
      let pfATyped ← mkExpectedTypeHint pfA (← mkEq lhsA rhsA)
      thms ← addEq thms s!"st5_ac_{lo}" (mkApp (mkConst ``hwBarrett8h) (mkApp2 (mkConst ``simdAdd8h) vLo vHi)) rhsA
        (mkAppN (mkConst ``fold_invSt_barrett_comm) #[vHi, vLo, rhsA, pfATyped])
      let lhsS := mkApp2 (mkConst ``hwMontMulTwisted8h) (mkApp2 (mkConst ``simdSub8h) vHi vLo) (mkRawNatLit k)
      let rhsS := mkInvV 5 hi
      thms ← addEq thms s!"st5_s_{hi}" lhsS rhsS (mkApp3 (mkConst ``hwStage5_sub_rule) blkF offF st4E)
  -- Stage 6 (step=8, s0=5 -> s1=6)
  let st5E := mkInvSt 5
  for blk in [:2] do
    let blkF ← mkFinLit 2 blk; let k := 3 - blk
    for off in [:8] do
      let offF ← mkFinLit 8 off; let lo := 16 * blk + off; let hi := lo + 8
      let vLo := mkInvV 5 lo; let vHi := mkInvV 5 hi
      let lhsA := mkApp (mkConst ``hwBarrett8h) (mkApp2 (mkConst ``simdAdd8h) vHi vLo)
      let rhsA := mkInvV 6 lo
      let pfA := mkApp3 (mkConst ``hwStage6_add_rule) blkF offF st5E
      thms ← addEq thms s!"st6_a_{lo}" lhsA rhsA pfA
      let pfATyped ← mkExpectedTypeHint pfA (← mkEq lhsA rhsA)
      thms ← addEq thms s!"st6_ac_{lo}" (mkApp (mkConst ``hwBarrett8h) (mkApp2 (mkConst ``simdAdd8h) vLo vHi)) rhsA
        (mkAppN (mkConst ``fold_invSt_barrett_comm) #[vHi, vLo, rhsA, pfATyped])
      let lhsS := mkApp2 (mkConst ``hwMontMulTwisted8h) (mkApp2 (mkConst ``simdSub8h) vHi vLo) (mkRawNatLit k)
      let rhsS := mkInvV 6 hi
      thms ← addEq thms s!"st6_s_{hi}" lhsS rhsS (mkApp3 (mkConst ``hwStage6_sub_rule) blkF offF st5E)
  -- Stage 7 (step=16, s0=6 -> s1=7)
  let st6E := mkInvSt 6
  for off in [:16] do
    let offF ← mkFinLit 16 off; let lo := off; let hi := lo + 16
    let vLo := mkInvV 6 lo; let vHi := mkInvV 6 hi
    let lhsA := mkApp (mkConst ``hwBarrett8h) (mkApp2 (mkConst ``simdAdd8h) vHi vLo)
    let rhsA := mkInvV 7 lo
    let pfA := mkApp2 (mkConst ``hwStage7_add_rule) offF st6E
    thms ← addEq thms s!"st7_a_{lo}" lhsA rhsA pfA
    let pfATyped ← mkExpectedTypeHint pfA (← mkEq lhsA rhsA)
    thms ← addEq thms s!"st7_ac_{lo}" (mkApp (mkConst ``hwBarrett8h) (mkApp2 (mkConst ``simdAdd8h) vLo vHi)) rhsA
      (mkAppN (mkConst ``fold_invSt_barrett_comm) #[vHi, vLo, rhsA, pfATyped])
    let lhsS := mkApp2 (mkConst ``hwMontMulTwisted8h) (mkApp2 (mkConst ``simdSub8h) vHi vLo) (mkRawNatLit 1)
    let rhsS := mkInvV 7 hi
    thms ← addEq thms s!"st7_s_{hi}" lhsS rhsS (mkApp2 (mkConst ``hwStage7_sub_rule) offF st6E)
  -- Stage 8 (final Barrett on all 32 vectors)
  let st7E := mkInvSt 7
  for i in [:32] do
    let iF ← mkFinLit 32 i
    let lhs := mkApp (mkConst ``hwBarrett8h) (mkInvV 7 i)
    let rhs := mkInvV 8 i
    thms ← addEq thms s!"st8_{i}" lhs rhs (mkApp2 (mkConst ``hwStage8_get_rule) iF st7E)
  Simp.mkContext (config := { decide := false, zeta := false, beta := false, eta := false, iota := false, proj := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

end InvNttSimpBuilder

local elab "step_decaps_invntt " nLit:num " , " pTerm:term " with " symMapE:term " , " allocaMapE:term " , "
    hSymE:term " , " hAllocaE:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let blocksArr ← extractDecapsBlocksArray
    let pE ← Lean.Elab.Tactic.elabTerm pTerm none
    let sm ← Lean.Elab.Tactic.elabTerm symMapE none
    let am ← Lean.Elab.Tactic.elabTerm allocaMapE none
    let hs ← Lean.Elab.Tactic.elabTerm hSymE none
    let ha ← Lean.Elab.Tactic.elabTerm hAllocaE none
    let ctx ← mkInvNttSimpCtx pE
    for _ in [:nLit.getNat] do
      stepOneDecapsBlock blocksArr sm am hs ha (some (ctx, #[``invV]))

private theorem fold_or_zero_evalBinOp (v : BitVec 64) :
    evalBinOp BinOp.or W.w64
      (Val.asInt W.w64 (argAt ((fun x => evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (CorePureOp.const W.w64 0#64) [] :: x) ((fun x => Val.int W.w64 v :: x) [])) 0))
      (Val.asInt W.w64 (argAt ((fun x => evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (CorePureOp.const W.w64 0#64) [] :: x) ((fun x => Val.int W.w64 v :: x) [])) 1)) = v := by
  simp [evalBinOp, evalCorePureOp, argAt, Val.asInt]

private def invSbufs0 (ab : AllocaId → BitVec 64) (uPtr : BitVec 64) (stack2384 : List (BitVec 8))
    (p2 : Poly16) : List SymBuf :=
  [{ base := ab 0, len := 2384, dq := .full, constBytes := some stack2384, chunk16 := some (stackChunk16 stack2384) },
   { base := uPtr, len := 512, dq := .full, constBytes := some (poly16ToBytes p2), chunk16 := some (invV 0 p2) }]

private def invSbufs (ab : AllocaId → BitVec 64) (uPtr : BitVec 64) (stack2384 : List (BitVec 8))
    (p2 : Poly16) (c0 cU : List (Nat × BitVec 128)) : List SymBuf :=
  [{ base := ab 0, len := 2384, chunk16 := some (stackChunk16 stack2384), cache16 := c0 },
   { base := uPtr, len := 512, chunk16 := some (invV 0 p2), cache16 := cU }]

private def invSargs_288 (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) : List SymVal :=
  [ .val (.int .w64 (zetasPtr + 134#64)),
    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row))),
    .val (.int .w64 (BitVec.ofNat 64 (1536 + 1536 * row))),
    .val (.int .w64 zetasPtr), .val (.int .w64 1441#64), .val (.int .w64 6144#64),
    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row))),
    .val (.int .w64 x29Val), .val (.v128 0#128),
    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
    .val (.int .w64 (ab 0 + 22528#64)), .ptr 1 0,
    .val (.v128 5316993114016037027336470557871834112#128),
    .val (.int .w64 55457#64), .val (.int .w64 (BitVec.ofNat 64 (row + 1))), .val (.int .w64 31498#64),
    .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 (BitVec.truncate 16 20159#64))),
    .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
    .val (.int .w64 (ab 0 + 19296#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
    .val (.int .w64 (ab 0 + 11984#64)), .val (.int .w64 20159#64) ]

private def invC0_292 (p2 : Poly16) : List (Nat × BitVec 128) :=
  [(2320, invV 3 p2 30), (2368, invV 3 p2 29), (2336, invV 3 p2 28), (2304, invV 3 p2 25),
   (2208, invV 3 p2 27), (2224, invV 3 p2 24), (2128, invV 3 p2 26)]

private def invCU_292 (p2 : Poly16) : List (Nat × BitVec 128) :=
  [(368, invV 3 p2 23), (352, invV 3 p2 22), (336, invV 3 p2 21), (320, invV 3 p2 20),
   (304, invV 3 p2 19), (288, invV 3 p2 18), (272, invV 3 p2 17), (256, invV 3 p2 16),
   (240, invV 3 p2 15), (224, invV 3 p2 14), (208, invV 3 p2 13), (192, invV 3 p2 12),
   (144, invV 3 p2 9), (128, invV 3 p2 8), (176, invV 3 p2 11), (160, invV 3 p2 10), (112, invV 3 p2 7),
   (96, invV 3 p2 6), (80, invV 3 p2 5), (64, invV 3 p2 4), (48, invV 3 p2 3), (16, invV 3 p2 1),
   (0, invV 3 p2 0), (32, invV 3 p2 2)]

private def invSargs_292 (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) (p2 : Poly16) : List SymVal :=
  [SymVal.val (Val.int W.w64 16#64), SymVal.val (Val.int W.w64 (zetasPtr + 134#64)),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (1536 + 1536 * row))), SymVal.val (Val.int W.w64 zetasPtr),
   SymVal.val (Val.int W.w64 1441#64), SymVal.val (Val.int W.w64 6144#64),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row))),
   SymVal.val (Val.int W.w64 x29Val), SymVal.val (Val.v128 0#128),
   SymVal.val (Val.v128 (simdMul8h (simdSub8h (invV 3 p2 3) (invV 3 p2 1)) (dup8x16 31164#16))),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 22528#64)), SymVal.ptr 1 0,
   SymVal.val (Val.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 3 p2 3) (invV 3 p2 1)) (dup8x16 20159#16)) (dup8x16 1024#16))),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdSub8h (invV 3 p2 2) (invV 3 p2 0)) (dup8x16 1468#16))),
   SymVal.val (Val.v128 (dup8x16 1024#16)),
   SymVal.val (Val.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 3 p2 2) (invV 3 p2 0)) (dup8x16 20159#16)) (dup8x16 1024#16))),
   SymVal.val (Val.v128 (simdAdd8h (invV 3 p2 6) (invV 3 p2 4))), SymVal.val (Val.int W.w64 55457#64),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (row + 1))), SymVal.val (Val.v128 (dup8x16 1024#16)),
   SymVal.val (Val.int W.w64 31498#64), SymVal.val (Val.v128 (simdAdd8h (invV 3 p2 3) (invV 3 p2 1))),
   SymVal.val (Val.v128 (simdAdd8h (invV 3 p2 2) (invV 3 p2 0))), SymVal.val (Val.v128 (dup8x16 3329#16)),
   SymVal.val (Val.v128 (dup8x16 20159#16)), SymVal.val (Val.v128 (invV 3 p2 31)),
   SymVal.val (Val.v128 (simdAdd8h (invV 3 p2 7) (invV 3 p2 5))), SymVal.val (Val.v128 (dup8x16 31164#16)),
   SymVal.val (Val.v128 (simdSub8h (invV 3 p2 6) (invV 3 p2 4))),
   SymVal.val (Val.v128 (simdSub8h (invV 3 p2 7) (invV 3 p2 5))),
   SymVal.val (Val.v128 (simdSub8h (invV 3 p2 2) (invV 3 p2 0))),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdSub8h (invV 3 p2 3) (invV 3 p2 1)) (dup8x16 1468#16))),
   SymVal.val (Val.v128 (dup8x16 54334#16)), SymVal.val (Val.v128 (dup8x16 64062#16)),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 19296#64)), SymVal.val (Val.int W.w64 62209#64),
   SymVal.val (Val.int W.w64 3329#64), SymVal.val (Val.int W.w64 (ab 0 + 11984#64)),
   SymVal.val (Val.int W.w64 20159#64)]

private def invC0_296 (p2 : Poly16) : List (Nat × BitVec 128) :=
  [(2224, invV 4 p2 27), (2064, invV 4 p2 24), (2304, invV 4 p2 26), (2080, invV 4 p2 25),
   (1984, invV 4 p2 23), (2048, invV 4 p2 22), (2096, invV 4 p2 19), (2016, invV 4 p2 16),
   (2000, invV 4 p2 15), (2272, invV 4 p2 18), (2160, invV 4 p2 14), (2176, invV 4 p2 10),
   (2192, invV 4 p2 11), (2240, invV 4 p2 8), (2144, invV 4 p2 1), (2112, invV 4 p2 0),
   (2256, invV 4 p2 6), (2288, invV 4 p2 2), (2352, invV 4 p2 3), (2320, invV 3 p2 30),
   (2368, invV 3 p2 29), (2336, invV 3 p2 28), (2208, invV 3 p2 27), (2128, invV 3 p2 26)]

private def invCU_296 (p2 : Poly16) : List (Nat × BitVec 128) :=
  [(480, invV 3 p2 30), (464, invV 3 p2 29), (448, invV 3 p2 28), (432, invV 3 p2 27),
   (416, invV 3 p2 26), (400, invV 3 p2 25), (384, invV 3 p2 24), (496, invV 3 p2 31),
   (368, invV 3 p2 23), (352, invV 3 p2 22), (336, invV 3 p2 21), (320, invV 3 p2 20),
   (304, invV 3 p2 19), (288, invV 3 p2 18), (272, invV 3 p2 17), (256, invV 3 p2 16),
   (240, invV 3 p2 15), (224, invV 3 p2 14), (208, invV 3 p2 13), (192, invV 3 p2 12),
   (144, invV 3 p2 9), (128, invV 3 p2 8), (176, invV 3 p2 11), (160, invV 3 p2 10), (112, invV 3 p2 7),
   (96, invV 3 p2 6), (80, invV 3 p2 5), (64, invV 3 p2 4), (48, invV 3 p2 3), (16, invV 3 p2 1),
   (0, invV 3 p2 0), (32, invV 3 p2 2)]

private def invSargs_296 (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) (p2 : Poly16) : List SymVal :=
  [SymVal.val (Val.int W.w64 16#64), SymVal.val (Val.int W.w64 (zetasPtr + 134#64)),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row))),
   SymVal.val (Val.int W.w64 287#64), SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (1536 + 1536 * row))),
   SymVal.val (Val.int W.w64 zetasPtr), SymVal.val (Val.int W.w64 1441#64),
   SymVal.val (Val.int W.w64 6144#64),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row))),
   SymVal.val (Val.int W.w64 x29Val), SymVal.val (Val.v128 0#128),
   SymVal.val (Val.v128 (simdAdd8h (invV 4 p2 4) (invV 4 p2 0))),
   SymVal.val (Val.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 3 p2 31) (invV 3 p2 29)) (dup8x16 20159#16)) (dup8x16 1024#16))),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 22528#64)), SymVal.ptr 1 0, SymVal.val (Val.v128 (dup8x16 48842#16)),
   SymVal.val (Val.v128 (dup8x16 62207#16)), SymVal.val (Val.v128 (simdAdd8h (invV 3 p2 31) (invV 3 p2 29))),
   SymVal.val (Val.v128 (simdMul8h (simdSub8h (invV 3 p2 31) (invV 3 p2 29)) (dup8x16 44629#16))),
   SymVal.val (Val.v128 (invV 4 p2 12)), SymVal.val (Val.v128 (invV 4 p2 1)),
   SymVal.val (Val.int W.w64 55457#64), SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (row + 1))),
   SymVal.val (Val.int W.w64 31498#64),
   SymVal.val (Val.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (invV 3 p2 30) (invV 3 p2 28)) (dup8x16 44629#16)) (dup8x16 3329#16)) 1)),
   SymVal.val (Val.v128 (dup8x16 65365#16)), SymVal.val (Val.v128 (invV 4 p2 7)),
   SymVal.val (Val.v128 (invV 4 p2 17)),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdAdd8h (invV 4 p2 4) (invV 4 p2 0)) (dup8x16 20159#16))),
   SymVal.val (Val.v128 (dup8x16 3329#16)), SymVal.val (Val.v128 (dup8x16 20159#16)),
   SymVal.val (Val.v128 (simdSub8h (invV 3 p2 31) (invV 3 p2 29))), SymVal.val (Val.v128 (invV 4 p2 20)),
   SymVal.val (Val.v128 (dup8x16 28191#16)), SymVal.val (Val.v128 (invV 4 p2 5)),
   SymVal.val (Val.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h (invV 3 p2 30) (invV 3 p2 28)) (dup8x16 65365#16)) 1)),
   SymVal.val (Val.v128 (invV 4 p2 21)), SymVal.val (Val.v128 (simdSub8h (invV 4 p2 4) (invV 4 p2 0))),
   SymVal.val (Val.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 3 p2 30) (invV 3 p2 28)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   SymVal.val (Val.v128 (dup8x16 1024#16)),
   SymVal.val (Val.v128 (simdMul8h (simdSub8h (invV 4 p2 4) (invV 4 p2 0)) (dup8x16 48842#16))),
   SymVal.val (Val.v128 (invV 4 p2 13)), SymVal.val (Val.v128 (simdAdd8h (invV 3 p2 30) (invV 3 p2 28))),
   SymVal.val (Val.v128 (invV 4 p2 9)), SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 19296#64)), SymVal.val (Val.int W.w64 62209#64),
   SymVal.val (Val.int W.w64 3329#64), SymVal.val (Val.int W.w64 (ab 0 + 11984#64)),
   SymVal.val (Val.int W.w64 20159#64)]

private def invC0_300 (p2 : Poly16) : List (Nat × BitVec 128) :=
  [(2128, invV 5 p2 13), (2144, invV 5 p2 12), (2240, invV 5 p2 3), (2352, invV 5 p2 7),
   (2336, invV 5 p2 6), (2256, invV 5 p2 2), (2320, invV 5 p2 5), (2368, invV 5 p2 4),
   (2208, invV 5 p2 0), (2288, invV 5 p2 1), (2032, invV 4 p2 31), (2112, invV 4 p2 30),
   (2224, invV 4 p2 27), (2064, invV 4 p2 24), (2304, invV 4 p2 26), (2080, invV 4 p2 25),
   (1984, invV 4 p2 23), (2048, invV 4 p2 22), (2096, invV 4 p2 19), (2016, invV 4 p2 16),
   (2000, invV 4 p2 15), (2272, invV 4 p2 18), (2160, invV 4 p2 14), (2176, invV 4 p2 10),
   (2192, invV 4 p2 11)]

private def invCU_300 (p2 : Poly16) : List (Nat × BitVec 128) :=
  [(464, invV 5 p2 29), (448, invV 5 p2 28), (400, invV 5 p2 25), (384, invV 5 p2 24),
   (368, invV 5 p2 23), (352, invV 5 p2 22), (304, invV 5 p2 19), (288, invV 5 p2 18),
   (336, invV 5 p2 21), (320, invV 5 p2 20), (272, invV 5 p2 17), (256, invV 5 p2 16),
   (480, invV 3 p2 30), (432, invV 3 p2 27), (416, invV 3 p2 26), (496, invV 3 p2 31),
   (240, invV 3 p2 15), (224, invV 3 p2 14), (208, invV 3 p2 13), (192, invV 3 p2 12),
   (144, invV 3 p2 9), (128, invV 3 p2 8), (176, invV 3 p2 11), (160, invV 3 p2 10), (112, invV 3 p2 7),
   (96, invV 3 p2 6), (80, invV 3 p2 5), (64, invV 3 p2 4), (48, invV 3 p2 3), (16, invV 3 p2 1),
   (0, invV 3 p2 0), (32, invV 3 p2 2)]

private def invSargs_300 (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) (p2 : Poly16) : List SymVal :=
  [SymVal.val (Val.int W.w64 16#64), SymVal.val (Val.int W.w64 (zetasPtr + 134#64)),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row))),
   SymVal.val (Val.int W.w64 64019#64), SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (1536 + 1536 * row))),
   SymVal.val (Val.int W.w64 zetasPtr), SymVal.val (Val.int W.w64 1441#64),
   SymVal.val (Val.int W.w64 6144#64),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row))),
   SymVal.val (Val.int W.w64 x29Val), SymVal.val (Val.v128 0#128),
   SymVal.val (Val.v128 (simdAdd8h (invV 5 p2 9) (invV 5 p2 1))),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdSub8h (invV 4 p2 31) (invV 4 p2 27)) (dup8x16 1493#16))),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 22528#64)), SymVal.ptr 1 0, SymVal.val (Val.v128 (dup8x16 62207#16)),
   SymVal.val (Val.v128 (dup8x16 1024#16)),
   SymVal.val (Val.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h (invV 4 p2 30) (invV 4 p2 26)) (dup8x16 1493#16)) 1)),
   SymVal.val (Val.v128 (simdAdd8h (invV 4 p2 31) (invV 4 p2 27))), SymVal.val (Val.int W.w64 55457#64),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (row + 1))),
   SymVal.val (Val.v128 (simdMul8h (simdSub8h (invV 4 p2 31) (invV 4 p2 27)) (dup8x16 13525#16))),
   SymVal.val (Val.int W.w64 31498#64), SymVal.val (Val.v128 (dup8x16 787#16)),
   SymVal.val (Val.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 4 p2 31) (invV 4 p2 27)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   SymVal.val (Val.v128 (invV 5 p2 1)), SymVal.val (Val.v128 (dup8x16 3329#16)),
   SymVal.val (Val.v128 (dup8x16 20159#16)), SymVal.val (Val.v128 (invV 5 p2 10)),
   SymVal.val (Val.v128 (invV 5 p2 3)), SymVal.val (Val.v128 (simdAdd8h (invV 5 p2 8) (invV 5 p2 0))),
   SymVal.val (Val.v128 (invV 5 p2 26)), SymVal.val (Val.v128 (invV 5 p2 15)),
   SymVal.val (Val.v128 (invV 5 p2 9)), SymVal.val (Val.v128 (simdSub8h (invV 5 p2 8) (invV 5 p2 0))),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdAdd8h (invV 5 p2 8) (invV 5 p2 0)) (dup8x16 20159#16))),
   SymVal.val (Val.v128 (invV 5 p2 11)),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdMul8h (simdSub8h (invV 4 p2 30) (invV 4 p2 26)) (dup8x16 13525#16)) (dup8x16 3329#16))),
   SymVal.val (Val.v128 (invV 5 p2 14)), SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 19296#64)), SymVal.val (Val.int W.w64 62209#64),
   SymVal.val (Val.int W.w64 3329#64), SymVal.val (Val.int W.w64 (ab 0 + 11984#64)),
   SymVal.val (Val.int W.w64 20159#64)]

private def invCU_304 (p2 : Poly16) : List (Nat × BitVec 128) :=
  [(368, invV 6 p2 23), (352, invV 6 p2 22), (464, invV 6 p2 29), (448, invV 6 p2 28),
   (336, invV 6 p2 21), (320, invV 6 p2 20), (432, invV 6 p2 27), (416, invV 6 p2 26),
   (304, invV 6 p2 19), (288, invV 6 p2 18), (400, invV 6 p2 25), (384, invV 6 p2 24),
   (272, invV 6 p2 17), (256, invV 6 p2 16), (240, invV 6 p2 15), (224, invV 6 p2 14),
   (112, invV 6 p2 7), (96, invV 6 p2 6), (208, invV 6 p2 13), (192, invV 6 p2 12), (80, invV 6 p2 5),
   (64, invV 6 p2 4), (176, invV 6 p2 11), (160, invV 6 p2 10), (48, invV 6 p2 3), (32, invV 6 p2 2),
   (144, invV 6 p2 9), (128, invV 6 p2 8), (16, invV 6 p2 1), (0, invV 6 p2 0), (496, invV 5 p2 31),
   (480, invV 5 p2 30)]

private def invSargs_304 (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) (p2 : Poly16) : List SymVal :=
  [SymVal.val (Val.int W.w64 16#64), SymVal.val (Val.int W.w64 (zetasPtr + 134#64)),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (1536 + 1536 * row))), SymVal.val (Val.int W.w64 zetasPtr),
   SymVal.val (Val.int W.w64 1441#64), SymVal.val (Val.int W.w64 6144#64),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row))),
   SymVal.val (Val.int W.w64 x29Val), SymVal.val (Val.v128 0#128),
   SymVal.val (Val.v128 (simdAdd8h (invV 6 p2 18) (invV 6 p2 2))),
   SymVal.val (Val.v128 (simdAdd8h (invV 6 p2 19) (invV 6 p2 3))),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 22528#64)), SymVal.ptr 1 0, SymVal.val (Val.v128 (dup8x16 62207#16)),
   SymVal.val (Val.v128 (dup8x16 1024#16)), SymVal.val (Val.v128 (invV 6 p2 31)),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdSub8h (invV 6 p2 16) (invV 6 p2 0)) (dup8x16 64778#16))),
   SymVal.val (Val.int W.w64 55457#64), SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (row + 1))),
   SymVal.val (Val.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 6 p2 16) (invV 6 p2 0)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   SymVal.val (Val.int W.w64 31498#64),
   SymVal.val (Val.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 6 p2 17) (invV 6 p2 1)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   SymVal.val (Val.v128 (simdAdd8h (invV 6 p2 17) (invV 6 p2 1))), SymVal.val (Val.v128 (invV 6 p2 30)),
   SymVal.val (Val.v128 (dup8x16 3329#16)), SymVal.val (Val.v128 (dup8x16 20159#16)),
   SymVal.val (Val.v128 (dup8x16 64778#16)),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdMul8h (simdSub8h (invV 6 p2 16) (invV 6 p2 0)) (dup8x16 31498#16)) (dup8x16 3329#16))),
   SymVal.val (Val.v128 (simdSub8h (invV 6 p2 17) (invV 6 p2 1))),
   SymVal.val (Val.v128 (simdMul8h (simdSub8h (invV 6 p2 17) (invV 6 p2 1)) (dup8x16 31498#16))),
   SymVal.val (Val.v128 (invV 6 p2 2)), SymVal.val (Val.v128 (invV 6 p2 3)),
   SymVal.val (Val.v128 (invV 6 p2 19)), SymVal.val (Val.v128 (simdAdd8h (invV 6 p2 16) (invV 6 p2 0))),
   SymVal.val (Val.v128 (dup8x16 31498#16)), SymVal.val (Val.v128 (invV 6 p2 18)),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 19296#64)), SymVal.val (Val.int W.w64 62209#64),
   SymVal.val (Val.int W.w64 3329#64), SymVal.val (Val.int W.w64 (ab 0 + 11984#64)),
   SymVal.val (Val.int W.w64 20159#64)]

private def invCU_307 (p2 : Poly16) : List (Nat × BitVec 128) :=
  [(208, invV 7 p2 13), (192, invV 7 p2 12), (432, invV 7 p2 27), (416, invV 7 p2 26),
   (176, invV 7 p2 11), (160, invV 7 p2 10), (400, invV 7 p2 25), (384, invV 7 p2 24),
   (144, invV 7 p2 9), (128, invV 7 p2 8), (368, invV 7 p2 23), (352, invV 7 p2 22), (112, invV 7 p2 7),
   (96, invV 7 p2 6), (336, invV 7 p2 21), (320, invV 7 p2 20), (80, invV 7 p2 5), (64, invV 7 p2 4),
   (304, invV 7 p2 19), (288, invV 7 p2 18), (48, invV 7 p2 3), (32, invV 7 p2 2), (272, invV 7 p2 17),
   (256, invV 7 p2 16), (16, invV 7 p2 1), (0, invV 7 p2 0), (496, invV 6 p2 31), (480, invV 6 p2 30),
   (464, invV 6 p2 29), (448, invV 6 p2 28), (240, invV 6 p2 15), (224, invV 6 p2 14)]

private def invSargs_307 (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) (p2 : Poly16) : List SymVal :=
  [SymVal.val (Val.int W.w64 16#64), SymVal.val (Val.int W.w64 (zetasPtr + 134#64)),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (1536 + 1536 * row))), SymVal.val (Val.int W.w64 zetasPtr),
   SymVal.val (Val.int W.w64 1441#64), SymVal.val (Val.int W.w64 6144#64),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row))),
   SymVal.val (Val.int W.w64 x29Val), SymVal.val (Val.v128 0#128), SymVal.val (Val.v128 (invV 7 p2 0)),
   SymVal.val (Val.v128 (invV 7 p2 1)),
   SymVal.val (Val.int W.w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 22528#64)), SymVal.ptr 1 0, SymVal.val (Val.v128 (dup8x16 62207#16)),
   SymVal.val (Val.v128 (dup8x16 1024#16)),
   SymVal.val (Val.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 6 p2 30) (invV 6 p2 14)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   SymVal.val (Val.int W.w64 55457#64), SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (row + 1))),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdSub8h (invV 6 p2 30) (invV 6 p2 14)) (dup8x16 64778#16))),
   SymVal.val (Val.int W.w64 31498#64), SymVal.val (Val.v128 (invV 7 p2 29)),
   SymVal.val (Val.v128 (simdAdd8h (invV 6 p2 30) (invV 6 p2 14))),
   SymVal.val (Val.v128 (simdAdd8h (invV 6 p2 31) (invV 6 p2 15))), SymVal.val (Val.v128 (dup8x16 3329#16)),
   SymVal.val (Val.v128 (dup8x16 20159#16)),
   SymVal.val (Val.v128 (simdSqdmulh8h (simdSub8h (invV 6 p2 31) (invV 6 p2 15)) (dup8x16 64778#16))),
   SymVal.val (Val.v128 (simdMul8h (simdSub8h (invV 6 p2 30) (invV 6 p2 14)) (dup8x16 31498#16))),
   SymVal.val (Val.v128 (invV 7 p2 28)),
   SymVal.val (Val.v128 (simdMul8h (simdSub8h (invV 6 p2 31) (invV 6 p2 15)) (dup8x16 31498#16))),
   SymVal.val (Val.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h (invV 6 p2 31) (invV 6 p2 15)) (dup8x16 20159#16)) (dup8x16 1024#16))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (BitVec.ofNat 64 (16 + 512 * row))),
   SymVal.val (Val.int W.w64 (ab 0 + 19296#64)), SymVal.val (Val.int W.w64 62209#64),
   SymVal.val (Val.int W.w64 3329#64), SymVal.val (Val.int W.w64 (ab 0 + 11984#64)),
   SymVal.val (Val.int W.w64 20159#64)]

private def b310Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) :
    List Val :=
  [ .int .w64 16#64,
    .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val, .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row + 1)), .int .w64 31498#64,
    .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
    .v128 323002139300386343124531078118684750591#128,
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 (ab 0 + 19296#64), .int .w64 62209#64, .int .w64 3329#64,
    .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ]

private theorem lookupNat_none_of_keys_range {α : Type} {l : List (Nat × α)} (lo hi : Nat) {k : Nat}
    (h : (l.map Prod.fst).all (fun x => decide (lo ≤ x ∧ x < hi)) = true)
    (hk : k < lo ∨ hi ≤ k) :
    lookupNat l k = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold lookupNat
    rw [show (hd.1.beq k) = false by
      cases hB : hd.1.beq k
      · rfl
      · have := Nat.eq_of_beq_eq_true hB; omega]
    exact ih h.2

private theorem decaps768_b288_to_b292
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {row : Nat} {stack2384 : List (BitVec 8)} {p2 : Poly16}
    {bases : Nat → BitVec 64} {m : BufMem}
    (hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hB : ∀ i sb, (invSbufs0 ab uPtr stack2384 p2)[i]? = some sb → sb.base = bases i)
    (hM : SymBufsMatch (invSbufs0 ab uPtr stack2384 p2) m)
    (hCont : (∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_292 p2) (invCU_292 p2))[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_292 p2) (invCU_292 p2)) m' →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 292
        ((invSargs_292 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 288
      ((invSargs_288 ab zetasPtr x29Val row).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem := by
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  revert hM; revert m; revert hB
  step_decaps_invntt 4 , p2 with emptySymMap , allocaMap0 , hSym , hAll
  intro hB' m' hM'
  simp only [fold_or_zero_evalBinOp]
  exact hCont hB' m' hM'

private theorem decaps768_b292_to_b296
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {row : Nat} {stack2384 : List (BitVec 8)} {p2 : Poly16}
    {bases : Nat → BitVec 64} {m : BufMem}
    (hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hB : ∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_292 p2) (invCU_292 p2))[i]? = some sb → sb.base = bases i)
    (hM : SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_292 p2) (invCU_292 p2)) m)
    (hCont : (∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_296 p2) (invCU_296 p2))[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_296 p2) (invCU_296 p2)) m' →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 296
        ((invSargs_296 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 292
      ((invSargs_292 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem := by
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  revert hM; revert m; revert hB
  step_decaps_invntt 4 , p2 with emptySymMap , allocaMap0 , hSym , hAll
  intro hB' m' hM'
  exact hCont hB' m' hM'

private theorem decaps768_b296_to_b300
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {row : Nat} {stack2384 : List (BitVec 8)} {p2 : Poly16}
    {bases : Nat → BitVec 64} {m : BufMem}
    (hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hB : ∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_296 p2) (invCU_296 p2))[i]? = some sb → sb.base = bases i)
    (hM : SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_296 p2) (invCU_296 p2)) m)
    (hCont : (∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_300 p2))[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_300 p2)) m' →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 300
        ((invSargs_300 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 296
      ((invSargs_296 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem := by
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  revert hM; revert m; revert hB
  step_decaps_invntt 4 , p2 with emptySymMap , allocaMap0 , hSym , hAll
  intro hB' m' hM'
  exact hCont hB' m' hM'

private theorem decaps768_b300_to_b304
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {row : Nat} {stack2384 : List (BitVec 8)} {p2 : Poly16}
    {bases : Nat → BitVec 64} {m : BufMem}
    (hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hB : ∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_300 p2))[i]? = some sb → sb.base = bases i)
    (hM : SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_300 p2)) m)
    (hCont : (∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_304 p2))[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_304 p2)) m' →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 304
        ((invSargs_304 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 300
      ((invSargs_300 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem := by
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  revert hM; revert m; revert hB
  step_decaps_invntt 4 , p2 with emptySymMap , allocaMap0 , hSym , hAll
  intro hB' m' hM'
  simp only [fold_or_zero_evalBinOp]
  exact hCont hB' m' hM'

private theorem decaps768_b304_to_b307
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {row : Nat} {stack2384 : List (BitVec 8)} {p2 : Poly16}
    {bases : Nat → BitVec 64} {m : BufMem}
    (hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hB : ∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_304 p2))[i]? = some sb → sb.base = bases i)
    (hM : SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_304 p2)) m)
    (hCont : (∀ i sb, (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_307 p2))[i]? = some sb → sb.base = bases i) →
      ∀ m', SymBufsMatch (invSbufs ab uPtr stack2384 p2 (invC0_300 p2) (invCU_307 p2)) m' →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 307
        ((invSargs_307 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 304
      ((invSargs_304 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem := by
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  revert hM; revert m; revert hB
  step_decaps_invntt 3 , p2 with emptySymMap , allocaMap0 , hSym , hAll
  intro hB' m' hM'
  exact hCont hB' m' hM'

private theorem decaps768_b307_to_b310
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {row : Nat} {stack2384 : List (BitVec 8)} {p0 : Poly16}
    {bases : Nat → BitVec 64} {m : BufMem}
    (hLen : stack2384.length = 2384) (hp0 : p0.size = 256)
    (hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hB : ∀ i sb, (invSbufs ab uPtr stack2384 ((neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1)
        (invC0_300 ((neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1))
        (invCU_307 ((neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1)))[i]? = some sb → sb.base = bases i)
    (hM : SymBufsMatch (invSbufs ab uPtr stack2384 ((neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1)
        (invC0_300 ((neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1))
        (invCU_307 ((neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1))) m)
    (hDone : ∀ stack2384', stack2384'.length = 2384 →
      (∀ idx < 1984, stack2384'[idx]? = stack2384[idx]?) →
      Stop (.jump 310 (b310Args ab zetasPtr x29Val row) regs)
        [.init (ab 0) .full stack2384',
         .init uPtr .full (poly16ToBytes (neonInvNttMontgomery16 p0))]) :
    let p2 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 307
      ((invSargs_307 ab zetasPtr x29Val row p2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem := by
  intro p2
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  revert hM; revert m; revert hB
  step_decaps_invntt 3 , p2 with emptySymMap , allocaMap0 , hSym , hAll
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨c0, r1, rfl, hM0, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cU, r2, rfl, hMU, hR2⟩
  rcases symBufsMatch_nil_elim hR2 with rfl
  have ⟨s2384', hC0Eq, hLen', _⟩ := hM0
  subst hC0Eq
  have hPres : ∀ idx < 1984, s2384'[idx]? = stack2384[idx]? := fun idx hIdx =>
    stack_preserved_of_matches_chunk16 hLen rfl rfl rfl hM0 (by omega)
      (lookupNat_none_of_keys_ge 1984 (by simp only [List.map_cons, List.map_nil]; decide) (by omega))
  have hInvSize : (neonInvNttMontgomery16 p0).size = 256 := by
    simp only [neonInvNttMontgomery16, Array.size_map]
    exact neonInvNttStage16_size (neonInvNttStage16_size (neonInvNttStage16_size
      (neonInvNttStage16_size (neonInvNttStage16_size (neonInvNttStage16_size
        (neonInvNttStage16_size hp0 (by decide) (by decide))
        (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide)
  have ⟨uBs', hUEq, hUVal⟩ := (fun {sb : SymBuf} {cell : BufCell}
      (hM : LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches sb cell)
      (hLen : sb.len = 512)
      (hC : (List.range 32).map (fun k => some (invV 8 p2 k)) =
            (List.range 32).map (fun k => lookupNat sb.cache16 (16 * k))) =>
    buf_eq_poly16ToBytes_of_matches (p := neonInvNttMontgomery16 p0) hLen hInvSize hM fun j => by
      rw [← invV_8_eq_polyChunk hp0 j.val j.isLt]
      have hAt := congrArg (fun l => l[j.val]?) hC.symm
      simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.some.injEq] at hAt
      exact hAt) hMU rfl rfl
  subst hUEq hUVal
  refine BufReaches.done _ _ _ _ ?_
  dsimp only [b310Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map] at hDone ⊢
  simp only [barrett_c1024_eq, barrett_cf2ff_eq] at hDone ⊢
  exact hDone s2384' hLen' hPres

/-- InvNTT Stages 3..8 + final Barrett (`b288..b309 -> b310`, 22 straight-line blocks,
    split into 6 small 3-4 block helpers for low kernel replay RSS). -/
private theorem decaps768_b288_to_b310
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {uPtr zetasPtr x29Val : BitVec 64} {row : Nat} {stack2384 : List (BitVec 8)} {p0 : Poly16}
    (hLen : stack2384.length = 2384) (hp0 : p0.size = 256)
    (hU : uPtr = ab 0 + BitVec.ofNat 64 (22528 + 512 * row))
    (hDone : ∀ stack2384', stack2384'.length = 2384 →
      (∀ idx < 1984, stack2384'[idx]? = stack2384[idx]?) →
      Stop (.jump 310 (b310Args ab zetasPtr x29Val row) regs)
        [.init (ab 0) .full stack2384',
         .init uPtr .full (poly16ToBytes (neonInvNttMontgomery16 p0))]) :
    let p1 := (neonInvNttStage16 2 127 true p0).1
    let p2 := (neonInvNttStage16 4 63 false p1).1
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 288
      (b288Args ab zetasPtr x29Val row) regs
      [.init (ab 0) .full stack2384, .init uPtr .full (poly16ToBytes p2)]
      arm64BufRawSem := by
  intro p1 p2
  have hp1 : p1.size = 256 := neonInvNttStage16_size hp0 (by decide) (by decide)
  have hp2 : p2.size = 256 := neonInvNttStage16_size hp1 (by decide) (by decide)
  let sb0 : SymBuf := { base := ab 0, len := 2384, dq := .full, constBytes := some stack2384, chunk16 := some (stackChunk16 stack2384) }
  let sbU : SymBuf := { base := uPtr, len := 512, dq := .full, constBytes := some (poly16ToBytes p2), chunk16 := some (invV 0 p2) }
  let sbufs0 := [sb0, sbU]
  let bases := symBases sbufs0
  have hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
    allocaMap0_ok (by simp [sbufs0, sb0])
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stack2384, .init uPtr .full (poly16ToBytes p2)] :=
    symBufsMatch_cons
      (by
        have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16 (base := ab 0) (dq := .full) (bs := stack2384)
          (f := stackChunk16 stack2384) (by omega)
          (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode stack2384 k (by omega))
        simpa only [sb0, hLen] using h)
      (symBufsMatch_cons
        (by
          have h := poly_matches_chunk16 (base := uPtr) (dq := .full) hp2
          simpa only [sbU, show polyChunk p2 = invV 0 p2 from funext fun k => (invV0_eq_polyChunk p2 k).symm] using h)
        symBufsMatch_nil)
  have hEq0 : b288Args ab zetasPtr x29Val row = (invSargs_288 ab zetasPtr x29Val row).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp only [b288Args, invSargs_288, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sb0, sbU,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hU]
  rw [hEq0]
  refine decaps768_b288_to_b292 hAll (symBases_agree sbufs0) hMatch0 fun hB1 m1 hM1 => ?_
  refine decaps768_b292_to_b296 hAll hB1 hM1 fun hB2 m2 hM2 => ?_
  refine decaps768_b296_to_b300 hAll hB2 hM2 fun hB3 m3 hM3 => ?_
  refine decaps768_b300_to_b304 hAll hB3 hM3 fun hB4 m4 hM4 => ?_
  refine decaps768_b304_to_b307 hAll hB4 hM4 fun hB5 m5 hM5 => ?_
  exact decaps768_b307_to_b310 hLen hp0 hAll hB5 hM5 hDone

/-! ### Post-InvNTT Scale (`1441`) + Add `e1` + Barrett (`b310`) & Row Loop (`b311`) -/

private def b311Args (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row : Nat) :
    List Val :=
  [ .int .w64 (zetasPtr + 134#64),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * row)),
    .int .w64 (BitVec.ofNat 64 (1536 + 1536 * row)),
    .int .w64 zetasPtr, .int .w64 1441#64, .int .w64 6144#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * row)),
    .int .w64 x29Val, .v128 0#128,
    .int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * row)),
    .int .w64 (ab 0 + 22528#64),
    .v128 5316993114016037027336470557871834112#128,
    .int .w64 55457#64, .int .w64 (BitVec.ofNat 64 (row + 1)), .int .w64 31498#64,
    .v128 323002139300386343124531078118684750591#128,
    .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
    .int .w64 (ab 0 + 19296#64), .int .w64 62209#64, .int .w64 3329#64,
    .int .w64 (ab 0 + 11984#64), .int .w64 20159#64 ]

private theorem neonInvNttMontgomery16_size_local {p0 : Poly16} (hp0 : p0.size = 256) :
    (neonInvNttMontgomery16 p0).size = 256 := by
  simp only [neonInvNttMontgomery16, Array.size_map]
  exact neonInvNttStage16_size (neonInvNttStage16_size (neonInvNttStage16_size
    (neonInvNttStage16_size (neonInvNttStage16_size (neonInvNttStage16_size
      (neonInvNttStage16_size hp0 (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)

private theorem fold_b310_vec (dot e1 : Poly16) (hdot : dot.size = 256) (k : Nat) (hk : k < 32) :
    let u := polyChunk (neonInvNttMontgomery16 dot) k
    let e := polyChunk e1 k
    let m := simdSub8h
      (simdSshr8h (simdSqdmulh8h u (dup8x16 (BitVec.truncate 16 1441#64))) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h u (dup8x16 (BitVec.truncate 16 55457#64))) (dup8x16 3329#16)) 1)
    let s := simdAdd8h e m
    simdMla8h s
      (simdSshr8h (simdAdd8h (simdSqdmulh8h s (dup8x16 20159#16))
        5316993114016037027336470557871834112#128) 11)
      323002139300386343124531078118684750591#128 =
    polyChunk ((polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16) k := by
  intro u e m s
  have hB : simdMla8h s
      (simdSshr8h (simdAdd8h (simdSqdmulh8h s (dup8x16 20159#16))
        5316993114016037027336470557871834112#128) 11)
      323002139300386343124531078118684750591#128 = simdBarrett8h s := by
    rw [barrett_c1024_eq, barrett_cf2ff_eq]; exact simdBarrett8h_eq_mla s
  rw [hB]
  apply ext_lane16
  intro l
  have hm : k % 32 = k := Nat.mod_eq_of_lt hk
  have hlt : 8 * k + l.val < 256 := by omega
  have hInvSz : (neonInvNttMontgomery16 dot).size = 256 := neonInvNttMontgomery16_size_local hdot
  have hM : lane16 m l = neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD (8 * k + l.val) 0#16) 1441#16 := by
    simp only [m, u, polyChunk, hm, lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
      lane16_simdMul8h, lane16_dup8x16, lane16_polyVec128, neonMontgomeryMul16, neonMontgomeryReduce16]
    rw [show BitVec.truncate 16 1441#64 = 1441#16 from rfl,
        show BitVec.truncate 16 55457#64 = 1441#16 * 62209#16 from rfl, ← BitVec.mul_assoc]
  simp only [s, e, polyChunk, hm, lane16_simdBarrett8h, lane16_simdAdd8h, hM, lane16_polyVec128,
    polyAdd16, neonPolyInvNttFromMontInv16, Array.getD_eq_getD_getElem?, Array.getD_getElem?,
    Array.size_map, Array.size_ofFn, hlt, hInvSz, ↓reduceDIte, Array.getElem_map,
    Array.getElem_ofFn]
  rw [BitVec.add_comm]

private theorem fold_b310_vec_direct {uAll : List (BitVec 8)} (dot e1 : Poly16)
    (hdot : dot.size = 256) (idx k : Nat) (hk : k < 32)
    (hChunk : stackChunk16 uAll idx = polyChunk (neonInvNttMontgomery16 dot) k) :
    let u := stackChunk16 uAll idx
    let e := polyChunk e1 k
    let m := simdSub8h
      (simdSshr8h (simdSqdmulh8h u (dup8x16 (BitVec.truncate 16 1441#64))) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h u (dup8x16 (BitVec.truncate 16 55457#64))) (dup8x16 3329#16)) 1)
    let s := simdAdd8h e m
    simdMla8h s
      (simdSshr8h (simdAdd8h (simdSqdmulh8h s (dup8x16 20159#16))
        5316993114016037027336470557871834112#128) 11)
      323002139300386343124531078118684750591#128 =
    polyChunk ((polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16) k := by
  dsimp only; rw [hChunk]; exact fold_b310_vec dot e1 hdot k hk

private theorem stackChunk16_row_eq_polyChunk {uAll : List (BitVec 8)} {p : Poly16}
    (hp : p.size = 256) (rv : Nat) (hUAllLen : uAll.length = 1536) (hrv : rv < 3)
    (hSlice : (uAll.drop (512 * rv)).take 512 = poly16ToBytes p)
    (idx k : Nat) (hk : k < 32) (hIdx : idx = 32 * rv + k) :
    stackChunk16 uAll idx = polyChunk p k := by
  subst hIdx
  exact stackChunk16_eq_polyChunk (off := 32 * rv) hp
    (by simpa only [show 16 * (32 * rv) = 512 * rv by omega] using hSlice)
    (by omega) k hk

section B310SimpBuilder
open Lean Elab Tactic Meta

private meta def stepB310Loop (dotE e1E hdotE hChunkFnE : Expr) (rv : Nat)
    (symMapE allocaMapE hSymE hAllocaE : Expr) : TacticM Unit := do
  let blocksArr ← extractDecapsBlocksArray
  let mut thms : SimpTheorems := {}
  for k in [:32] do
    let kE := mkRawNatLit k
    let idxE := mkRawNatLit (32 * rv + k)
    let hkPf ← mkDecideProof (← mkAppM ``LT.lt #[kE, mkRawNatLit 32])
    let rhsIdx ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkRawNatLit 32, mkRawNatLit rv], kE]
    let hIdxPf ← mkDecideProof (← mkEq idxE rhsIdx)
    let pfChunk := mkAppN hChunkFnE #[idxE, kE, hkPf, hIdxPf]
    let pfFold ← mkAppM ``fold_b310_vec_direct #[dotE, e1E, hdotE, idxE, kE, hkPf, pfChunk]
    thms ← thms.add (.other (Name.mkSimple s!"b310_{k}")) #[] pfFold
  let ctx ← Simp.mkContext
    (config := { decide := false, zeta := false, beta := false, eta := false, iota := false, proj := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  for _ in [:16] do
    stepOneDecapsBlock blocksArr symMapE allocaMapE hSymE hAllocaE (some (ctx, #[``polyChunk]))

end B310SimpBuilder

local elab "step_decaps_b310 " dotT:term " , " e1T:term " , " hdotT:term " , " hChunkT:term
    " , " rv:num " with " symMapE:term " , " allocaMapE:term " , " hSymE:term " , " hAllocaE:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    stepB310Loop
      (← Lean.Elab.Tactic.elabTerm dotT none)
      (← Lean.Elab.Tactic.elabTerm e1T none)
      (← Lean.Elab.Tactic.elabTerm hdotT none)
      (← Lean.Elab.Tactic.elabTerm hChunkT none)
      rv.getNat
      (← Lean.Elab.Tactic.elabTerm symMapE none)
      (← Lean.Elab.Tactic.elabTerm allocaMapE none)
      (← Lean.Elab.Tactic.elabTerm hSymE none)
      (← Lean.Elab.Tactic.elabTerm hAllocaE none)

private def b310MkSargs (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (rv : Nat) : List SymVal :=
  [ .val (.int .w64 16#64),
    .val (.int .w64 (zetasPtr + 134#64)),
    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 512 * rv))),
    .ptr 1 16,
    .val (.int .w64 (BitVec.ofNat 64 (1536 + 1536 * rv))),
    .val (.int .w64 zetasPtr), .val (.int .w64 1441#64), .val (.int .w64 6144#64),
    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (7344 + 1536 * rv))),
    .val (.int .w64 x29Val), .val (.v128 0#128),
    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (20848 + 512 * rv))),
    .ptr 0 0,
    .val (.v128 5316993114016037027336470557871834112#128),
    .val (.int .w64 55457#64), .val (.int .w64 (BitVec.ofNat 64 (rv + 1))), .val (.int .w64 31498#64),
    .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 20159#16)),
    .val (.v128 323002139300386343124531078118684750591#128),
    .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * rv))),
    .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * rv))),
    .val (.int .w64 (ab 0 + 19296#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
    .val (.int .w64 (ab 0 + 11984#64)), .val (.int .w64 20159#64) ]

private theorem uAll_eq_updateSlice_of_cache16_list {uAll uAll' : List (BitVec 8)} {uOut : Poly16}
    {sbU : SymBuf} {rowOff : Nat}
    (hRowOff : rowOff + 512 ≤ 1536) (hRowMod : rowOff % 16 = 0)
    (hUAllLen : uAll.length = 1536) (hUAll'Len : uAll'.length = 1536)
    (hUOutSize : uOut.size = 256)
    (hSbLen : sbU.len = 1536)
    (hSbCh : sbU.chunk16 = some (stackChunk16 uAll))
    (hMU : LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches sbU (.init sbU.base .full uAll'))
    (hCov : (List.range 32).map (fun j => some (polyChunk uOut j)) =
            (List.range 32).map (fun j => lookupNat sbU.cache16 (rowOff + 16 * j)))
    (hKeys : (sbU.cache16.map Prod.fst).all (fun k => decide (rowOff ≤ k ∧ k < rowOff + 512)) = true) :
    uAll' = updateSlice uAll rowOff (poly16ToBytes uOut) := by
  have hUOutLen : (poly16ToBytes uOut).length = 512 := by
    rw [poly16ToBytes_eq_vec32 uOut hUOutSize]; exact vec32ToBytes_length _
  have ⟨bs0, hCell, _, _, _, hC16, _, _⟩ := hMU
  injection hCell with _ _ hBsEq; subst hBsEq
  apply List.ext_getElem?
  intro idx
  by_cases hLt : idx < 1536
  · by_cases hIn : rowOff ≤ idx ∧ idx < rowOff + 512
    · have hSlice : (uAll'.drop rowOff).take 512 = poly16ToBytes uOut :=
        poly16ToBytes_of_chunks (by simp [hUAll'Len]; omega) hUOutSize fun j => by
          have hAt := congrArg (fun l => l[j.val]?) hCov.symm
          simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.some.injEq] at hAt
          have h1 := (hC16 (rowOff + 16 * j.val) (polyChunk uOut j.val) hAt).2.2
          have hj32 : j.val % 32 = j.val := Nat.mod_eq_of_lt j.isLt
          rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
          simpa only [polyChunk, hj32] using h1
      have hUpd := updateSlice_slice_eq (bs := uAll) (off := rowOff) (n := 512) hUOutLen (by omega)
      have hAt := congrArg (fun l => l[idx - rowOff]?) (hSlice.trans hUpd.symm)
      simp only [List.getElem?_take_of_lt (show idx - rowOff < 512 by omega), List.getElem?_drop,
        show rowOff + (idx - rowOff) = idx by omega] at hAt
      exact hAt
    · rw [updateSlice_getElem?_of_outside (by rw [hUOutLen]; omega) (by rw [hUOutLen]; omega)]
      exact stack_preserved_of_matches_chunk16 hUAllLen hSbLen rfl hSbCh hMU hLt
        (lookupNat_none_of_keys_range rowOff (rowOff + 512) hKeys (by omega))
  · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [updateSlice_length (by rw [hUOutLen]; omega)]; omega)]

private theorem decaps768_b310_row0
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {uAll : List (BitVec 8)} {dot e1 : Poly16}
    (hUAllLen : uAll.length = 1536) (hdot : dot.size = 256) (he1 : e1.size = 256)
    (hRowSlice : (uAll.drop 0).take 512 = poly16ToBytes (neonInvNttMontgomery16 dot))
    (hDone :
      let uOut := (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16
      Stop (.jump 311 (b311Args ab zetasPtr x29Val 0) regs)
        [.init (ab 0 + 22528#64) .full (updateSlice uAll 0 (poly16ToBytes uOut)),
         .init (ab 0 + BitVec.ofNat 64 20832) .full (poly16ToBytes e1)]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 310
      (b310Args ab zetasPtr x29Val 0) regs
      [.init (ab 0 + 22528#64) .full uAll,
       .init (ab 0 + BitVec.ofNat 64 20832) .full (poly16ToBytes e1)]
      arm64BufRawSem := by
  let uOut := (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16
  have hUOutSize : uOut.size = 256 := by simp [uOut, polyAdd16]
  have hUOutLen : (poly16ToBytes uOut).length = 512 := by
    rw [poly16ToBytes_eq_vec32 uOut hUOutSize]; exact vec32ToBytes_length _
  let e1Ptr := ab 0 + BitVec.ofNat 64 20832
  let sbU : SymBuf := { base := ab 0 + 22528#64, len := 1536, dq := .full, constBytes := some uAll, chunk16 := some (stackChunk16 uAll) }
  let sbE : SymBuf := { base := e1Ptr, len := 512, dq := .full, constBytes := some (poly16ToBytes e1), chunk16 := some (polyChunk e1) }
  let sbufs0 := [sbU, sbE]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0 + 22528#64) .full uAll, .init e1Ptr .full (poly16ToBytes e1)] :=
    symBufsMatch_cons
      (by
        have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16
          (base := ab 0 + 22528#64) (dq := .full) (bs := uAll) (f := stackChunk16 uAll) (by omega)
          (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode uAll k (by omega))
        simpa only [sbU, hUAllLen] using h)
      (symBufsMatch_cons (poly_matches_chunk16 he1) symBufsMatch_nil)
  have hE16 : ab 0 + BitVec.ofNat 64 20832 + 16#64 = ab 0 + BitVec.ofNat 64 20848 := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  have hEq0 : b310Args ab zetasPtr x29Val 0 = (b310MkSargs ab zetasPtr x29Val 0).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp only [b310Args, b310MkSargs, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbE, e1Ptr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hE16]
  rw [hEq0]
  have hInvSize : (neonInvNttMontgomery16 dot).size = 256 := neonInvNttMontgomery16_size_local hdot
  have hChunkFn : ∀ idx k, k < 32 → idx = 32 * 0 + k →
      stackChunk16 uAll idx = polyChunk (neonInvNttMontgomery16 dot) k :=
    stackChunk16_row_eq_polyChunk hInvSize 0 hUAllLen (by decide) hRowSlice
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 310
        ((b310MkSargs ab zetasPtr x29Val 0).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ hMatch0
  dsimp only [b310MkSargs]
  step_decaps_b310 dot , e1 , hdot , hChunkFn , 0 with emptySymMap , emptyAllocaMap , hSym , hAll
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cU, r1, rfl, hMU, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cE, r2, rfl, hME, hR2⟩
  rcases symBufsMatch_nil_elim hR2 with rfl
  rcases hME with ⟨eBs', rfl, _, _, hCE, _, _, _⟩; cases hCE _ rfl
  have ⟨uAll', hCUEq, hUAll'Len, _, _, _, _, _⟩ := hMU
  subst hCUEq
  have hEqUpd : uAll' = updateSlice uAll 0 (poly16ToBytes uOut) :=
    uAll_eq_updateSlice_of_cache16_list (rowOff := 0) (by decide) (by decide) hUAllLen hUAll'Len hUOutSize
      rfl rfl hMU rfl (by dsimp only [List.map]; decide)
  subst hEqUpd
  refine BufReaches.done _ _ _ _ ?_
  simp only [b311Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbE, e1Ptr, List.map,
    List.getElem?_cons_zero] at hDone ⊢
  exact hDone

private theorem decaps768_b310_row1
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {uAll : List (BitVec 8)} {dot e1 : Poly16}
    (hUAllLen : uAll.length = 1536) (hdot : dot.size = 256) (he1 : e1.size = 256)
    (hRowSlice : (uAll.drop 512).take 512 = poly16ToBytes (neonInvNttMontgomery16 dot))
    (hDone :
      let uOut := (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16
      Stop (.jump 311 (b311Args ab zetasPtr x29Val 1) regs)
        [.init (ab 0 + 22528#64) .full (updateSlice uAll 512 (poly16ToBytes uOut)),
         .init (ab 0 + BitVec.ofNat 64 (20832 + 512)) .full (poly16ToBytes e1)]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 310
      (b310Args ab zetasPtr x29Val 1) regs
      [.init (ab 0 + 22528#64) .full uAll,
       .init (ab 0 + BitVec.ofNat 64 (20832 + 512)) .full (poly16ToBytes e1)]
      arm64BufRawSem := by
  let uOut := (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16
  have hUOutSize : uOut.size = 256 := by simp [uOut, polyAdd16]
  have hUOutLen : (poly16ToBytes uOut).length = 512 := by
    rw [poly16ToBytes_eq_vec32 uOut hUOutSize]; exact vec32ToBytes_length _
  let e1Ptr := ab 0 + BitVec.ofNat 64 (20832 + 512)
  let sbU : SymBuf := { base := ab 0 + 22528#64, len := 1536, dq := .full, constBytes := some uAll, chunk16 := some (stackChunk16 uAll) }
  let sbE : SymBuf := { base := e1Ptr, len := 512, dq := .full, constBytes := some (poly16ToBytes e1), chunk16 := some (polyChunk e1) }
  let sbufs0 := [sbU, sbE]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0 + 22528#64) .full uAll, .init e1Ptr .full (poly16ToBytes e1)] :=
    symBufsMatch_cons
      (by
        have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16
          (base := ab 0 + 22528#64) (dq := .full) (bs := uAll) (f := stackChunk16 uAll) (by omega)
          (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode uAll k (by omega))
        simpa only [sbU, hUAllLen] using h)
      (symBufsMatch_cons (poly_matches_chunk16 he1) symBufsMatch_nil)
  have hE16 : ab 0 + BitVec.ofNat 64 (20832 + 512) + 16#64 = ab 0 + BitVec.ofNat 64 (20848 + 512) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  have hEq0 : b310Args ab zetasPtr x29Val 1 = (b310MkSargs ab zetasPtr x29Val 1).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp only [b310Args, b310MkSargs, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbE, e1Ptr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hE16]
  rw [hEq0]
  have hInvSize : (neonInvNttMontgomery16 dot).size = 256 := neonInvNttMontgomery16_size_local hdot
  have hChunkFn : ∀ idx k, k < 32 → idx = 32 * 1 + k →
      stackChunk16 uAll idx = polyChunk (neonInvNttMontgomery16 dot) k :=
    stackChunk16_row_eq_polyChunk hInvSize 1 hUAllLen (by decide) hRowSlice
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 310
        ((b310MkSargs ab zetasPtr x29Val 1).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ hMatch0
  dsimp only [b310MkSargs]
  step_decaps_b310 dot , e1 , hdot , hChunkFn , 1 with emptySymMap , emptyAllocaMap , hSym , hAll
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cU, r1, rfl, hMU, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cE, r2, rfl, hME, hR2⟩
  rcases symBufsMatch_nil_elim hR2 with rfl
  rcases hME with ⟨eBs', rfl, _, _, hCE, _, _, _⟩; cases hCE _ rfl
  have ⟨uAll', hCUEq, hUAll'Len, _, _, _, _, _⟩ := hMU
  subst hCUEq
  have hEqUpd : uAll' = updateSlice uAll 512 (poly16ToBytes uOut) :=
    uAll_eq_updateSlice_of_cache16_list (rowOff := 512) (by decide) (by decide) hUAllLen hUAll'Len hUOutSize
      rfl rfl hMU rfl (by dsimp only [List.map]; decide)
  subst hEqUpd
  refine BufReaches.done _ _ _ _ ?_
  simp only [b311Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbE, e1Ptr, List.map,
    List.getElem?_cons_zero] at hDone ⊢
  exact hDone

private theorem decaps768_b310_row2
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {uAll : List (BitVec 8)} {dot e1 : Poly16}
    (hUAllLen : uAll.length = 1536) (hdot : dot.size = 256) (he1 : e1.size = 256)
    (hRowSlice : (uAll.drop 1024).take 512 = poly16ToBytes (neonInvNttMontgomery16 dot))
    (hDone :
      let uOut := (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16
      Stop (.jump 311 (b311Args ab zetasPtr x29Val 2) regs)
        [.init (ab 0 + 22528#64) .full (updateSlice uAll 1024 (poly16ToBytes uOut)),
         .init (ab 0 + BitVec.ofNat 64 (20832 + 1024)) .full (poly16ToBytes e1)]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 310
      (b310Args ab zetasPtr x29Val 2) regs
      [.init (ab 0 + 22528#64) .full uAll,
       .init (ab 0 + BitVec.ofNat 64 (20832 + 1024)) .full (poly16ToBytes e1)]
      arm64BufRawSem := by
  let uOut := (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16
  have hUOutSize : uOut.size = 256 := by simp [uOut, polyAdd16]
  have hUOutLen : (poly16ToBytes uOut).length = 512 := by
    rw [poly16ToBytes_eq_vec32 uOut hUOutSize]; exact vec32ToBytes_length _
  let e1Ptr := ab 0 + BitVec.ofNat 64 (20832 + 1024)
  let sbU : SymBuf := { base := ab 0 + 22528#64, len := 1536, dq := .full, constBytes := some uAll, chunk16 := some (stackChunk16 uAll) }
  let sbE : SymBuf := { base := e1Ptr, len := 512, dq := .full, constBytes := some (poly16ToBytes e1), chunk16 := some (polyChunk e1) }
  let sbufs0 := [sbU, sbE]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := fun _ _ h => nomatch h
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0 + 22528#64) .full uAll, .init e1Ptr .full (poly16ToBytes e1)] :=
    symBufsMatch_cons
      (by
        have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16
          (base := ab 0 + 22528#64) (dq := .full) (bs := uAll) (f := stackChunk16 uAll) (by omega)
          (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode uAll k (by omega))
        simpa only [sbU, hUAllLen] using h)
      (symBufsMatch_cons (poly_matches_chunk16 he1) symBufsMatch_nil)
  have hE16 : ab 0 + BitVec.ofNat 64 (20832 + 1024) + 16#64 = ab 0 + BitVec.ofNat 64 (20848 + 1024) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  have hEq0 : b310Args ab zetasPtr x29Val 2 = (b310MkSargs ab zetasPtr x29Val 2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    simp only [b310Args, b310MkSargs, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbE, e1Ptr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hE16]
  rw [hEq0]
  have hInvSize : (neonInvNttMontgomery16 dot).size = 256 := neonInvNttMontgomery16_size_local hdot
  have hChunkFn : ∀ idx k, k < 32 → idx = 32 * 2 + k →
      stackChunk16 uAll idx = polyChunk (neonInvNttMontgomery16 dot) k :=
    stackChunk16_row_eq_polyChunk hInvSize 2 hUAllLen (by decide) hRowSlice
  suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 310
        ((b310MkSargs ab zetasPtr x29Val 2).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ hMatch0
  dsimp only [b310MkSargs]
  step_decaps_b310 dot , e1 , hdot , hChunkFn , 2 with emptySymMap , emptyAllocaMap , hSym , hAll
  intro _ mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cU, r1, rfl, hMU, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨cE, r2, rfl, hME, hR2⟩
  rcases symBufsMatch_nil_elim hR2 with rfl
  rcases hME with ⟨eBs', rfl, _, _, hCE, _, _, _⟩; cases hCE _ rfl
  have ⟨uAll', hCUEq, hUAll'Len, _, _, _, _, _⟩ := hMU
  subst hCUEq
  have hEqUpd : uAll' = updateSlice uAll 1024 (poly16ToBytes uOut) :=
    uAll_eq_updateSlice_of_cache16_list (rowOff := 1024) (by decide) (by decide) hUAllLen hUAll'Len hUOutSize
      rfl rfl hMU rfl (by dsimp only [List.map]; decide)
  subst hEqUpd
  refine BufReaches.done _ _ _ _ ?_
  simp only [b311Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sbU, sbE, e1Ptr, List.map,
    List.getElem?_cons_zero] at hDone ⊢
  exact hDone

/-- Post-InvNTT scale by `1441`, add `e1[row]`, and Barrett reduce (`b310` × 16 iters -> `b311`).
    Operates on `[uAll (1536 B at ab 0 + 22528), e1_row (512 B)]`, preserving the other 2 rows of `uAll`. -/
private theorem decaps768_b310_to_b311
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {row : Fin 3}
    {uAll : List (BitVec 8)} {dot e1 : Poly16}
    (hUAllLen : uAll.length = 1536) (hdot : dot.size = 256) (he1 : e1.size = 256)
    (hRowSlice : (uAll.drop (512 * row.val)).take 512 = poly16ToBytes (neonInvNttMontgomery16 dot))
    (hDone :
      let uOut := (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e1).map neonBarrettReduce16
      Stop (.jump 311 (b311Args ab zetasPtr x29Val row.val) regs)
        [.init (ab 0 + 22528#64) .full (updateSlice uAll (512 * row.val) (poly16ToBytes uOut)),
         .init (ab 0 + BitVec.ofNat 64 (20832 + 512 * row.val)) .full (poly16ToBytes e1)]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 310
      (b310Args ab zetasPtr x29Val row.val) regs
      [.init (ab 0 + 22528#64) .full uAll,
       .init (ab 0 + BitVec.ofNat 64 (20832 + 512 * row.val)) .full (poly16ToBytes e1)]
      arm64BufRawSem := by
  rcases row with ⟨vr, hvr⟩
  match vr, hvr with
  | 0, _ => exact decaps768_b310_row0 hUAllLen hdot he1 hRowSlice hDone
  | 1, _ => exact decaps768_b310_row1 hUAllLen hdot he1 hRowSlice hDone
  | 2, _ => exact decaps768_b310_row2 hUAllLen hdot he1 hRowSlice hDone
  | _ + 3, h => exact absurd h (by omega)

/-- Step `b311 -> (b275 if row < 2 else b312)`: loads `cst3f0Vec` from `ab 0 + 160` and bumps row pointers. -/
private theorem decaps768_b311_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {zetasPtr x29Val : BitVec 64} {row : Fin 3} {stackHdr : List (BitVec 8)}
    (hLen : stackHdr.length = 176)
    (h160 : (stackHdr.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hDone :
      if row.val < 2 then
        Stop (.jump 275 (b275Args ab zetasPtr x29Val (row.val + 1)) regs) [.init (ab 0) .full stackHdr]
      else
        Stop (.jump 312 [.int .w64 x29Val] regs) [.init (ab 0) .full stackHdr]) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 311
      (b311Args ab zetasPtr x29Val row.val) regs [.init (ab 0) .full stackHdr] arm64BufRawSem := by
  let sb0 : SymBuf := { base := ab 0, len := 176, dq := .full, constBytes := some stackHdr, chunk16 := some (stackChunk16 stackHdr) }
  let sbufs0 := [sb0]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) :=
    allocaMap0_ok (by simp [sbufs0, sb0])
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stackHdr] :=
    symBufsMatch_cons
      (by
        have h := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_chunk16 (base := ab 0) (dq := .full) (bs := stackHdr)
          (f := stackChunk16 stackHdr) (by omega)
          (fun k hk => by simpa only [leBytes128_eq_encodeLE] using stackChunk16_encode stackHdr k (by omega))
        simpa only [sb0, hLen] using h)
      symBufsMatch_nil
  have hCst3f0 : stackChunk16 stackHdr 10 = cst3f0Vec := by
    have hEnc := stackChunk16_encode stackHdr 10 (by omega)
    rw [show 16 * 10 = 160 from rfl, h160] at hEnc
    have hC3 : libcrux_ml_kem_cst16_off3f0Atom.bytes = Val.encodeLE .w128 (.v128 cst3f0Vec) := by decide +kernel
    rw [hC3] at hEnc
    have hDec := congrArg (Val.decodeLE .w128) hEnc
    rw [Val.decodeLE_encodeLE .w128 rfl, Val.decodeLE_encodeLE .w128 rfl] at hDec
    exact (Val.v128.inj hDec).symm
  let mkSargs (rv : Nat) : List SymVal :=
    [ .val (.int .w64 (zetasPtr + 134#64)),
      .ptr 0 (22544 + 512 * rv),
      .val (.int .w64 (BitVec.ofNat 64 (1536 + 1536 * rv))),
      .val (.int .w64 zetasPtr), .val (.int .w64 1441#64), .val (.int .w64 6144#64),
      .ptr 0 (7344 + 1536 * rv),
      .val (.int .w64 x29Val), .val (.v128 0#128),
      .ptr 0 (20848 + 512 * rv),
      .val (.int .w64 (ab 0 + 22528#64)),
      .val (.v128 5316993114016037027336470557871834112#128),
      .val (.int .w64 55457#64), .val (.int .w64 (BitVec.ofNat 64 (rv + 1))), .val (.int .w64 31498#64),
      .val (.v128 323002139300386343124531078118684750591#128),
      .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * rv))),
      .val (.int .w64 (ab 0 + 19296#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
      .val (.int .w64 (ab 0 + 11984#64)), .val (.int .w64 20159#64) ]
  have hMk : ∀ rv : Fin 3, b311Args ab zetasPtr x29Val rv.val = (mkSargs rv.val).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := by
    intro rv; fin_cases rv <;> rfl
  rw [hMk row]
  fin_cases row <;> (
    suffices hMain : (∀ i sb, sbufs0[i]? = some sb → sb.base = bases i) →
        ∀ m, SymBufsMatch sbufs0 m →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 311
          ((mkSargs _).map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
      hMain (symBases_agree sbufs0) _ hMatch0
    dsimp only [mkSargs]
    step_decaps_blocks 1 with emptySymMap , allocaMap0 , hSym , hAll
    intro _ m' hM'
    rcases symBufsMatch_cons_elim hM' with ⟨c0, r0, rfl, hM0, hR0⟩
    rcases symBufsMatch_nil_elim hR0 with rfl
    rcases hM0 with ⟨hdr', rfl, _, _, hC0, _, _, _⟩; cases hC0 _ rfl
    refine BufReaches.done _ _ _ _ ?_
    split at hDone
    · next hLt =>
        dsimp only at hLt
        first
        | omega
        | (simp only [b275Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sb0, List.map,
            List.getElem?_cons_zero, hCst3f0] at hDone ⊢
           exact hDone)
    · next hGe =>
        dsimp only at hGe
        first
        | omega
        | (simp only [LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map] at hDone ⊢
           exact hDone))

/-! ### Section 5D: Full Row Composition (`b275..b311`) & All-3-Row Part A (`b275 -> b312`) -/

private theorem poly16ToBytes_length_256 {p : Poly16} (hp : p.size = 256) :
    (poly16ToBytes p).length = 512 := by
  rw [poly16ToBytes_eq_vec32 p hp]; exact vec32ToBytes_length _

private theorem reencUDot3Poly_size (a0 a1 a2 r0 r1 r2 : Poly16) :
    (reencUDot3Poly a0 a1 a2 r0 r1 r2).size = 256 := by
  simp [reencUDot3Poly, polyAdd16]

private theorem reencUPoly_size (a0 a1 a2 r0 r1 r2 e1 : Poly16) :
    (reencUPoly a0 a1 a2 r0 r1 r2 e1).size = 256 := by
  simp [reencUPoly, polyAdd16]

private theorem ptsTo_split_prefix (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (n : Nat) (hLen : n ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have hD : bs = bs.take n ++ bs.drop n := (List.take_append_drop n bs).symm
  have hT : (bs.take n).length = n := by simp; omega
  conv_lhs => rw [hD]
  rw [ptsTo_append (by simp; omega), hT]

private theorem ptsTo_join_prefix (base : BitVec 64) (dq : Dfrac) (bs pre : List (BitVec 8))
    (n : Nat) (hPre : pre.length = n) (hLen : n ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base dq pre ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n)) =
      ptsTo base dq (pre ++ bs.drop n) := by
  rw [ptsTo_append (by simp [hPre]; omega), hPre]

private theorem addr_add_nat (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]

/-- Complete single row `row : Fin 3` of Part A (`b275..b311 -> b275 (row+1)` or `b312`). -/
private theorem decaps768_row_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {regs : RegEnv}
    {row : Fin 3} {a0 a1 a2 r0 r1 r2 e1 : Poly16}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (h144 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (h160 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (ha0 : a0.size = 256) (ha1 : a1.size = 256) (ha2 : a2.size = 256)
    (hr0 : r0.size = 256) (hr1 : r1.size = 256) (hr2 : r2.size = 256)
    (he1 : e1.size = 256)
    (hA0 : (stack.drop (7344 + 1536 * row.val)).take 512 = poly16ToBytes a0)
    (hA1 : (stack.drop (7344 + 1536 * row.val + 512)).take 512 = poly16ToBytes a1)
    (hA2 : (stack.drop (7344 + 1536 * row.val + 1024)).take 512 = poly16ToBytes a2)
    (hR0 : (stack.drop 19296).take 512 = poly16ToBytes r0)
    (hR1 : (stack.drop 19808).take 512 = poly16ToBytes r1)
    (hR2 : (stack.drop 20320).take 512 = poly16ToBytes r2)
    (hE1 : (stack.drop (20832 + 512 * row.val)).take 512 = poly16ToBytes e1)
    (hUZero : (stack.drop (22528 + 512 * row.val)).take 512 = List.replicate 512 0#8)
    (hCont :
      ∀ stack', stack'.length = 25792 →
        (stack'.drop (22528 + 512 * row.val)).take 512 =
          poly16ToBytes (reencUPoly a0 a1 a2 r0 r1 r2 e1) →
        (∀ idx < 25792, ¬ (1984 ≤ idx ∧ idx < 2384) → ¬ (11984 ≤ idx ∧ idx < 12496) →
          ¬ (22528 + 512 * row.val ≤ idx ∧ idx < 22528 + 512 * row.val + 512) →
          stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
          if row.val < 2 then
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
              275 (b275Args ab zetasPtr x29Val (row.val + 1)) regs
          else
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
              312 [.int .w64 x29Val] regs) :
    ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        275 (b275Args ab zetasPtr x29Val row.val) regs := by
  have hRowLt := row.isLt
  set dot := reencUDot3Poly a0 a1 a2 r0 r1 r2
  have hDotSz : dot.size = 256 := reencUDot3Poly_size a0 a1 a2 r0 r1 r2
  set p1 := (neonInvNttStage16 2 127 true dot).1
  have hp1Sz : p1.size = 256 := neonInvNttStage16_size hDotSz (by decide) (by decide)
  set p2 := (neonInvNttStage16 4 63 false p1).1
  have hp2Sz : p2.size = 256 := neonInvNttStage16_size hp1Sz (by decide) (by decide)
  set pInv := neonInvNttMontgomery16 dot
  have hInvSz : pInv.size = 256 := neonInvNttMontgomery16_size_local hDotSz
  set uOut := reencUPoly a0 a1 a2 r0 r1 r2 e1
  have hUOutSz : uOut.size = 256 := reencUPoly_size a0 a1 a2 r0 r1 r2 e1
  -- 1. b275..b283 -> b284 (dot product)
  refine decaps768_b275_to_b284 (row := row) hAb hStackLen ha0 ha1 ha2 hr0 hr1 hr2
    hA0 hA1 hA2 hR0 hR1 hR2 hUZero ?_
  intro stack1 hLen1 hU1 hPres1
  -- 2. b284 -> b285 (zero-mem step)
  have hPack284 : ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) := by
    change _ ⊢ emp ∗ _; sep_perm
  refine AtomSep.Entails.trans hPack284 ?_
  let Stop285 : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump 285 (b285Args ab zetasPtr x29Val row.val) regs ∧ m' = []
  have hR284 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop285 284
      (b284Args ab zetasPtr x29Val row.val) regs [] arm64BufRawSem :=
    bufReaches_of_blocks_eq decaps768_blocks_eq (decaps768_b284_step ⟨rfl, rfl⟩)
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop285)
    (F := ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) hR284 ?_ ?_
  · intro nb nvs nrs m' ⟨hJ, hm'⟩; cases hJ; subst hm'
    refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F)
      (by change emp ∗ _ ⊢ _; sep_perm) ?_
    -- 3. b285 -> b286 (InvNTT layer 2 on u_row)
    let uOff := 22528 + 512 * row.val
    let F285 := ptsTo (ab 0) .full (stack1.take uOff) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (uOff + 512)) .full (stack1.drop (uOff + 512)) ∗ F
    have hPack285 : ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
        interpBufMem arm64V4Arch.logic [.init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes dot),
          .init zetasPtr dqZ zetasAtom.bytes] ∗ F285 := by
      rw [ptsTo_split_slice (ab 0) .full stack1 uOff 512 (by omega) (by omega), hU1, interpBufMem_two]
      dsimp only [F285]; sep_perm
    refine AtomSep.Entails.trans hPack285 ?_
    let Stop286 : StepOutcome → BufMem → Prop := fun out m' =>
      out = .jump 286 (b286Args ab zetasPtr x29Val row.val) regs ∧
      m' = [.init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p1),
            .init zetasPtr dqZ zetasAtom.bytes]
    have hR285 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop286 285
        (b285Args ab zetasPtr x29Val row.val) regs
        [.init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes dot), .init zetasPtr dqZ zetasAtom.bytes]
        arm64BufRawSem :=
      bufReaches_of_blocks_eq decaps768_blocks_eq (decaps768_b285_to_b286 hDotSz rfl ⟨rfl, rfl⟩)
    refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop286) (F := F285) hR285 ?_ ?_
    · intro nb nvs nrs m' ⟨hJ, hm'⟩; cases hJ; subst hm'
      set stack2 := updateSlice stack1 uOff (poly16ToBytes p1)
      have hLen2 : stack2.length = 25792 :=
        (updateSlice_length (by rw [poly16ToBytes_length_256 hp1Sz]; omega)).trans hLen1
      have hU2 : (stack2.drop uOff).take 512 = poly16ToBytes p1 :=
        updateSlice_slice_eq (poly16ToBytes_length_256 hp1Sz) (by omega)
      have hUnpack286 : interpBufMem arm64V4Arch.logic
          [.init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p1), .init zetasPtr dqZ zetasAtom.bytes] ∗ F285 ⊢
          ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F := by
        rw [interpBufMem_two]
        dsimp only [F285]
        rw [← ptsTo_join_updateSlice (ab 0) .full stack1 (poly16ToBytes p1) uOff 512
          (poly16ToBytes_length_256 hp1Sz) (by omega) (by omega)]
        sep_perm
      refine AtomSep.Entails.trans hUnpack286 ?_
      -- 4. b286 -> b287 (loads cst400 at ab 0 + 144)
      have hHdr160_144 : ((stack2.take 160).drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
        have hEq : (stack2.drop 144).take 16 = (stack.drop 144).take 16 :=
          slice_eq_of_pointwise fun i hi => by
            rw [updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hp1Sz]; omega)
              (by rw [poly16ToBytes_length_256 hp1Sz]; omega)]
            exact hPres1 (144 + i) (by omega) (by omega) (by omega)
        exact hEq.trans h144
      let F286 := ptsTo (ab 0 + BitVec.ofNat 64 160) .full (stack2.drop 160) ∗
        ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F
      have hPack286 : ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
          interpBufMem arm64V4Arch.logic [.init (ab 0) .full (stack2.take 160)] ∗ F286 := by
        rw [ptsTo_split_prefix (ab 0) .full stack2 160 (by omega) (by omega), interpBufMem_one]
        dsimp only [F286]; sep_perm
      refine AtomSep.Entails.trans hPack286 ?_
      let Stop287 : StepOutcome → BufMem → Prop := fun out m' =>
        out = .jump 287 (b287Args ab zetasPtr x29Val row.val) regs ∧
        m' = [.init (ab 0) .full (stack2.take 160)]
      have hR286 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop287 286
          (b286Args ab zetasPtr x29Val row.val) regs [.init (ab 0) .full (stack2.take 160)] arm64BufRawSem :=
        bufReaches_of_blocks_eq decaps768_blocks_eq
          (decaps768_b286_step (by simp [hLen2]) hHdr160_144 ⟨rfl, rfl⟩)
      refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop287) (F := F286) hR286 ?_ ?_
      · intro nb nvs nrs m' ⟨hJ, hm'⟩; cases hJ; subst hm'
        have hUnpack287 : interpBufMem arm64V4Arch.logic [.init (ab 0) .full (stack2.take 160)] ∗ F286 ⊢
            ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F := by
          rw [interpBufMem_one]; dsimp only [F286]
          rw [ptsTo_split_prefix (ab 0) .full stack2 160 (by omega) (by omega)]; sep_perm
        refine AtomSep.Entails.trans hUnpack287 ?_
        -- 5. b287 -> b288 (InvNTT layer 4 on u_row)
        let F287 := ptsTo (ab 0) .full (stack2.take uOff) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (uOff + 512)) .full (stack2.drop (uOff + 512)) ∗ F
        have hPack287 : ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
            interpBufMem arm64V4Arch.logic [.init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p1),
              .init zetasPtr dqZ zetasAtom.bytes] ∗ F287 := by
          rw [ptsTo_split_slice (ab 0) .full stack2 uOff 512 (by omega) (by omega), hU2, interpBufMem_two]
          dsimp only [F287]; sep_perm
        refine AtomSep.Entails.trans hPack287 ?_
        let Stop288 : StepOutcome → BufMem → Prop := fun out m' =>
          out = .jump 288 (b288Args ab zetasPtr x29Val row.val) regs ∧
          m' = [.init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p2),
                .init zetasPtr dqZ zetasAtom.bytes]
        have hR287 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop288 287
            (b287Args ab zetasPtr x29Val row.val) regs
            [.init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p1), .init zetasPtr dqZ zetasAtom.bytes]
            arm64BufRawSem :=
          bufReaches_of_blocks_eq decaps768_blocks_eq (decaps768_b287_to_b288 hp1Sz rfl ⟨rfl, rfl⟩)
        refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop288) (F := F287) hR287 ?_ ?_
        · intro nb nvs nrs m' ⟨hJ, hm'⟩; cases hJ; subst hm'
          set stack3 := updateSlice stack2 uOff (poly16ToBytes p2)
          have hLen3 : stack3.length = 25792 :=
            (updateSlice_length (by rw [poly16ToBytes_length_256 hp2Sz]; omega)).trans hLen2
          have hU3 : (stack3.drop uOff).take 512 = poly16ToBytes p2 :=
            updateSlice_slice_eq (poly16ToBytes_length_256 hp2Sz) (by omega)
          have hUnpack288 : interpBufMem arm64V4Arch.logic
              [.init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p2), .init zetasPtr dqZ zetasAtom.bytes] ∗ F287 ⊢
              ptsTo (ab 0) .full stack3 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F := by
            rw [interpBufMem_two]; dsimp only [F287]
            rw [← ptsTo_join_updateSlice (ab 0) .full stack2 (poly16ToBytes p2) uOff 512
              (poly16ToBytes_length_256 hp2Sz) (by omega) (by omega)]; sep_perm
          refine AtomSep.Entails.trans hUnpack288 ?_
          -- 6. b288..b309 -> b310 (InvNTT stages 3..8 on [stack3.take 2384, u_row])
          let mid288 := (stack3.drop 2384).take (uOff - 2384)
          let F288 := ptsTo (ab 0 + BitVec.ofNat 64 2384) .full mid288 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (uOff + 512)) .full (stack3.drop (uOff + 512)) ∗
            ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F
          have hSplit288 : ptsTo (ab 0) .full stack3 =
              (ptsTo (ab 0) .full (stack3.take 2384) ∗
               ptsTo (ab 0 + BitVec.ofNat 64 2384) .full mid288 ∗
               ptsTo (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p2) ∗
               ptsTo (ab 0 + BitVec.ofNat 64 (uOff + 512)) .full (stack3.drop (uOff + 512))) := by
            have h1 := ptsTo_split_prefix (ab 0) .full stack3 2384 (by omega) (by omega)
            have h2 := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 2384) .full (stack3.drop 2384)
              (uOff - 2384) 512 (by simp [hLen3]; omega) (by simp [hLen3])
            rw [List.drop_drop, List.drop_drop, show 2384 + (uOff - 2384) = uOff by omega, hU3,
                addr_add_nat, addr_add_nat, show 2384 + (uOff - 2384) = uOff by omega,
                show 2384 + (uOff - 2384 + 512) = uOff + 512 by omega] at h2
            rw [h1, h2]
          have hPack288 : ptsTo (ab 0) .full stack3 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
              interpBufMem arm64V4Arch.logic [.init (ab 0) .full (stack3.take 2384),
                .init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p2)] ∗ F288 := by
            rw [hSplit288, interpBufMem_two]; dsimp only [F288]; sep_perm
          refine AtomSep.Entails.trans hPack288 ?_
          let Stop310 : StepOutcome → BufMem → Prop := fun out m' =>
            out = .jump 310 (b310Args ab zetasPtr x29Val row.val) regs ∧
            ∃ s2384', s2384'.length = 2384 ∧ (∀ idx < 1984, s2384'[idx]? = (stack3.take 2384)[idx]?) ∧
              m' = [.init (ab 0) .full s2384', .init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes pInv)]
          have hR288 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop310 288
              (b288Args ab zetasPtr x29Val row.val) regs
              [.init (ab 0) .full (stack3.take 2384), .init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes p2)]
              arm64BufRawSem :=
            bufReaches_of_blocks_eq decaps768_blocks_eq
              (decaps768_b288_to_b310 (by simp [hLen3]) hDotSz rfl fun s2384' hL hP => ⟨rfl, s2384', hL, hP, rfl⟩)
          refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop310) (F := F288) hR288 ?_ ?_
          · intro nb nvs nrs m' ⟨hJ, s2384', hSLen, hSPres, hm'⟩; cases hJ; subst hm'
            set stack4 := updateSlice (s2384' ++ stack3.drop 2384) uOff (poly16ToBytes pInv)
            have hS34Len : (s2384' ++ stack3.drop 2384).length = 25792 := by simp [hSLen, hLen3]
            have hLen4 : stack4.length = 25792 :=
              (updateSlice_length (by rw [poly16ToBytes_length_256 hInvSz]; omega)).trans hS34Len
            have hJoin288 : interpBufMem arm64V4Arch.logic
                [.init (ab 0) .full s2384', .init (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes pInv)] ∗ F288 ⊢
                ptsTo (ab 0) .full stack4 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F := by
              rw [interpBufMem_two]; dsimp only [F288]
              have hJoinMid : (ptsTo (ab 0 + BitVec.ofNat 64 2384) .full mid288 ∗
                  ptsTo (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes pInv) ∗
                  ptsTo (ab 0 + BitVec.ofNat 64 (uOff + 512)) .full (stack3.drop (uOff + 512))) =
                  ptsTo (ab 0 + BitVec.ofNat 64 2384) .full (updateSlice (stack3.drop 2384) (uOff - 2384) (poly16ToBytes pInv)) := by
                have h := ptsTo_join_updateSlice (ab 0 + BitVec.ofNat 64 2384) .full (stack3.drop 2384)
                  (poly16ToBytes pInv) (uOff - 2384) 512 (poly16ToBytes_length_256 hInvSz)
                  (by simp [hLen3]; omega) (by simp [hLen3])
                rw [addr_add_nat, addr_add_nat, show 2384 + (uOff - 2384) = uOff by omega,
                    show 2384 + (uOff - 2384 + 512) = uOff + 512 by omega, List.drop_drop,
                    show 2384 + (uOff - 2384 + 512) = uOff + 512 by omega] at h
                exact h
              have hEqS4 : s2384' ++ updateSlice (stack3.drop 2384) (uOff - 2384) (poly16ToBytes pInv) = stack4 := by
                apply List.ext_getElem?
                intro idx
                by_cases h1 : idx < 2384
                · rw [List.getElem?_append_left (by omega),
                      updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hInvSz]; omega)
                        (by rw [poly16ToBytes_length_256 hInvSz]; omega),
                      List.getElem?_append_left (by omega)]
                · rw [List.getElem?_append_right (by omega)]
                  by_cases h2 : uOff ≤ idx ∧ idx < uOff + 512
                  · have hP1 := updateSlice_slice_eq (bs := stack3.drop 2384) (off := uOff - 2384) (n := 512)
                      (poly16ToBytes_length_256 hInvSz) (by simp [hLen3]; omega)
                    have hP2 := updateSlice_slice_eq (bs := s2384' ++ stack3.drop 2384) (off := uOff) (n := 512)
                      (poly16ToBytes_length_256 hInvSz) (by omega)
                    have hAt := congrArg (fun l => l[idx - uOff]?) (hP1.trans hP2.symm)
                    simp only [List.getElem?_take_of_lt (show idx - uOff < 512 by omega), List.getElem?_drop,
                      show uOff - 2384 + (idx - uOff) = idx - 2384 by omega,
                      show uOff + (idx - uOff) = idx by omega] at hAt
                    rw [hSLen]; exact hAt
                  · rw [updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hInvSz]; simp [hLen3]; omega)
                          (by rw [poly16ToBytes_length_256 hInvSz]; omega),
                        updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hInvSz]; omega)
                          (by rw [poly16ToBytes_length_256 hInvSz]; omega),
                        List.getElem?_append_right (by omega), hSLen, List.getElem?_drop,
                        show 2384 + (idx - 2384) = idx by omega]
              have hJoinAll : (ptsTo (ab 0) .full s2384' ∗
                  ptsTo (ab 0 + BitVec.ofNat 64 2384) .full (updateSlice (stack3.drop 2384) (uOff - 2384) (poly16ToBytes pInv))) =
                  ptsTo (ab 0) .full stack4 := by
                rw [← hEqS4, ptsTo_append (by
                  rw [hSLen, updateSlice_length (by rw [poly16ToBytes_length_256 hInvSz]; simp [hLen3]; omega)]
                  simp [hLen3]), hSLen]
              refine AtomSep.Entails.trans (Q := (ptsTo (ab 0) .full s2384' ∗
                  (ptsTo (ab 0 + BitVec.ofNat 64 2384) .full mid288 ∗
                   ptsTo (ab 0 + BitVec.ofNat 64 uOff) .full (poly16ToBytes pInv) ∗
                   ptsTo (ab 0 + BitVec.ofNat 64 (uOff + 512)) .full (stack3.drop (uOff + 512)))) ∗
                  ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) (by sep_perm) ?_
              rw [hJoinMid, hJoinAll]; exact AtomSep.Entails.refl _
            refine AtomSep.Entails.trans hJoin288 ?_
            have hPres4 : ∀ idx < 25792, ¬ (1984 ≤ idx ∧ idx < 2384) → ¬ (11984 ≤ idx ∧ idx < 12496) →
                ¬ (uOff ≤ idx ∧ idx < uOff + 512) → stack4[idx]? = stack[idx]? := by
              intro idx hIdx hNotS hNotSc hNotU
              rw [updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hInvSz]; omega)
                (by rw [poly16ToBytes_length_256 hInvSz]; omega)]
              by_cases h1 : idx < 2384
              · rw [List.getElem?_append_left (by omega), hSPres idx (by omega),
                    List.getElem?_take_of_lt h1]
                rw [updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hp2Sz]; omega)
                      (by rw [poly16ToBytes_length_256 hp2Sz]; omega),
                    updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hp1Sz]; omega)
                      (by rw [poly16ToBytes_length_256 hp1Sz]; omega)]
                exact hPres1 idx hIdx hNotSc hNotU
              · rw [List.getElem?_append_right (by omega), hSLen, List.getElem?_drop,
                    show 2384 + (idx - 2384) = idx by omega,
                    updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hp2Sz]; omega)
                      (by rw [poly16ToBytes_length_256 hp2Sz]; omega),
                    updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hp1Sz]; omega)
                      (by rw [poly16ToBytes_length_256 hp1Sz]; omega)]
                exact hPres1 idx hIdx hNotSc hNotU
            -- 7. b310 -> b311 (scale 1441 + add e1 + Barrett on [uAll (22528..24064), e1_row])
            let eOff := 20832 + 512 * row.val
            let uAll4 := (stack4.drop 22528).take 1536
            have hUAll4Len : uAll4.length = 1536 := by simp [uAll4, hLen4]
            have hUAll4Row : (uAll4.drop (512 * row.val)).take 512 = poly16ToBytes pInv := by
              rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
              exact updateSlice_slice_eq (poly16ToBytes_length_256 hInvSz) (by omega)
            have hE1_4 : (stack4.drop eOff).take 512 = poly16ToBytes e1 := by
              have hEq := slice_eq_of_pointwise (bs₁ := stack4) (bs₂ := stack) (off := eOff) (len := 512)
                fun i hi => hPres4 (eOff + i) (by omega) (by omega) (by omega) (by omega)
              exact hEq.trans hE1
            let mid310 := (stack4.drop (eOff + 512)).take (22528 - (eOff + 512))
            let F310 := ptsTo (ab 0) .full (stack4.take eOff) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (eOff + 512)) .full mid310 ∗
              ptsTo (ab 0 + BitVec.ofNat 64 24064) .full (stack4.drop 24064) ∗
              ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F
            have hSplit310 : ptsTo (ab 0) .full stack4 =
                (ptsTo (ab 0) .full (stack4.take eOff) ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 eOff) .full (poly16ToBytes e1) ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 (eOff + 512)) .full mid310 ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 22528) .full uAll4 ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 24064) .full (stack4.drop 24064)) := by
              have h1 := ptsTo_split_slice (ab 0) .full stack4 eOff 512 (by omega) (by omega)
              have h2 := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 (eOff + 512)) .full (stack4.drop (eOff + 512))
                (22528 - (eOff + 512)) 1536 (by simp [hLen4]; omega) (by simp [hLen4]; omega)
              rw [List.drop_drop, List.drop_drop, show eOff + 512 + (22528 - (eOff + 512)) = 22528 by omega,
                  show eOff + 512 + (22528 - (eOff + 512) + 1536) = 24064 by omega,
                  addr_add_nat, addr_add_nat, show eOff + 512 + (22528 - (eOff + 512)) = 22528 by omega,
                  show eOff + 512 + (22528 - (eOff + 512) + 1536) = 24064 by omega] at h2
              rw [h1, hE1_4, h2]
            have hPack310 : ptsTo (ab 0) .full stack4 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
                interpBufMem arm64V4Arch.logic [.init (ab 0 + 22528#64) .full uAll4,
                  .init (ab 0 + BitVec.ofNat 64 eOff) .full (poly16ToBytes e1)] ∗ F310 := by
              rw [hSplit310, interpBufMem_two]; dsimp only [F310]; sep_perm
            refine AtomSep.Entails.trans hPack310 ?_
            let Stop311 : StepOutcome → BufMem → Prop := fun out m' =>
              out = .jump 311 (b311Args ab zetasPtr x29Val row.val) regs ∧
              m' = [.init (ab 0 + 22528#64) .full (updateSlice uAll4 (512 * row.val) (poly16ToBytes uOut)),
                    .init (ab 0 + BitVec.ofNat 64 eOff) .full (poly16ToBytes e1)]
            have hR310 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop311 310
                (b310Args ab zetasPtr x29Val row.val) regs
                [.init (ab 0 + 22528#64) .full uAll4, .init (ab 0 + BitVec.ofNat 64 eOff) .full (poly16ToBytes e1)]
                arm64BufRawSem :=
              bufReaches_of_blocks_eq decaps768_blocks_eq
                (decaps768_b310_to_b311 (row := row) hUAll4Len hDotSz he1 hUAll4Row ⟨rfl, rfl⟩)
            refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop311) (F := F310) hR310 ?_ ?_
            · intro nb nvs nrs m' ⟨hJ, hm'⟩; cases hJ; subst hm'
              set stack5 := updateSlice stack4 22528 (updateSlice uAll4 (512 * row.val) (poly16ToBytes uOut))
              have hUpdUAllLen : (updateSlice uAll4 (512 * row.val) (poly16ToBytes uOut)).length = 1536 :=
                (updateSlice_length (by rw [poly16ToBytes_length_256 hUOutSz, hUAll4Len]; omega)).trans hUAll4Len
              have hLen5 : stack5.length = 25792 :=
                (updateSlice_length (by rw [hUpdUAllLen]; omega)).trans hLen4
              have hJoin310 : interpBufMem arm64V4Arch.logic
                  [.init (ab 0 + 22528#64) .full (updateSlice uAll4 (512 * row.val) (poly16ToBytes uOut)),
                   .init (ab 0 + BitVec.ofNat 64 eOff) .full (poly16ToBytes e1)] ∗ F310 ⊢
                  ptsTo (ab 0) .full stack5 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F := by
                rw [interpBufMem_two]; dsimp only [F310]
                have hS := ptsTo_split_slice (ab 0) .full stack5 eOff 512 (by omega) (by omega)
                have hS2 := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 (eOff + 512)) .full (stack5.drop (eOff + 512))
                  (22528 - (eOff + 512)) 1536 (by simp [hLen5]; omega) (by simp [hLen5]; omega)
                rw [List.drop_drop, List.drop_drop, show eOff + 512 + (22528 - (eOff + 512)) = 22528 by omega,
                    show eOff + 512 + (22528 - (eOff + 512) + 1536) = 24064 by omega,
                    addr_add_nat, addr_add_nat, show eOff + 512 + (22528 - (eOff + 512)) = 22528 by omega,
                    show eOff + 512 + (22528 - (eOff + 512) + 1536) = 24064 by omega] at hS2
                have hTake5 : stack5.take eOff = stack4.take eOff := by
                  simpa only [List.drop_zero] using slice_eq_of_pointwise (bs₁ := stack5) (bs₂ := stack4) (off := 0) (len := eOff)
                    fun i hi => updateSlice_getElem?_of_outside (by rw [hUpdUAllLen]; omega) (by rw [hUpdUAllLen]; omega)
                have hE5 : (stack5.drop eOff).take 512 = poly16ToBytes e1 :=
                  (slice_eq_of_pointwise fun i hi => updateSlice_getElem?_of_outside (by rw [hUpdUAllLen]; omega)
                    (by rw [hUpdUAllLen]; omega)).trans hE1_4
                have hMid5 : (stack5.drop (eOff + 512)).take (22528 - (eOff + 512)) = mid310 :=
                  slice_eq_of_pointwise fun i hi => updateSlice_getElem?_of_outside (by rw [hUpdUAllLen]; omega)
                    (by rw [hUpdUAllLen]; omega)
                have hUAll5 : (stack5.drop 22528).take 1536 = updateSlice uAll4 (512 * row.val) (poly16ToBytes uOut) :=
                  updateSlice_slice_eq hUpdUAllLen (by omega)
                have hDrop5 : stack5.drop 24064 = stack4.drop 24064 := by
                  apply List.ext_getElem?; intro i
                  simp only [List.getElem?_drop]
                  exact updateSlice_getElem?_of_outside (by rw [hUpdUAllLen]; omega) (by rw [hUpdUAllLen]; omega)
                rw [hS, hS2, hTake5, hE5, hMid5, hUAll5, hDrop5]; sep_perm
              refine AtomSep.Entails.trans hJoin310 ?_
              have hU5 : (stack5.drop uOff).take 512 = poly16ToBytes uOut := by
                have hUAll5 := updateSlice_slice_eq (bs := stack4) (off := 22528) (n := 1536) hUpdUAllLen (by omega)
                have hSub := congrArg (fun l => (l.drop (512 * row.val)).take 512) hUAll5
                rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at hSub
                exact hSub.trans (updateSlice_slice_eq (poly16ToBytes_length_256 hUOutSz) (by rw [hUAll4Len]; omega))
              have hPres5 : ∀ idx < 25792, ¬ (1984 ≤ idx ∧ idx < 2384) → ¬ (11984 ≤ idx ∧ idx < 12496) →
                  ¬ (uOff ≤ idx ∧ idx < uOff + 512) → stack5[idx]? = stack[idx]? := by
                intro idx hIdx hNotS hNotSc hNotU
                by_cases hInUAll : 22528 ≤ idx ∧ idx < 24064
                · have hUAll5 := updateSlice_slice_eq (bs := stack4) (off := 22528) (n := 1536) hUpdUAllLen (by omega)
                  have hAt := congrArg (fun l => l[idx - 22528]?) hUAll5
                  simp only [List.getElem?_take_of_lt (show idx - 22528 < 1536 by omega), List.getElem?_drop,
                    show 22528 + (idx - 22528) = idx by omega] at hAt
                  rw [hAt, updateSlice_getElem?_of_outside (by rw [poly16ToBytes_length_256 hUOutSz, hUAll4Len]; omega)
                    (by rw [poly16ToBytes_length_256 hUOutSz]; omega)]
                  simp only [uAll4, List.getElem?_take_of_lt (show idx - 22528 < 1536 by omega), List.getElem?_drop,
                    show 22528 + (idx - 22528) = idx by omega]
                  exact hPres4 idx hIdx hNotS hNotSc hNotU
                · rw [updateSlice_getElem?_of_outside (by rw [hUpdUAllLen]; omega) (by rw [hUpdUAllLen]; omega)]
                  exact hPres4 idx hIdx hNotS hNotSc hNotU
              -- 8. b311 -> b275 (row + 1) or b312
              have hHdr176_160 : ((stack5.take 176).drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := by
                rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                exact (slice_eq_of_pointwise fun i hi => hPres5 (160 + i) (by omega) (by omega) (by omega) (by omega)).trans h160
              let F311 := ptsTo (ab 0 + BitVec.ofNat 64 176) .full (stack5.drop 176) ∗
                ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F
              have hPack311 : ptsTo (ab 0) .full stack5 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
                  interpBufMem arm64V4Arch.logic [.init (ab 0) .full (stack5.take 176)] ∗ F311 := by
                rw [ptsTo_split_prefix (ab 0) .full stack5 176 (by omega) (by omega), interpBufMem_one]
                dsimp only [F311]; sep_perm
              refine AtomSep.Entails.trans hPack311 ?_
              let StopNext : StepOutcome → BufMem → Prop := fun out m' =>
                (if row.val < 2 then out = .jump 275 (b275Args ab zetasPtr x29Val (row.val + 1)) regs
                 else out = .jump 312 [.int .w64 x29Val] regs) ∧
                m' = [.init (ab 0) .full (stack5.take 176)]
              have hR311 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase StopNext 311
                  (b311Args ab zetasPtr x29Val row.val) regs [.init (ab 0) .full (stack5.take 176)] arm64BufRawSem :=
                bufReaches_of_blocks_eq decaps768_blocks_eq
                  (decaps768_b311_step (row := row) (by simp [hLen5]) hHdr176_160
                    (by split <;> (rename_i h; dsimp only [StopNext]; simp only [h, ↓reduceIte]; exact ⟨trivial, trivial⟩)))
              refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := StopNext) (F := F311) hR311 ?_ ?_
              · intro nb nvs nrs m' ⟨hJ, hm'⟩; subst hm'
                have hUnpack311 : interpBufMem arm64V4Arch.logic [.init (ab 0) .full (stack5.take 176)] ∗ F311 ⊢
                    ptsTo (ab 0) .full stack5 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F := by
                  rw [interpBufMem_one]; dsimp only [F311]
                  rw [ptsTo_split_prefix (ab 0) .full stack5 176 (by omega) (by omega)]; sep_perm
                refine AtomSep.Entails.trans hUnpack311 ?_
                have hC := hCont stack5 hLen5 hU5 hPres5
                split at hJ
                · next hLt => cases hJ; simpa only [hLt, ↓reduceIte] using hC
                · next hGe => cases hJ; simpa only [hGe, ↓reduceIte] using hC
              · intro vals _ m' ⟨hJ, _⟩; split at hJ <;> cases hJ
            · intro vals _ m' ⟨hJ, _⟩; cases hJ
          · intro vals _ m' ⟨hJ, _⟩; cases hJ
        · intro vals _ m' ⟨hJ, _⟩; cases hJ
      · intro vals _ m' ⟨hJ, _⟩; cases hJ
    · intro vals _ m' ⟨hJ, _⟩; cases hJ
  · intro vals _ m' ⟨hJ, _⟩; cases hJ

/-- Complete all 3 rows of Part A (`b275 -> b312`): computes `u0, u1, u2` at `[22528..24064)`. -/
private theorem decaps768_b275_to_b312
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {regs : RegEnv}
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 r0 r1 r2 e10 e11 e12 : Poly16}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (h144 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (h160 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (ha00 : a00.size = 256) (ha01 : a01.size = 256) (ha02 : a02.size = 256)
    (ha10 : a10.size = 256) (ha11 : a11.size = 256) (ha12 : a12.size = 256)
    (ha20 : a20.size = 256) (ha21 : a21.size = 256) (ha22 : a22.size = 256)
    (hr0 : r0.size = 256) (hr1 : r1.size = 256) (hr2 : r2.size = 256)
    (he10 : e10.size = 256) (he11 : e11.size = 256) (he12 : e12.size = 256)
    (hA00 : (stack.drop 7344).take 512 = poly16ToBytes a00)
    (hA01 : (stack.drop 7856).take 512 = poly16ToBytes a01)
    (hA02 : (stack.drop 8368).take 512 = poly16ToBytes a02)
    (hA10 : (stack.drop 8880).take 512 = poly16ToBytes a10)
    (hA11 : (stack.drop 9392).take 512 = poly16ToBytes a11)
    (hA12 : (stack.drop 9904).take 512 = poly16ToBytes a12)
    (hA20 : (stack.drop 10416).take 512 = poly16ToBytes a20)
    (hA21 : (stack.drop 10928).take 512 = poly16ToBytes a21)
    (hA22 : (stack.drop 11440).take 512 = poly16ToBytes a22)
    (hR0 : (stack.drop 19296).take 512 = poly16ToBytes r0)
    (hR1 : (stack.drop 19808).take 512 = poly16ToBytes r1)
    (hR2 : (stack.drop 20320).take 512 = poly16ToBytes r2)
    (hE10 : (stack.drop 20832).take 512 = poly16ToBytes e10)
    (hE11 : (stack.drop 21344).take 512 = poly16ToBytes e11)
    (hE12 : (stack.drop 21856).take 512 = poly16ToBytes e12)
    (hUZero : (stack.drop 22528).take 1536 = List.replicate 1536 0#8)
    (hCont :
      let u0 := reencUPoly a00 a01 a02 r0 r1 r2 e10
      let u1 := reencUPoly a10 a11 a12 r0 r1 r2 e11
      let u2 := reencUPoly a20 a21 a22 r0 r1 r2 e12
      ∀ stack', stack'.length = 25792 →
        (stack'.drop 22528).take 512 = poly16ToBytes u0 →
        (stack'.drop 23040).take 512 = poly16ToBytes u1 →
        (stack'.drop 23552).take 512 = poly16ToBytes u2 →
        (∀ idx < 25792, ¬ (1984 ≤ idx ∧ idx < 2384) → ¬ (11984 ≤ idx ∧ idx < 12496) →
          ¬ (22528 ≤ idx ∧ idx < 24064) → stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
            312 [.int .w64 x29Val] regs) :
    ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        275 (b275Args ab zetasPtr x29Val 0) regs := by
  have hZeroSub : ∀ k : Nat, k < 3 → (stack.drop (22528 + 512 * k)).take 512 = List.replicate 512 0#8 := by
    intro k hk
    have h := congrArg (fun l => (l.drop (512 * k)).take 512) hUZero
    rw [List.drop_take, List.drop_drop, List.take_take] at h
    simp only [List.drop_replicate, List.take_replicate] at h
    rw [show min 512 (1536 - 512 * k) = 512 by omega] at h
    exact h
  -- Row 0
  refine decaps768_row_step (row := ⟨0, by decide⟩) hAb hStackLen h144 h160
    ha00 ha01 ha02 hr0 hr1 hr2 he10 hA00 hA01 hA02 hR0 hR1 hR2 hE10 (hZeroSub 0 (by decide)) ?_
  intro s1 hL1 hU0_1 hP1
  dsimp only at hU0_1 hP1
  dsimp only [show (0 : Nat) < 2 by decide, ↓reduceIte]
  -- Row 1
  refine decaps768_row_step (row := ⟨1, by decide⟩) hAb hL1
    ((slice_eq_of_pointwise fun i hi => hP1 (144 + i) (by omega) (by omega) (by omega) (by omega)).trans h144)
    ((slice_eq_of_pointwise fun i hi => hP1 (160 + i) (by omega) (by omega) (by omega) (by omega)).trans h160)
    ha10 ha11 ha12 hr0 hr1 hr2 he11
    ((slice_eq_of_pointwise fun i hi => hP1 (8880 + i) (by omega) (by omega) (by omega) (by omega)).trans hA10)
    ((slice_eq_of_pointwise fun i hi => hP1 (9392 + i) (by omega) (by omega) (by omega) (by omega)).trans hA11)
    ((slice_eq_of_pointwise fun i hi => hP1 (9904 + i) (by omega) (by omega) (by omega) (by omega)).trans hA12)
    ((slice_eq_of_pointwise fun i hi => hP1 (19296 + i) (by omega) (by omega) (by omega) (by omega)).trans hR0)
    ((slice_eq_of_pointwise fun i hi => hP1 (19808 + i) (by omega) (by omega) (by omega) (by omega)).trans hR1)
    ((slice_eq_of_pointwise fun i hi => hP1 (20320 + i) (by omega) (by omega) (by omega) (by omega)).trans hR2)
    ((slice_eq_of_pointwise fun i hi => hP1 (21344 + i) (by omega) (by omega) (by omega) (by omega)).trans hE11)
    ((slice_eq_of_pointwise fun i hi => hP1 (23040 + i) (by omega) (by omega) (by omega) (by omega)).trans (hZeroSub 1 (by decide))) ?_
  intro s2 hL2 hU1_2 hP2
  dsimp only at hU1_2 hP2
  dsimp only [show (1 : Nat) < 2 by decide, ↓reduceIte]
  have hP12 : ∀ idx < 25792, ¬ (1984 ≤ idx ∧ idx < 2384) → ¬ (11984 ≤ idx ∧ idx < 12496) →
      ¬ (22528 ≤ idx ∧ idx < 23552) → s2[idx]? = stack[idx]? := fun idx h1 h2 h3 h4 =>
    (hP2 idx h1 h2 h3 (by omega)).trans (hP1 idx h1 h2 h3 (by omega))
  -- Row 2
  refine decaps768_row_step (row := ⟨2, by decide⟩) hAb hL2
    ((slice_eq_of_pointwise fun i hi => hP12 (144 + i) (by omega) (by omega) (by omega) (by omega)).trans h144)
    ((slice_eq_of_pointwise fun i hi => hP12 (160 + i) (by omega) (by omega) (by omega) (by omega)).trans h160)
    ha20 ha21 ha22 hr0 hr1 hr2 he12
    ((slice_eq_of_pointwise fun i hi => hP12 (10416 + i) (by omega) (by omega) (by omega) (by omega)).trans hA20)
    ((slice_eq_of_pointwise fun i hi => hP12 (10928 + i) (by omega) (by omega) (by omega) (by omega)).trans hA21)
    ((slice_eq_of_pointwise fun i hi => hP12 (11440 + i) (by omega) (by omega) (by omega) (by omega)).trans hA22)
    ((slice_eq_of_pointwise fun i hi => hP12 (19296 + i) (by omega) (by omega) (by omega) (by omega)).trans hR0)
    ((slice_eq_of_pointwise fun i hi => hP12 (19808 + i) (by omega) (by omega) (by omega) (by omega)).trans hR1)
    ((slice_eq_of_pointwise fun i hi => hP12 (20320 + i) (by omega) (by omega) (by omega) (by omega)).trans hR2)
    ((slice_eq_of_pointwise fun i hi => hP12 (21856 + i) (by omega) (by omega) (by omega) (by omega)).trans hE12)
    ((slice_eq_of_pointwise fun i hi => hP12 (23552 + i) (by omega) (by omega) (by omega) (by omega)).trans (hZeroSub 2 (by decide))) ?_
  intro s3 hL3 hU2_3 hP3
  dsimp only at hU2_3 hP3
  dsimp only [show ¬ ((2 : Nat) < 2) by decide, ↓reduceIte]
  exact hCont s3 hL3
    ((slice_eq_of_pointwise fun i hi => (hP3 (22528 + i) (by omega) (by omega) (by omega) (by omega)).trans
      (hP2 (22528 + i) (by omega) (by omega) (by omega) (by omega))).trans hU0_1)
    ((slice_eq_of_pointwise fun i hi => hP3 (23040 + i) (by omega) (by omega) (by omega) (by omega)).trans hU1_2)
    hU2_3
    (fun idx h1 h2 h3 h4 => (hP3 idx h1 h2 h3 (by omega)).trans (hP12 idx h1 h2 h3 (by omega)))

/-! ## Section 6: Part B — Compress10 + Serialize10 (`b312..b316 -> b317`) -/

private theorem exec_store_ptsTo
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}
    {w : MemW} {a : BitVec 64} {v : Val} {oldBs : List (BitVec 8)} {F : SepProp}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {addrVar valVar : VarId}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = v)
    (hLen : oldBs.length = w.bytes)
    (hCont : (F ∗ ptsTo a .full (Val.encodeLE w v)) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env regs k)) :
    (ptsTo a .full oldBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.store w addrVar valVar) :: rest) env regs k) := by
  dsimp only [evalPromotedOps, arm64WpFuncM] at hCont ⊢
  rw [hAddr, hVal]
  exact wpFuncM_store_full (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (onExit := fun o _ => onExit o) hLen hCont

private theorem exec_store_in_stack
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}
    {w : MemW} {off : Nat} {v : Val} {stack : List (BitVec 8)} {F : SepProp}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {addrVar valVar : VarId}
    (hLen : stack.length = 25792) (hRange : off + w.bytes ≤ 25792)
    (hAddr : (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = v)
    (hEncLen : (Val.encodeLE w v).length = w.bytes)
    (hCont : (ptsTo (ab 0) .full (updateSlice stack off (Val.encodeLE w v)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.store w addrVar valVar) :: rest) env regs k) := by
  let Frest := ptsTo (ab 0) .full (stack.take off) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ F
  have hSplit : ptsTo (ab 0) .full stack ∗ F ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((stack.drop off).take w.bytes) ∗ Frest := by
    rw [ptsTo_split_slice (ab 0) .full stack off w.bytes (by omega) (by omega)]
    dsimp only [Frest]; sep_perm
  refine AtomSep.Entails.trans hSplit (exec_store_ptsTo hAddr hVal (by simp [hLen]; omega) ?_)
  have hJoin : Frest ∗ ptsTo (ab 0 + BitVec.ofNat 64 off) .full (Val.encodeLE w v) ⊢
      ptsTo (ab 0) .full (updateSlice stack off (Val.encodeLE w v)) ∗ F := by
    dsimp only [Frest]
    rw [← ptsTo_join_updateSlice (ab 0) .full stack (Val.encodeLE w v) off w.bytes
      hEncLen (by omega) (by omega)]
    sep_perm
  exact AtomSep.Entails.trans hJoin hCont

private theorem exec_pure_ops_fast
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal} {F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    (hStep : stepMlKemOpsFast emptySymMap emptyAllocaMap ops senv [] = some (senv', []))
    (hCont : F ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (fun _ => 0#64))) regs k)) :
    F ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
        (senv.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (fun _ => 0#64))) regs k) := by
  have h := arm64WpFuncM_of_stepMlKemOpsFast (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (Q := Q) (Qtail := Qtail) (bases := fun _ => 0#64)
    (symMap := emptySymMap) (allocaMap := emptyAllocaMap)
    (ops := ops) (rest := rest) (senv := senv) (senv' := senv')
    (sbufs := []) (sbufs' := []) (m := []) (F := F) (regs := regs) (k := k)
    (fun _ _ h => by simp at h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    hStep symBufsMatch_nil (fun m' hm' => by
      rcases symBufsMatch_nil_elim hm' with rfl
      refine AtomSep.Entails.trans (Q := F) (by change emp ∗ F ⊢ F; sep_perm) hCont)
  exact AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic [] ∗ F)
    (by change F ⊢ emp ∗ F; sep_perm) h

private theorem exec_stack_pure_ops_fast
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {stack : List (BitVec 8)} {F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    (hLen : stack.length = 25792)
    (hStep :
      let sb0 : SymBuf := { base := ab 0, len := 25792, dq := .full, constBytes := some stack }
      stepMlKemOpsFast emptySymMap allocaMap0 ops senv [sb0] = some (senv', [sb0]))
    (hCont : (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
        (senv'.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [{ base := ab 0, len := 25792, dq := .full, constBytes := some stack }])))
        regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
        (senv.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [{ base := ab 0, len := 25792, dq := .full, constBytes := some stack }])))
        regs k) := by
  let sb0 : SymBuf := { base := ab 0, len := 25792, dq := .full, constBytes := some stack }
  have hM0 : sb0.Matches (.init (ab 0) .full stack) := by
    simpa only [sb0, hLen] using LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymBuf.Matches.init_constBytes (base := ab 0) (dq := .full) (bs := stack) (by omega)
  have h := arm64WpFuncM_of_stepMlKemOpsFast (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (Q := Q) (Qtail := Qtail) (bases := symBases [sb0])
    (symMap := emptySymMap) (allocaMap := allocaMap0)
    (ops := ops) (rest := rest) (senv := senv) (senv' := senv')
    (sbufs := [sb0]) (sbufs' := [sb0]) (m := [.init (ab 0) .full stack]) (F := F) (regs := regs) (k := k)
    (symBases_agree [sb0]) (fun _ _ h => nomatch h) (allocaMap0_ok rfl)
    hStep (symBufsMatch_cons hM0 symBufsMatch_nil) (fun m' hm' => by
      rcases symBufsMatch_cons_elim hm' with ⟨c0, r0, rfl, hMc, hR0⟩
      rcases symBufsMatch_nil_elim hR0 with rfl
      rcases hMc with ⟨bs', rfl, _, _, hConst, _, _, _⟩
      cases hConst stack rfl
      refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full stack ∗ F)
        (by rw [interpBufMem_one]; exact AtomSep.Entails.refl _) hCont)
  exact AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F)
    (by rw [interpBufMem_one]; exact AtomSep.Entails.refl _) h

private def b313Args (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (ab 0 + 22528#64),
    .int .w64 (BitVec.ofNat 64 i),
    .int .w64 (ab 0 + 24576#64),
    .int .w64 (ab 0 + 18160#64),
    .int .w64 x29Val,
    .int .w64 (ab 0 + 12000#64),
    .int .w64 (ab 0 + 25424#64) ]

private def b314Args (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (ab 0 + 22528#64),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab 0 + 24576#64),
    .int .w64 (ab 0 + 18160#64),
    .int .w64 x29Val,
    .int .w64 (ab 0 + 12000#64),
    .int .w64 (ab 0 + 25424#64),
    .int .w64 (BitVec.ofNat 64 (320 * i)) ]

private def b315Args (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i c : Nat) : List Val :=
  [ .int .w64 (18446744073709551296#64 + BitVec.ofNat 64 (20 * c)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (22544 + 32 * c)),
    .int .w64 (ab 0 + 22528#64),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab 0 + 24576#64),
    .int .w64 (ab 0 + 18160#64),
    .int .w64 x29Val,
    .int .w64 (ab 0 + 12000#64),
    .int .w64 (ab 0 + 25424#64),
    .int .w64 (BitVec.ofNat 64 (320 * i)),
    .v128 (dup8x16 3329#16),
    .v128 (dup4x32 67107840#32),
    .v128 (dup4x32 1664#32),
    .v128 (dup4x32 10321340#32) ]

private theorem evalPromotedBlockStep_decaps_eq (bid : Nat) (hLt : bid < mlkemV5Decaps768_l1.blocks.length)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (args : List Val) (regs : RegEnv) :
    let blk := mlkemV5Decaps768_l1.blocks[bid]'hLt
    evalPromotedBlockStep (promoteFn mlkemV5Decaps768_l1 decaps768Plan) symAddr ab tls bid args regs =
      evalPromotedOps symAddr ab tls (blk.ops.map .orig) args.reverse regs
        (fun env' regs' => evalPromotedTerm blk.term env' regs') := by
  intro blk
  rw [evalPromotedBlockStep_eq mlkemV5Decaps768_l1 decaps768Plan symAddr ab tls bid hLt args regs,
      promoteBlock_ops_empty decaps768Plan bid _ rfl rfl]

/-- Step `b312 -> b313 (i = 0)`: copies `u'[0..2]` (`[22528..24064)`) into `[12000..13536)`,
    stores Vec metadata at `11992` (`3#64`) and `13536` (`0#64`), and stores the 4 Compress10
    SIMD constants at `[2320..2384)`. -/
private theorem decaps768_b312_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {x29Val : BitVec 64} {regs : RegEnv}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stack.length = 25792)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hCont :
      ∀ stack', stack'.length = 25792 →
        (stack'.drop 12000).take 1536 = (stack.drop 22528).take 1536 →
        (stack'.drop 2320).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 10321340#32)) →
        (stack'.drop 2336).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 1664#32)) →
        (stack'.drop 2352).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 67107840#32)) →
        (stack'.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)) →
        (∀ idx < 25792, ¬ (2320 ≤ idx ∧ idx < 2384) → ¬ (11992 ≤ idx ∧ idx < 13544) →
          stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ F ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
            313 (b313Args ab x29Val 0) regs) :
    ptsTo (ab 0) .full stack ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        312 [.int .w64 x29Val] regs := by
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps_eq 312 (by decide +kernel)]
  set ops := (mlkemV5Decaps768_l1.blocks[312]'(by decide +kernel)).ops
  let sb (st : List (BitVec 8)) : SymBuf := { base := ab 0, len := 25792, dq := .full, constBytes := some st }
  -- ops[0..13]
  have hSplit0 : ops.map PromotedOp.orig = (ops.take 14).map .orig ++ (ops.drop 14).map .orig := by
    rw [← List.map_append, List.take_append_drop]
  rw [hSplit0]
  let senv0 : List SymVal := [.val (.int .w64 x29Val)]
  eval_step_fast hS0 senv14 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 (ops.take 14) senv0 [sb stack]
  refine exec_stack_pure_ops_fast hLen hS0 ?_
  -- op14 (0 ||| ab0+12000) & op15 (memcpy 12000 <- 22528, 1536)
  have hDrop14 : (ops.drop 14).map PromotedOp.orig =
      .orig (.pure (.bin .or .w64) [0, 3]) :: .orig (.call 0 1 [0, 7, 11]) :: (ops.drop 16).map .orig := rfl
  rw [hDrop14]
  change (ptsTo (ab 0) .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit _ _
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 0 1 [0, 7, 11]) :: (ops.drop 16).map .orig)
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.bin .or .w64)
        (envGetList (senv14.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) [0, 3]) ::
        senv14.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) regs _)
  have hOr14 : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.bin .or .w64)
      (envGetList (senv14.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) [0, 3]) =
      .int .w64 (ab 0 + 12000#64) := by
    simp only [senv14, envGetList, envGet, List.map, evalCorePureOp, argAt, Val.asInt, evalBinOp,
      LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ↓reduceDIte, BitVec.zero_or]
  rw [hOr14]
  refine exec_memcpy_in_stack (dstOff := 12000) (srcOff := 22528) (n := 1536)
    hAb hLen (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
  set s1 := updateSlice stack 12000 ((stack.drop 22528).take 1536)
  have hL1 : s1.length = 25792 := (updateSlice_length (by simp [hLen])).trans hLen
  have hSBEq : ∀ a b, symBases [sb a] = symBases [sb b] := fun _ _ => funext fun k => by cases k <;> rfl
  -- ops[16..37]
  have hSplit16 : (ops.drop 16).map PromotedOp.orig =
      ((ops.drop 16).take 22).map .orig ++ (ops.drop 38).map .orig := rfl
  rw [hSplit16]
  let senv16 : List SymVal := .ptr 0 12000 :: .ptr 0 12000 :: senv14
  have hEnv16 : (Val.int .w64 (ab 0 + 12000#64) :: Val.int .w64 (ab 0 + 12000#64) ::
      senv14.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) = senv16.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1])) := by
    rw [hSBEq stack s1]; rfl
  rw [hEnv16]
  eval_step_fast hS16 senv38 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 16).take 22) senv16 [sb s1]
  refine exec_stack_pure_ops_fast hL1 hS16 ?_
  -- op38 (.store .w64 at 11992, val 3#64)
  have hDrop38 : (ops.drop 38).map PromotedOp.orig =
      .orig (.store .w64 0 6) :: .orig (.pure (.allocaAddr 0 2368) []) ::
      .orig (.store .w128 0 15) :: (ops.drop 41).map .orig := rfl
  rw [hDrop38]
  refine exec_store_in_stack (w := .w64) (off := 11992) (v := .int .w64 3#64) hL1 (by decide) rfl rfl rfl ?_
  set s2 := updateSlice s1 11992 (Val.encodeLE .w64 (.int .w64 3#64))
  have hL2 : s2.length = 25792 := (updateSlice_length (by rw [hL1, Val.encodeLE_length]; decide)).trans hL1
  -- op39 (allocaAddr 0 2368) & op40 (.store .w128 at 2368, dup8x16 3329#16)
  dsimp only [evalPromotedOps, envGetList, List.map, evalCorePureOp]
  refine exec_store_in_stack (w := .w128) (off := 2368) (v := .v128 (dup8x16 3329#16)) hL2 (by decide) rfl rfl rfl ?_
  set s3 := updateSlice s2 2368 (Val.encodeLE .w128 (.v128 (dup8x16 3329#16)))
  have hL3 : s3.length = 25792 := (updateSlice_length (by rw [hL2, Val.encodeLE_length]; decide)).trans hL2
  -- ops[41..49] (9 pure/isaRaw ops)
  have hSplit41 : (ops.drop 41).map PromotedOp.orig =
      ((ops.drop 41).take 9).map .orig ++ (ops.drop 50).map .orig := rfl
  rw [hSplit41]
  let senv41 : List SymVal := .ptr 0 2368 :: senv38
  have hEnv41 : (Val.int .w64 (ab 0 + BitVec.ofInt 64 2368) :: senv38.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1]))) =
      senv41.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s3])) := by
    rw [hSBEq s1 s3]; rfl
  rw [hEnv41]
  eval_step_fast hS41 senv50 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 41).take 9) senv41 [sb s3]
  refine exec_stack_pure_ops_fast hL3 hS41 ?_
  -- op50 (.store .w64 at 13536, val 0#64)
  have hDrop50 : (ops.drop 50).map PromotedOp.orig =
      .orig (.store .w64 1 0) :: .orig (.pure (.allocaAddr 0 2352) []) ::
      .orig (.store .w128 0 9) :: (ops.drop 53).map .orig := rfl
  rw [hDrop50]
  refine exec_store_in_stack (w := .w64) (off := 13536) (v := .int .w64 0#64) hL3 (by decide) rfl rfl rfl ?_
  set s4 := updateSlice s3 13536 (Val.encodeLE .w64 (.int .w64 0#64))
  have hL4 : s4.length = 25792 := (updateSlice_length (by rw [hL3, Val.encodeLE_length]; decide)).trans hL3
  -- op51 (allocaAddr 0 2352) & op52 (.store .w128 at 2352, dup4x32 67107840#32)
  dsimp only [evalPromotedOps, envGetList, List.map, evalCorePureOp]
  refine exec_store_in_stack (w := .w128) (off := 2352) (v := .v128 (dup4x32 67107840#32)) hL4 (by decide) rfl rfl rfl ?_
  set s5 := updateSlice s4 2352 (Val.encodeLE .w128 (.v128 (dup4x32 67107840#32)))
  have hL5 : s5.length = 25792 := (updateSlice_length (by rw [hL4, Val.encodeLE_length]; decide)).trans hL4
  -- ops[53..54] (2 ops: isaRaw 5185, allocaAddr 0 2336)
  have hSplit53 : (ops.drop 53).map PromotedOp.orig =
      ((ops.drop 53).take 2).map .orig ++ (ops.drop 55).map .orig := rfl
  rw [hSplit53]
  let senv53 : List SymVal := .ptr 0 2352 :: senv50
  have hEnv53 : (Val.int .w64 (ab 0 + BitVec.ofInt 64 2352) :: senv50.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s3]))) =
      senv53.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s5])) := by
    rw [hSBEq s3 s5]; rfl
  rw [hEnv53]
  eval_step_fast hS53 senv55 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 53).take 2) senv53 [sb s5]
  refine exec_stack_pure_ops_fast hL5 hS53 ?_
  -- op55 (.store .w128 at 2336, dup4x32 1664#32)
  have hDrop55 : (ops.drop 55).map PromotedOp.orig =
      .orig (.store .w128 0 1) :: (ops.drop 56).map .orig := rfl
  rw [hDrop55]
  refine exec_store_in_stack (w := .w128) (off := 2336) (v := .v128 (dup4x32 1664#32)) hL5 (by decide) rfl rfl rfl ?_
  set s6 := updateSlice s5 2336 (Val.encodeLE .w128 (.v128 (dup4x32 1664#32)))
  have hL6 : s6.length = 25792 := (updateSlice_length (by rw [hL5, Val.encodeLE_length]; decide)).trans hL5
  -- ops[56..57] (2 ops: isaRaw 5185, allocaAddr 0 2320)
  have hSplit56 : (ops.drop 56).map PromotedOp.orig =
      ((ops.drop 56).take 2).map .orig ++ [.orig (.store .w128 0 1)] := rfl
  rw [hSplit56]
  have hEnv56 : senv55.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s5])) = senv55.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s6])) := by
    rw [hSBEq s5 s6]
  rw [hEnv56]
  eval_step_fast hS56 senv58 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 56).take 2) senv55 [sb s6]
  refine exec_stack_pure_ops_fast hL6 hS56 ?_
  -- op58 (.store .w128 at 2320, dup4x32 10321340#32)
  refine exec_store_in_stack (w := .w128) (off := 2320) (v := .v128 (dup4x32 10321340#32)) hL6 (by decide) rfl rfl rfl ?_
  set s7 := updateSlice s6 2320 (Val.encodeLE .w128 (.v128 (dup4x32 10321340#32)))
  have hL7 : s7.length = 25792 := (updateSlice_length (by rw [hL6, Val.encodeLE_length]; decide)).trans hL6
  dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sb,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, arm64WpFuncM_ret]
  have hEnc8 : ∀ v, (Val.encodeLE .w64 v).length = 8 := fun v => (Val.encodeLE_length .w64 v).trans rfl
  have hEnc16 : ∀ v, (Val.encodeLE .w128 v).length = 16 := fun v => (Val.encodeLE_length .w128 v).trans rfl
  have hUOut : (s7.drop 12000).take 1536 = (stack.drop 22528).take 1536 :=
    (slice_eq_of_pointwise fun i hi => by
      dsimp only [s7, s6, s5, s4, s3, s2]
      rw [updateSlice_getElem?_of_outside (by rw [hL6, hEnc16]; omega) (by rw [hEnc16]; omega),
          updateSlice_getElem?_of_outside (by rw [hL5, hEnc16]; omega) (by rw [hEnc16]; omega),
          updateSlice_getElem?_of_outside (by rw [hL4, hEnc16]; omega) (by rw [hEnc16]; omega),
          updateSlice_getElem?_of_outside (by rw [hL3, hEnc8]; omega) (by rw [hEnc8]; omega),
          updateSlice_getElem?_of_outside (by rw [hL2, hEnc16]; omega) (by rw [hEnc16]; omega),
          updateSlice_getElem?_of_outside (by rw [hL1, hEnc8]; omega) (by rw [hEnc8]; omega)]).trans
      (updateSlice_slice_eq (by simp [hLen]) (by omega))
  have hC2320 : (s7.drop 2320).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 10321340#32)) :=
    updateSlice_slice_eq (hEnc16 _) (by omega)
  have hC2336 : (s7.drop 2336).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 1664#32)) :=
    (slice_eq_of_pointwise fun i hi =>
      updateSlice_getElem?_of_outside (by rw [hL6, hEnc16]; omega) (by rw [hEnc16]; omega)).trans
      (updateSlice_slice_eq (hEnc16 _) (by omega))
  have hC2352 : (s7.drop 2352).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 67107840#32)) :=
    (slice_eq_of_pointwise fun i hi => by
      dsimp only [s7, s6]
      rw [updateSlice_getElem?_of_outside (by rw [hL6, hEnc16]; omega) (by rw [hEnc16]; omega),
          updateSlice_getElem?_of_outside (by rw [hL5, hEnc16]; omega) (by rw [hEnc16]; omega)]).trans
      (updateSlice_slice_eq (hEnc16 _) (by omega))
  have hC2368 : (s7.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)) :=
    (slice_eq_of_pointwise fun i hi => by
      dsimp only [s7, s6, s5, s4]
      rw [updateSlice_getElem?_of_outside (by rw [hL6, hEnc16]; omega) (by rw [hEnc16]; omega),
          updateSlice_getElem?_of_outside (by rw [hL5, hEnc16]; omega) (by rw [hEnc16]; omega),
          updateSlice_getElem?_of_outside (by rw [hL4, hEnc16]; omega) (by rw [hEnc16]; omega),
          updateSlice_getElem?_of_outside (by rw [hL3, hEnc8]; omega) (by rw [hEnc8]; omega)]).trans
      (updateSlice_slice_eq (hEnc16 _) (by omega))
  have hPres : ∀ idx < 25792, ¬ (2320 ≤ idx ∧ idx < 2384) → ¬ (11992 ≤ idx ∧ idx < 13544) →
      s7[idx]? = stack[idx]? := fun idx hIdx hNotC hNotU => by
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [updateSlice_getElem?_of_outside (by rw [hL6, hEnc16]; omega) (by rw [hEnc16]; omega),
        updateSlice_getElem?_of_outside (by rw [hL5, hEnc16]; omega) (by rw [hEnc16]; omega),
        updateSlice_getElem?_of_outside (by rw [hL4, hEnc16]; omega) (by rw [hEnc16]; omega),
        updateSlice_getElem?_of_outside (by rw [hL3, hEnc8]; omega) (by rw [hEnc8]; omega),
        updateSlice_getElem?_of_outside (by rw [hL2, hEnc16]; omega) (by rw [hEnc16]; omega),
        updateSlice_getElem?_of_outside (by rw [hL1, hEnc8]; omega) (by rw [hEnc8]; omega),
        updateSlice_getElem?_of_outside (by simp [hLen]) (by simp [hLen]; omega)]
  exact hCont s7 hL7 hUOut hC2320 hC2336 hC2352 hC2368 hPres

/-- Step `b313 -> b314` (`i : Fin 3`): copies `u'[i]` from `12000 + 512 * i` to `22528` via 3 `memcpy`s. -/
private theorem decaps768_b313_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {x29Val : BitVec 64} {regs : RegEnv} {i : Fin 3}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stack.length = 25792)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hCont :
      ∀ stack', stack'.length = 25792 →
        (stack'.drop 22528).take 512 = (stack.drop (12000 + 512 * i.val)).take 512 →
        (∀ idx < 25792, ¬ (22528 ≤ idx ∧ idx < 23048) → ¬ (24576 ≤ idx ∧ idx < 25096) →
          stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ F ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
            314 (b314Args ab x29Val i.val) regs) :
    ptsTo (ab 0) .full stack ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        313 (b313Args ab x29Val i.val) regs := by
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps_eq 313 (by decide +kernel)]
  set ops := (mlkemV5Decaps768_l1.blocks[313]'(by decide +kernel)).ops
  let sb (st : List (BitVec 8)) : SymBuf := { base := ab 0, len := 25792, dq := .full, constBytes := some st }
  have hSBEq : ∀ a b, symBases [sb a] = symBases [sb b] := fun _ _ => funext fun k => by cases k <;> rfl
  let mkSargs (iv : Nat) : List SymVal :=
    [ .ptr 0 22528, .val (.int .w64 (BitVec.ofNat 64 iv)), .ptr 0 24576, .ptr 0 18160,
      .val (.int .w64 x29Val), .ptr 0 12000, .ptr 0 25424 ]
  have hMk : ∀ iv : Fin 3, (b313Args ab x29Val iv.val).reverse =
      (mkSargs iv.val).reverse.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack])) := by
    intro iv; fin_cases iv <;> rfl
  rw [hMk i]
  have hSplit0 : ops.map PromotedOp.orig = (ops.take 11).map .orig ++ (ops.drop 11).map .orig := by
    rw [← List.map_append, List.take_append_drop]
  have hDrop11 : (ops.drop 11).map PromotedOp.orig =
      .orig (.call 0 1 [6, 8, 4]) :: ((ops.drop 12).take 6).map .orig ++ (ops.drop 18).map .orig := rfl
  have hDrop18 : (ops.drop 18).map PromotedOp.orig =
      .orig (.call 0 1 [4, 0, 2]) :: ((ops.drop 19).take 7).map .orig ++ (ops.drop 26).map .orig := rfl
  have hDrop26 : (ops.drop 26).map PromotedOp.orig =
      .orig (.call 0 1 [0, 4, 2]) :: ((ops.drop 27).take 12).map .orig ++ [] := rfl
  rcases i with ⟨iv, hiv⟩
  rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl
  · rw [hSplit0]
    eval_step_fast hS0 senv11 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 (ops.take 11) (mkSargs 0).reverse [sb stack]
    refine exec_stack_pure_ops_fast hLen hS0 ?_
    rw [hDrop11]
    refine exec_memcpy_in_stack (dstOff := 22536) (srcOff := 12000) (n := 512)
      hAb hLen (by omega) (by omega) (Or.inr (by omega)) hMemcpy rfl rfl rfl ?_
    set s1 := updateSlice stack 22536 ((stack.drop 12000).take 512)
    have hL1 : s1.length = 25792 := (updateSlice_length (by simp [hLen])).trans hLen
    let senv12 : List SymVal := .ptr 0 22536 :: senv11
    have hEnv12 : (Val.int .w64 (ab 0 + 22536#64) :: senv11.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) =
        senv12.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1])) := by rw [hSBEq stack s1]; rfl
    rw [hEnv12]
    eval_step_fast hS12 senv18 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 12).take 6) senv12 [sb s1]
    refine exec_stack_pure_ops_fast hL1 hS12 ?_
    rw [hDrop18]
    refine exec_memcpy_in_stack (dstOff := 24576) (srcOff := 22528) (n := 520)
      hAb hL1 (by omega) (by omega) (Or.inr (by omega)) hMemcpy rfl rfl rfl ?_
    set s2 := updateSlice s1 24576 ((s1.drop 22528).take 520)
    have hL2 : s2.length = 25792 := (updateSlice_length (by simp [hL1])).trans hL1
    let senv19 : List SymVal := .ptr 0 24576 :: senv18
    have hEnv19 : (Val.int .w64 (ab 0 + 24576#64) :: senv18.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1]))) =
        senv19.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2])) := by rw [hSBEq s1 s2]; rfl
    rw [hEnv19]
    eval_step_fast hS19 senv26 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 19).take 7) senv19 [sb s2]
    refine exec_stack_pure_ops_fast hL2 hS19 ?_
    rw [hDrop26]
    refine exec_memcpy_in_stack (dstOff := 22528) (srcOff := 24584) (n := 512)
      hAb hL2 (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s3 := updateSlice s2 22528 ((s2.drop 24584).take 512)
    have hL3 : s3.length = 25792 := (updateSlice_length (by simp [hL2])).trans hL2
    let senv27 : List SymVal := .ptr 0 22528 :: senv26
    have hEnv27 : (Val.int .w64 (ab 0 + 22528#64) :: senv26.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2]))) =
        senv27.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s3])) := by rw [hSBEq s2 s3]; rfl
    rw [hEnv27]
    eval_step_fast hS27 senv39 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 27).take 12) senv27 [sb s3]
    refine exec_stack_pure_ops_fast hL3 hS27 ?_
    dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sb,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool,
      arm64WpFuncM_ret]
    have hU : (s3.drop 22528).take 512 = (stack.drop 12000).take 512 := by
      have h3 : (s3.drop 22528).take 512 = (s2.drop 24584).take 512 :=
        updateSlice_slice_eq (by simp [hL2]) (by omega)
      have h2 := congrArg (fun l => (l.drop 8).take 512)
        (updateSlice_slice_eq (bs := s1) (patch := (s1.drop 22528).take 520) (off := 24576) (n := 520)
          (by simp [hL1]) (by omega))
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
          List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h2
      have h1 : (s1.drop 22536).take 512 = (stack.drop 12000).take 512 :=
        updateSlice_slice_eq (by simp [hLen]) (by omega)
      exact h3.trans (h2.trans h1)
    have hP : ∀ idx < 25792, ¬ (22528 ≤ idx ∧ idx < 23048) → ¬ (24576 ≤ idx ∧ idx < 25096) →
        s3[idx]? = stack[idx]? := fun idx hIdx h1 h2 => by
      dsimp only [s3]
      rw [updateSlice_getElem?_of_outside (by simp [hL2]) (by simp [hL2]; omega)]
      dsimp only [s2]
      rw [updateSlice_getElem?_of_outside (by simp [hL1]) (by simp [hL1]; omega)]
      dsimp only [s1]
      rw [updateSlice_getElem?_of_outside (by simp [hLen]) (by simp [hLen]; omega)]
    exact hCont s3 hL3 hU hP
  · rw [hSplit0]
    eval_step_fast hS0 senv11 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 (ops.take 11) (mkSargs 1).reverse [sb stack]
    refine exec_stack_pure_ops_fast hLen hS0 ?_
    rw [hDrop11]
    refine exec_memcpy_in_stack (dstOff := 22536) (srcOff := 12512) (n := 512)
      hAb hLen (by omega) (by omega) (Or.inr (by omega)) hMemcpy rfl rfl rfl ?_
    set s1 := updateSlice stack 22536 ((stack.drop 12512).take 512)
    have hL1 : s1.length = 25792 := (updateSlice_length (by simp [hLen])).trans hLen
    let senv12 : List SymVal := .ptr 0 22536 :: senv11
    have hEnv12 : (Val.int .w64 (ab 0 + 22536#64) :: senv11.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) =
        senv12.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1])) := by rw [hSBEq stack s1]; rfl
    rw [hEnv12]
    eval_step_fast hS12 senv18 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 12).take 6) senv12 [sb s1]
    refine exec_stack_pure_ops_fast hL1 hS12 ?_
    rw [hDrop18]
    refine exec_memcpy_in_stack (dstOff := 24576) (srcOff := 22528) (n := 520)
      hAb hL1 (by omega) (by omega) (Or.inr (by omega)) hMemcpy rfl rfl rfl ?_
    set s2 := updateSlice s1 24576 ((s1.drop 22528).take 520)
    have hL2 : s2.length = 25792 := (updateSlice_length (by simp [hL1])).trans hL1
    let senv19 : List SymVal := .ptr 0 24576 :: senv18
    have hEnv19 : (Val.int .w64 (ab 0 + 24576#64) :: senv18.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1]))) =
        senv19.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2])) := by rw [hSBEq s1 s2]; rfl
    rw [hEnv19]
    eval_step_fast hS19 senv26 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 19).take 7) senv19 [sb s2]
    refine exec_stack_pure_ops_fast hL2 hS19 ?_
    rw [hDrop26]
    refine exec_memcpy_in_stack (dstOff := 22528) (srcOff := 24584) (n := 512)
      hAb hL2 (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s3 := updateSlice s2 22528 ((s2.drop 24584).take 512)
    have hL3 : s3.length = 25792 := (updateSlice_length (by simp [hL2])).trans hL2
    let senv27 : List SymVal := .ptr 0 22528 :: senv26
    have hEnv27 : (Val.int .w64 (ab 0 + 22528#64) :: senv26.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2]))) =
        senv27.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s3])) := by rw [hSBEq s2 s3]; rfl
    rw [hEnv27]
    eval_step_fast hS27 senv39 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 27).take 12) senv27 [sb s3]
    refine exec_stack_pure_ops_fast hL3 hS27 ?_
    dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sb,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool,
      arm64WpFuncM_ret]
    have hU : (s3.drop 22528).take 512 = (stack.drop 12512).take 512 := by
      have h3 : (s3.drop 22528).take 512 = (s2.drop 24584).take 512 :=
        updateSlice_slice_eq (by simp [hL2]) (by omega)
      have h2 := congrArg (fun l => (l.drop 8).take 512)
        (updateSlice_slice_eq (bs := s1) (patch := (s1.drop 22528).take 520) (off := 24576) (n := 520)
          (by simp [hL1]) (by omega))
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
          List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h2
      have h1 : (s1.drop 22536).take 512 = (stack.drop 12512).take 512 :=
        updateSlice_slice_eq (by simp [hLen]) (by omega)
      exact h3.trans (h2.trans h1)
    have hP : ∀ idx < 25792, ¬ (22528 ≤ idx ∧ idx < 23048) → ¬ (24576 ≤ idx ∧ idx < 25096) →
        s3[idx]? = stack[idx]? := fun idx hIdx h1 h2 => by
      dsimp only [s3]
      rw [updateSlice_getElem?_of_outside (by simp [hL2]) (by simp [hL2]; omega)]
      dsimp only [s2]
      rw [updateSlice_getElem?_of_outside (by simp [hL1]) (by simp [hL1]; omega)]
      dsimp only [s1]
      rw [updateSlice_getElem?_of_outside (by simp [hLen]) (by simp [hLen]; omega)]
    exact hCont s3 hL3 hU hP
  · rw [hSplit0]
    eval_step_fast hS0 senv11 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 (ops.take 11) (mkSargs 2).reverse [sb stack]
    refine exec_stack_pure_ops_fast hLen hS0 ?_
    rw [hDrop11]
    refine exec_memcpy_in_stack (dstOff := 22536) (srcOff := 13024) (n := 512)
      hAb hLen (by omega) (by omega) (Or.inr (by omega)) hMemcpy rfl rfl rfl ?_
    set s1 := updateSlice stack 22536 ((stack.drop 13024).take 512)
    have hL1 : s1.length = 25792 := (updateSlice_length (by simp [hLen])).trans hLen
    let senv12 : List SymVal := .ptr 0 22536 :: senv11
    have hEnv12 : (Val.int .w64 (ab 0 + 22536#64) :: senv11.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) =
        senv12.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1])) := by rw [hSBEq stack s1]; rfl
    rw [hEnv12]
    eval_step_fast hS12 senv18 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 12).take 6) senv12 [sb s1]
    refine exec_stack_pure_ops_fast hL1 hS12 ?_
    rw [hDrop18]
    refine exec_memcpy_in_stack (dstOff := 24576) (srcOff := 22528) (n := 520)
      hAb hL1 (by omega) (by omega) (Or.inr (by omega)) hMemcpy rfl rfl rfl ?_
    set s2 := updateSlice s1 24576 ((s1.drop 22528).take 520)
    have hL2 : s2.length = 25792 := (updateSlice_length (by simp [hL1])).trans hL1
    let senv19 : List SymVal := .ptr 0 24576 :: senv18
    have hEnv19 : (Val.int .w64 (ab 0 + 24576#64) :: senv18.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1]))) =
        senv19.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2])) := by rw [hSBEq s1 s2]; rfl
    rw [hEnv19]
    eval_step_fast hS19 senv26 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 19).take 7) senv19 [sb s2]
    refine exec_stack_pure_ops_fast hL2 hS19 ?_
    rw [hDrop26]
    refine exec_memcpy_in_stack (dstOff := 22528) (srcOff := 24584) (n := 512)
      hAb hL2 (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s3 := updateSlice s2 22528 ((s2.drop 24584).take 512)
    have hL3 : s3.length = 25792 := (updateSlice_length (by simp [hL2])).trans hL2
    let senv27 : List SymVal := .ptr 0 22528 :: senv26
    have hEnv27 : (Val.int .w64 (ab 0 + 22528#64) :: senv26.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2]))) =
        senv27.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s3])) := by rw [hSBEq s2 s3]; rfl
    rw [hEnv27]
    eval_step_fast hS27 senv39 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 27).take 12) senv27 [sb s3]
    refine exec_stack_pure_ops_fast hL3 hS27 ?_
    dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sb,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool,
      arm64WpFuncM_ret]
    have hU : (s3.drop 22528).take 512 = (stack.drop 13024).take 512 := by
      have h3 : (s3.drop 22528).take 512 = (s2.drop 24584).take 512 :=
        updateSlice_slice_eq (by simp [hL2]) (by omega)
      have h2 := congrArg (fun l => (l.drop 8).take 512)
        (updateSlice_slice_eq (bs := s1) (patch := (s1.drop 22528).take 520) (off := 24576) (n := 520)
          (by simp [hL1]) (by omega))
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
          List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h2
      have h1 : (s1.drop 22536).take 512 = (stack.drop 13024).take 512 :=
        updateSlice_slice_eq (by simp [hLen]) (by omega)
      exact h3.trans (h2.trans h1)
    have hP : ∀ idx < 25792, ¬ (22528 ≤ idx ∧ idx < 23048) → ¬ (24576 ≤ idx ∧ idx < 25096) →
        s3[idx]? = stack[idx]? := fun idx hIdx h1 h2 => by
      dsimp only [s3]
      rw [updateSlice_getElem?_of_outside (by simp [hL2]) (by simp [hL2]; omega)]
      dsimp only [s2]
      rw [updateSlice_getElem?_of_outside (by simp [hL1]) (by simp [hL1]; omega)]
      dsimp only [s1]
      rw [updateSlice_getElem?_of_outside (by simp [hLen]) (by simp [hLen]; omega)]
    exact hCont s3 hL3 hU hP

/-- Step `b314 -> b315 (c = 0)`: loads the 4 Compress10 SIMD constants from `[2320..2384)` and
    zeroes the 320-byte scratch buffer `[25424..25744)`. -/
private theorem decaps768_b314_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {regs : RegEnv}
    {x29Val : BitVec 64} {i : Nat} {stack : List (BitVec 8)}
    (hLen : stack.length = 25792)
    (hC2320 : (stack.drop 2320).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 10321340#32)))
    (hC2336 : (stack.drop 2336).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 1664#32)))
    (hC2352 : (stack.drop 2352).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 67107840#32)))
    (hC2368 : (stack.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)))
    (hDone : ∀ stack', stack'.length = 25792 →
      (∀ idx < 25792, ¬ (25424 ≤ idx ∧ idx < 25744) → stack'[idx]? = stack[idx]?) →
      Stop (.jump 315 (b315Args ab x29Val i 0) regs) [.init (ab 0) .full stack']) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 314
      (b314Args ab x29Val i) regs [.init (ab 0) .full stack] arm64BufRawSem := by
  let sb0 : SymBuf := { base := ab 0, len := 25792, dq := .full, constBytes := some stack, chunk16 := some (stackChunk16 stack) }
  let sbufs0 := [sb0]
  let bases := symBases sbufs0
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hAll : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := allocaMap0_ok rfl
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full stack] :=
    symBufsMatch_cons (by simpa only [sb0, hLen] using stack_matches_chunk16 hLen) symBufsMatch_nil
  have hChk : ∀ k v, 16 * k + 16 ≤ 25792 → (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 v) →
      stackChunk16 stack k = v := fun k v hB hEq => by
    have hE := stackChunk16_encode stack k (by omega)
    rw [hEq] at hE
    have hD := congrArg (Val.decodeLE .w128) hE
    rw [Val.decodeLE_encodeLE .w128 rfl, Val.decodeLE_encodeLE .w128 rfl] at hD
    exact (Val.v128.inj hD).symm
  have h145 : stackChunk16 stack 145 = dup4x32 10321340#32 := hChk 145 _ (by omega) hC2320
  have h146 : stackChunk16 stack 146 = dup4x32 1664#32 := hChk 146 _ (by omega) hC2336
  have h147 : stackChunk16 stack 147 = dup4x32 67107840#32 := hChk 147 _ (by omega) hC2352
  have h148 : stackChunk16 stack 148 = dup8x16 3329#16 := hChk 148 _ (by omega) hC2368
  let sargs0 : List SymVal :=
    [ .ptr 0 22528, .val (.int .w64 (BitVec.ofNat 64 (i + 1))), .ptr 0 24576, .ptr 0 18160,
      .val (.int .w64 x29Val), .ptr 0 12000, .ptr 0 25424, .val (.int .w64 (BitVec.ofNat 64 (320 * i))) ]
  have hEq0 : b314Args ab x29Val i = sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases) := rfl
  rw [hEq0]
  suffices hMain : (∀ j sb, sbufs0[j]? = some sb → sb.base = bases j) →
      ∀ m, SymBufsMatch sbufs0 m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 314
        (sargs0.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval bases)) regs m arm64BufRawSem from
    hMain (symBases_agree sbufs0) _ hMatch0
  step_decaps_blocks 1 with emptySymMap , allocaMap0 , hSym , hAll
  intro _ m' hM'
  rcases symBufsMatch_cons_elim hM' with ⟨c0, r0, rfl, hM0, hR0⟩
  rcases symBufsMatch_nil_elim hR0 with rfl
  have ⟨stack', hC0Eq, hLen', _⟩ := hM0
  subst hC0Eq
  have hPres : ∀ idx < 25792, ¬ (25424 ≤ idx ∧ idx < 25744) → stack'[idx]? = stack[idx]? := fun idx hIdx hNot =>
    stack_preserved_of_matches_chunk16 hLen rfl rfl rfl hM0 hIdx
      (lookupNat_none_of_keys_range 25424 25744 (by simp only [List.map_cons, List.map_nil]; decide) (by omega))
  refine BufReaches.done _ _ _ _ ?_
  simp only [b315Args, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, bases, symBases, sbufs0, sb0, List.map,
    List.getElem?_cons_zero, h145, h146, h147, h148] at hDone ⊢
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hDone stack' hLen' hPres

private theorem b315_outAddr_eq (ab : AllocaId → BitVec 64) (c k : Nat) :
    ab 0 + 25424#64 + (18446744073709551296#64 + BitVec.ofNat 64 (20 * c)) + BitVec.ofNat 64 (320 + k) =
      ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c) + BitVec.ofNat 64 k := by
  bv_solve

/-- Single iteration `c < 16` of the Compress10 + Serialize10 loop `b315`. -/
private theorem decaps768_b315_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {x29Val : BitVec 64} {regs : RegEnv} {i c : Nat} (hc : c < 16)
    {u : Poly16} {old20 : List (BitVec 8)} (hOldLen : old20.length = 20)
    (hCont :
      let inSlice := ab 0 + BitVec.ofNat 64 (22528 + 32 * c)
      let outSlice := ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c)
      ptsTo inSlice .full (leBytes128 (PolyVec128 u ⟨2 * c, by omega⟩) ++
        leBytes128 (PolyVec128 u ⟨2 * c + 1, by omega⟩)) ∗
      ptsTo outSlice .full (ser10ChunkAt u c) ∗ F ⊢
        if c + 1 < 16 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
            315 (b315Args ab x29Val i (c + 1)) regs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
            316 (b314Args ab x29Val i) regs) :
    let inSlice := ab 0 + BitVec.ofNat 64 (22528 + 32 * c)
    let outSlice := ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c)
    ptsTo inSlice .full (leBytes128 (PolyVec128 u ⟨2 * c, by omega⟩) ++
      leBytes128 (PolyVec128 u ⟨2 * c + 1, by omega⟩)) ∗
    ptsTo outSlice .full old20 ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        315 (b315Args ab x29Val i c) regs := by
  intro inSlice outSlice
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps_eq 315 (by decide +kernel)]
  set ops := (mlkemV5Decaps768_l1.blocks[315]'(by decide +kernel)).ops
  set v0 := PolyVec128 u ⟨2 * c, by omega⟩
  set v1 := PolyVec128 u ⟨2 * c + 1, by omega⟩
  set inBs := leBytes128 v0 ++ leBytes128 v1
  have hInLen : inBs.length = 32 := by simp [inBs]
  obtain ⟨k0, hk0⟩ : ∃ x, x = dup8x16 3329#16 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ x, x = dup4x32 67107840#32 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ x, x = dup4x32 1664#32 := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ x, x = dup4x32 10321340#32 := ⟨_, rfl⟩
  obtain ⟨idx20, hidx20⟩ : ∃ x, x = (18446744073709551296#64 + BitVec.ofNat 64 (20 * c)) := ⟨_, rfl⟩
  obtain ⟨outBase, houtBase⟩ : ∃ x, x = ab 0 + 25424#64 := ⟨_, rfl⟩
  obtain ⟨inBase, hinBase⟩ : ∃ x, x = inSlice := ⟨_, rfl⟩
  let sbIn : SymBuf :=
    { base := inBase, len := 32, dq := .full, constBytes := some inBs,
      chunk16 := some (fun k => if k == 0 then v0 else v1) }
  have hMatchIn : sbIn.Matches (.init inBase .full inBs) := by
    refine ⟨inBs, rfl, hInLen, by dsimp [sbIn]; omega,
      fun cb h => by dsimp [sbIn] at h; cases h; rfl,
      fun _ _ h => by simp [sbIn, lookupNat] at h,
      fun _ _ h => by simp [sbIn, lookupNat] at h,
      fun f k h _ hLt => ?_⟩
    have hL0 : (leBytes128 v0).length = 16 := by rw [leBytes128_eq_encodeLE]; exact Val.encodeLE_length .w128 (.v128 v0)
    have hL1 : (leBytes128 v1).length = 16 := by rw [leBytes128_eq_encodeLE]; exact Val.encodeLE_length .w128 (.v128 v1)
    dsimp [sbIn] at h hLt; cases h
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.mul_zero, List.drop_zero]; dsimp only [inBs]
      rw [List.take_append_of_le_length (by omega), ← hL0, List.take_length, leBytes128_eq_encodeLE]; rfl
    · dsimp only [inBs]
      rw [show 16 * 1 = (leBytes128 v0).length by omega, List.drop_append_of_le_length (Nat.le_refl _),
          List.drop_length, List.nil_append, ← hL1, List.take_length, leBytes128_eq_encodeLE]; rfl
  let sargs0 : List SymVal :=
    [ .val (.int .w64 idx20),
      .ptr 0 16,
      .val (.int .w64 (ab 0 + 22528#64)),
      .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
      .val (.int .w64 (ab 0 + 24576#64)),
      .val (.int .w64 (ab 0 + 18160#64)),
      .val (.int .w64 x29Val),
      .val (.int .w64 (ab 0 + 12000#64)),
      .val (.int .w64 outBase),
      .val (.int .w64 (BitVec.ofNat 64 (320 * i))),
      .val (.v128 k0),
      .val (.v128 k1),
      .val (.v128 k2),
      .val (.v128 k3) ]
  have hIn16 : inBase + 16#64 = ab 0 + BitVec.ofNat 64 (22544 + 32 * c) := by
    rw [hinBase]; dsimp only [inSlice]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add_nat,
        show 22528 + 32 * c + 16 = 22544 + 32 * c by omega]
  have hArgsEq : (b315Args ab x29Val i c).reverse = sargs0.reverse.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sbIn])) := by
    simp only [b315Args, sargs0, List.reverse, List.reverseAux, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sbIn,
      List.getElem?_cons_zero, hIn16, hk0, hk1, hk2, hk3, hidx20, houtBase]
  rw [hArgsEq]
  -- ops[0..65]: 66 ops (loads v0, v1 and computes full compress10 + mix + v64, v65)
  have hSplit0 : ops.map PromotedOp.orig = (ops.take 66).map .orig ++ (ops.drop 66).map .orig := by
    rw [← List.map_append, List.take_append_drop]
  rw [hSplit0]
  eval_step_fast hS0 senv66 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap (ops.take 66) sargs0.reverse [sbIn]
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init inBase .full inBs] ∗ (ptsTo outSlice .full old20 ∗ F))
    (by rw [interpBufMem_one, hinBase]; sep_perm) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases [sbIn])
    (symMap := emptySymMap) (allocaMap := emptyAllocaMap)
    (symBases_agree [sbIn]) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    hS0 (symBufsMatch_cons hMatchIn symBufsMatch_nil) ?_
  intro m1 hM1
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, r1, rfl, hMc1, hR1⟩
  rcases symBufsMatch_nil_elim hR1 with rfl
  rcases hMc1 with ⟨bs1, rfl, _, _, hConst1, _, _, _⟩
  cases hConst1 inBs rfl
  refine AtomSep.Entails.trans (Q := ptsTo outSlice .full old20 ∗ (ptsTo inSlice .full inBs ∗ F))
    (by rw [interpBufMem_one, hinBase]; sep_perm) ?_
  -- Fold compressed + mixed vectors v58, v59 in env to neonSerialize10Mix (neonCompress8h 10 v0/v1)
  set c0 := neonCompress8h 10 v0
  set c1 := neonCompress8h 10 v1
  set m0 := neonSerialize10Mix c0
  set m1 := neonSerialize10Mix c1
  have hCmp0 :
      (simdTrn1_8h
        (simdUshr4s (simdSqdmulh4s (simdAdd4s
          (simdShl4s (simdAdd8h (simdCmltZero8h v0 &&& dup8x16 3329#16) v0) 10 &&& dup4x32 67108863#32)
          (dup4x32 1664#32)) (dup4x32 10321340#32)) 4)
        (simdUshr4s (simdSqdmulh4s (simdAdd4s
          (simdUshr4s (simdAdd8h (simdCmltZero8h v0 &&& dup8x16 3329#16) v0) 6 &&& dup4x32 67107840#32)
          (dup4x32 1664#32)) (dup4x32 10321340#32)) 4) &&& dup8x16 1023#16) = c0 := by
    rw [show dup4x32 67108863#32 = 5316911905149440998477757220690853887#128 from rfl,
        show dup8x16 1023#16 = 5311800737928130741176962285842662399#128 from rfl]
    exact ser10_compress_eq v0
  have hCmp1 :
      (simdTrn1_8h
        (simdUshr4s (simdSqdmulh4s (simdAdd4s
          (simdShl4s (simdAdd8h (simdCmltZero8h v1 &&& dup8x16 3329#16) v1) 10 &&& dup4x32 67108863#32)
          (dup4x32 1664#32)) (dup4x32 10321340#32)) 4)
        (simdUshr4s (simdSqdmulh4s (simdAdd4s
          (simdUshr4s (simdAdd8h (simdCmltZero8h v1 &&& dup8x16 3329#16) v1) 6 &&& dup4x32 67107840#32)
          (dup4x32 1664#32)) (dup4x32 10321340#32)) 4) &&& dup8x16 1023#16) = c1 := by
    rw [show dup4x32 67108863#32 = 5316911905149440998477757220690853887#128 from rfl,
        show dup8x16 1023#16 = 5311800737928130741176962285842662399#128 from rfl]
    exact ser10_compress_eq v1
  have hMix0 :
      simdSli2d
        (simdTrn1_4s (simdSli4s (simdTrn1_8h c0 c0) (simdTrn2_8h c0 c0) 10)
                     (simdSli4s (simdTrn1_8h c0 c0) (simdTrn2_8h c0 c0) 10))
        (simdTrn2_4s (simdSli4s (simdTrn1_8h c0 c0) (simdTrn2_8h c0 c0) 10)
                     (simdSli4s (simdTrn1_8h c0 c0) (simdTrn2_8h c0 c0) 10)) 20 = m0 :=
    ser10_mix_eq v0
  have hMix1 :
      simdSli2d
        (simdTrn1_4s (simdSli4s (simdTrn1_8h c1 c1) (simdTrn2_8h c1 c1) 10)
                     (simdSli4s (simdTrn1_8h c1 c1) (simdTrn2_8h c1 c1) 10))
        (simdTrn2_4s (simdSli4s (simdTrn1_8h c1 c1) (simdTrn2_8h c1 c1) 10)
                     (simdSli4s (simdTrn1_8h c1 c1) (simdTrn2_8h c1 c1) 10)) 20 = m1 :=
    ser10_mix_eq v1
  -- Split old20 into 8 disjoint chunks: [0..4), [4..5), [5..9), [9..10), [10..14), [14..15), [15..19), [19..20)
  have hOldSplit : ptsTo outSlice .full old20 =
      (ptsTo outSlice .full (old20.take 4) ∗
       ptsTo (outSlice + 4#64) .full ((old20.drop 4).take 1) ∗
       ptsTo (outSlice + 5#64) .full ((old20.drop 5).take 4) ∗
       ptsTo (outSlice + 9#64) .full ((old20.drop 9).take 1) ∗
       ptsTo (outSlice + 10#64) .full ((old20.drop 10).take 4) ∗
       ptsTo (outSlice + 14#64) .full ((old20.drop 14).take 1) ∗
       ptsTo (outSlice + 15#64) .full ((old20.drop 15).take 4) ∗
       ptsTo (outSlice + 19#64) .full (old20.drop 19)) := by
    have hD : old20 = old20.take 4 ++ (old20.drop 4).take 1 ++ (old20.drop 5).take 4 ++
        (old20.drop 9).take 1 ++ (old20.drop 10).take 4 ++ (old20.drop 14).take 1 ++
        (old20.drop 15).take 4 ++ old20.drop 19 := by
      have hStep : ∀ a b : Nat, (old20.drop a).take b ++ old20.drop (a + b) = old20.drop a := fun a b => by
        rw [← List.drop_drop, List.take_append_drop]
      simp only [List.append_assoc]
      rw [show (19 : Nat) = 15 + 4 from rfl, hStep 15 4,
          show (15 : Nat) = 14 + 1 from rfl, hStep 14 1,
          show (14 : Nat) = 10 + 4 from rfl, hStep 10 4,
          show (10 : Nat) = 9 + 1 from rfl, hStep 9 1,
          show (9 : Nat) = 5 + 4 from rfl, hStep 5 4,
          show (5 : Nat) = 4 + 1 from rfl, hStep 4 1,
          List.take_append_drop]
    conv_lhs => rw [hD]
    repeat rw [ptsTo_append (by simp [hOldLen])]
    simp only [List.length_append, List.length_take, List.length_drop, hOldLen]
    sep_perm
  rw [hOldSplit]
  -- Fold compressed + mixed vectors in senv66 and replace `.ptr 0` in tail with evaluated vals
  let v6 := outBase + idx20
  let senv67 : List SymVal :=
    [ .val (.int .w32 (m0.truncate 32)),
      .val (.int .w64 (v6 + 320#64)),
      .val (.int .w64 320#64),
      .val (.v128 ((lane8 m0 12).zeroExtend 128)),
      .val (.v128 (simdExt16b m0 m0 8)),
      .val (.v128 ((lane8 m0 4).zeroExtend 128)),
      .val (.v128 m1),
      .val (.v128 m0) ] ++ (senv66.drop 8).map (fun sv => .val (sv.eval (symBases [sbIn])))
  have hAlign67 : senv66.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sbIn])) = senv67.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (fun _ => 0#64)) := by
    conv_lhs => rw [← List.take_append_drop 8 senv66]
    rw [List.map_append]
    dsimp only [senv67]
    rw [List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · have hV0Idx : ((fun k => if (k == 0) = true then v0 else v1)
          ((16 - (18446744073709551616 - (18446744073709551600#64).toNat)) / 16)) = v0 := rfl
      have hV1Idx : ((fun k => if (k == 0) = true then v0 else v1)
          ((16 - (18446744073709551616 - (18446744073709551600#64).toNat) + (16#64).toNat) / 16)) = v1 := rfl
      dsimp only [senv66, List.take, v6, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
        Val.asInt, ↓reduceDIte, hV0Idx, hV1Idx, hk0, hk1, hk2, hk3, hCmp0, hCmp1, hMix0, hMix1]
    · exact congrArg (fun f => (senv66.drop 8).map f) (funext fun _ => rfl)
  rw [hAlign67]
  have hDrop66 : (ops.drop 66).map PromotedOp.orig =
      .orig (.store .w32 1 0) :: ((ops.drop 67).take 2).map .orig ++ (ops.drop 69).map .orig := rfl
  rw [hDrop66]
  -- Store 1: op66 (.w32 at outSlice + 0, m0.truncate 32)
  refine AtomSep.Entails.trans (Q := ptsTo outSlice .full (old20.take 4) ∗ _) (by sep_perm) ?_
  refine exec_store_ptsTo (w := .w32) (a := outSlice) (v := .int .w32 (m0.truncate 32))
    (by dsimp only [senv67, v6, outSlice, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, List.cons_append, Val.as64]
        rw [houtBase, hidx20]
        simpa only [Nat.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using b315_outAddr_eq ab c 0)
    rfl (by simp [hOldLen]) ?_
  -- ops[67..68]
  eval_step_fast hS67 senv69 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap ((ops.drop 67).take 2) senv67 []
  refine exec_pure_ops_fast hS67 ?_
  -- op69 (.store .w32 at outSlice + 10, m1.truncate 32)
  have hDrop69 : (ops.drop 69).map PromotedOp.orig =
      .orig (.store .w32 59 0) :: ((ops.drop 70).take 5).map .orig ++ (ops.drop 75).map .orig := rfl
  rw [hDrop69]
  refine AtomSep.Entails.trans (Q := ptsTo (outSlice + 10#64) .full ((old20.drop 10).take 4) ∗ _) (by sep_perm) ?_
  refine exec_store_ptsTo (w := .w32) (a := outSlice + 10#64) (v := .int .w32 (m1.truncate 32))
    (by dsimp only [senv69, senv67, senv66, v6, outSlice, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sbIn, List.map, List.map_append,
          List.drop, Val.as64]
        rw [houtBase, hidx20]; exact b315_outAddr_eq ab c 10)
    rfl (by simp [hOldLen]) ?_
  -- ops[70..74]
  eval_step_fast hS70 senv75 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap ((ops.drop 70).take 5) senv69 []
  refine exec_pure_ops_fast hS70 ?_
  -- op75 (.store .w8 at outSlice + 4, ((lane8 m0 4).zeroExtend 128).truncate 8)
  have hDrop75 : (ops.drop 75).map PromotedOp.orig =
      .orig (.store .w8 1 0) :: ((ops.drop 76).take 3).map .orig ++ (ops.drop 79).map .orig := rfl
  rw [hDrop75]
  refine AtomSep.Entails.trans (Q := ptsTo (outSlice + 4#64) .full ((old20.drop 4).take 1) ∗ _) (by sep_perm) ?_
  refine exec_store_ptsTo (w := .w8) (a := outSlice + 4#64)
    (v := .int .w8 (BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m0 4))))
    (by dsimp only [senv75, v6, outSlice, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, Val.as64]
        rw [houtBase, hidx20]; exact b315_outAddr_eq ab c 4)
    rfl (by simp [hOldLen]) ?_
  -- ops[76..78]
  eval_step_fast hS76 senv79 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap ((ops.drop 76).take 3) senv75 []
  refine exec_pure_ops_fast hS76 ?_
  -- op79 (.store .w32 at outSlice + 5, (simdExt16b m0 m0 8).truncate 32)
  have hDrop79 : (ops.drop 79).map PromotedOp.orig =
      .orig (.store .w32 6 0) :: ((ops.drop 80).take 5).map .orig ++ (ops.drop 85).map .orig := rfl
  rw [hDrop79]
  refine AtomSep.Entails.trans (Q := ptsTo (outSlice + 5#64) .full ((old20.drop 5).take 4) ∗ _) (by sep_perm) ?_
  refine exec_store_ptsTo (w := .w32) (a := outSlice + 5#64)
    (v := .int .w32 (BitVec.truncate 32 (simdExt16b m0 m0 8)))
    (by dsimp only [senv79, v6, outSlice, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, Val.as64]
        rw [houtBase, hidx20]; exact b315_outAddr_eq ab c 5)
    rfl (by simp [hOldLen]) ?_
  -- ops[80..84]
  eval_step_fast hS80 senv85 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap ((ops.drop 80).take 5) senv79 []
  refine exec_pure_ops_fast hS80 ?_
  -- op85 (.store .w8 at outSlice + 9, ((lane8 m0 12).zeroExtend 128).truncate 8)
  have hDrop85 : (ops.drop 85).map PromotedOp.orig =
      .orig (.store .w8 1 0) :: ((ops.drop 86).take 3).map .orig ++ (ops.drop 89).map .orig := rfl
  rw [hDrop85]
  refine AtomSep.Entails.trans (Q := ptsTo (outSlice + 9#64) .full ((old20.drop 9).take 1) ∗ _) (by sep_perm) ?_
  refine exec_store_ptsTo (w := .w8) (a := outSlice + 9#64)
    (v := .int .w8 (BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m0 12))))
    (by dsimp only [senv85, v6, outSlice, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, Val.as64]
        rw [houtBase, hidx20]; exact b315_outAddr_eq ab c 9)
    rfl (by simp [hOldLen]) ?_
  -- ops[86..88]
  eval_step_fast hS86 senv89 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap ((ops.drop 86).take 3) senv85 []
  refine exec_pure_ops_fast hS86 ?_
  -- op89 (.store .w8 at outSlice + 14, ((lane8 m1 4).zeroExtend 128).truncate 8)
  have hDrop89 : (ops.drop 89).map PromotedOp.orig =
      .orig (.store .w8 1 0) :: ((ops.drop 90).take 3).map .orig ++ (ops.drop 93).map .orig := rfl
  rw [hDrop89]
  refine AtomSep.Entails.trans (Q := ptsTo (outSlice + 14#64) .full ((old20.drop 14).take 1) ∗ _) (by sep_perm) ?_
  refine exec_store_ptsTo (w := .w8) (a := outSlice + 14#64)
    (v := .int .w8 (BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m1 4))))
    (by dsimp only [senv89, v6, outSlice, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, Val.as64]
        rw [houtBase, hidx20]; exact b315_outAddr_eq ab c 14)
    rfl (by simp [hOldLen]) ?_
  -- ops[90..92]
  eval_step_fast hS90 senv93 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap ((ops.drop 90).take 3) senv89 []
  refine exec_pure_ops_fast hS90 ?_
  -- op93 (.store .w8 at outSlice + 19, ((lane8 m1 12).zeroExtend 128).truncate 8)
  have hDrop93 : (ops.drop 93).map PromotedOp.orig =
      .orig (.store .w8 1 0) :: ((ops.drop 94).take 1).map .orig ++ (ops.drop 95).map .orig := rfl
  rw [hDrop93]
  refine AtomSep.Entails.trans (Q := ptsTo (outSlice + 19#64) .full (old20.drop 19) ∗ _) (by sep_perm) ?_
  refine exec_store_ptsTo (w := .w8) (a := outSlice + 19#64)
    (v := .int .w8 (BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m1 12))))
    (by dsimp only [senv93, v6, outSlice, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, Val.as64]
        rw [houtBase, hidx20]; exact b315_outAddr_eq ab c 19)
    rfl (by simp [hOldLen]) ?_
  -- op94
  eval_step_fast hS94 senv95 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap ((ops.drop 94).take 1) senv93 []
  refine exec_pure_ops_fast hS94 ?_
  -- op95 (.store .w32 at outSlice + 15, (simdExt16b m1 m1 8).truncate 32)
  have hDrop95 : (ops.drop 95).map PromotedOp.orig =
      .orig (.store .w32 10 0) :: ((ops.drop 96).take 1).map .orig ++ [] := rfl
  rw [hDrop95]
  refine AtomSep.Entails.trans (Q := ptsTo (outSlice + 15#64) .full ((old20.drop 15).take 4) ∗ _) (by sep_perm) ?_
  refine exec_store_ptsTo (w := .w32) (a := outSlice + 15#64)
    (v := .int .w32 (BitVec.truncate 32 (simdExt16b m1 m1 8)))
    (by dsimp only [senv95, v6, outSlice, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, List.map, Val.as64]
        rw [houtBase, hidx20]; exact b315_outAddr_eq ab c 15)
    rfl (by simp [hOldLen]) ?_
  -- op96 (boolNot)
  eval_step_fast hS96 senv97 sbufsTmp : stepMlKemOpsFast emptySymMap emptyAllocaMap ((ops.drop 96).take 1) senv95 []
  refine exec_pure_ops_fast hS96 ?_
  -- Rejoin 8 chunks into `ser10ChunkAt u c` via `ptsTo_ser10_merge20`!
  have hEnc32 : ∀ x : BitVec 32, Val.encodeLE .w32 (.int .w32 x) = leBytes32 x := fun _ => rfl
  have hEnc8 : ∀ x : BitVec 8, Val.encodeLE .w8 (.int .w8 x) = [x] := fun _ => rfl
  have hMerge20 : ptsTo outSlice .full (Val.encodeLE .w32 (.int .w32 (m0.truncate 32))) ∗
      ptsTo (outSlice + 4#64) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m0 4))))) ∗
      ptsTo (outSlice + 5#64) .full (Val.encodeLE .w32 (.int .w32 (BitVec.truncate 32 (simdExt16b m0 m0 8)))) ∗
      ptsTo (outSlice + 9#64) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m0 12))))) ∗
      ptsTo (outSlice + 10#64) .full (Val.encodeLE .w32 (.int .w32 (m1.truncate 32))) ∗
      ptsTo (outSlice + 14#64) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m1 4))))) ∗
      ptsTo (outSlice + 15#64) .full (Val.encodeLE .w32 (.int .w32 (BitVec.truncate 32 (simdExt16b m1 m1 8)))) ∗
      ptsTo (outSlice + 19#64) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m1 12))))) =
      ptsTo outSlice .full (ser10ChunkAt u c) := by
    have hMod : c % 16 = c := Nat.mod_eq_of_lt hc
    have hM := ptsTo_ser10_merge20 outSlice c0 c1
    dsimp only at hM
    simp only [hEnc32, hEnc8, ser10ChunkAt, hMod]
    exact hM
  refine AtomSep.Entails.trans (Q := ptsTo inSlice .full inBs ∗ ptsTo outSlice .full (ser10ChunkAt u c) ∗ F) ?_ ?_
  · rw [← hMerge20]; sep_perm
  -- Terminator condBr
  have hTerm315 : (mlkemV5Decaps768_l1.blocks[315]'(by decide +kernel)).term =
      .condBr 0 315 [78, 71, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89]
                    316 [100, 99, 98, 97, 96, 95, 94, 93] := rfl
  rw [hTerm315]
  dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, senv97, senv66,
    List.map, HAppend.hAppend, Append.append, List.append, List.drop, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sbIn,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    arm64WpFuncM_ret]
  simp only [↓reduceDIte, hidx20, hinBase, houtBase, hk0, hk1, hk2, hk3]
  have hStep20 : 18446744073709551296#64 + BitVec.ofNat 64 (20 * c) + 20#64 =
      18446744073709551296#64 + BitVec.ofNat 64 (20 * (c + 1)) := by
    rw [BitVec.add_assoc, show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl,
        ← BitVec.ofNat_add, show 20 * c + 20 = 20 * (c + 1) by omega]
  have hInStep : inSlice + 48#64 = ab 0 + BitVec.ofNat 64 (22544 + 32 * (c + 1)) := by
    dsimp only [inSlice]
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, addr_add_nat,
        show 22528 + 32 * c + 48 = 22544 + 32 * (c + 1) by omega]
  by_cases hNext : c + 1 < 16
  · have hNe : (18446744073709551296#64 + BitVec.ofNat 64 (20 * (c + 1)) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro hEq
      have hT := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hT
      have : 20 * (c + 1) < 320 := by omega
      omega
    simp only [hStep20, hNe, Bool.not_false, ↓reduceIte, hInStep, hNext, arm64WpFuncM_ret] at hCont ⊢
    exact hCont
  · have hEqZ : (18446744073709551296#64 + BitVec.ofNat 64 (20 * c) + 20#64 == 0#64) = true := by
      have hc15 : c = 15 := by omega
      subst hc15; rfl
    simp only [hEqZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNext, arm64WpFuncM_ret] at hCont ⊢
    exact hCont

private theorem poly16ToBytes_eq_vecs128BytesFrom {u : Poly16} (hu : u.size = 256) :
    poly16ToBytes u = Encaps1Defs.vecs128BytesFrom (PolyVec128 u) 0 32 := by
  have hSlice : ∀ n k, (hkn : k + n ≤ 32) → ∀ j, (hj : j < n) →
      ((Encaps1Defs.vecs128BytesFrom (PolyVec128 u) k n).drop (16 * j)).take 16 =
        leBytes128 (PolyVec128 u ⟨k + j, by omega⟩) := by
    intro n
    induction n with
    | zero => intro _ _ _ hj; omega
    | succ m ih =>
      intro k hkn j hj
      dsimp only [Encaps1Defs.vecs128BytesFrom]
      have hL : (leBytes128 (PolyVec128 u ⟨k % 32, Nat.mod_lt _ (by decide)⟩)).length = 16 := by
        rw [leBytes128_eq_encodeLE]; exact Val.encodeLE_length .w128 _
      cases j with
      | zero =>
        rw [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by omega),
            ← hL, List.take_length]
        exact congrArg (fun idx => leBytes128 (PolyVec128 u idx))
          (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k < 32)]))
      | succ j' =>
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hL]; omega), List.nil_append, hL,
            show 16 * (j' + 1) - 16 = 16 * j' by omega]
        simpa only [show k + 1 + j' = k + (j' + 1) by omega] using ih (k + 1) (by omega) j' (by omega)
  symm
  refine poly16ToBytes_of_chunks (by simp [Encaps1Defs.vecs128BytesFrom_length]) hu fun j => ?_
  simpa only [Nat.zero_add, leBytes128_eq_encodeLE] using hSlice 32 0 (Nat.le_refl 32) j.val j.isLt

/-- Full 16-iteration Compress10 + Serialize10 loop `b315 -> b316`. -/
private theorem decaps768_b315_to_b316
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {x29Val : BitVec 64} {regs : RegEnv} {i : Nat}
    {u : Poly16} {old320 : List (BitVec 8)} (hu : u.size = 256) (hOld320 : old320.length = 320)
    (hCont :
      ptsTo (ab 0 + 22528#64) .full (poly16ToBytes u) ∗
      ptsTo (ab 0 + 25424#64) .full (ser10PolyBytes u) ∗ F ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
          316 (b314Args ab x29Val i) regs) :
    ptsTo (ab 0 + 22528#64) .full (poly16ToBytes u) ∗
    ptsTo (ab 0 + 25424#64) .full old320 ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        315 (b315Args ab x29Val i 0) regs := by
  -- Helper: run remaining `n` iterations from `c` (`0 < n`, `c + n = 16`)
  have hLoop : ∀ (n c : Nat), 0 < n → c + n = 16 → ∀ (remOld : List (BitVec 8)) (G : SepProp),
      remOld.length = 20 * n →
      (pairSlots32 u (ab 0 + 22528#64) c n ∗ outSlots20 u (ab 0 + 25424#64) c n ∗ G ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
          316 (b314Args ab x29Val i) regs) →
      (pairSlots32 u (ab 0 + 22528#64) c n ∗
       ptsTo (ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c)) .full remOld ∗ G ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
          315 (b315Args ab x29Val i c) regs) := by
    intro n
    induction n with
    | zero => intro c hPos; omega
    | succ m ih =>
      intro c _ hcn remOld G hRemLen hDone
      have hc : c < 16 := by omega
      have hMod : c % 16 = c := Nat.mod_eq_of_lt hc
      have hSplitRem : ptsTo (ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c)) .full remOld =
          (ptsTo (ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c)) .full (remOld.take 20) ∗
           ptsTo (ab 0 + 25424#64 + BitVec.ofNat 64 (20 * (c + 1))) .full (remOld.drop 20)) := by
        have h := ptsTo_split_prefix (ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c)) .full remOld 20
          (by omega) (by omega)
        rwa [addr_add_nat (ab 0 + 25424#64) (20 * c) 20, show 20 * c + 20 = 20 * (c + 1) by omega] at h
      have hInAddr : ab 0 + 22528#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (22528 + 32 * c) :=
        addr_add_nat (ab 0) 22528 (32 * c)
      dsimp only [pairSlots32]
      simp only [hMod]
      rw [hInAddr, hSplitRem]
      refine AtomSep.Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 (22528 + 32 * c)) .full
          (leBytes128 (PolyVec128 u ⟨2 * c, by omega⟩) ++ leBytes128 (PolyVec128 u ⟨2 * c + 1, by omega⟩)) ∗
          ptsTo (ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c)) .full (remOld.take 20) ∗
          (pairSlots32 u (ab 0 + 22528#64) (c + 1) m ∗
           ptsTo (ab 0 + 25424#64 + BitVec.ofNat 64 (20 * (c + 1))) .full (remOld.drop 20) ∗ G))
        (by sep_perm) ?_
      refine decaps768_b315_iter hc (by simp [hRemLen]) ?_
      cases m with
      | zero =>
        simp only [show ¬ (c + 1 < 16) by omega, ↓reduceIte]
        have hEmpty : remOld.drop 20 = [] := List.drop_eq_nil_of_le (by omega)
        refine AtomSep.Entails.trans ?_ hDone
        dsimp only [pairSlots32, outSlots20]
        simp only [hMod]
        rw [hInAddr, hEmpty, ptsTo_nil]; sep_perm
      | succ m' =>
        simp only [show c + 1 < 16 by omega, ↓reduceIte]
        have hStep := ih (c + 1) (by omega) (by omega) (remOld.drop 20)
          (ptsTo (ab 0 + BitVec.ofNat 64 (22528 + 32 * c)) .full
            (leBytes128 (PolyVec128 u ⟨2 * c, by omega⟩) ++ leBytes128 (PolyVec128 u ⟨2 * c + 1, by omega⟩)) ∗
           ptsTo (ab 0 + 25424#64 + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkAt u c) ∗ G)
          (by simp [hRemLen]; omega) (by
            refine AtomSep.Entails.trans ?_ hDone
            dsimp only [pairSlots32, outSlots20]
            simp only [hMod]
            rw [hInAddr]; sep_perm)
        refine AtomSep.Entails.trans (by sep_perm) hStep
  have h0 := hLoop 16 0 (by decide) rfl old320 F (by omega) (by
    rw [← vecs128_eq_pairSlots32 u (ab 0 + 22528#64), ← poly16ToBytes_eq_vecs128BytesFrom hu,
        outSlots20_eq_ptsTo u (ab 0 + 25424#64)]
    exact hCont)
  rw [← vecs128_eq_pairSlots32 u (ab 0 + 22528#64), ← poly16ToBytes_eq_vecs128BytesFrom hu] at h0
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h0

/-- Step `b316 -> (b313 (i+1) if i < 2 else b317 [x29Val])`: copies `ser10(u'[i])` from `25424` to `18160 + 320 * i`. -/
private theorem decaps768_b316_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {x29Val : BitVec 64} {regs : RegEnv} {i : Fin 3}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stack.length = 25792)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hCont :
      ∀ stack', stack'.length = 25792 →
        (stack'.drop (18160 + 320 * i.val)).take 320 = (stack.drop 25424).take 320 →
        (∀ idx < 25792, ¬ (18160 + 320 * i.val ≤ idx ∧ idx < 18160 + 320 * i.val + 320) →
          ¬ (25104 ≤ idx ∧ idx < 25424) → stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ F ⊢
          if i.val < 2 then
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
              313 (b313Args ab x29Val (i.val + 1)) regs
          else
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
              317 [.int .w64 x29Val] regs) :
    ptsTo (ab 0) .full stack ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        316 (b314Args ab x29Val i.val) regs := by
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768)
  rw [evalPromotedBlockStep_decaps_eq 316 (by decide +kernel)]
  set ops := (mlkemV5Decaps768_l1.blocks[316]'(by decide +kernel)).ops
  let sb (st : List (BitVec 8)) : SymBuf := { base := ab 0, len := 25792, dq := .full, constBytes := some st }
  have hSBEq : ∀ a b, symBases [sb a] = symBases [sb b] := fun _ _ => funext fun k => by cases k <;> rfl
  let mkSargs (iv : Nat) : List SymVal :=
    [ .ptr 0 22528, .val (.int .w64 (BitVec.ofNat 64 (iv + 1))), .ptr 0 24576, .ptr 0 18160,
      .val (.int .w64 x29Val), .ptr 0 12000, .ptr 0 25424, .val (.int .w64 (BitVec.ofNat 64 (320 * iv))) ]
  have hMk : ∀ iv : Fin 3, (b314Args ab x29Val iv.val).reverse =
      (mkSargs iv.val).reverse.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack])) := by
    intro iv; fin_cases iv <;> rfl
  rw [hMk i]
  have hSplit0 : ops.map PromotedOp.orig = (ops.take 8).map .orig ++ (ops.drop 8).map .orig := by
    rw [← List.map_append, List.take_append_drop]
  have hDrop8 : (ops.drop 8).map PromotedOp.orig =
      .orig (.call 0 1 [2, 0, 4]) :: ((ops.drop 9).take 6).map .orig ++ (ops.drop 15).map .orig := rfl
  have hDrop15 : (ops.drop 15).map PromotedOp.orig =
      .orig (.call 0 1 [4, 0, 2]) :: ((ops.drop 16).take 8).map .orig ++ [] := rfl
  rcases i with ⟨iv, hiv⟩
  have hivCases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  rcases hivCases with rfl | rfl | rfl
  · rw [hSplit0]
    eval_step_fast hS0 senv8 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 (ops.take 8) (mkSargs 0).reverse [sb stack]
    refine exec_stack_pure_ops_fast hLen hS0 ?_
    rw [hDrop8]
    refine exec_memcpy_in_stack (dstOff := 25104) (srcOff := 25424) (n := 320)
      hAb hLen (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s1 := updateSlice stack 25104 ((stack.drop 25424).take 320)
    have hL1 : s1.length = 25792 := (updateSlice_length (by simp [hLen])).trans hLen
    let senv9 : List SymVal := .ptr 0 25104 :: senv8
    have hEnv9 : (Val.int .w64 (ab 0 + 25104#64) :: senv8.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) =
        senv9.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1])) := by rw [hSBEq stack s1]; rfl
    rw [hEnv9]
    eval_step_fast hS9 senv15 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 9).take 6) senv9 [sb s1]
    refine exec_stack_pure_ops_fast hL1 hS9 ?_
    rw [hDrop15]
    refine exec_memcpy_in_stack (dstOff := 18160) (srcOff := 25104) (n := 320)
      hAb hL1 (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s2 := updateSlice s1 18160 ((s1.drop 25104).take 320)
    have hL2 : s2.length = 25792 := (updateSlice_length (by simp [hL1])).trans hL1
    let senv16 : List SymVal := .ptr 0 18160 :: senv15
    have hEnv16 : (Val.int .w64 (ab 0 + 18160#64) :: senv15.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1]))) =
        senv16.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2])) := by rw [hSBEq s1 s2]; rfl
    rw [hEnv16]
    eval_step_fast hS16 senv24 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 16).take 8) senv16 [sb s2]
    refine exec_stack_pure_ops_fast hL2 hS16 ?_
    dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sb,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool,
      arm64WpFuncM_ret]
    have hOut : (s2.drop 18160).take 320 = (stack.drop 25424).take 320 :=
      (updateSlice_slice_eq (by simp [hL1]) (by omega)).trans (updateSlice_slice_eq (by simp [hLen]) (by omega))
    have hP : ∀ idx < 25792, ¬ (18160 ≤ idx ∧ idx < 18480) →
        ¬ (25104 ≤ idx ∧ idx < 25424) → s2[idx]? = stack[idx]? := fun idx hIdx h1 h2 => by
      dsimp only [s2]
      rw [updateSlice_getElem?_of_outside (by simp [hL1]) (by simp [hL1]; omega)]
      dsimp only [s1]
      rw [updateSlice_getElem?_of_outside (by simp [hLen]) (by simp [hLen]; omega)]
    exact hCont s2 hL2 hOut hP
  · rw [hSplit0]
    eval_step_fast hS0 senv8 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 (ops.take 8) (mkSargs 1).reverse [sb stack]
    refine exec_stack_pure_ops_fast hLen hS0 ?_
    rw [hDrop8]
    refine exec_memcpy_in_stack (dstOff := 25104) (srcOff := 25424) (n := 320)
      hAb hLen (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s1 := updateSlice stack 25104 ((stack.drop 25424).take 320)
    have hL1 : s1.length = 25792 := (updateSlice_length (by simp [hLen])).trans hLen
    let senv9 : List SymVal := .ptr 0 25104 :: senv8
    have hEnv9 : (Val.int .w64 (ab 0 + 25104#64) :: senv8.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) =
        senv9.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1])) := by rw [hSBEq stack s1]; rfl
    rw [hEnv9]
    eval_step_fast hS9 senv15 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 9).take 6) senv9 [sb s1]
    refine exec_stack_pure_ops_fast hL1 hS9 ?_
    rw [hDrop15]
    refine exec_memcpy_in_stack (dstOff := 18480) (srcOff := 25104) (n := 320)
      hAb hL1 (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s2 := updateSlice s1 18480 ((s1.drop 25104).take 320)
    have hL2 : s2.length = 25792 := (updateSlice_length (by simp [hL1])).trans hL1
    let senv16 : List SymVal := .ptr 0 18480 :: senv15
    have hEnv16 : (Val.int .w64 (ab 0 + 18480#64) :: senv15.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1]))) =
        senv16.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2])) := by rw [hSBEq s1 s2]; rfl
    rw [hEnv16]
    eval_step_fast hS16 senv24 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 16).take 8) senv16 [sb s2]
    refine exec_stack_pure_ops_fast hL2 hS16 ?_
    dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sb,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool,
      arm64WpFuncM_ret]
    have hOut : (s2.drop 18480).take 320 = (stack.drop 25424).take 320 :=
      (updateSlice_slice_eq (by simp [hL1]) (by omega)).trans (updateSlice_slice_eq (by simp [hLen]) (by omega))
    have hP : ∀ idx < 25792, ¬ (18480 ≤ idx ∧ idx < 18800) →
        ¬ (25104 ≤ idx ∧ idx < 25424) → s2[idx]? = stack[idx]? := fun idx hIdx h1 h2 => by
      dsimp only [s2]
      rw [updateSlice_getElem?_of_outside (by simp [hL1]) (by simp [hL1]; omega)]
      dsimp only [s1]
      rw [updateSlice_getElem?_of_outside (by simp [hLen]) (by simp [hLen]; omega)]
    exact hCont s2 hL2 hOut hP
  · rw [hSplit0]
    eval_step_fast hS0 senv8 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 (ops.take 8) (mkSargs 2).reverse [sb stack]
    refine exec_stack_pure_ops_fast hLen hS0 ?_
    rw [hDrop8]
    refine exec_memcpy_in_stack (dstOff := 25104) (srcOff := 25424) (n := 320)
      hAb hLen (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s1 := updateSlice stack 25104 ((stack.drop 25424).take 320)
    have hL1 : s1.length = 25792 := (updateSlice_length (by simp [hLen])).trans hLen
    let senv9 : List SymVal := .ptr 0 25104 :: senv8
    have hEnv9 : (Val.int .w64 (ab 0 + 25104#64) :: senv8.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb stack]))) =
        senv9.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1])) := by rw [hSBEq stack s1]; rfl
    rw [hEnv9]
    eval_step_fast hS9 senv15 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 9).take 6) senv9 [sb s1]
    refine exec_stack_pure_ops_fast hL1 hS9 ?_
    rw [hDrop15]
    refine exec_memcpy_in_stack (dstOff := 18800) (srcOff := 25104) (n := 320)
      hAb hL1 (by omega) (by omega) (Or.inl (by omega)) hMemcpy rfl rfl rfl ?_
    set s2 := updateSlice s1 18800 ((s1.drop 25104).take 320)
    have hL2 : s2.length = 25792 := (updateSlice_length (by simp [hL1])).trans hL1
    let senv16 : List SymVal := .ptr 0 18800 :: senv15
    have hEnv16 : (Val.int .w64 (ab 0 + 18800#64) :: senv15.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s1]))) =
        senv16.map (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval (symBases [sb s2])) := by rw [hSBEq s1 s2]; rfl
    rw [hEnv16]
    eval_step_fast hS16 senv24 sbufsTmp : stepMlKemOpsFast emptySymMap allocaMap0 ((ops.drop 16).take 8) senv16 [sb s2]
    refine exec_stack_pure_ops_fast hL2 hS16 ?_
    dsimp only [evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.map, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim.SymVal.eval, symBases, sb,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool,
      arm64WpFuncM_ret]
    have hOut : (s2.drop 18800).take 320 = (stack.drop 25424).take 320 :=
      (updateSlice_slice_eq (by simp [hL1]) (by omega)).trans (updateSlice_slice_eq (by simp [hLen]) (by omega))
    have hP : ∀ idx < 25792, ¬ (18800 ≤ idx ∧ idx < 19120) →
        ¬ (25104 ≤ idx ∧ idx < 25424) → s2[idx]? = stack[idx]? := fun idx hIdx h1 h2 => by
      dsimp only [s2]
      rw [updateSlice_getElem?_of_outside (by simp [hL1]) (by simp [hL1]; omega)]
      dsimp only [s1]
      rw [updateSlice_getElem?_of_outside (by simp [hLen]) (by simp [hLen]; omega)]
    exact hCont s2 hL2 hOut hP

/-- Single outer iteration `i : Fin 3` of Part B (`b313..b316 -> b313 (i+1)` or `b317`). -/
private theorem decaps768_ser10_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {x29Val : BitVec 64} {regs : RegEnv} {i : Fin 3} {u : Poly16}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stack.length = 25792) (hu : u.size = 256)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hU : (stack.drop (12000 + 512 * i.val)).take 512 = poly16ToBytes u)
    (hC2320 : (stack.drop 2320).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 10321340#32)))
    (hC2336 : (stack.drop 2336).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 1664#32)))
    (hC2352 : (stack.drop 2352).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 67107840#32)))
    (hC2368 : (stack.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)))
    (hCont :
      ∀ stack', stack'.length = 25792 →
        (stack'.drop (18160 + 320 * i.val)).take 320 = ser10PolyBytes u →
        (∀ idx < 25792, ¬ (18160 + 320 * i.val ≤ idx ∧ idx < 18160 + 320 * i.val + 320) →
          ¬ (22528 ≤ idx ∧ idx < 23048) → ¬ (24576 ≤ idx ∧ idx < 25744) →
          stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ F ⊢
          if i.val < 2 then
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
              313 (b313Args ab x29Val (i.val + 1)) regs
          else
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
              317 [.int .w64 x29Val] regs) :
    ptsTo (ab 0) .full stack ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        313 (b313Args ab x29Val i.val) regs := by
  have hiLt := i.isLt
  -- 1. b313 -> b314
  refine decaps768_b313_step (i := i) hAb hLen hMemcpy ?_
  intro s1 hL1 hU1 hP1
  rw [hU] at hU1
  -- 2. b314 -> b315
  have hPack314 : ptsTo (ab 0) .full s1 ∗ F ⊢
      interpBufMem arm64V4Arch.logic [.init (ab 0) .full s1] ∗ F := by
    rw [interpBufMem_one]; exact AtomSep.Entails.refl _
  refine AtomSep.Entails.trans hPack314 ?_
  let Stop315 : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump 315 (b315Args ab x29Val i.val 0) regs ∧
    ∃ s2, s2.length = 25792 ∧ (∀ idx < 25792, ¬ (25424 ≤ idx ∧ idx < 25744) → s2[idx]? = s1[idx]?) ∧
      m' = [.init (ab 0) .full s2]
  have hR314 : BufReaches (promoteFn mlkemV5Decaps768_l1 decaps768Plan) envCtx.symAddr ab cfg.tlsBase Stop315 314
      (b314Args ab x29Val i.val) regs [.init (ab 0) .full s1] arm64BufRawSem :=
    bufReaches_of_blocks_eq decaps768_blocks_eq
      (decaps768_b314_step hL1
        ((slice_eq_of_pointwise fun k hk => hP1 (2320 + k) (by omega) (by omega) (by omega)).trans hC2320)
        ((slice_eq_of_pointwise fun k hk => hP1 (2336 + k) (by omega) (by omega) (by omega)).trans hC2336)
        ((slice_eq_of_pointwise fun k hk => hP1 (2352 + k) (by omega) (by omega) (by omega)).trans hC2352)
        ((slice_eq_of_pointwise fun k hk => hP1 (2368 + k) (by omega) (by omega) (by omega)).trans hC2368)
        fun s2 hL2 hP2 => ⟨rfl, s2, hL2, hP2, rfl⟩)
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768 (Stop := Stop315) (F := F) hR314 ?_ ?_
  · intro nb nvs nrs m' ⟨hJ, s2, hL2, hP2, hm'⟩; cases hJ; subst hm'
    refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full s2 ∗ F) (by rw [interpBufMem_one]; exact AtomSep.Entails.refl _) ?_
    have hU2 : (s2.drop 22528).take 512 = poly16ToBytes u :=
      (slice_eq_of_pointwise fun k hk => hP2 (22528 + k) (by omega) (by omega)).trans hU1
    -- 3. b315 -> b316 (split [22528..23040) and [25424..25744) out of s2)
    let mid315 := (s2.drop 23040).take 2384
    let old320 := (s2.drop 25424).take 320
    let F315 := ptsTo (ab 0) .full (s2.take 22528) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 23040) .full mid315 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 25744) .full (s2.drop 25744) ∗ F
    have hSplit315 : ptsTo (ab 0) .full s2 =
        (ptsTo (ab 0) .full (s2.take 22528) ∗
         ptsTo (ab 0 + 22528#64) .full (poly16ToBytes u) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 23040) .full mid315 ∗
         ptsTo (ab 0 + 25424#64) .full old320 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 25744) .full (s2.drop 25744)) := by
      have h1 := ptsTo_split_slice (ab 0) .full s2 22528 512 (by omega) (by omega)
      have h2 := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 23040) .full (s2.drop 23040)
        2384 320 (by simp [hL2]) (by simp [hL2])
      rw [List.drop_drop, List.drop_drop, addr_add_nat, addr_add_nat] at h2
      rw [h1, hU2, h2]
    refine AtomSep.Entails.trans (Q := ptsTo (ab 0 + 22528#64) .full (poly16ToBytes u) ∗
        ptsTo (ab 0 + 25424#64) .full old320 ∗ F315)
      (by rw [hSplit315]; dsimp only [F315]; sep_perm) ?_
    refine decaps768_b315_to_b316 hu (by simp [old320, hL2]) ?_
    set s3 := updateSlice s2 25424 (ser10PolyBytes u)
    have hL3 : s3.length = 25792 := (updateSlice_length (by rw [ser10PolyBytes_length]; omega)).trans hL2
    have hJoin315 : ptsTo (ab 0 + 22528#64) .full (poly16ToBytes u) ∗
        ptsTo (ab 0 + 25424#64) .full (ser10PolyBytes u) ∗ F315 ⊢
        ptsTo (ab 0) .full s3 ∗ F := by
      dsimp only [F315]
      have h1 := ptsTo_split_slice (ab 0) .full s3 22528 512 (by omega) (by omega)
      have h2 := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 23040) .full (s3.drop 23040)
        2384 320 (by simp [hL3]) (by simp [hL3])
      rw [List.drop_drop, List.drop_drop, addr_add_nat, addr_add_nat] at h2
      have hT3 : s3.take 22528 = s2.take 22528 := by
        simpa only [List.drop_zero] using slice_eq_of_pointwise (bs₁ := s3) (bs₂ := s2) (off := 0) (len := 22528)
          fun k hk => updateSlice_getElem?_of_outside (by rw [ser10PolyBytes_length]; omega)
            (by rw [ser10PolyBytes_length]; omega)
      have hU3 : (s3.drop 22528).take 512 = poly16ToBytes u :=
        (slice_eq_of_pointwise fun k hk => updateSlice_getElem?_of_outside (by rw [ser10PolyBytes_length]; omega)
          (by rw [ser10PolyBytes_length]; omega)).trans hU2
      have hM3 : (s3.drop 23040).take 2384 = mid315 :=
        slice_eq_of_pointwise fun k hk => updateSlice_getElem?_of_outside (by rw [ser10PolyBytes_length]; omega)
          (by rw [ser10PolyBytes_length]; omega)
      have hO3 : (s3.drop 25424).take 320 = ser10PolyBytes u :=
        updateSlice_slice_eq (ser10PolyBytes_length u) (by omega)
      have hD3 : s3.drop 25744 = s2.drop 25744 := by
        apply List.ext_getElem?; intro k; simp only [List.getElem?_drop]
        exact updateSlice_getElem?_of_outside (by rw [ser10PolyBytes_length]; omega)
          (by rw [ser10PolyBytes_length]; omega)
      rw [h1, h2, hT3, hU3, hM3, hO3, hD3]; sep_perm
    refine AtomSep.Entails.trans hJoin315 ?_
    -- 4. b316 -> b313 (i+1) or b317
    refine decaps768_b316_step (i := i) hAb hL3 hMemcpy ?_
    intro s4 hL4 hCt4 hP4
    have hO3 : (s3.drop 25424).take 320 = ser10PolyBytes u :=
      updateSlice_slice_eq (ser10PolyBytes_length u) (by omega)
    rw [hO3] at hCt4
    refine hCont s4 hL4 hCt4 (fun idx hIdx hNotCt hNotU hNotHi => ?_)
    rw [hP4 idx hIdx hNotCt (by omega),
        updateSlice_getElem?_of_outside (by rw [ser10PolyBytes_length]; omega)
          (by rw [ser10PolyBytes_length]; omega),
        hP2 idx hIdx (by omega),
        hP1 idx hIdx hNotU (by omega)]
  · intro vals _ m' ⟨hJ, _⟩; cases hJ

/-- Complete Part B (`b312..b316 -> b317`): copies `u'[0..2]` into `[12000..13536)` and computes
    `ct1' = ser10(u0) ++ ser10(u1) ++ ser10(u2)` at `[18160..19120)`. -/
private theorem decaps768_b312_to_b317
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack : List (BitVec 8)} {x29Val : BitVec 64} {regs : RegEnv} {u0 u1 u2 : Poly16}
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stack.length = 25792)
    (hu0 : u0.size = 256) (hu1 : u1.size = 256) (hu2 : u2.size = 256)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hU0 : (stack.drop 22528).take 512 = poly16ToBytes u0)
    (hU1 : (stack.drop 23040).take 512 = poly16ToBytes u1)
    (hU2 : (stack.drop 23552).take 512 = poly16ToBytes u2)
    (hCont :
      ∀ stack', stack'.length = 25792 →
        (stack'.drop 12000).take 1536 = poly16ToBytes u0 ++ poly16ToBytes u1 ++ poly16ToBytes u2 →
        (stack'.drop 18160).take 960 = ser10PolyBytes u0 ++ ser10PolyBytes u1 ++ ser10PolyBytes u2 →
        (∀ idx < 25792, ¬ (2320 ≤ idx ∧ idx < 2384) → ¬ (11992 ≤ idx ∧ idx < 13544) →
          ¬ (18160 ≤ idx ∧ idx < 19120) → ¬ (22528 ≤ idx ∧ idx < 23048) →
          ¬ (24576 ≤ idx ∧ idx < 25744) → stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ F ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
            317 [.int .w64 x29Val] regs) :
    ptsTo (ab 0) .full stack ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        312 [.int .w64 x29Val] regs := by
  have hUAll : (stack.drop 22528).take 1536 = poly16ToBytes u0 ++ poly16ToBytes u1 ++ poly16ToBytes u2 := by
    have hL0 := poly16ToBytes_length_256 hu0
    have hL1 := poly16ToBytes_length_256 hu1
    have hL2 := poly16ToBytes_length_256 hu2
    apply List.ext_getElem?; intro k
    by_cases hk0 : k < 512
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.append_assoc,
          List.getElem?_append_left (by omega), ← hU0, List.getElem?_take_of_lt hk0, List.getElem?_drop]
    · by_cases hk1 : k < 1024
      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.append_assoc,
            List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), hL0,
            ← hU1, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            show 23040 + (k - 512) = 22528 + k by omega]
      · by_cases hk2 : k < 1536
        · rw [List.getElem?_take_of_lt hk2, List.getElem?_drop,
              List.getElem?_append_right (by simp [hL0, hL1]; omega),
              show (poly16ToBytes u0 ++ poly16ToBytes u1).length = 1024 by simp [hL0, hL1],
              ← hU2, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              show 23552 + (k - 1024) = 22528 + k by omega]
        · rw [List.getElem?_eq_none (by simp [hLen]; omega),
              List.getElem?_eq_none (by simp [hL0, hL1, hL2]; omega)]
  -- 1. b312 -> b313 (i = 0)
  refine decaps768_b312_step hAb hLen hMemcpy ?_
  intro s1 hL1 hU1 hC0 hC1 hC2 hC3 hP1
  rw [hUAll] at hU1
  have hSubU : ∀ (s : List (BitVec 8)), (s.drop 12000).take 1536 = poly16ToBytes u0 ++ poly16ToBytes u1 ++ poly16ToBytes u2 →
      (s.drop 12000).take 512 = poly16ToBytes u0 ∧
      (s.drop 12512).take 512 = poly16ToBytes u1 ∧
      (s.drop 13024).take 512 = poly16ToBytes u2 := by
    intro s hs
    have hL0 := poly16ToBytes_length_256 hu0
    have hL1' := poly16ToBytes_length_256 hu1
    have hL2' := poly16ToBytes_length_256 hu2
    refine ⟨?_, ?_, ?_⟩
    · apply List.ext_getElem?; intro k
      by_cases hk : k < 512
      · have hAt := congrArg (fun l => l[k]?) hs
        simp only [List.getElem?_take_of_lt (show k < 1536 by omega), List.getElem?_drop,
          List.append_assoc, List.getElem?_append_left (by omega : k < (poly16ToBytes u0).length)] at hAt
        simpa only [List.getElem?_take_of_lt hk, List.getElem?_drop] using hAt
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · apply List.ext_getElem?; intro k
      by_cases hk : k < 512
      · have hAt := congrArg (fun l => l[512 + k]?) hs
        simp only [List.getElem?_take_of_lt (show 512 + k < 1536 by omega), List.getElem?_drop,
          List.append_assoc, List.getElem?_append_right (by omega : (poly16ToBytes u0).length ≤ 512 + k),
          hL0, show 512 + k - 512 = k by omega,
          List.getElem?_append_left (by omega : k < (poly16ToBytes u1).length),
          show 12000 + (512 + k) = 12512 + k by omega] at hAt
        simpa only [List.getElem?_take_of_lt hk, List.getElem?_drop] using hAt
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · apply List.ext_getElem?; intro k
      by_cases hk : k < 512
      · have hAt := congrArg (fun l => l[1024 + k]?) hs
        have hL01 : (poly16ToBytes u0 ++ poly16ToBytes u1).length = 1024 := by simp [hL0, hL1']
        simp only [List.getElem?_take_of_lt (show 1024 + k < 1536 by omega), List.getElem?_drop,
          List.getElem?_append_right (by omega : (poly16ToBytes u0 ++ poly16ToBytes u1).length ≤ 1024 + k),
          hL01, show 1024 + k - 1024 = k by omega,
          show 12000 + (1024 + k) = 13024 + k by omega] at hAt
        simpa only [List.getElem?_take_of_lt hk, List.getElem?_drop] using hAt
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  have ⟨hU1_0, hU1_1, hU1_2⟩ := hSubU s1 hU1
  -- 2. i = 0
  refine decaps768_ser10_iter (i := ⟨0, by decide⟩) hAb hL1 hu0 hMemcpy hU1_0 hC0 hC1 hC2 hC3 ?_
  intro s2 hL2 hCt0 hP2
  dsimp only at hCt0 hP2
  dsimp only [show (0 : Nat) < 2 by decide, ↓reduceIte]
  -- 3. i = 1
  refine decaps768_ser10_iter (i := ⟨1, by decide⟩) hAb hL2 hu1 hMemcpy
    ((slice_eq_of_pointwise fun k hk => hP2 (12512 + k) (by omega) (by omega) (by omega) (by omega)).trans hU1_1)
    ((slice_eq_of_pointwise fun k hk => hP2 (2320 + k) (by omega) (by omega) (by omega) (by omega)).trans hC0)
    ((slice_eq_of_pointwise fun k hk => hP2 (2336 + k) (by omega) (by omega) (by omega) (by omega)).trans hC1)
    ((slice_eq_of_pointwise fun k hk => hP2 (2352 + k) (by omega) (by omega) (by omega) (by omega)).trans hC2)
    ((slice_eq_of_pointwise fun k hk => hP2 (2368 + k) (by omega) (by omega) (by omega) (by omega)).trans hC3) ?_
  intro s3 hL3 hCt1 hP3
  dsimp only at hCt1 hP3
  dsimp only [show (1 : Nat) < 2 by decide, ↓reduceIte]
  have hP23 : ∀ idx < 25792, ¬ (18160 ≤ idx ∧ idx < 18800) → ¬ (22528 ≤ idx ∧ idx < 23048) →
      ¬ (24576 ≤ idx ∧ idx < 25744) → s3[idx]? = s1[idx]? := fun idx h1 h2 h3 h4 =>
    (hP3 idx h1 (by omega) h3 h4).trans (hP2 idx h1 (by omega) h3 h4)
  -- 4. i = 2
  refine decaps768_ser10_iter (i := ⟨2, by decide⟩) hAb hL3 hu2 hMemcpy
    ((slice_eq_of_pointwise fun k hk => hP23 (13024 + k) (by omega) (by omega) (by omega) (by omega)).trans hU1_2)
    ((slice_eq_of_pointwise fun k hk => hP23 (2320 + k) (by omega) (by omega) (by omega) (by omega)).trans hC0)
    ((slice_eq_of_pointwise fun k hk => hP23 (2336 + k) (by omega) (by omega) (by omega) (by omega)).trans hC1)
    ((slice_eq_of_pointwise fun k hk => hP23 (2352 + k) (by omega) (by omega) (by omega) (by omega)).trans hC2)
    ((slice_eq_of_pointwise fun k hk => hP23 (2368 + k) (by omega) (by omega) (by omega) (by omega)).trans hC3) ?_
  intro s4 hL4 hCt2 hP4
  dsimp only at hCt2 hP4
  dsimp only [show ¬ ((2 : Nat) < 2) by decide, ↓reduceIte]
  have hCt0_4 : (s4.drop 18160).take 320 = ser10PolyBytes u0 :=
    (slice_eq_of_pointwise fun k hk => (hP4 (18160 + k) (by omega) (by omega) (by omega) (by omega)).trans
      (hP3 (18160 + k) (by omega) (by omega) (by omega) (by omega))).trans hCt0
  have hCt1_4 : (s4.drop 18480).take 320 = ser10PolyBytes u1 :=
    (slice_eq_of_pointwise fun k hk => hP4 (18480 + k) (by omega) (by omega) (by omega) (by omega)).trans hCt1
  have hCtAll : (s4.drop 18160).take 960 = ser10PolyBytes u0 ++ ser10PolyBytes u1 ++ ser10PolyBytes u2 := by
    have hS0 := ser10PolyBytes_length u0
    have hS1 := ser10PolyBytes_length u1
    have hS2 := ser10PolyBytes_length u2
    apply List.ext_getElem?; intro k
    by_cases hk0 : k < 320
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.append_assoc,
          List.getElem?_append_left (by omega), ← hCt0_4, List.getElem?_take_of_lt hk0, List.getElem?_drop]
    · by_cases hk1 : k < 640
      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.append_assoc,
            List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), hS0,
            ← hCt1_4, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            show 18480 + (k - 320) = 18160 + k by omega]
      · by_cases hk2 : k < 960
        · rw [List.getElem?_take_of_lt hk2, List.getElem?_drop,
              List.getElem?_append_right (by simp [hS0, hS1]; omega),
              show (ser10PolyBytes u0 ++ ser10PolyBytes u1).length = 640 by simp [hS0, hS1],
              ← hCt2, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              show 18800 + (k - 640) = 18160 + k by omega]
        · rw [List.getElem?_eq_none (by simp [hL4]; omega),
              List.getElem?_eq_none (by simp [hS0, hS1, hS2]; omega)]
  have hU4 : (s4.drop 12000).take 1536 = poly16ToBytes u0 ++ poly16ToBytes u1 ++ poly16ToBytes u2 :=
    (slice_eq_of_pointwise fun k hk => (hP4 (12000 + k) (by omega) (by omega) (by omega) (by omega)).trans
      (hP23 (12000 + k) (by omega) (by omega) (by omega) (by omega))).trans hU1
  have hPAll : ∀ idx < 25792, ¬ (2320 ≤ idx ∧ idx < 2384) → ¬ (11992 ≤ idx ∧ idx < 13544) →
      ¬ (18160 ≤ idx ∧ idx < 19120) → ¬ (22528 ≤ idx ∧ idx < 23048) →
      ¬ (24576 ≤ idx ∧ idx < 25744) → s4[idx]? = stack[idx]? := fun idx h1 h2 h3 h4 h5 h6 =>
    (hP4 idx h1 (by omega) h5 h6).trans ((hP23 idx h1 (by omega) h5 h6).trans (hP1 idx h1 h2 h3))
  exact hCont s4 hL4 hU4 hCtAll hPAll

/-! ## Section 7: Top-Level Exported Phase 7 Theorem (`b273..b316 -> b317`) -/

public section

/-- **Wave 4C Phase 7 (`b273..b316 -> b317`)** of `decapsulate_compressed_key`
    (`mlkemV5Decaps768_l1` under `decaps768Plan = keptAllocaPlan 25792`):

    - Moves `e2` (`512` B at `[11984..12496)`) to `[1424..1904)`, `[1920..1936)`, `[1952..1968)`.
    - Computes `u'[i] = Barrett(InvNTT(A^T[i] · rHat) + e1[i])` for `i = 0, 1, 2` and stores
      `u'[0..2]` (`1536` B) at `[12000..13536)`.
    - Compresses and serializes `ct1' = compressAndEncode 10 fu0 ++ compressAndEncode 10 fu1 ++ compressAndEncode 10 fu2`
      (`960` B) at `[18160..19120)`.
    - Preserves every byte of `alloca 0` (`[0, 25792)`) outside `reencUWritten` byte-for-byte
      (including `136` `sretPtr`, `144..176` SIMD constants, `2384`/`3472` `ct`, `4624` `K_bar`,
      `4720` `z||ct`, `7344..11952` `A^T`, `13544..18160` `t_hat`, `19296..22368` `r_hat` & `e1`). -/
theorem decaps768V5_reencU_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp)
    (stack e2Bytes : List (BitVec 8)) (zetasPtr x29Val : BitVec 64)
    (dqZ : Dfrac) (regs : RegEnv) (F : SepProp)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 r0 r1 r2 e10 e11 e12 : Poly16)
    (fa00 fa01 fa02 fa10 fa11 fa12 fa20 fa21 fa22 fr0 fr1 fr2 fe10 fe11 fe12 : Poly)
    (hCalls : Decaps768ReencUCallsOk envCtx)
    (hSym11 : envCtx.symAddr 11 = zetasPtr + 134#64)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (hE2Len : e2Bytes.length = 512)
    (hE2 : (stack.drop 11984).take 512 = e2Bytes)
    (h144 : (stack.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (h160 : (stack.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (hA00 : (stack.drop 7344).take 512 = poly16ToBytes a00)
    (hA01 : (stack.drop 7856).take 512 = poly16ToBytes a01)
    (hA02 : (stack.drop 8368).take 512 = poly16ToBytes a02)
    (hA10 : (stack.drop 8880).take 512 = poly16ToBytes a10)
    (hA11 : (stack.drop 9392).take 512 = poly16ToBytes a11)
    (hA12 : (stack.drop 9904).take 512 = poly16ToBytes a12)
    (hA20 : (stack.drop 10416).take 512 = poly16ToBytes a20)
    (hA21 : (stack.drop 10928).take 512 = poly16ToBytes a21)
    (hA22 : (stack.drop 11440).take 512 = poly16ToBytes a22)
    (hR0 : (stack.drop 19296).take 512 = poly16ToBytes r0)
    (hR1 : (stack.drop 19808).take 512 = poly16ToBytes r1)
    (hR2 : (stack.drop 20320).take 512 = poly16ToBytes r2)
    (hE10 : (stack.drop 20832).take 512 = poly16ToBytes e10)
    (hE11 : (stack.drop 21344).take 512 = poly16ToBytes e11)
    (hE12 : (stack.drop 21856).take 512 = poly16ToBytes e12)
    (ha00_b : PolyBounded16 4095 a00) (ha01_b : PolyBounded16 4095 a01) (ha02_b : PolyBounded16 4095 a02)
    (ha10_b : PolyBounded16 4095 a10) (ha11_b : PolyBounded16 4095 a11) (ha12_b : PolyBounded16 4095 a12)
    (ha20_b : PolyBounded16 4095 a20) (ha21_b : PolyBounded16 4095 a21) (ha22_b : PolyBounded16 4095 a22)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1) (hr2_b : PolyBounded16 4095 r2)
    (he10_b : PolyBounded16 2 e10) (he11_b : PolyBounded16 2 e11) (he12_b : PolyBounded16 2 e12)
    (ha00_r : PolyRepresents a00 fa00) (ha01_r : PolyRepresents a01 fa01) (ha02_r : PolyRepresents a02 fa02)
    (ha10_r : PolyRepresents a10 fa10) (ha11_r : PolyRepresents a11 fa11) (ha12_r : PolyRepresents a12 fa12)
    (ha20_r : PolyRepresents a20 fa20) (ha21_r : PolyRepresents a21 fa21) (ha22_r : PolyRepresents a22 fa22)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1) (hr2_r : PolyRepresents r2 fr2)
    (he10_r : PolyRepresents e10 fe10) (he11_r : PolyRepresents e11 fe11) (he12_r : PolyRepresents e12 fe12)
    (hCont :
      let u0 := reencUPoly a00 a01 a02 r0 r1 r2 e10
      let u1 := reencUPoly a10 a11 a12 r0 r1 r2 e11
      let u2 := reencUPoly a20 a21 a22 r0 r1 r2 e12
      let fu0 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa00, fa01, fa02] #[fr0, fr1, fr2])) fe10
      let fu1 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa10, fa11, fa12] #[fr0, fr1, fr2])) fe11
      let fu2 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa20, fa21, fa22] #[fr0, fr1, fr2])) fe12
      ∀ stack' : List (BitVec 8),
        stack'.length = 25792 →
        (stack'.drop 1424).take 480 = e2Bytes.take 480 →
        (stack'.drop 1920).take 16 = (e2Bytes.drop 480).take 16 →
        (stack'.drop 1952).take 16 = (e2Bytes.drop 496).take 16 →
        (stack'.drop 12000).take 1536 = poly16ToBytes u0 ++ poly16ToBytes u1 ++ poly16ToBytes u2 →
        (stack'.drop 18160).take 960 =
          compressAndEncode 10 fu0 ++ compressAndEncode 10 fu1 ++ compressAndEncode 10 fu2 →
        (∀ idx < 25792, ¬ reencUWritten idx → stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
            317 [.int .w64 x29Val] regs) :
    ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 decaps768Plan post tailPost
        273 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  have hSpec0 := reencUPoly_spec ha00_b ha01_b ha02_b hr0_b hr1_b hr2_b
    ha00_r ha01_r ha02_r hr0_r hr1_r hr2_r he10_b he10_r
  have hSpec1 := reencUPoly_spec ha10_b ha11_b ha12_b hr0_b hr1_b hr2_b
    ha10_r ha11_r ha12_r hr0_r hr1_r hr2_r he11_b he11_r
  have hSpec2 := reencUPoly_spec ha20_b ha21_b ha22_b hr0_b hr1_b hr2_b
    ha20_r ha21_r ha22_r hr0_r hr1_r hr2_r he12_b he12_r
  have hSer0 : ser10PolyBytes (reencUPoly a00 a01 a02 r0 r1 r2 e10) =
      compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa00, fa01, fa02] #[fr0, fr1, fr2])) fe10) :=
    ser10PolyBytes_eq_compressAndEncode (by omega) hSpec0.1 hSpec0.2.1
  have hSer1 : ser10PolyBytes (reencUPoly a10 a11 a12 r0 r1 r2 e11) =
      compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa10, fa11, fa12] #[fr0, fr1, fr2])) fe11) :=
    ser10PolyBytes_eq_compressAndEncode (by omega) hSpec1.1 hSpec1.2.1
  have hSer2 : ser10PolyBytes (reencUPoly a20 a21 a22 r0 r1 r2 e12) =
      compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa20, fa21, fa22] #[fr0, fr1, fr2])) fe12) :=
    ser10PolyBytes_eq_compressAndEncode (by omega) hSpec2.1 hSpec2.2.1
  -- 1. b273..b274 -> b275 (move e2 + memset u' buffer)
  refine decaps768_b273_to_b275 (F := ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F)
    hAb hSym11 hCalls.memset_ok hStackLen hE2Len hE2 h160 ?_
  intro s1 hL1 hE2_a hE2_b hE2_c hUZero hP1
  -- 2. b275..b311 -> b312 (3 rows of dot product + InvNTT + scale + add e1 + Barrett)
  refine decaps768_b275_to_b312 hAb hL1
    ((slice_eq_of_pointwise fun k hk => hP1 (144 + k) (by omega) (by omega)).trans h144)
    ((slice_eq_of_pointwise fun k hk => hP1 (160 + k) (by omega) (by omega)).trans h160)
    ha00_b.1 ha01_b.1 ha02_b.1 ha10_b.1 ha11_b.1 ha12_b.1 ha20_b.1 ha21_b.1 ha22_b.1
    hr0_b.1 hr1_b.1 hr2_b.1 he10_b.1 he11_b.1 he12_b.1
    ((slice_eq_of_pointwise fun k hk => hP1 (7344 + k) (by omega) (by omega)).trans hA00)
    ((slice_eq_of_pointwise fun k hk => hP1 (7856 + k) (by omega) (by omega)).trans hA01)
    ((slice_eq_of_pointwise fun k hk => hP1 (8368 + k) (by omega) (by omega)).trans hA02)
    ((slice_eq_of_pointwise fun k hk => hP1 (8880 + k) (by omega) (by omega)).trans hA10)
    ((slice_eq_of_pointwise fun k hk => hP1 (9392 + k) (by omega) (by omega)).trans hA11)
    ((slice_eq_of_pointwise fun k hk => hP1 (9904 + k) (by omega) (by omega)).trans hA12)
    ((slice_eq_of_pointwise fun k hk => hP1 (10416 + k) (by omega) (by omega)).trans hA20)
    ((slice_eq_of_pointwise fun k hk => hP1 (10928 + k) (by omega) (by omega)).trans hA21)
    ((slice_eq_of_pointwise fun k hk => hP1 (11440 + k) (by omega) (by omega)).trans hA22)
    ((slice_eq_of_pointwise fun k hk => hP1 (19296 + k) (by omega) (by omega)).trans hR0)
    ((slice_eq_of_pointwise fun k hk => hP1 (19808 + k) (by omega) (by omega)).trans hR1)
    ((slice_eq_of_pointwise fun k hk => hP1 (20320 + k) (by omega) (by omega)).trans hR2)
    ((slice_eq_of_pointwise fun k hk => hP1 (20832 + k) (by omega) (by omega)).trans hE10)
    ((slice_eq_of_pointwise fun k hk => hP1 (21344 + k) (by omega) (by omega)).trans hE11)
    ((slice_eq_of_pointwise fun k hk => hP1 (21856 + k) (by omega) (by omega)).trans hE12)
    hUZero ?_
  intro u0 u1 u2 s2 hL2 hU0 hU1 hU2 hP2
  -- 3. b312..b316 -> b317 (copy u'[0..2] + Compress10/Serialize10 ct1')
  refine decaps768_b312_to_b317 (F := ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) hAb hL2
    (reencUPoly_size _ _ _ _ _ _ _) (reencUPoly_size _ _ _ _ _ _ _) (reencUPoly_size _ _ _ _ _ _ _)
    hCalls.memcpy_ok hU0 hU1 hU2 ?_
  intro s3 hL3 hUOut hCtOut hP3
  rw [hSer0, hSer1, hSer2] at hCtOut
  refine hCont s3 hL3
    ((slice_eq_of_pointwise fun k hk => (hP3 (1424 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (hP2 (1424 + k) (by omega) (by omega) (by omega) (by omega))).trans hE2_a)
    ((slice_eq_of_pointwise fun k hk => (hP3 (1920 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (hP2 (1920 + k) (by omega) (by omega) (by omega) (by omega))).trans hE2_b)
    ((slice_eq_of_pointwise fun k hk => (hP3 (1952 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (hP2 (1952 + k) (by omega) (by omega) (by omega) (by omega))).trans hE2_c)
    hUOut hCtOut ?_
  intro idx hIdx hNotW
  simp only [reencUWritten] at hNotW
  exact (hP3 idx hIdx (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    ((hP2 idx hIdx (by omega) (by omega) (by omega)).trans (hP1 idx hIdx (by omega)))

end

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencU
