/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertDefs
import ProofLib.X86.Lowering.CertLemmas
import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Logic.Core
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Sep.Tactics

/-!
# AVX / AVX2 / YMM Step Combinators & Vector Lemmas (`ProofLib.X86.Lowering.CertAvxBase`)

- **Layer / Role**: Untrusted x86-64 lowering soundness base module (`prooflib-x86`, `Role::Proof`).
- **Purpose**: Provides pure 128/256-bit vector and memory bridge lemmas plus `cpuRes`-guarded
  `ReachesWith` step-lifting combinators (`reachesWith_lift_{pure_det,load1_at,load2,store128,store256}`)
  shared by normal and relocated SSE/SSSE3/VEX/AVX2 certificate lowering proofs.
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open _root_.X86 (Reg64 XmmReg OpSize X86Regs VexWidth VexMoveKind SseBitOp SsePackedIntOp
  SsePackedIntExtOp SseShiftOp VexBlendImmOp VexBroadcastOp VexPermOp)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Pure Bitvector & YMM Register Helpers -/

public theorem cpuState_readYmm_eq (s : X86.State) (r : XmmReg) :
    s.readYmm r = (X86Regs.ofState s).readYmmHi r ++ (X86Regs.ofState s).readXmm r := rfl

public theorem bv256_extract_lo_concat (hi lo : BitVec 128) :
    (hi ++ lo).extractLsb' 0 128 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true,
    Bool.true_and, Nat.zero_add, ↓reduceIte]

public theorem bv256_extract_hi_concat (hi lo : BitVec 128) :
    (hi ++ lo).extractLsb' 128 128 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true,
    Bool.true_and, show ¬(128 + i < 128) by omega, ↓reduceIte, show 128 + i - 128 = i by omega]

public theorem bv256_extract_lo_zext (lo : BitVec 128) :
    (lo.zeroExtend 256).extractLsb' 0 128 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    hi', decide_true, Bool.true_and, Nat.zero_add, show i < 256 by omega]

private theorem bv_getLsbD_ge {n : Nat} (v : BitVec n) (i : Nat) (h : n ≤ i) :
    v.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) h))

public theorem bv256_extract_hi_zext (lo : BitVec 128) :
    (lo.zeroExtend 256).extractLsb' 128 128 = 0#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi', decide_true, Bool.true_and, show 128 + i < 256 by omega]
  exact bv_getLsbD_ge lo (128 + i) (by omega)

public theorem bv256_zext_eq_concat (lo : BitVec 128) :
    lo.zeroExtend 256 = 0#128 ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi', decide_true, Bool.true_and]
  by_cases h128 : i < 128
  · simp [h128]
  · simp only [h128, ↓reduceIte, BitVec.getLsbD_zero]
    exact bv_getLsbD_ge lo i (by omega)

public theorem bv384_extract_zext128 (v : BitVec 128) :
    (v.zeroExtend 384).extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 384 by omega]

public theorem bv64_trunc_zext_eq {n : Nat} (hn : n ≤ 64) (v : BitVec n) :
    (v.zeroExtend 64).truncate n = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]

public theorem bv128_extract64_trunc {n : Nat} (hn : n ≤ 64) (v : BitVec 128) :
    (v.extractLsb' 0 64).truncate n = v.extractLsb' 0 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, hi, show i < 64 by omega]

public theorem bv256_xor_self_eq_zero (v : BitVec 256) : v ^^^ v = 0#256 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

public theorem bv256_bitop_concat (op : SseBitOp) (aHi aLo bHi bLo : BitVec 128) :
    ((match op with
      | .xorps | .xorpd | .pxor    => (aHi ++ aLo) ^^^ (bHi ++ bLo)
      | .orps  | .orpd  | .por     => (aHi ++ aLo) ||| (bHi ++ bLo)
      | .andps | .andpd | .pand    => (aHi ++ aLo) &&& (bHi ++ bLo)
      | .andnps | .andnpd | .pandn => (~~~(aHi ++ aLo)) &&& (bHi ++ bLo)) : BitVec 256) =
    evalSseBitV4 op aHi bHi ++ evalSseBitV4 op aLo bLo := by
  cases op <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [evalSseBitV4, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    by_cases h128 : i < 128
    · simp [h128]
    · have hSub : i - 128 < 128 := by omega
      simp [h128, hSub])

private theorem packLanes_congr (w : Nat) (f g : Nat → BitVec w) :
    ∀ (n : Nat) (acc : BitVec 128),
      (∀ i, i < n → f i = g i) →
      X86.packLanes w f n acc = X86.packLanes w g n acc
  | 0, _, _ => rfl
  | n + 1, acc, h => by
      simp only [X86.packLanes, h n (Nat.lt_succ_self n)]
      exact packLanes_congr w f g n _ fun i hi => h i (Nat.lt_succ_of_lt hi)

public theorem vpblendd_imm_lo_eq (a b : BitVec 128) (imm : BitVec 8) :
    X86.computeBlendImm128 .blendps a b imm =
    X86.computeBlendImm128 .blendps a b (((imm &&& 0x0F#8).zeroExtend 64).truncate 8) := by
  rw [bv64_trunc_zext_eq (by omega)]
  unfold X86.computeBlendImm128
  refine packLanes_congr 32 _ _ 4 0#128 fun i hi => ?_
  have hM : (0x0F#8 : BitVec 8).getLsbD i = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  simp [BitVec.getLsbD_and, hM]

public theorem vpblendd_imm_hi_eq (a b : BitVec 128) (imm : BitVec 8) :
    X86.computeBlendImm128 .blendps a b (imm >>> 4) =
    X86.computeBlendImm128 .blendps a b ((((imm >>> 4) &&& 0x0F#8).zeroExtend 64).truncate 8) := by
  rw [bv64_trunc_zext_eq (by omega)]
  unfold X86.computeBlendImm128
  refine packLanes_congr 32 _ _ 4 0#128 fun i hi => ?_
  have hM : (0x0F#8 : BitVec 8).getLsbD i = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  simp [BitVec.getLsbD_and, hM]

private theorem packLanes256_congr (w : Nat) (f g : Nat → BitVec w) :
    ∀ (n : Nat) (acc : BitVec 256),
      (∀ i, i < n → f i = g i) →
      X86.packLanes256 w f n acc = X86.packLanes256 w g n acc
  | 0, _, _ => rfl
  | n + 1, acc, h => by
      simp only [X86.packLanes256, h n (Nat.lt_succ_self n)]
      exact packLanes256_congr w f g n _ fun i hi => h i (Nat.lt_succ_of_lt hi)

private theorem packLanes_getLsbD (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) :
    ∀ (n : Nat) (acc : BitVec 128) (i : Nat), i < 128 →
      (X86.packLanes w f n acc).getLsbD i =
        (acc.getLsbD i || (decide (i < n * w) && (f (i / w)).getLsbD (i % w)))
  | 0, acc, i, _ => by simp [X86.packLanes]
  | n + 1, acc, i, hi => by
      simp only [X86.packLanes]
      rw [packLanes_getLsbD w hw f n _ i hi]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hlt : i < n * w
      · have hlt2 : i < (n + 1) * w := by rw [Nat.succ_mul]; omega
        simp [hlt, hlt2]
      · by_cases hlt2 : i < (n + 1) * w
        · have hSub : i - n * w < w := by rw [Nat.succ_mul] at hlt2; omega
          have hEq : i = (i - n * w) + n * w := by omega
          have hDiv : i / w = n :=
            (congrArg (· / w) hEq).trans (by rw [Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hSub, Nat.zero_add])
          have hMod : i % w = i - n * w :=
            (congrArg (· % w) hEq).trans (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSub])
          simp [hlt, hlt2, hDiv, hMod, show i - n * w < 128 by omega]
        · have hNotSub : ¬(i - n * w < w) := by rw [Nat.succ_mul] at hlt2; omega
          have hF : (f n).getLsbD (i - n * w) = false := bv_getLsbD_ge _ _ (by omega)
          simp [hlt, hlt2, hF]

private theorem packLanes256_getLsbD (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) :
    ∀ (n : Nat) (acc : BitVec 256) (i : Nat), i < 256 →
      (X86.packLanes256 w f n acc).getLsbD i =
        (acc.getLsbD i || (decide (i < n * w) && (f (i / w)).getLsbD (i % w)))
  | 0, acc, i, _ => by simp [X86.packLanes256]
  | n + 1, acc, i, hi => by
      simp only [X86.packLanes256]
      rw [packLanes256_getLsbD w hw f n _ i hi]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hlt : i < n * w
      · have hlt2 : i < (n + 1) * w := by rw [Nat.succ_mul]; omega
        simp [hlt, hlt2]
      · by_cases hlt2 : i < (n + 1) * w
        · have hSub : i - n * w < w := by rw [Nat.succ_mul] at hlt2; omega
          have hEq : i = (i - n * w) + n * w := by omega
          have hDiv : i / w = n :=
            (congrArg (· / w) hEq).trans (by rw [Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hSub, Nat.zero_add])
          have hMod : i % w = i - n * w :=
            (congrArg (· % w) hEq).trans (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSub])
          simp [hlt, hlt2, hDiv, hMod, show i - n * w < 256 by omega]
        · have hNotSub : ¬(i - n * w < w) := by rw [Nat.succ_mul] at hlt2; omega
          have hF : (f n).getLsbD (i - n * w) = false := bv_getLsbD_ge _ _ (by omega)
          simp [hlt, hlt2, hF]

public theorem packLanes256_const_lo (w n : Nat) (hw : 0 < w) (hn : n * w = 128) (v : BitVec w) :
    (X86.packLanes256 w (fun _ => v) n 0#256).extractLsb' 0 128 =
      X86.packLanes w (fun _ => v) n 0#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [packLanes256_getLsbD w hw _ n 0#256 i (by omega), packLanes_getLsbD w hw _ n 0#128 i hi]
  simp [hn, hi]

public theorem packLanes256_const_double (w n : Nat) (hw : 0 < w) (hn : n * w = 128) (v : BitVec w) :
    X86.packLanes256 w (fun _ => v) (2 * n) 0#256 =
      X86.packLanes w (fun _ => v) n 0#128 ++ X86.packLanes w (fun _ => v) n 0#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [packLanes256_getLsbD w hw _ (2 * n) 0#256 i hi, BitVec.getLsbD_append]
  have h256 : 2 * n * w = 256 := by rw [Nat.mul_assoc, hn]
  simp only [BitVec.getLsbD_zero, Bool.false_or, h256, hi, decide_true, Bool.true_and]
  by_cases h128 : i < 128
  · simp only [h128, ↓reduceIte]
    rw [packLanes_getLsbD w hw _ n 0#128 i h128]
    simp [hn, h128]
  · simp only [h128, ↓reduceIte]
    have hSub : i - 128 < 128 := by omega
    rw [packLanes_getLsbD w hw _ n 0#128 (i - 128) hSub]
    have hMod : (i - 128) % w = i % w := by
      have hEq : i = (i - 128) + n * w := by omega
      exact (Nat.add_mul_mod_self_right (i - 128) n w).symm.trans (congrArg (· % w) hEq.symm)
    simp [hn, hSub, hMod]

public theorem vptest_w128_and_eq (aLo bLo : BitVec 128) :
    (((0#128 ++ aLo) &&& (0#128 ++ bLo)) == 0#256) =
      (((aLo.zeroExtend 256 &&& bLo.zeroExtend 256).extractLsb' 0 128) == 0#128) := by
  rw [bv256_zext_eq_concat aLo, bv256_zext_eq_concat bLo]
  have hL : ((0#128 ++ aLo) &&& (0#128 ++ bLo)) = 0#128 ++ (aLo &&& bLo) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
    by_cases h128 : i < 128 <;> simp [h128]
  rw [hL, bv256_extract_lo_concat]
  cases h : (aLo &&& bLo == 0#128)
  · have hne : aLo &&& bLo ≠ 0#128 := by simpa [beq_iff_eq] using h
    apply beq_false_of_ne; intro heq; apply hne
    have := congrArg (fun v : BitVec 256 => v.extractLsb' 0 128) heq
    simpa [bv256_extract_lo_concat] using this
  · have heq : aLo &&& bLo = 0#128 := by simpa [beq_iff_eq] using h
    rw [heq]; rfl

public theorem vptest_w128_andn_eq (aLo bLo : BitVec 128) :
    (((~~~(0#128 ++ aLo)) &&& (0#128 ++ bLo)) == 0#256) =
      ((((~~~aLo.zeroExtend 256) &&& bLo.zeroExtend 256).extractLsb' 0 128) == 0#128) := by
  rw [bv256_zext_eq_concat aLo, bv256_zext_eq_concat bLo]
  have hL : ((~~~(0#128 ++ aLo)) &&& (0#128 ++ bLo)) = 0#128 ++ ((~~~aLo) &&& bLo) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    by_cases h128 : i < 128 <;> simp [h128]
  rw [hL, bv256_extract_lo_concat]
  cases h : ((~~~aLo) &&& bLo == 0#128)
  · have hne : (~~~aLo) &&& bLo ≠ 0#128 := by simpa [beq_iff_eq] using h
    apply beq_false_of_ne; intro heq; apply hne
    have := congrArg (fun v : BitVec 256 => v.extractLsb' 0 128) heq
    simpa [bv256_extract_lo_concat] using this
  · have heq : (~~~aLo) &&& bLo = 0#128 := by simpa [beq_iff_eq] using h
    rw [heq]; rfl

/-! ## 2. `X86Regs` & `x86EnvAgrees` Helpers for VEX / YMM Updates -/

private theorem xmmFile_get_set_eq (xf : X86.XmmRegFile) (r : XmmReg) (v : BitVec 128) :
    (xf.set r v).get r = v := by
  cases r <;> rfl

private theorem xmmFile_get_set_ne (xf : X86.XmmRegFile) {r r' : XmmReg}
    (hne : r' ≠ r) (v : BitVec 128) :
    (xf.set r v).get r' = xf.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl

private theorem vecHi_getHi16_setHi16_eq (vh : X86.VecHiFile) (r : XmmReg) (v : BitVec 384) :
    (vh.setHi16 r v).getHi16 r = v := by
  cases r <;> rfl

private theorem vecHi_getHi16_setHi16_ne (vh : X86.VecHiFile) {r r' : XmmReg}
    (hne : r' ≠ r) (v : BitVec 384) :
    (vh.setHi16 r v).getHi16 r' = vh.getHi16 r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl

private theorem vecHi_zeroUpper0_15_getHi16 (vh : X86.VecHiFile) (r : XmmReg) :
    vh.zeroUpper0_15.getHi16 r = 0#384 := by
  cases r <;> rfl

public theorem avx_envAgrees_xmm {m : SymLocs} {env xs : List Val} {rb : X86Regs}
    {dst : XmmReg} {n : Nat} {vDst : VarId} {val : BitVec 128}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hDst : envGet (xs ++ env) vDst = .v128 val) :
    x86EnvAgrees ((m.shift n).set (.xmm dst) vDst).toMap (xs ++ env) (rb.writeXmm dst val) := by
  change x86EnvAgrees (((m.shift n).killAll []).setMany [(.xmm dst, vDst)]).toMap _ _
  refine cert_envAgrees_killAll_setMany (ks := []) hag hlen ?_ ?_
  · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    rw [hDst]; simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq]
  · intro l hNotU _
    cases l with
    | gpr _ | ymmHi _ => rfl
    | flag f => cases f <;> rfl
    | xmm x =>
        have hne : x ≠ dst := fun he => by subst he; simp at hNotU
        simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_ne _ hne]

public theorem cert_envAgrees_vexWrite {m : SymLocs} {env xs : List Val} {rb : X86Regs}
    {dst : XmmReg} {n : Nat} {loIdx hiIdx : VarId} {loVal hiVal : BitVec 128}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hLo : envGet (xs ++ env) loIdx = .v128 loVal)
    (hHi : envGet (xs ++ env) hiIdx = .v128 hiVal) :
    x86EnvAgrees (((m.shift n).set (.xmm dst) loIdx).set (.ymmHi dst) hiIdx).toMap
      (xs ++ env) (rb.writeYmm dst (hiVal ++ loVal)) := by
  change x86EnvAgrees (((m.shift n).killAll []).setMany [(.xmm dst, loIdx), (.ymmHi dst, hiIdx)]).toMap _ _
  refine cert_envAgrees_killAll_setMany (ks := []) hag hlen ?_ ?_
  · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hLo]
      simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeYmm, xmmFile_get_set_eq, bv256_extract_lo_concat]
    · rw [hHi]
      simp [x86LocEnv, X86Regs.readYmmHi, X86Regs.writeYmm, vecHi_getHi16_setHi16_eq,
        bv256_extract_hi_concat, bv384_extract_zext128]
  · intro l hNotU _
    cases l with
    | gpr _ => rfl
    | flag f => cases f <;> rfl
    | xmm x =>
        have hne : x ≠ dst := fun he => by subst he; simp at hNotU
        simp only [x86LocEnv, X86Regs.readXmm, X86Regs.writeYmm]
        rw [xmmFile_get_set_ne _ hne]
    | ymmHi x =>
        have hne : x ≠ dst := fun he => by subst he; simp at hNotU
        simp only [x86LocEnv, X86Regs.readYmmHi, X86Regs.writeYmm]
        rw [vecHi_getHi16_setHi16_ne _ hne]

public theorem writeVexXmm_eq_writeYmm_zero (rb : X86Regs) (dst : XmmReg) (v : BitVec 128) :
    rb.writeVexXmm dst v = rb.writeYmm dst (0#128 ++ v) := by
  apply X86Regs.ext <;> simp [X86Regs.writeVexXmm, X86Regs.writeYmm,
    bv256_extract_lo_concat, bv256_extract_hi_concat]

public theorem cert_envAgrees_vzeroupper {m : SymLocs} {env : List Val} {rb : X86Regs}
    (hag : x86EnvAgrees m.toMap env rb) :
    x86EnvAgrees ((m.shift 1).setMany (allYmmHiLocs.map (·, 0))).toMap
      (.v128 0#128 :: env) rb.zeroUpperAll := by
  change x86EnvAgrees (((m.shift 1).killAll []).setMany (allYmmHiLocs.map (·, 0))).toMap
    ([.v128 0#128] ++ env) rb.zeroUpperAll
  refine cert_envAgrees_killAll_setMany (ks := []) hag rfl ?_ ?_
  · intro l v hm
    simp only [List.mem_map, Prod.mk.injEq] at hm
    rcases hm with ⟨l', hl', rfl, rfl⟩
    simp only [allYmmHiLocs, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [x86LocEnv, X86Regs.readYmmHi, X86Regs.zeroUpperAll, vecHi_zeroUpper0_15_getHi16]
  · intro l hNotU _
    cases l with
    | gpr _ | xmm _ => rfl
    | flag f => cases f <;> rfl
    | ymmHi x =>
        exfalso; apply hNotU
        cases x <;> simp [allYmmHiLocs]

public theorem cert_envAgrees_vptest {m : SymLocs} {env xs : List Val} {rb : X86Regs}
    {n : Nat} {zfV cfV : Bool}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hZf : envGet (xs ++ env) 2 = .bool zfV)
    (hCf : envGet (xs ++ env) 1 = .bool cfV)
    (hF : envGet (xs ++ env) 0 = .bool false) :
    x86EnvAgrees ((m.shift n).setMany
      [(.flag .zf, 2), (.flag .cf, 1), (.flag .pf, 0),
       (.flag .af, 0), (.flag .sf, 0), (.flag .of, 0)]).toMap (xs ++ env)
      (rb.setRFlags { cf := cfV, pf := false, af := false, zf := zfV,
                      sf := false, of := false, df := rb.rflags.df }) := by
  change x86EnvAgrees (((m.shift n).killAll []).setMany _).toMap _ _
  refine cert_envAgrees_killAll_setMany (ks := []) hag hlen ?_ ?_
  · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hZf]; rfl
    · rw [hCf]; rfl
    all_goals (rw [hF]; rfl)
  · intro l hNotU _
    cases l with
    | gpr _ | xmm _ | ymmHi _ => rfl
    | flag f => cases f with
      | df => rfl
      | zf | cf | pf | af | sf | of => simp at hNotU

/-! ## 3. 256-Bit Memory Read / Write Bridge Lemmas -/

private theorem allPerm_split {V : Type} (m : AsmCore.Mem V) (p : Option AsmCore.Perm → Bool)
    (n1 n2 : Nat) : ∀ (addr : BitVec 64),
    m.allPerm p addr n1 = true → m.allPerm p (addr + BitVec.ofNat 64 n1) n2 = true →
    m.allPerm p addr (n1 + n2) = true := by
  induction n1 with
  | zero => intro addr _ h2; simpa using h2
  | succ k ih =>
      intro addr h1 h2
      simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, Nat.succ_add] at h1 ⊢
      refine ⟨h1.1, ih (addr + 1#64) h1.2 ?_⟩
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + k = k + 1 by omega]

private theorem allMetaReadable_split {V : Type} [AsmCore.VmMeta V] (m : AsmCore.Mem V)
    (n1 n2 : Nat) : ∀ (addr : BitVec 64),
    m.allMetaReadable addr n1 = true → m.allMetaReadable (addr + BitVec.ofNat 64 n1) n2 = true →
    m.allMetaReadable addr (n1 + n2) = true := by
  induction n1 with
  | zero => intro addr _ h2; simpa using h2
  | succ k ih =>
      intro addr h1 h2
      simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true, Nat.succ_add] at h1 ⊢
      refine ⟨h1.1, ih (addr + 1#64) h1.2 ?_⟩
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + k = k + 1 by omega]

private theorem canRead_add_split32 (m : X86.Memory) (addr : BitVec 64)
    (h1 : m.canRead addr 16 = true) (h2 : m.canRead (addr + 16#64) 16 = true) :
    m.canRead addr 32 = true := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨allPerm_split m _ 16 16 addr h1.1 h2.1, allMetaReadable_split m 16 16 addr h1.2 h2.2⟩

private theorem writeMem256_props (m : X86.Memory) (addr : BitVec 64) (lo hi : BitVec 128) :
    let m' := (m.write128 addr lo).write128 (addr + 16#64) hi
    let bs1 := AsmCore.leBytes128 lo
    let bs2 := AsmCore.leBytes128 hi
    (∀ a, m'.perm a = m.perm a) ∧
    (∀ a, m'.isAnon a = m.isAnon a) ∧
    (∀ (i : Nat) (hi32 : i < 32),
      m'.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m'.read8 (addr + BitVec.ofNat 64 i) = (bs1 ++ bs2)[i]'(by simp [bs1, bs2, AsmCore.leBytes128]; omega)) ∧
    (∀ a, ¬ (a - addr).toNat < 32 → m'.cells a = m.cells a) := by
  dsimp only
  rw [X86.mem_write128_eq_writeBytes, X86.mem_write128_eq_writeBytes]
  have hL1 : (AsmCore.leBytes128 lo).length = 16 := rfl
  have hL2 : (AsmCore.leBytes128 hi).length = 16 := rfl
  refine ⟨fun a => by rw [X86.mem_writeBytes_perm, X86.mem_writeBytes_perm],
          fun a => by rw [X86.mem_writeBytes_anon, X86.mem_writeBytes_anon],
          fun i hi32 => ?_, fun a hout => ?_⟩
  · by_cases h16 : i < 16
    · have hout2 : ¬ ((addr + BitVec.ofNat 64 i) - (addr + 16#64)).toNat < (AsmCore.leBytes128 hi).length := by
        rw [hL2]
        have hSub : ((addr + BitVec.ofNat 64 i) - (addr + 16#64)).toNat = 2 ^ 64 - 16 + i := by bv_omega
        omega
      have hC := X86.mem_writeBytes_cells_out (m.writeBytes addr (AsmCore.leBytes128 lo))
        (addr + 16#64) (AsmCore.leBytes128 hi) (by rw [hL2]; omega) hout2
      have hIn1 := X86.mem_writeBytes_in m addr (AsmCore.leBytes128 lo) (by rw [hL1]; omega) i (by omega)
      rw [List.getElem_append_left (by omega)]
      exact ⟨by simp only [AsmCore.Mem.isLazyFree, hC]; exact hIn1.1,
             by simp only [AsmCore.Mem.read8, hC]; exact hIn1.2⟩
    · have hAddrEq : addr + BitVec.ofNat 64 i = (addr + 16#64) + BitVec.ofNat 64 (i - 16) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]
      rw [hAddrEq]
      have hIn2 := X86.mem_writeBytes_in (m.writeBytes addr (AsmCore.leBytes128 lo))
        (addr + 16#64) (AsmCore.leBytes128 hi) (by rw [hL2]; omega) (i - 16) (by omega)
      rw [List.getElem_append_right (by omega)]
      simpa [hL1] using hIn2
  · have hout2 : ¬ (a - (addr + 16#64)).toNat < (AsmCore.leBytes128 hi).length := by
      rw [hL2]; intro hLt
      apply hout
      have hEq : (a - addr).toNat = (a - (addr + 16#64)).toNat + 16 := by bv_omega
      omega
    have hout1 : ¬ (a - addr).toNat < (AsmCore.leBytes128 lo).length := by rw [hL1]; omega
    rw [X86.mem_writeBytes_cells_out _ _ _ (by rw [hL2]; omega) hout2,
        X86.mem_writeBytes_cells_out _ _ _ (by rw [hL1]; omega) hout1]

/-! ## 4. Generic `ReachesWith` Combinators for `cpuRes cpu` Steps -/

/-- State guard matching `cpuRes cpu`. -/
@[expose] public def cpuGuard : Option X86.CpuProfile → X86.State → Prop
  | none,   _ => True
  | some c, s => True ∧ s.cpu = c

private theorem reaches_with_cpuRes {cfg : X86.RunCfg} {pc : BitVec 64}
    {cpu : Option X86.CpuProfile} {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : X86.ReachesWith cfg pc (cpuGuard cpu) P post) :
    X86.Reaches cfg pc (cpuRes cpu ∗ P) post := by
  cases cpu with
  | none =>
      refine X86.Reaches.mono_pre (P' := P)
        (by dsimp only [cpuRes]; rw [X86.emp_sepConj]; exact X86.Entails.rfl) ?_
      exact X86.Reaches.of_reachesWith h
  | some c =>
      refine X86.Reaches.of_reachesWith ?_
      refine X86.ReachesWith.observe_cpu ?_
      exact X86.ReachesWith.mono_pre (X86.sepConj_elim_right _ _) h

private theorem reachesWith_uninitBupd_left {cfg : X86.RunCfg} {pc : BitVec 64}
    {G : X86.State → Prop} {Q : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : X86.ReachesWith cfg pc G Q post) :
    X86.ReachesWith cfg pc G (uninitBupd x86IpmLogic Q) post := by
  let K : X86.SepProp := ∀ₛ pc', post pc' -∗ X86.ExecAt cfg pc'
  let Φ : X86.SepProp := K -∗ X86.ExecAtWith cfg pc G
  change uninitBupd x86IpmLogic Q ⊢ Φ
  refine uninitBupd_elim x86IpmLogic (Φ := Φ) h ?_ ?_
  · exact X86.ReachesWith.bupd_left (X86.Entails.refl (|==> Φ)) (X86.Entails.refl Φ)
  · intro addr len P' hP'
    exact X86.ReachesWith.materialize_uninit addr len fun bs hLen => hP' bs hLen

private theorem reachesWith_uninitBupd_elim {cfg : X86.RunCfg} {pc : BitVec 64}
    {G : X86.State → Prop} {P R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : X86.ReachesWith cfg pc G (P ∗ R) post) :
    X86.ReachesWith cfg pc G (P ∗ uninitBupd x86IpmLogic R) post :=
  X86.ReachesWith.mono_pre (uninitBupd_frame_l x86IpmLogic P R) (reachesWith_uninitBupd_left h)

public theorem avx_read128_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 16)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read128 addr = AsmCore.word128OfBytesLE memBs 0 := by
  have hLo := cert_read64_of_memBs (m := m) (addr := addr) (memBs := memBs.take 8)
    (by simp [hlen])
    (fun i hi => by
      have hi' : i < memBs.length := by simp [hlen] at hi; omega
      simpa [List.getElem_take] using hread i hi')
  have hHi := cert_read64_of_memBs (m := m) (addr := addr + 8#64) (memBs := memBs.drop 8)
    (by simp [hlen])
    (fun i hi => by
      have hi' : 8 + i < memBs.length := by simp [hlen] at hi; omega
      have hA : addr + 8#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (8 + i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hA, hread (8 + i) hi', List.getElem_drop])
  simp only [AsmCore.Mem.read128, AsmCore.word128OfBytesLE, hLo, hHi]
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hlen; subst hlen; rfl) | (simp at hlen)

private theorem pack_step_post {ctx : X86L1Ctx x86V4Arch} {cpu : Option X86.CpuProfile}
    {pc pc' nextPc : BitVec 64} {bs : List (BitVec 8)}
    {locMap' : X86LocMap} {rb' : X86Regs} {env' : List Val} {k : List Val → X86.SepProp}
    (hag' : x86EnvAgrees locMap' env' rb') :
    (X86.codeAt pc bs ∗ cpuRes cpu) ∗
      (⌜pc' = nextPc⌝ ∗ (X86.regsOwn rb' ∗ x86V4Arch.ditInv ctx.lm) ∗ k env') ⊢
    (X86.codeAt pc bs ∗ cpuRes cpu) ∗
      (∃ₛ rb'' : X86Regs, ∃ₛ env'' : List Val,
        ⌜pc' = nextPc⌝ ∗ x86EnvMatch x86V4Arch ctx.lm locMap' env'' rb'' ∗ k env'') := by
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hag' X86.Entails.rfl))) ?_
  change ⌜pc' = nextPc⌝ ∗ x86EnvMatch x86V4Arch ctx.lm locMap' env' rb' ∗ k env' ⊢ _
  refine X86.Entails.trans (X86.sepExists_intro (fun env'' => ⌜pc' = nextPc⌝ ∗
      x86EnvMatch x86V4Arch ctx.lm locMap' env'' rb' ∗ k env'') env') ?_
  exact X86.sepExists_intro (fun rb'' => ∃ₛ env'', ⌜pc' = nextPc⌝ ∗
      x86EnvMatch x86V4Arch ctx.lm locMap' env'' rb'' ∗ k env'') rb'

public theorem reachesWith_lift_pure_det {ctx : X86L1Ctx x86V4Arch}
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : X86.Instr} {locMap locMap' : X86LocMap} {ops : List Op}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hBody : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ rb' env',
        (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k ⊢ k env') ∧
        x86EnvAgrees locMap' env' rb' ∧
        (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
          cpuGuard cpu s →
          let res := X86.execInstPure inst bs.length s
          res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
          X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
          res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
          res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none))
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap' ops := by
  intro rb env k hG
  refine X86.Reaches.mono_pre (P' := (X86.codeAt pc bs ∗ cpuRes cpu) ∗
      (⌜x86EnvAgrees locMap env rb⌝ ∗ (X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k)))
    (by simp only [x86EnvMatch]; sep_perm) ?_
  refine X86.Reaches.mono_pre (P' := ⌜x86EnvAgrees locMap env rb⌝ ∗
      ((X86.codeAt pc bs ∗ cpuRes cpu) ∗ (X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k)))
    (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hag => ?_
  obtain ⟨rb', env', hWp, hag', hEval⟩ := hBody rb env k hG hag
  refine X86.Reaches.mono_pre (P' := cpuRes cpu ∗ ((X86.codeAt pc bs ∗ X86.regsOwn rb) ∗
      (X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm ∗ k env')))
    (X86.Entails.trans (Q := (X86.codeAt pc bs ∗ X86.codeAt pc bs) ∗ (cpuRes cpu ∗ cpuRes cpu) ∗
        X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k)
      (X86.Entails.trans (by sep_perm : _ ⊢
          X86.codeAt pc bs ∗ cpuRes cpu ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k)
        (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _))
          (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _)) X86.Entails.rfl)))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWp)))) (by sep_perm))) ?_
  refine reaches_with_cpuRes ?_
  refine X86.ReachesWith.mono_post ?_
    (X86.ReachesWith.frame (X86.ReachesWith.step_pure_det hext hpos hle15 hdec hEval hdet hnoHi32 hnoLdmxcsr)
      (R := X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm ∗ k env'))
  intro pc'
  refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.codeAt pc bs ∗ cpuRes cpu) ∗
      (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ (X86.regsOwn rb' ∗ x86V4Arch.ditInv ctx.lm) ∗ k env'))
    (pack_step_post hag')

/-- Helper: peel one `Op.load mw vAddr` inside `ReachesWith`, observing the bytes in `G` via
    `observe_ptsTo` (or `materialize_uninit` + `observe_ptsTo` for the uninitialized arm) and
    restoring the loaded `ptsTo` back into the continuation wand before stepping. -/
private theorem reachesWith_peel_load {cfg : X86.RunCfg} {pc addr : BitVec 64}
    {mw : MemW} {G : X86.State → Prop} {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    {ctx : X86L1Ctx x86V4Arch} {vAddr : VarId} {env : List Val} {rest : List Op}
    {k : List Val → X86.SepProp}
    (hAddr : envGet env vAddr = .int .w64 addr)
    (hStep : ∀ memBs : List (BitVec 8), memBs.length = mw.bytes →
      X86.ReachesWith cfg pc
        (fun s => G s ∧ s.mem.canRead addr memBs.length = true ∧
          ∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi)
        (P ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (Val.decodeLE mw memBs :: env) k)
        post) :
    X86.ReachesWith cfg pc G
      (P ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load mw vAddr :: rest) env k)
      post := by
  have hLoad : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load mw vAddr :: rest) env k ⊢
      uninitBupd x86IpmLogic
        ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ ∗
            X86.ptsTo addr dq memBs ∗
            (X86.ptsTo addr dq memBs -∗
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (Val.decodeLE mw memBs :: env) k)) ∨ₛ
         (X86.ptsToUninit addr mw.bytes ∗
            ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ -∗
              X86.ptsTo addr .full memBs -∗
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (Val.decodeLE mw memBs :: env) k)) := by
    have h0 := cert_wpOps_load_x86 ctx mw vAddr rest env k
    simp only [hAddr, Val.as64] at h0
    exact X86.Entails.trans h0 (X86.sepConj_elim_right _ _)
  refine X86.ReachesWith.mono_pre (X86.sepConj_mono_right _ hLoad) ?_
  refine reachesWith_uninitBupd_elim ?_
  refine X86.ReachesWith.mono_pre (X86.Entails.of_eq (X86.sepOr_sepConj_right _ _ _)) ?_
  refine X86.ReachesWith.or_left ?_ ?_
  · refine X86.ReachesWith.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_right _ _)) ?_
    refine X86.ReachesWith.exists_left fun dq => ?_
    refine X86.ReachesWith.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_right _ _)) ?_
    refine X86.ReachesWith.exists_left fun memBs => ?_
    refine X86.ReachesWith.mono_pre (P' := ⌜memBs.length = mw.bytes⌝ ∗
        (P ∗ X86.ptsTo addr dq memBs ∗
          (X86.ptsTo addr dq memBs -∗
            wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (Val.decodeLE mw memBs :: env) k)))
      (by sep_perm) ?_
    refine X86.ReachesWith.pure_left fun hlen => ?_
    refine X86.ReachesWith.mono_pre (P' := X86.ptsTo addr dq memBs ∗
        (P ∗ (X86.ptsTo addr dq memBs -∗
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (Val.decodeLE mw memBs :: env) k)))
      (by sep_perm) ?_
    refine X86.ReachesWith.observe_ptsTo ?_
    refine X86.ReachesWith.mono_pre ?_ (hStep memBs hlen)
    refine X86.Entails.trans (by sep_perm : _ ⊢ P ∗ (X86.ptsTo addr dq memBs ∗ (X86.ptsTo addr dq memBs -∗ _)))
      (X86.sepConj_mono_right _ (X86.sepImp_mp_symm _ _))
  · refine X86.ReachesWith.mono_pre (by sep_perm : _ ⊢ X86.ptsToUninit addr mw.bytes ∗ (P ∗ _)) ?_
    refine X86.ReachesWith.materialize_uninit addr mw.bytes fun memBs hlen => ?_
    refine X86.ReachesWith.observe_ptsTo ?_
    refine X86.ReachesWith.mono_pre ?_ (hStep memBs hlen)
    let Qk : X86.SepProp :=
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (Val.decodeLE mw memBs :: env) k
    have hElim : X86.ptsTo addr .full memBs ∗
        (∀ₛ bs : List (BitVec 8), ⌜bs.length = mw.bytes⌝ -∗ X86.ptsTo addr .full bs -∗
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (Val.decodeLE mw bs :: env) k) ⊢ Qk := by
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepForall_elim _ memBs)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _
          (X86.Entails.trans (X86.pure_sepConj_intro_left hlen X86.Entails.rfl) (X86.sepImp_mp_symm _ _))) ?_
      exact X86.sepImp_mp_symm _ _
    refine X86.Entails.trans (by sep_perm : _ ⊢ P ∗ (X86.ptsTo addr .full memBs ∗ _))
      (X86.sepConj_mono_right _ hElim)

/-- Lift a single-load instruction where `.load mw vAddr` sits at arbitrary `vAddr` (`0` or `4`). -/
public theorem reachesWith_lift_load1_at {ctx : X86L1Ctx x86V4Arch}
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : X86.Instr} {mw : MemW} {vAddr : VarId} {locMap locMap' : X86LocMap}
    {preOps postOps : List Op} {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hBody : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ (eff : BitVec 64) (xsPre : List Val) (Ppre : Prop),
        (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (preOps ++ .load mw vAddr :: postOps) env k ⊢
          ⌜Ppre⌝ ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load mw vAddr :: postOps) (xsPre ++ env) k) ∧
        (Ppre → envGet (xsPre ++ env) vAddr = .int .w64 eff) ∧
        ∀ (_hP : Ppre) (memBs : List (BitVec 8)), memBs.length = mw.bytes →
          ∃ rb' env',
            (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit postOps (Val.decodeLE mw memBs :: (xsPre ++ env)) k ⊢ k env') ∧
            x86EnvAgrees locMap' env' rb' ∧
            (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
              cpuGuard cpu s → s.mem.canRead eff mw.bytes = true →
              (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (eff + BitVec.ofNat 64 i) = memBs[i]'hi) →
              let res := X86.execInstPure inst bs.length s
              res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
              X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
              res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
              res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none))
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap' (preOps ++ .load mw vAddr :: postOps) := by
  intro rb env k hG
  refine X86.Reaches.mono_pre (P' := ⌜x86EnvAgrees locMap env rb⌝ ∗
      (cpuRes cpu ∗ ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm) ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (preOps ++ .load mw vAddr :: postOps) env k)))
    (by
      simp only [x86EnvMatch]
      refine X86.Entails.trans (by sep_perm : _ ⊢
          X86.codeAt pc bs ∗ cpuRes cpu ∗ ⌜x86EnvAgrees locMap env rb⌝ ∗
          X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _))
          (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _)) X86.Entails.rfl)) (by sep_perm)) ?_
  refine X86.Reaches.pure_left fun hag => ?_
  obtain ⟨eff, xsPre, Ppre, hPreWp, hAddr, hRest⟩ := hBody rb env k hG hag
  refine reaches_with_cpuRes ?_
  refine X86.ReachesWith.mono_pre (X86.sepConj_mono_right _ hPreWp) ?_
  refine X86.ReachesWith.mono_pre (P' := ⌜Ppre⌝ ∗
      ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm) ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load mw vAddr :: postOps) (xsPre ++ env) k))
    (by sep_perm) ?_
  refine X86.ReachesWith.pure_left fun hP => ?_
  refine reachesWith_peel_load (hAddr hP) fun memBs hlen => ?_
  obtain ⟨rb', env', hPostWp, hag', hEval⟩ := hRest hP memBs hlen
  refine X86.ReachesWith.mono_pre (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb) ∗
      (X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm ∗ k env'))
    (X86.Entails.trans (X86.sepConj_mono_right _ hPostWp) (by sep_perm)) ?_
  refine X86.ReachesWith.mono_post ?_
    (X86.ReachesWith.frame
      (X86.ReachesWith.step_pure_det hext hpos hle15 hdec
        (fun s hrun hrip hrb ⟨hGc, hCr, hRd⟩ => hEval s hrun hrip hrb hGc (by rwa [hlen] at hCr) hRd) hdet hnoHi32 hnoLdmxcsr)
      (R := X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm ∗ k env'))
  intro pc'
  refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.codeAt pc bs ∗ cpuRes cpu) ∗
      (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ (X86.regsOwn rb' ∗ x86V4Arch.ditInv ctx.lm) ∗ k env'))
    (pack_step_post hag')

/-- Lift a 256-bit two-half load instruction (`preOps ++ [.load .w128 vAddr, .pure (.const .w64 0x10#64) [],
    .pure (.bin .add .w64) [vAddr2, 0], .load .w128 0] ++ postOps`) with `cpuRes cpu`. -/
public theorem reachesWith_lift_load2 {ctx : X86L1Ctx x86V4Arch}
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : X86.Instr} {vAddr1 vAddr2 : VarId} {locMap locMap' : X86LocMap}
    {preOps postOps : List Op} {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hBody : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ (eff : BitVec 64) (xsPre : List Val) (Ppre : Prop),
        (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          (preOps ++ .load .w128 vAddr1 :: .pure (.const .w64 0x10#64) [] ::
            .pure (.bin .add .w64) [vAddr2, 0] :: .load .w128 0 :: postOps) env k ⊢
          ⌜Ppre⌝ ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            (.load .w128 vAddr1 :: .pure (.const .w64 0x10#64) [] ::
              .pure (.bin .add .w64) [vAddr2, 0] :: .load .w128 0 :: postOps) (xsPre ++ env) k) ∧
        (Ppre → envGet (xsPre ++ env) vAddr1 = .int .w64 eff ∧
          ∀ v1 : Val, envGet (.int .w64 0x10#64 :: v1 :: (xsPre ++ env)) vAddr2 = .int .w64 eff) ∧
        ∀ (_hP : Ppre) (bs1 bs2 : List (BitVec 8)), bs1.length = 16 → bs2.length = 16 →
          let lo := AsmCore.word128OfBytesLE bs1 0
          let hi := AsmCore.word128OfBytesLE bs2 0
          let envAfter2 := .v128 hi :: .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .v128 lo :: (xsPre ++ env)
          ∃ rb' env',
            (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit postOps envAfter2 k ⊢ k env') ∧
            x86EnvAgrees locMap' env' rb' ∧
            (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
              cpuGuard cpu s → s.mem.canRead eff 32 = true →
              s.mem.read128 eff = lo → s.mem.read128 (eff + 16#64) = hi →
              let res := X86.execInstPure inst bs.length s
              res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
              X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
              res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
              res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none))
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap'
      (preOps ++ .load .w128 vAddr1 :: .pure (.const .w64 0x10#64) [] ::
        .pure (.bin .add .w64) [vAddr2, 0] :: .load .w128 0 :: postOps) := by
  intro rb env k hG
  let allOps := preOps ++ .load .w128 vAddr1 :: .pure (.const .w64 0x10#64) [] ::
      .pure (.bin .add .w64) [vAddr2, 0] :: .load .w128 0 :: postOps
  refine X86.Reaches.mono_pre (P' := ⌜x86EnvAgrees locMap env rb⌝ ∗
      (cpuRes cpu ∗ ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm) ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit allOps env k)))
    (by
      simp only [x86EnvMatch]
      refine X86.Entails.trans (by sep_perm : _ ⊢
          X86.codeAt pc bs ∗ cpuRes cpu ∗ ⌜x86EnvAgrees locMap env rb⌝ ∗
          X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit allOps env k) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _))
          (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _)) X86.Entails.rfl)) (by sep_perm)) ?_
  refine X86.Reaches.pure_left fun hag => ?_
  obtain ⟨eff, xsPre, Ppre, hPreWp, hAddrs, hRest⟩ := hBody rb env k hG hag
  refine reaches_with_cpuRes ?_
  refine X86.ReachesWith.mono_pre (X86.sepConj_mono_right _ hPreWp) ?_
  refine X86.ReachesWith.mono_pre (P' := ⌜Ppre⌝ ∗
      ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm) ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          (.load .w128 vAddr1 :: .pure (.const .w64 0x10#64) [] ::
            .pure (.bin .add .w64) [vAddr2, 0] :: .load .w128 0 :: postOps) (xsPre ++ env) k))
    (by sep_perm) ?_
  refine X86.ReachesWith.pure_left fun hP => ?_
  obtain ⟨hAddr1, hAddr2⟩ := hAddrs hP
  refine reachesWith_peel_load hAddr1 fun bs1 hlen1 => ?_
  have hMidPure : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.pure (.const .w64 0x10#64) [] :: .pure (.bin .add .w64) [vAddr2, 0] :: .load .w128 0 :: postOps)
      (Val.decodeLE .w128 bs1 :: (xsPre ++ env)) k =
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        (.load .w128 0 :: postOps)
        (.int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: Val.decodeLE .w128 bs1 :: (xsPre ++ env)) k := by
    simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
      cert_envGet_cons_zero, hAddr2 (Val.decodeLE .w128 bs1), evalCorePureOp, evalBinOp,
      argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.asInt, ↓reduceDIte]
  refine X86.ReachesWith.mono_pre (X86.sepConj_mono_right _ (X86.Entails.of_eq hMidPure)) ?_
  refine reachesWith_peel_load (addr := eff + 0x10#64) (by rfl) fun bs2 hlen2 => ?_
  obtain ⟨rb', env', hPostWp, hag', hEval⟩ := hRest hP bs1 bs2 hlen1 hlen2
  refine X86.ReachesWith.mono_pre (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb) ∗
      (X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm ∗ k env'))
    (X86.Entails.trans (X86.sepConj_mono_right _ (by simpa [Val.decodeLE] using hPostWp)) (by sep_perm)) ?_
  refine X86.ReachesWith.mono_post ?_
    (X86.ReachesWith.frame
      (X86.ReachesWith.step_pure_det hext hpos hle15 hdec
        (fun s hrun hrip hrb ⟨⟨hGc, hCr1, hRd1⟩, hCr2, hRd2⟩ =>
          hEval s hrun hrip hrb hGc
            (canRead_add_split32 s.mem eff (by rwa [hlen1] at hCr1) (by rwa [hlen2] at hCr2))
            (avx_read128_of_memBs hlen1 hRd1) (avx_read128_of_memBs hlen2 hRd2))
        hdet hnoHi32 hnoLdmxcsr)
      (R := X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm ∗ k env'))
  intro pc'
  refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.codeAt pc bs ∗ cpuRes cpu) ∗
      (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ (X86.regsOwn rb' ∗ x86V4Arch.ditInv ctx.lm) ∗ k env'))
    (pack_step_post hag')

/-- Lift a 128-bit VEX store (`preOps ++ [.store .w128 vAddr vVal]`) with `cpuRes cpu`. -/
public theorem reachesWith_lift_store128 {ctx : X86L1Ctx x86V4Arch}
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : X86.Instr} {vAddr vVal : VarId} {locMap locMap' : X86LocMap}
    {preOps : List Op} {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hBody : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ (eff : BitVec 64) (v128 : BitVec 128) (xsPre : List Val) (Ppre : Prop),
        (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (preOps ++ [.store .w128 vAddr vVal]) env k ⊢
          ⌜Ppre⌝ ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.store .w128 vAddr vVal] (xsPre ++ env) k) ∧
        (Ppre → envGet (xsPre ++ env) vAddr = .int .w64 eff ∧ envGet (xsPre ++ env) vVal = .v128 v128) ∧
        (Ppre → x86EnvAgrees locMap' (xsPre ++ env) rb) ∧
        (Ppre → ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
          cpuGuard cpu s → s.mem.canWrite eff 16 = true →
          let res := X86.execInstPure inst bs.length s
          res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
          X86Regs.ofState res.state = rb ∧
          res.state.mem = s.mem.writeBytes eff (AsmCore.leBytes128 v128) ∧
          res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
          res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none))
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap' (preOps ++ [.store .w128 vAddr vVal]) := by
  intro rb env k hG
  refine X86.Reaches.mono_pre (P' := ⌜x86EnvAgrees locMap env rb⌝ ∗
      (cpuRes cpu ∗ ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm) ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (preOps ++ [.store .w128 vAddr vVal]) env k)))
    (by
      simp only [x86EnvMatch]
      refine X86.Entails.trans (by sep_perm : _ ⊢
          X86.codeAt pc bs ∗ cpuRes cpu ∗ ⌜x86EnvAgrees locMap env rb⌝ ∗
          X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _))
          (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _)) X86.Entails.rfl)) (by sep_perm)) ?_
  refine X86.Reaches.pure_left fun hag => ?_
  obtain ⟨eff, v128, xsPre, Ppre, hPreWp, hGet, hag', hEval⟩ := hBody rb env k hG hag
  refine reaches_with_cpuRes ?_
  refine X86.ReachesWith.mono_pre (X86.sepConj_mono_right _ hPreWp) ?_
  refine X86.ReachesWith.mono_pre (P' := ⌜Ppre⌝ ∗
      ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm) ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.store .w128 vAddr vVal] (xsPre ++ env) k))
    (by sep_perm) ?_
  refine X86.ReachesWith.pure_left fun hP => ?_
  obtain ⟨hAddr, hVal⟩ := hGet hP
  let bsNew := AsmCore.leBytes128 v128
  have hLen16 : bsNew.length = 16 := rfl
  have hStoreBupd : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.store .w128 vAddr vVal] (xsPre ++ env) k ⊢
      |==> (X86.ptsToUninit eff bsNew.length ∗ (X86.ptsTo eff .full bsNew -∗ k (xsPre ++ env))) := by
    rw [cert_wpOps_store_x86]
    simp only [hAddr, hVal, Val.as64, Val.encodeLE, MemW.bytes, cert_wpOps_nil]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans (X86.bupd_mono (X86.sepConj_mono_left _ (wpWritable_entails_ptsToUninit eff 16))) ?_
    exact X86.Entails.trans (X86.bupd_mono (X86.bupd_frame_r _ _)) (X86.Entails.of_eq (X86.bupd_trans _))
  refine X86.ReachesWith.bupd_left (X86.Entails.trans (X86.sepConj_mono_right _ hStoreBupd) (X86.bupd_frame_l _ _)) ?_
  refine X86.ReachesWith.mono_pre (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit eff bsNew.length) ∗
      (X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm ∗ (X86.ptsTo eff .full bsNew -∗ k (xsPre ++ env))))
    (by sep_perm) ?_
  refine X86.ReachesWith.mono_post ?_
    (X86.ReachesWith.frame
      (X86.ReachesWith.step_mem_write_uninit_det hext hpos hle15 hdec (bsNew := bsNew)
        (fun s hrun hrip hrb hGc hCw => by
          obtain ⟨hst, hri, hrb', hmem, hfs, hgs, hos, hug, huf⟩ := hEval hP s hrun hrip hrb hGc hCw
          refine ⟨hst, hri, hrb', fun a => by rw [hmem, X86.mem_writeBytes_perm],
            fun a => by rw [hmem, X86.mem_writeBytes_anon],
            fun i hi => by rw [hmem]; exact X86.mem_writeBytes_in s.mem eff bsNew (by rw [hLen16]; omega) i hi,
            fun a hout => by rw [hmem]; exact X86.mem_writeBytes_cells_out s.mem eff bsNew (by rw [hLen16]; omega) hout,
            hfs, hgs, hos, hug, huf⟩) hdet hnoHi32 hnoLdmxcsr)
      (R := X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm ∗ (X86.ptsTo eff .full bsNew -∗ k (xsPre ++ env))))
  intro pc'
  refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.codeAt pc bs ∗ cpuRes cpu) ∗
      (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ (X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm) ∗
        (X86.ptsTo eff .full bsNew ∗ (X86.ptsTo eff .full bsNew -∗ k (xsPre ++ env))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepImp_mp_symm _ _))))
    (pack_step_post (hag' hP))

/-- Lift a 256-bit VEX store (`preOps ++ [.store .w128 vAddr1 vLo, .pure (.const .w64 0x10#64) [],
    .pure (.bin .add .w64) [vAddr2, 0], .store .w128 0 vHi]`) with `cpuRes cpu`. -/
public theorem reachesWith_lift_store256 {ctx : X86L1Ctx x86V4Arch}
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : X86.Instr} {vAddr1 vLo vAddr2 vHi : VarId} {locMap locMap' : X86LocMap}
    {preOps : List Op} {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hBody : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ (eff : BitVec 64) (lo hi : BitVec 128) (xsPre : List Val) (Ppre : Prop),
        (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          (preOps ++ [.store .w128 vAddr1 vLo, .pure (.const .w64 0x10#64) [],
                      .pure (.bin .add .w64) [vAddr2, 0], .store .w128 0 vHi]) env k ⊢
          ⌜Ppre⌝ ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            [.store .w128 vAddr1 vLo, .pure (.const .w64 0x10#64) [],
             .pure (.bin .add .w64) [vAddr2, 0], .store .w128 0 vHi] (xsPre ++ env) k) ∧
        (Ppre → envGet (xsPre ++ env) vAddr1 = .int .w64 eff ∧
          envGet (xsPre ++ env) vLo = .v128 lo ∧
          envGet (.int .w64 0x10#64 :: (xsPre ++ env)) vAddr2 = .int .w64 eff ∧
          envGet (.int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: (xsPre ++ env)) vHi = .v128 hi) ∧
        (Ppre → x86EnvAgrees locMap' (.int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: (xsPre ++ env)) rb) ∧
        (Ppre → ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
          cpuGuard cpu s → s.mem.canWrite eff 32 = true →
          let res := X86.execInstPure inst bs.length s
          res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
          X86Regs.ofState res.state = rb ∧
          res.state.mem = (s.mem.write128 eff lo).write128 (eff + 16#64) hi ∧
          res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
          res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none))
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap'
      (preOps ++ [.store .w128 vAddr1 vLo, .pure (.const .w64 0x10#64) [],
                  .pure (.bin .add .w64) [vAddr2, 0], .store .w128 0 vHi]) := by
  intro rb env k hG
  let allOps := preOps ++ [.store .w128 vAddr1 vLo, .pure (.const .w64 0x10#64) [],
      .pure (.bin .add .w64) [vAddr2, 0], .store .w128 0 vHi]
  refine X86.Reaches.mono_pre (P' := ⌜x86EnvAgrees locMap env rb⌝ ∗
      (cpuRes cpu ∗ ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm) ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit allOps env k)))
    (by
      simp only [x86EnvMatch]
      refine X86.Entails.trans (by sep_perm : _ ⊢
          X86.codeAt pc bs ∗ cpuRes cpu ∗ ⌜x86EnvAgrees locMap env rb⌝ ∗
          X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit allOps env k) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _))
          (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup _)) X86.Entails.rfl)) (by sep_perm)) ?_
  refine X86.Reaches.pure_left fun hag => ?_
  obtain ⟨eff, lo, hi, xsPre, Ppre, hPreWp, hGet, hag', hEval⟩ := hBody rb env k hG hag
  refine reaches_with_cpuRes ?_
  refine X86.ReachesWith.mono_pre (X86.sepConj_mono_right _ hPreWp) ?_
  refine X86.ReachesWith.mono_pre (P' := ⌜Ppre⌝ ∗
      ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm) ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          [.store .w128 vAddr1 vLo, .pure (.const .w64 0x10#64) [],
           .pure (.bin .add .w64) [vAddr2, 0], .store .w128 0 vHi] (xsPre ++ env) k))
    (by sep_perm) ?_
  refine X86.ReachesWith.pure_left fun hP => ?_
  obtain ⟨hAddr1, hLo, hAddr2, hHi⟩ := hGet hP
  let bs1 := AsmCore.leBytes128 lo
  let bs2 := AsmCore.leBytes128 hi
  let env' := .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: (xsPre ++ env)
  have hPairBupd : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.store .w128 vAddr1 vLo, .pure (.const .w64 0x10#64) [],
       .pure (.bin .add .w64) [vAddr2, 0], .store .w128 0 vHi] (xsPre ++ env) k ⊢
      |==> (X86.ptsToUninit eff 16 ∗
        (X86.ptsTo eff .full bs1 -∗
          |==> (X86.ptsToUninit (eff + 16#64) 16 ∗ (X86.ptsTo (eff + 16#64) .full bs2 -∗ k env')))) := by
    have hTail : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        [.pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [vAddr2, 0], .store .w128 0 vHi]
        (xsPre ++ env) k ⊢
        |==> (X86.ptsToUninit (eff + 16#64) 16 ∗ (X86.ptsTo (eff + 16#64) .full bs2 -∗ k env')) := by
      simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
        cert_envGet_cons_zero, hAddr2, evalCorePureOp, evalBinOp, argAt, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte]
      rw [cert_wpOps_store_x86]
      simp only [cert_envGet_cons_zero, hHi, Val.as64, Val.encodeLE, MemW.bytes, cert_wpOps_nil]
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans (X86.bupd_mono (X86.sepConj_mono_left _ (wpWritable_entails_ptsToUninit (eff + 16#64) 16))) ?_
      exact X86.Entails.trans (X86.bupd_mono (X86.bupd_frame_r _ _)) (X86.Entails.of_eq (X86.bupd_trans _))
    rw [cert_wpOps_store_x86]
    simp only [hAddr1, hLo, Val.as64, Val.encodeLE, MemW.bytes]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans (X86.bupd_mono
        (X86.sepConj_mono (wpWritable_entails_ptsToUninit eff 16)
          (X86.sepImp_mono X86.Entails.rfl hTail))) ?_
    exact X86.Entails.trans (X86.bupd_mono (X86.bupd_frame_r _ _)) (X86.Entails.of_eq (X86.bupd_trans _))
  refine X86.ReachesWith.bupd_left (X86.Entails.trans (X86.sepConj_mono_right _ hPairBupd) (X86.bupd_frame_l _ _)) ?_
  refine X86.ReachesWith.mono_pre (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit eff 16 ∗
        (X86.ptsTo eff .full bs1 -∗
          |==> (X86.ptsToUninit (eff + 16#64) 16 ∗ (X86.ptsTo (eff + 16#64) .full bs2 -∗ k env')))) ∗
      (X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm)) (by sep_perm) ?_
  refine X86.ReachesWith.mono_post ?_
    (X86.ReachesWith.frame
      (X86.ReachesWith.step_mem_write_pair_seq (bs1 := bs1) (bs2 := bs2) (K := k env')
        rfl rfl hext hpos hle15 hdec
        (fun s hrun hrip hrb hGc hCw => by
          obtain ⟨hst, hri, hrb', hmem, hfs, hgs, hos, hug, huf⟩ := hEval hP s hrun hrip hrb hGc hCw
          obtain ⟨hpm, han, hin, hout⟩ := writeMem256_props s.mem eff lo hi
          exact ⟨hst, hri, hrb', fun a => by rw [hmem]; exact hpm a,
            fun a => by rw [hmem]; exact han a,
            fun i hi32 => by rw [hmem]; exact hin i hi32,
            fun a ho => by rw [hmem]; exact hout a ho,
            hfs, hgs, hos, hug, huf⟩) hdet hnoHi32 hnoLdmxcsr)
      (R := X86.codeAt pc bs ∗ cpuRes cpu ∗ x86V4Arch.ditInv ctx.lm))
  intro pc'
  refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.codeAt pc bs ∗ cpuRes cpu) ∗
      (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ (X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm) ∗ k env'))
    (pack_step_post (hag' hP))

end ProofLib.X86.Lowering
