/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.MemsetDelta
import VerifiedLibraries.Musl.Proofs.Ct.Step

/-!
# Position-Independent Small-Buffer Constant-Time Proof for Musl `memset` (`n ≤ 96`)

Strict-`FEAT_DIT` constant-time proof over `ctCodeCtx base memsetSmallWords` (32 words = 128 B)
for arbitrary 4-byte-aligned `base : BitVec 64`, arbitrary fill byte `rb.x1`, arbitrary alignment
of `dstPtr`, and `0 ≤ n ≤ 96`, together with the 1-step lift `memsetSmall_fullCtx_reachesEff_ct`
to the full 65-word `ctCodeCtx base memsetWords` context.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep AtomSep.Effects

private theorem base_add_4_0 (base : BitVec 64) : base + BitVec.ofNat 64 (4 * 0) = base := by
  simp

private theorem bv_neg_add_sub64 (a c : BitVec 64) : a + (-c) = a - c := by
  rw [BitVec.sub_eq_add_neg]

private theorem bv_add_two_const (a b c : BitVec 64) : (a + b) + c = a + (b + c) :=
  BitVec.add_assoc a b c

private theorem bv_sub_add_const (a b c : BitVec 64) : (a - b) + c = a - (b - c) := by
  bv_solve

private theorem bv_add_sub_assoc (a b c : BitVec 64) : (a + b) - c = a + (b - c) := by
  bv_solve

private theorem bv_end_sub (dstPtr : BitVec 64) (n k : Nat) (hk : k ≤ n) (hn : n < 2 ^ 64) :
    (dstPtr + BitVec.ofNat 64 n) - BitVec.ofNat 64 k = dstPtr + BitVec.ofNat 64 (n - k) := by
  have hsub : BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le
      (by simp [BitVec.le_def, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega)]
    simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64)]
  rw [← hsub, bv_add_sub_assoc]

private theorem ofNat64_getElem_eq_getLsbD32 (n k : Nat) (hk : k < 32) {b : Bool}
    (hb : (BitVec.ofNat 32 n).getLsbD k = b) :
    (BitVec.ofNat 64 n)[k]'(Nat.lt_trans hk (by decide)) = b := by
  rw [← hb, BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat,
    BitVec.getElem_eq_testBit_toNat]
  change (n % 2 ^ 64).testBit k = (n % 2 ^ 32).testBit k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  simp [hk, Nat.lt_trans hk (by decide : 32 < 64)]

private theorem getLsbD32_true_le (n k : Nat) (hk : k < 32) (hn : n < 2 ^ 32)
    (hb : (BitVec.ofNat 32 n).getLsbD k = true) : 2 ^ k ≤ n := by
  rw [BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.testBit_eq_decide_div_mod_eq] at hb
  simp only [decide_eq_true_eq] at hb
  have hpos : 0 < n / 2 ^ k := Nat.pos_of_ne_zero fun h => by rw [h] at hb; cases hb
  have h1 := Nat.div_mul_le_self n (2 ^ k)
  calc 2 ^ k = 1 * 2 ^ k := (Nat.one_mul _).symm
    _ ≤ (n / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ hpos
    _ ≤ n := h1

private theorem frame_any {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc base dstPtr : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    {rb rb' : MachineRegs} {ct0 ct1 : List Effect}
    (h : ReachesEffAt onExit pc
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      nextPc
      (ctCodeCtx base ws ∗ ctTraceOwn ct1 ∗ regsOwn rb')) :
    ReachesEffAt onExit pc
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      nextPc
      (ctCodeCtx base ws ∗ ctTraceOwn ct1 ∗ regsOwn rb' ∗ ptsToAny dstPtr n) :=
  (h.frame (ptsToAny dstPtr n)).conseq (by sep_perm) (by sep_perm)

private theorem post_pack {base dstPtr : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    {rb rb' : MachineRegs} {ct : List Effect}
    (hm : GprMaskEq 0xfff80000#32 rb rb')
    (hv : VregMaskEq calleeSavedVregMask rb rb')
    (hx0 : rb'.x0 = dstPtr) :
    (ctCodeCtx base ws ∗ ctTraceOwn ct ∗ regsOwn rb' ∗ ptsToAny dstPtr n) ⊢
      (ctCodeCtx base ws ∗ ctTraceOwn ct ∗
        (∃ₛ r, ⌜GprMaskEq 0xfff80000#32 rb r ∧ VregMaskEq calleeSavedVregMask rb r ∧
          r.x0 = dstPtr⌝ ∗ regsOwn r) ∗ ptsToAny dstPtr n) :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left ⟨hm, hv, hx0⟩ Entails.rfl)
      (sepExists_intro (Φ := fun r => ⌜GprMaskEq 0xfff80000#32 rb r ∧
        VregMaskEq calleeSavedVregMask rb r ∧ r.x0 = dstPtr⌝ ∗ regsOwn r) rb'))))

private theorem memsetSmall_16_96_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {v0Val : BitVec 128} {rb5 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 96) (hge16 : n ≥ 16)
    (hx0 : rb5.x0 = dstPtr) (hx2 : rb5.x2 = BitVec.ofNat 64 n)
    (hx4 : rb5.x4 = dstPtr + BitVec.ofNat 64 n) (hv0 : rb5.readVReg128 0#5 = v0Val) :
    let ct5 := (((ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch false]) ++
      [Effect.pc (base + 16#64)]) ++ [Effect.pc (base + 20#64), Effect.branch true]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 21))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct5 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
      rb5.x30
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb5 rb' ∧ VregMaskEq calleeSavedVregMask rb5 rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  intro ct5
  have hlen : 4 * memsetSmallWords.length ≤ 2 ^ 64 := by decide
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hgt96 : ¬n > 96 := by omega
  let endPtr := dstPtr + BitVec.ofNat 64 n
  have hrb5_id : GprMaskEq 0xfff80000#32 rb5 rb5 := gprMaskEq_refl _ _
  have hrb5_vid : VregMaskEq calleeSavedVregMask rb5 rb5 := vregMaskEq_refl _ _
  -- idx 21: str q0, [x0]
  have hs21 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 21))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct5 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
      (base + BitVec.ofNat 64 (4 * 22))
      (ctCodeCtx base memsetSmallWords ∗
        ctTraceOwn (ct5 ++ [Effect.pc (base + 0x54#64), Effect.memWrite dstPtr 16]) ∗
        regsOwn rb5 ∗ ptsToAny dstPtr n) := by
    refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 21)
      (bufBase := dstPtr) (off := 0) (totalLen := n)
      (inst := .strSimd .Q128 0#5 (.Offset .x0 0#64))
      (ea := dstPtr) (newBs := encodeSimdSizedPure .Q128 v0Val) (rb' := rb5)
      (effs := [Effect.memWrite dstPtr 16])
      hbase hlen (by decide) (by decide) rfl
      (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0]
          simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0])
      (by simp) (by simp [encodeSimdSizedPure]; omega) hn64
      (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0])
  let ct21 := ct5 ++ [Effect.pc (base + 0x54#64), Effect.memWrite dstPtr 16]
  cases hb6 : (BitVec.ofNat 32 n).getLsbD 6 with
  | true =>
    have hge64 : 64 ≤ n := getLsbD32_true_le n 6 (by decide) (by omega) hb6
    have hs22 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 22))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct21 ∗ regsOwn rb5)
        (base + BitVec.ofNat 64 (4 * 28))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct21 ++ [Effect.pc (base + 0x58#64), Effect.branch true]) ∗ regsOwn rb5) := by
      refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 22) (taken := true)
        (inst := .tbz .W32 true .x2 6 0x18#64) hbase hlen (by decide) (by decide)
        (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx2,
              ofNat64_getElem_eq_getLsbD32 n 6 (by decide) hb6, BitVec.add_assoc])
        (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, hx2,
              ofNat64_getElem_eq_getLsbD32 n 6 (by decide) hb6])
    let ct22 := ct21 ++ [Effect.pc (base + 0x58#64), Effect.branch true]
    have hs28 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 28))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct22 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 29))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct22 ++ [Effect.pc (base + 0x70#64), Effect.memWrite (dstPtr + 0x10#64) 16]) ∗
          regsOwn rb5 ∗ ptsToAny dstPtr n) := by
      refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 28)
        (bufBase := dstPtr) (off := 16) (totalLen := n)
        (inst := .strSimd .Q128 0#5 (.Offset .x0 0x10#64))
        (ea := dstPtr + 0x10#64) (newBs := encodeSimdSizedPure .Q128 v0Val) (rb' := rb5)
        (effs := [Effect.memWrite (dstPtr + 0x10#64) 16])
        hbase hlen (by decide) (by decide) rfl
        (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0]
            simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0])
        rfl (by simp [encodeSimdSizedPure]; omega) hn64
        (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0])
    let ct28 := ct22 ++ [Effect.pc (base + 0x70#64), Effect.memWrite (dstPtr + 0x10#64) 16]
    have h30 : (dstPtr + 0x20#64) + 0x10#64 = dstPtr + 0x30#64 := bv_add_two_const dstPtr 0x20#64 0x10#64
    have hs29 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 29))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct28 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 30))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct28 ++ [Effect.pc (base + 0x74#64),
            Effect.memWrite (dstPtr + 0x20#64) 16, Effect.memWrite (dstPtr + 0x30#64) 16]) ∗
          regsOwn rb5 ∗ ptsToAny dstPtr n) := by
      refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 29)
        (bufBase := dstPtr) (off := 32) (totalLen := n)
        (inst := .stpSimd .Q128 0#5 0#5 (.Offset .x0 0x20#64))
        (ea := dstPtr + 0x20#64) (newBs := encodeSimdSizedPure .Q128 v0Val ++ encodeSimdSizedPure .Q128 v0Val)
        (rb' := rb5) (effs := [Effect.memWrite (dstPtr + 0x20#64) 16, Effect.memWrite (dstPtr + 0x30#64) 16])
        hbase hlen (by decide) (by decide) rfl
        (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0]
            simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0])
        rfl (by simp [encodeSimdSizedPure]; omega) hn64
        (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0, h30])
    let ct29 := ct28 ++ [Effect.pc (base + 0x74#64),
      Effect.memWrite (dstPtr + 0x20#64) 16, Effect.memWrite (dstPtr + 0x30#64) 16]
    have he32 := bv_end_sub dstPtr n 32 (by omega) (by omega)
    have hneg20 : endPtr + 0xffffffffffffffe0#64 = endPtr - 0x20#64 := bv_neg_add_sub64 endPtr 0x20#64
    have hneg10 : (endPtr - 0x20#64) + 0x10#64 = endPtr - 0x10#64 := bv_sub_add_const endPtr 0x20#64 0x10#64
    have hs30 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 30))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct29 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 31))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct29 ++ [Effect.pc (base + 0x78#64),
            Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16]) ∗
          regsOwn rb5 ∗ ptsToAny dstPtr n) := by
      refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 30)
        (bufBase := dstPtr) (off := n - 32) (totalLen := n)
        (inst := .stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffe0#64))
        (ea := endPtr - 0x20#64) (newBs := encodeSimdSizedPure .Q128 v0Val ++ encodeSimdSizedPure .Q128 v0Val)
        (rb' := rb5) (effs := [Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16])
        hbase hlen (by decide) (by decide) rfl
        (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0]
            simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4, endPtr, hneg20])
        he32 (by simp [encodeSimdSizedPure]; omega) hn64
        (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
              hx4, endPtr, hneg20, hneg10])
    have hs31 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 31))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct29 ++ [Effect.pc (base + 0x78#64),
            Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16]) ∗
          regsOwn rb5)
        rb5.x30
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗ regsOwn rb5) := by
      have hr := step_ret_x30_ct_w (onExit := onExit) (ws := memsetSmallWords) (idx := 31)
        (rb := rb5) (ct0 := ct29 ++ [Effect.pc (base + 0x78#64),
          Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16])
        hbase hlen (by decide) (by decide) rfl
      have htrEq :
          ((ct29 ++ [Effect.pc (base + 0x78#64),
            Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16]) ++
            [Effect.pc (base + BitVec.ofNat 64 (4 * 31))]) =
          ct0 ++ memsetZeroCtDelta base dstPtr n := by
        dsimp only [ct29, ct28, ct22, ct21, ct5, pcRange, memsetZeroCtDelta, memsetCtDelta, endPtr]
        simp only [hgt96, hge16, hb6, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
          base_add_4_0]
      rwa [htrEq] at hr
    have hstep := hs21.bind ((frame_any hs22).bind (hs28.bind (hs29.bind (hs30.bind (frame_any hs31)))))
    exact hstep.conseq Entails.rfl (post_pack hrb5_id hrb5_vid hx0)
  | false =>
    have hs22 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 22))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct21 ∗ regsOwn rb5)
        (base + BitVec.ofNat 64 (4 * 23))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct21 ++ [Effect.pc (base + 0x58#64), Effect.branch false]) ∗ regsOwn rb5) := by
      refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 22) (taken := false)
        (inst := .tbz .W32 true .x2 6 0x18#64) hbase hlen (by decide) (by decide)
        (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx2,
              ofNat64_getElem_eq_getLsbD32 n 6 (by decide) hb6, BitVec.add_assoc])
        (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, hx2,
              ofNat64_getElem_eq_getLsbD32 n 6 (by decide) hb6])
    let ct22 := ct21 ++ [Effect.pc (base + 0x58#64), Effect.branch false]
    have he16 := bv_end_sub dstPtr n 16 hge16 (by omega)
    have hneg10 : endPtr + 0xfffffffffffffff0#64 = endPtr - 0x10#64 := bv_neg_add_sub64 endPtr 0x10#64
    have hs23 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 23))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct22 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 24))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct22 ++ [Effect.pc (base + 0x5c#64), Effect.memWrite (endPtr - 0x10#64) 16]) ∗
          regsOwn rb5 ∗ ptsToAny dstPtr n) := by
      refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 23)
        (bufBase := dstPtr) (off := n - 16) (totalLen := n)
        (inst := .strSimd .Q128 0#5 (.UnscaledOffset .x4 0xfffffffffffffff0#64))
        (ea := endPtr - 0x10#64) (newBs := encodeSimdSizedPure .Q128 v0Val) (rb' := rb5)
        (effs := [Effect.memWrite (endPtr - 0x10#64) 16])
        hbase hlen (by decide) (by decide) rfl
        (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0]
            simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4, endPtr, hneg10])
        he16 (by simp [encodeSimdSizedPure]; omega) hn64
        (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
              hx4, endPtr, hneg10])
    let ct23 := ct22 ++ [Effect.pc (base + 0x5c#64), Effect.memWrite (endPtr - 0x10#64) 16]
    cases hb5 : (BitVec.ofNat 32 n).getLsbD 5 with
    | true =>
      have hge32 : 32 ≤ n := getLsbD32_true_le n 5 (by decide) (by omega) hb5
      have hs24 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 24))
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct23 ∗ regsOwn rb5)
          (base + BitVec.ofNat 64 (4 * 25))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct23 ++ [Effect.pc (base + 0x60#64), Effect.branch false]) ∗ regsOwn rb5) := by
        refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 24) (taken := false)
          (inst := .tbz .W32 false .x2 5 0xc#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx2,
                ofNat64_getElem_eq_getLsbD32 n 5 (by decide) hb5, BitVec.add_assoc])
          (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, hx2,
                ofNat64_getElem_eq_getLsbD32 n 5 (by decide) hb5])
      let ct24 := ct23 ++ [Effect.pc (base + 0x60#64), Effect.branch false]
      have hs25 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 25))
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct24 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
          (base + BitVec.ofNat 64 (4 * 26))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct24 ++ [Effect.pc (base + 0x64#64), Effect.memWrite (dstPtr + 0x10#64) 16]) ∗
            regsOwn rb5 ∗ ptsToAny dstPtr n) := by
        refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 25)
          (bufBase := dstPtr) (off := 16) (totalLen := n)
          (inst := .strSimd .Q128 0#5 (.Offset .x0 0x10#64))
          (ea := dstPtr + 0x10#64) (newBs := encodeSimdSizedPure .Q128 v0Val) (rb' := rb5)
          (effs := [Effect.memWrite (dstPtr + 0x10#64) 16])
          hbase hlen (by decide) (by decide) rfl
          (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0]
              simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0])
          rfl (by simp [encodeSimdSizedPure]; omega) hn64
          (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0])
      let ct25 := ct24 ++ [Effect.pc (base + 0x64#64), Effect.memWrite (dstPtr + 0x10#64) 16]
      have he32 := bv_end_sub dstPtr n 32 hge32 (by omega)
      have hneg20 : endPtr + 0xffffffffffffffe0#64 = endPtr - 0x20#64 := bv_neg_add_sub64 endPtr 0x20#64
      have hs26 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 26))
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct25 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
          (base + BitVec.ofNat 64 (4 * 27))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct25 ++ [Effect.pc (base + 0x68#64), Effect.memWrite (endPtr - 0x20#64) 16]) ∗
            regsOwn rb5 ∗ ptsToAny dstPtr n) := by
        refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 26)
          (bufBase := dstPtr) (off := n - 32) (totalLen := n)
          (inst := .strSimd .Q128 0#5 (.UnscaledOffset .x4 0xffffffffffffffe0#64))
          (ea := endPtr - 0x20#64) (newBs := encodeSimdSizedPure .Q128 v0Val) (rb' := rb5)
          (effs := [Effect.memWrite (endPtr - 0x20#64) 16])
          hbase hlen (by decide) (by decide) rfl
          (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0]
              simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4, endPtr, hneg20])
          he32 (by simp [encodeSimdSizedPure]; omega) hn64
          (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
                hx4, endPtr, hneg20])
      have hs27 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 27))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct25 ++ [Effect.pc (base + 0x68#64), Effect.memWrite (endPtr - 0x20#64) 16]) ∗
            regsOwn rb5)
          rb5.x30
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
            regsOwn rb5) := by
        have hr := step_ret_x30_ct_w (onExit := onExit) (ws := memsetSmallWords) (idx := 27)
          (rb := rb5) (ct0 := ct25 ++ [Effect.pc (base + 0x68#64), Effect.memWrite (endPtr - 0x20#64) 16])
          hbase hlen (by decide) (by decide) rfl
        have htrEq :
            ((ct25 ++ [Effect.pc (base + 0x68#64), Effect.memWrite (endPtr - 0x20#64) 16]) ++
              [Effect.pc (base + BitVec.ofNat 64 (4 * 27))]) =
            ct0 ++ memsetZeroCtDelta base dstPtr n := by
          dsimp only [ct25, ct24, ct23, ct22, ct21, ct5, pcRange, memsetZeroCtDelta, memsetCtDelta, endPtr]
          simp only [hgt96, hge16, hb6, hb5, Bool.false_eq_true, ↓reduceIte,
            List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
        rwa [htrEq] at hr
      have hstep := hs21.bind ((frame_any hs22).bind (hs23.bind ((frame_any hs24).bind
        (hs25.bind (hs26.bind (frame_any hs27))))))
      exact hstep.conseq Entails.rfl (post_pack hrb5_id hrb5_vid hx0)
    | false =>
      have hs24 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 24))
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct23 ∗ regsOwn rb5)
          (base + BitVec.ofNat 64 (4 * 27))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct23 ++ [Effect.pc (base + 0x60#64), Effect.branch true]) ∗ regsOwn rb5) := by
        refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 24) (taken := true)
          (inst := .tbz .W32 false .x2 5 0xc#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx2,
                ofNat64_getElem_eq_getLsbD32 n 5 (by decide) hb5, BitVec.add_assoc])
          (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, hx2,
                ofNat64_getElem_eq_getLsbD32 n 5 (by decide) hb5])
      have hs27 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 27))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct23 ++ [Effect.pc (base + 0x60#64), Effect.branch true]) ∗ regsOwn rb5)
          rb5.x30
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
            regsOwn rb5) := by
        have hr := step_ret_x30_ct_w (onExit := onExit) (ws := memsetSmallWords) (idx := 27)
          (rb := rb5) (ct0 := ct23 ++ [Effect.pc (base + 0x60#64), Effect.branch true])
          hbase hlen (by decide) (by decide) rfl
        have htrEq :
            ((ct23 ++ [Effect.pc (base + 0x60#64), Effect.branch true]) ++
              [Effect.pc (base + BitVec.ofNat 64 (4 * 27))]) =
            ct0 ++ memsetZeroCtDelta base dstPtr n := by
          dsimp only [ct23, ct22, ct21, ct5, pcRange, memsetZeroCtDelta, memsetCtDelta, endPtr]
          simp only [hgt96, hge16, hb6, hb5, Bool.false_eq_true, ↓reduceIte,
            List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
        rwa [htrEq] at hr
      have hstep := hs21.bind ((frame_any hs22).bind (hs23.bind (frame_any (hs24.bind hs27))))
      exact hstep.conseq Entails.rfl (post_pack hrb5_id hrb5_vid hx0)

private theorem memsetSmall_lt16_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {v0Val : BitVec 128} {rb5 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 96) (hge16 : ¬n ≥ 16)
    (hx0 : rb5.x0 = dstPtr) (hx2 : rb5.x2 = BitVec.ofNat 64 n)
    (hx4 : rb5.x4 = dstPtr + BitVec.ofNat 64 n) (hv0 : rb5.readVReg128 0#5 = v0Val) :
    let ct5 := (((ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch false]) ++
      [Effect.pc (base + 16#64)]) ++ [Effect.pc (base + 20#64), Effect.branch false]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 6))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct5 ∗ regsOwn rb5 ∗ ptsToAny dstPtr n)
      rb5.x30
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb5 rb' ∧ VregMaskEq calleeSavedVregMask rb5 rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  intro ct5
  have hlen : 4 * memsetSmallWords.length ≤ 2 ^ 64 := by decide
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hgt96 : ¬n > 96 := by omega
  let endPtr := dstPtr + BitVec.ofNat 64 n
  let x1Val : BitVec 64 := BitVec.setWidth 64 (getSimdLane v0Val 64 0)
  let rb7 : MachineRegs := { rb5 with x1 := x1Val }
  have hs6 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 6))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct5 ∗ regsOwn rb5)
      (base + BitVec.ofNat 64 (4 * 7))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct5 ++ [Effect.pc (base + 24#64)]) ∗ regsOwn rb7) := by
    refine step_pure_ct_w (ws := memsetSmallWords) (idx := 6)
      (inst := .simdInsDup true false 8#5 7#4 0#5 1#5)
      hbase hlen (by decide) (by decide) ?_ (by decide) (by decide)
    simp only [evalPureInstr?, evalSimdInsDupPure?, hv0, MachineRegs.writeReg,
      MachineRegs.writeReg64, x1Val, rb7]
    rw [pc_add_4_succ]; rfl
  let ct6 := ct5 ++ [Effect.pc (base + 24#64)]
  have hrb7_callee : GprMaskEq 0xfff80000#32 rb5 rb7 :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hrb7_vreg : VregMaskEq calleeSavedVregMask rb5 rb7 := vregMaskEq_of_simd_eq rfl
  have hrb7_x0 : rb7.x0 = dstPtr := hx0
  cases hb3 : (BitVec.ofNat 32 n).getLsbD 3 with
  | true =>
    have hge8 : 8 ≤ n := getLsbD32_true_le n 3 (by decide) (by omega) hb3
    have hs7 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 7))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct6 ∗ regsOwn rb7)
        (base + BitVec.ofNat 64 (4 * 8))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct6 ++ [Effect.pc (base + 28#64), Effect.branch false]) ∗ regsOwn rb7) := by
      refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 7) (taken := false)
        (inst := .tbz .W32 false .x2 3 0x14#64) hbase hlen (by decide) (by decide)
        (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
              ofNat64_getElem_eq_getLsbD32 n 3 (by decide) hb3, BitVec.add_assoc])
        (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
              ofNat64_getElem_eq_getLsbD32 n 3 (by decide) hb3])
    let ct7 := ct6 ++ [Effect.pc (base + 28#64), Effect.branch false]
    have hs8 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 8))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct7 ∗ regsOwn rb7 ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 9))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct7 ++ [Effect.pc (base + 32#64), Effect.memWrite dstPtr 8]) ∗
          regsOwn rb7 ∗ ptsToAny dstPtr n) := by
      refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 8)
        (bufBase := dstPtr) (off := 0) (totalLen := n)
        (inst := .str .X64 .x1 (.Offset .x0 0#64))
        (ea := dstPtr) (newBs := leBytes64 x1Val) (rb' := rb7) (effs := [Effect.memWrite dstPtr 8])
        hbase hlen (by decide) (by decide) rfl
        (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
            simp [MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx0, encodeMemSizedPure])
        (by simp) (by simp [leBytes64]; omega) hn64
        (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx0])
    have he8 := bv_end_sub dstPtr n 8 hge8 (by omega)
    have hneg8 : endPtr + 0xfffffffffffffff8#64 = endPtr - 8#64 := bv_neg_add_sub64 endPtr 8#64
    let ct8 := ct7 ++ [Effect.pc (base + 32#64), Effect.memWrite dstPtr 8]
    have hs9 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 9))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct8 ∗ regsOwn rb7 ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 10))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct8 ++ [Effect.pc (base + 36#64), Effect.memWrite (endPtr - 8#64) 8]) ∗
          regsOwn rb7 ∗ ptsToAny dstPtr n) := by
      refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 9)
        (bufBase := dstPtr) (off := n - 8) (totalLen := n)
        (inst := .str .X64 .x1 (.UnscaledOffset .x4 0xfffffffffffffff8#64))
        (ea := endPtr - 8#64) (newBs := leBytes64 x1Val) (rb' := rb7)
        (effs := [Effect.memWrite (endPtr - 8#64) 8])
        hbase hlen (by decide) (by decide) rfl
        (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
            simp [MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx4, endPtr, hneg8, encodeMemSizedPure])
        he8 (by simp [leBytes64]; omega) hn64
        (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
              rb7, hx4, endPtr, hneg8])
    have hs10 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 10))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct8 ++ [Effect.pc (base + 36#64), Effect.memWrite (endPtr - 8#64) 8]) ∗ regsOwn rb7)
        rb5.x30
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
          regsOwn rb7) := by
      have hr := step_ret_x30_ct_w (onExit := onExit) (ws := memsetSmallWords) (idx := 10)
        (rb := rb7) (ct0 := ct8 ++ [Effect.pc (base + 36#64), Effect.memWrite (endPtr - 8#64) 8])
        hbase hlen (by decide) (by decide) rfl
      have htrEq :
          ((ct8 ++ [Effect.pc (base + 36#64), Effect.memWrite (endPtr - 8#64) 8]) ++
            [Effect.pc (base + BitVec.ofNat 64 (4 * 10))]) =
          ct0 ++ memsetZeroCtDelta base dstPtr n := by
        dsimp only [ct8, ct7, ct6, ct5, pcRange, memsetZeroCtDelta, memsetCtDelta, endPtr]
        simp only [hgt96, hge16, hb3, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
          base_add_4_0]
      rwa [htrEq] at hr
    have hstep := (frame_any (hs6.bind hs7)).bind (hs8.bind (hs9.bind (frame_any hs10)))
    exact hstep.conseq Entails.rfl (post_pack hrb7_callee hrb7_vreg hrb7_x0)
  | false =>
    have hs7 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 7))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct6 ∗ regsOwn rb7)
        (base + BitVec.ofNat 64 (4 * 12))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct6 ++ [Effect.pc (base + 28#64), Effect.branch true]) ∗ regsOwn rb7) := by
      refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 7) (taken := true)
        (inst := .tbz .W32 false .x2 3 0x14#64) hbase hlen (by decide) (by decide)
        (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
              ofNat64_getElem_eq_getLsbD32 n 3 (by decide) hb3, BitVec.add_assoc])
        (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
              ofNat64_getElem_eq_getLsbD32 n 3 (by decide) hb3])
    let ct7 := ct6 ++ [Effect.pc (base + 28#64), Effect.branch true]
    cases hb2 : (BitVec.ofNat 32 n).getLsbD 2 with
    | true =>
      have hge4 : 4 ≤ n := getLsbD32_true_le n 2 (by decide) (by omega) hb2
      have hs12 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 12))
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct7 ∗ regsOwn rb7)
          (base + BitVec.ofNat 64 (4 * 13))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct7 ++ [Effect.pc (base + 48#64), Effect.branch false]) ∗ regsOwn rb7) := by
        refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 12) (taken := false)
          (inst := .tbz .W32 false .x2 2 0x10#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
                ofNat64_getElem_eq_getLsbD32 n 2 (by decide) hb2, BitVec.add_assoc])
          (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
                ofNat64_getElem_eq_getLsbD32 n 2 (by decide) hb2])
      let ct12 := ct7 ++ [Effect.pc (base + 48#64), Effect.branch false]
      have hs13 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 13))
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct12 ∗ regsOwn rb7 ∗ ptsToAny dstPtr n)
          (base + BitVec.ofNat 64 (4 * 14))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct12 ++ [Effect.pc (base + 52#64), Effect.memWrite dstPtr 4]) ∗
            regsOwn rb7 ∗ ptsToAny dstPtr n) := by
        refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 13)
          (bufBase := dstPtr) (off := 0) (totalLen := n)
          (inst := .str .W32 .x1 (.Offset .x0 0#64))
          (ea := dstPtr) (newBs := leBytes32 (x1Val.truncate 32)) (rb' := rb7)
          (effs := [Effect.memWrite dstPtr 4])
          hbase hlen (by decide) (by decide) rfl
          (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
              simp [MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx0, encodeMemSizedPure])
          (by simp) (by simp [leBytes32]; omega) hn64
          (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx0])
      have he4 := bv_end_sub dstPtr n 4 hge4 (by omega)
      have hneg4 : endPtr + 0xfffffffffffffffc#64 = endPtr - 4#64 := bv_neg_add_sub64 endPtr 4#64
      let ct13 := ct12 ++ [Effect.pc (base + 52#64), Effect.memWrite dstPtr 4]
      have hs14 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 14))
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct13 ∗ regsOwn rb7 ∗ ptsToAny dstPtr n)
          (base + BitVec.ofNat 64 (4 * 15))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct13 ++ [Effect.pc (base + 56#64), Effect.memWrite (endPtr - 4#64) 4]) ∗
            regsOwn rb7 ∗ ptsToAny dstPtr n) := by
        refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 14)
          (bufBase := dstPtr) (off := n - 4) (totalLen := n)
          (inst := .str .W32 .x1 (.UnscaledOffset .x4 0xfffffffffffffffc#64))
          (ea := endPtr - 4#64) (newBs := leBytes32 (x1Val.truncate 32)) (rb' := rb7)
          (effs := [Effect.memWrite (endPtr - 4#64) 4])
          hbase hlen (by decide) (by decide) rfl
          (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
              simp [MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx4, endPtr, hneg4, encodeMemSizedPure])
          he4 (by simp [leBytes32]; omega) hn64
          (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
                rb7, hx4, endPtr, hneg4])
      have hs15 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 15))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct13 ++ [Effect.pc (base + 56#64), Effect.memWrite (endPtr - 4#64) 4]) ∗ regsOwn rb7)
          rb5.x30
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
            regsOwn rb7) := by
        have hr := step_ret_x30_ct_w (onExit := onExit) (ws := memsetSmallWords) (idx := 15)
          (rb := rb7) (ct0 := ct13 ++ [Effect.pc (base + 56#64), Effect.memWrite (endPtr - 4#64) 4])
          hbase hlen (by decide) (by decide) rfl
        have htrEq :
            ((ct13 ++ [Effect.pc (base + 56#64), Effect.memWrite (endPtr - 4#64) 4]) ++
              [Effect.pc (base + BitVec.ofNat 64 (4 * 15))]) =
            ct0 ++ memsetZeroCtDelta base dstPtr n := by
          dsimp only [ct13, ct12, ct7, ct6, ct5, pcRange, memsetZeroCtDelta, memsetCtDelta, endPtr]
          simp only [hgt96, hge16, hb3, hb2, Bool.false_eq_true, ↓reduceIte,
            List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
        rwa [htrEq] at hr
      have hstep := (frame_any (hs6.bind (hs7.bind hs12))).bind (hs13.bind (hs14.bind (frame_any hs15)))
      exact hstep.conseq Entails.rfl (post_pack hrb7_callee hrb7_vreg hrb7_x0)
    | false =>
      have hs12 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 12))
          (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct7 ∗ regsOwn rb7)
          (base + BitVec.ofNat 64 (4 * 16))
          (ctCodeCtx base memsetSmallWords ∗
            ctTraceOwn (ct7 ++ [Effect.pc (base + 48#64), Effect.branch true]) ∗ regsOwn rb7) := by
        refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 12) (taken := true)
          (inst := .tbz .W32 false .x2 2 0x10#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
                ofNat64_getElem_eq_getLsbD32 n 2 (by decide) hb2, BitVec.add_assoc])
          (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
                ofNat64_getElem_eq_getLsbD32 n 2 (by decide) hb2])
      let ct12 := ct7 ++ [Effect.pc (base + 48#64), Effect.branch true]
      by_cases hn0 : n = 0
      · subst hn0
        have hs16 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 16))
            (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct12 ∗ regsOwn rb7)
            (base + BitVec.ofNat 64 (4 * 20))
            (ctCodeCtx base memsetSmallWords ∗
              ctTraceOwn (ct12 ++ [Effect.pc (base + 64#64), Effect.branch true]) ∗ regsOwn rb7) := by
          refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 16) (taken := true)
            (inst := .cbz .W64 false .x2 0x10#64) hbase hlen (by decide) (by decide)
            (by simp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
                  rb7, hx2, BitVec.add_assoc])
            (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
                  rb7, hx2])
        have hs20 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 20))
            (ctCodeCtx base memsetSmallWords ∗
              ctTraceOwn (ct12 ++ [Effect.pc (base + 64#64), Effect.branch true]) ∗ regsOwn rb7)
            rb5.x30
            (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr 0) ∗
              regsOwn rb7) := by
          have hr := step_ret_x30_ct_w (onExit := onExit) (ws := memsetSmallWords) (idx := 20)
            (rb := rb7) (ct0 := ct12 ++ [Effect.pc (base + 64#64), Effect.branch true])
            hbase hlen (by decide) (by decide) rfl
          have htrEq :
              ((ct12 ++ [Effect.pc (base + 64#64), Effect.branch true]) ++
                [Effect.pc (base + BitVec.ofNat 64 (4 * 20))]) =
              ct0 ++ memsetZeroCtDelta base dstPtr 0 := by
            dsimp only [ct12, ct7, ct6, ct5, pcRange, memsetZeroCtDelta, memsetCtDelta, endPtr]
            simp only [hgt96, hge16, hb3, hb2, Bool.false_eq_true, ↓reduceIte,
              List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
          rwa [htrEq] at hr
        have hstep := frame_any (dstPtr := dstPtr) (n := 0)
          (hs6.bind (hs7.bind (hs12.bind (hs16.bind hs20))))
        exact hstep.conseq Entails.rfl (post_pack hrb7_callee hrb7_vreg hrb7_x0)
      · have hne64 : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
          have ht := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at ht; omega
        have hs16 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 16))
            (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct12 ∗ regsOwn rb7)
            (base + BitVec.ofNat 64 (4 * 17))
            (ctCodeCtx base memsetSmallWords ∗
              ctTraceOwn (ct12 ++ [Effect.pc (base + 64#64), Effect.branch false]) ∗ regsOwn rb7) := by
          refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 16) (taken := false)
            (inst := .cbz .W64 false .x2 0x10#64) hbase hlen (by decide) (by decide)
            (by simp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
                  rb7, hx2, hne64, BitVec.add_assoc])
            (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
                  rb7, hx2, hne64])
        let ct16 := ct12 ++ [Effect.pc (base + 64#64), Effect.branch false]
        have hs17 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 17))
            (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct16 ∗ regsOwn rb7 ∗ ptsToAny dstPtr n)
            (base + BitVec.ofNat 64 (4 * 18))
            (ctCodeCtx base memsetSmallWords ∗
              ctTraceOwn (ct16 ++ [Effect.pc (base + 68#64), Effect.memWrite dstPtr 1]) ∗
              regsOwn rb7 ∗ ptsToAny dstPtr n) := by
          refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 17)
            (bufBase := dstPtr) (off := 0) (totalLen := n)
            (inst := .str .B8 .x1 (.Offset .x0 0#64))
            (ea := dstPtr) (newBs := [x1Val.truncate 8]) (rb' := rb7)
            (effs := [Effect.memWrite dstPtr 1])
            hbase hlen (by decide) (by decide) rfl
            (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
                simp [MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx0, encodeMemSizedPure])
            (by simp) (by simp; omega) hn64
            (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx0])
        let ct17 := ct16 ++ [Effect.pc (base + 68#64), Effect.memWrite dstPtr 1]
        cases hb1 : (BitVec.ofNat 32 n).getLsbD 1 with
        | true =>
          have hge2 : 2 ≤ n := getLsbD32_true_le n 1 (by decide) (by omega) hb1
          have hs18 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 18))
              (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct17 ∗ regsOwn rb7)
              (base + BitVec.ofNat 64 (4 * 19))
              (ctCodeCtx base memsetSmallWords ∗
                ctTraceOwn (ct17 ++ [Effect.pc (base + 72#64), Effect.branch false]) ∗ regsOwn rb7) := by
            refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 18) (taken := false)
              (inst := .tbz .W32 false .x2 1 8#64) hbase hlen (by decide) (by decide)
              (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
                    ofNat64_getElem_eq_getLsbD32 n 1 (by decide) hb1, BitVec.add_assoc])
              (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
                    ofNat64_getElem_eq_getLsbD32 n 1 (by decide) hb1])
          have he2 := bv_end_sub dstPtr n 2 hge2 (by omega)
          have hneg2 : endPtr + 0xfffffffffffffffe#64 = endPtr - 2#64 := bv_neg_add_sub64 endPtr 2#64
          let ct18 := ct17 ++ [Effect.pc (base + 72#64), Effect.branch false]
          have hs19 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 19))
              (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct18 ∗ regsOwn rb7 ∗ ptsToAny dstPtr n)
              (base + BitVec.ofNat 64 (4 * 20))
              (ctCodeCtx base memsetSmallWords ∗
                ctTraceOwn (ct18 ++ [Effect.pc (base + 76#64), Effect.memWrite (endPtr - 2#64) 2]) ∗
                regsOwn rb7 ∗ ptsToAny dstPtr n) := by
            refine step_memWrite_anySlice_ct_w (ws := memsetSmallWords) (idx := 19)
              (bufBase := dstPtr) (off := n - 2) (totalLen := n)
              (inst := .str .H16 .x1 (.UnscaledOffset .x4 0xfffffffffffffffe#64))
              (ea := endPtr - 2#64) (newBs := leBytes16 (x1Val.truncate 16)) (rb' := rb7)
              (effs := [Effect.memWrite (endPtr - 2#64) 2])
              hbase hlen (by decide) (by decide) rfl
              (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
                  simp [MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx4, endPtr, hneg2, encodeMemSizedPure])
              he2 (by simp [leBytes16]; omega) hn64
              (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
                    rb7, hx4, endPtr, hneg2])
          have hs20 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 20))
              (ctCodeCtx base memsetSmallWords ∗
                ctTraceOwn (ct18 ++ [Effect.pc (base + 76#64), Effect.memWrite (endPtr - 2#64) 2]) ∗
                regsOwn rb7)
              rb5.x30
              (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
                regsOwn rb7) := by
            have hr := step_ret_x30_ct_w (onExit := onExit) (ws := memsetSmallWords) (idx := 20)
              (rb := rb7) (ct0 := ct18 ++ [Effect.pc (base + 76#64), Effect.memWrite (endPtr - 2#64) 2])
              hbase hlen (by decide) (by decide) rfl
            have htrEq :
                ((ct18 ++ [Effect.pc (base + 76#64), Effect.memWrite (endPtr - 2#64) 2]) ++
                  [Effect.pc (base + BitVec.ofNat 64 (4 * 20))]) =
                ct0 ++ memsetZeroCtDelta base dstPtr n := by
              dsimp only [ct18, ct17, ct16, ct12, ct7, ct6, ct5, pcRange,
                memsetZeroCtDelta, memsetCtDelta, endPtr]
              simp only [hgt96, hge16, hb3, hb2, hn0, hb1, Bool.false_eq_true, ↓reduceIte,
                List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
            rwa [htrEq] at hr
          have hstep := (frame_any (hs6.bind (hs7.bind (hs12.bind hs16)))).bind
            (hs17.bind ((frame_any hs18).bind (hs19.bind (frame_any hs20))))
          exact hstep.conseq Entails.rfl (post_pack hrb7_callee hrb7_vreg hrb7_x0)
        | false =>
          have hs18 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 18))
              (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct17 ∗ regsOwn rb7)
              (base + BitVec.ofNat 64 (4 * 20))
              (ctCodeCtx base memsetSmallWords ∗
                ctTraceOwn (ct17 ++ [Effect.pc (base + 72#64), Effect.branch true]) ∗ regsOwn rb7) := by
            refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 18) (taken := true)
              (inst := .tbz .W32 false .x2 1 8#64) hbase hlen (by decide) (by decide)
              (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
                    ofNat64_getElem_eq_getLsbD32 n 1 (by decide) hb1, BitVec.add_assoc])
              (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, rb7, hx2,
                    ofNat64_getElem_eq_getLsbD32 n 1 (by decide) hb1])
          have hs20 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 20))
              (ctCodeCtx base memsetSmallWords ∗
                ctTraceOwn (ct17 ++ [Effect.pc (base + 72#64), Effect.branch true]) ∗ regsOwn rb7)
              rb5.x30
              (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
                regsOwn rb7) := by
            have hr := step_ret_x30_ct_w (onExit := onExit) (ws := memsetSmallWords) (idx := 20)
              (rb := rb7) (ct0 := ct17 ++ [Effect.pc (base + 72#64), Effect.branch true])
              hbase hlen (by decide) (by decide) rfl
            have htrEq :
                ((ct17 ++ [Effect.pc (base + 72#64), Effect.branch true]) ++
                  [Effect.pc (base + BitVec.ofNat 64 (4 * 20))]) =
                ct0 ++ memsetZeroCtDelta base dstPtr n := by
              dsimp only [ct17, ct16, ct12, ct7, ct6, ct5, pcRange,
                memsetZeroCtDelta, memsetCtDelta, endPtr]
              simp only [hgt96, hge16, hb3, hb2, hn0, hb1, Bool.false_eq_true, ↓reduceIte,
                List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
            rwa [htrEq] at hr
          have hstep := (frame_any (hs6.bind (hs7.bind (hs12.bind hs16)))).bind
            (hs17.bind (frame_any (hs18.bind hs20)))
          exact hstep.conseq Entails.rfl (post_pack hrb7_callee hrb7_vreg hrb7_x0)

/-- Strict-`FEAT_DIT` CT contract for musl `memset(dstPtr, c, n)` over the 32-word small-buffer
    prefix `memsetSmallWords`, for arbitrary 4-byte-aligned `base`, arbitrary fill byte `rb.x1`,
    arbitrary `dstPtr` alignment, and `0 ≤ n ≤ 96` (`0 B` stack). -/
public theorem memsetSmall_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 96)
    (hx0 : rb.x0 = dstPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  have hlen : 4 * memsetSmallWords.length ≤ 2 ^ 64 := by decide
  have hgt96 : ¬n > 96 := by omega
  let endPtr := dstPtr + BitVec.ofNat 64 n
  let v0Val : BitVec 128 := mapSimdLanes true 8 0#128
    (fun _ => (rb.x1.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128))
  let ps2 := subPState (BitVec.ofNat 64 n) 0x60#64
  let rb3 : MachineRegs := { rb.writeVReg128 0#5 v0Val with x4 := endPtr, pstate := ps2 }
  have h0eq : base + BitVec.ofNat 64 (4 * 0) = base := base_add_4_0 base
  have hs0 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 0))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      (base + BitVec.ofNat 64 (4 * 1))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 0))]) ∗
        regsOwn (rb.writeVReg128 0#5 v0Val)) := by
    refine step_pure_ct_w (ws := memsetSmallWords) (idx := 0)
      (inst := .simdInsDup true false 1#5 1#4 1#5 0#5)
      hbase hlen (by decide) (by decide) ?_ (by decide) (by decide)
    simp only [evalPureInstr?, evalSimdInsDupPure?, MachineRegs.readReg64, MachineRegs.readGpr, v0Val]
    rw [pc_add_4_succ]; rfl
  have hs12 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 1))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 0))]) ∗
        regsOwn (rb.writeVReg128 0#5 v0Val))
      (base + BitVec.ofNat 64 (4 * 3))
      (ctCodeCtx base memsetSmallWords ∗
        ctTraceOwn ((ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 0))]) ++ pcRange base 1 2) ∗
        regsOwn rb3) := by
    refine step_pureSeq_ct (ws := memsetSmallWords) (idx := 1) (n := 2)
      (instrs := [.addSubShift .W64 .ADD .x4 .x0 .x2 .LSL 0, .addSubImm .W64 .SUBS .xzr .x2 0x060#12 false])
      hbase hlen (by decide) (by decide) ?_
    ct_eval; simp [MachineRegs.writeVReg128, hx0, hx2, endPtr, ps2, rb3]
  have hs0_2 : ReachesEffAt onExit base
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      (base + BitVec.ofNat 64 (4 * 3))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ pcRange base 0 3) ∗ regsOwn rb3) := by
    have hb := hs0.bind hs12
    rw [h0eq] at hb
    simpa [pcRange, List.append_assoc, base_add_4_0] using hb
  have hrb3_callee : GprMaskEq 0xfff80000#32 rb rb3 :=
    gprMaskEq_trans (gprMaskEq_writeVReg128 0xfff80000#32 rb 0#5 v0Val)
      (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hrb3_vreg : VregMaskEq calleeSavedVregMask rb rb3 :=
    vregMaskEq_trans (vregMaskEq_writeVReg128 (mask := calleeSavedVregMask) (rd := 0#5) (by decide) v0Val)
      (vregMaskEq_of_simd_eq rfl)
  have hrb3_v0 : rb3.readVReg128 0#5 = v0Val := by
    simp [rb3, MachineRegs.readVReg128, MachineRegs.writeVReg128]
  have hrb3_x0 : rb3.x0 = dstPtr := hx0
  have hrb3_x2 : rb3.x2 = BitVec.ofNat 64 n := hx2
  have hps2_hi : ConditionHolds .HI ps2 = decide (n > 96) := by
    dsimp only [ps2]
    have h96 : (0x60#64 : BitVec 64).toNat = 96 := rfl
    rw [condHolds_hi_sub64, h96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have hs3 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 3))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ pcRange base 0 3) ∗ regsOwn rb3)
      (base + BitVec.ofNat 64 (4 * 4))
      (ctCodeCtx base memsetSmallWords ∗
        ctTraceOwn ((ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch false]) ∗
        regsOwn rb3) := by
    refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 3) (taken := false)
      (inst := .bCond .HI 0x74#64) hbase hlen (by decide) (by decide)
      (by simp [evalPureInstr?, rb3, hps2_hi, hgt96, BitVec.add_assoc])
      (by simp [condBrTaken?, rb3, hps2_hi, hgt96])
  let ps4 := subPState (BitVec.ofNat 64 n) 0x10#64
  let rb5 : MachineRegs := { rb3 with pstate := ps4 }
  let ct3 := (ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch false]
  have hs4 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 4))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct3 ∗ regsOwn rb3)
      (base + BitVec.ofNat 64 (4 * 5))
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct3 ++ [Effect.pc (base + 16#64)]) ∗ regsOwn rb5) := by
    refine step_pure_ct_w (ws := memsetSmallWords) (idx := 4)
      (inst := .addSubImm .W64 .SUBS .xzr .x2 0x10#12 false)
      hbase hlen (by decide) (by decide)
      (by ct_eval; simp [rb3, MachineRegs.writeVReg128, hx2, ps4, rb5, BitVec.add_assoc])
      (by decide) (by decide)
  have hps4_cs : ConditionHolds .CS ps4 = decide (n ≥ 16) := by
    dsimp only [ps4]
    have h16 : (0x10#64 : BitVec 64).toNat = 16 := rfl
    rw [condHolds_cs_sub64, h16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  let ct4 := ct3 ++ [Effect.pc (base + 16#64)]
  have hrb5_callee : GprMaskEq 0xfff80000#32 rb rb5 := hrb3_callee
  have hrb5_vreg : VregMaskEq calleeSavedVregMask rb rb5 := hrb3_vreg
  have liftPost :
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb5 rb' ∧ VregMaskEq calleeSavedVregMask rb5 rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) ⊢
      (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hv', hx0'⟩ => ?_
    exact Entails.trans
      (pure_sepConj_intro_left ⟨gprMaskEq_trans hrb5_callee hm', vregMaskEq_trans hrb5_vreg hv', hx0'⟩ Entails.rfl)
      (sepExists_intro (Φ := fun r => ⌜GprMaskEq 0xfff80000#32 rb r ∧
        VregMaskEq calleeSavedVregMask rb r ∧ r.x0 = dstPtr⌝ ∗ regsOwn r) rb')
  by_cases hge16 : n ≥ 16
  · have hs5 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 5))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct4 ∗ regsOwn rb5)
        (base + BitVec.ofNat 64 (4 * 21))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct4 ++ [Effect.pc (base + 20#64), Effect.branch true]) ∗ regsOwn rb5) := by
      refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 5) (taken := true)
        (inst := .bCond .CS 0x40#64) hbase hlen (by decide) (by decide)
        (by simp [evalPureInstr?, rb5, hps4_cs, hge16, BitVec.add_assoc])
        (by simp [condBrTaken?, rb5, hps4_cs, hge16])
    have hrest := memsetSmall_16_96_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
      (v0Val := v0Val) (rb5 := rb5) (ct0 := ct0) hbase hn hge16 hrb3_x0 hrb3_x2 rfl hrb3_v0
    have hfull := (frame_any (hs0_2.bind (hs3.bind (hs4.bind hs5)))).bind hrest
    exact hfull.conseq Entails.rfl liftPost
  · have hs5 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 5))
        (ctCodeCtx base memsetSmallWords ∗ ctTraceOwn ct4 ∗ regsOwn rb5)
        (base + BitVec.ofNat 64 (4 * 6))
        (ctCodeCtx base memsetSmallWords ∗
          ctTraceOwn (ct4 ++ [Effect.pc (base + 20#64), Effect.branch false]) ∗ regsOwn rb5) := by
      refine step_condBr_ct_w (ws := memsetSmallWords) (idx := 5) (taken := false)
        (inst := .bCond .CS 0x40#64) hbase hlen (by decide) (by decide)
        (by simp [evalPureInstr?, rb5, hps4_cs, hge16, BitVec.add_assoc])
        (by simp [condBrTaken?, rb5, hps4_cs, hge16])
    have hrest := memsetSmall_lt16_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
      (v0Val := v0Val) (rb5 := rb5) (ct0 := ct0) hbase hn hge16 hrb3_x0 hrb3_x2 rfl hrb3_v0
    have hfull := (frame_any (hs0_2.bind (hs3.bind (hs4.bind hs5)))).bind hrest
    exact hfull.conseq Entails.rfl liftPost

/-- Lift `memsetSmall_reachesEff_ct` (`n ≤ 96`) to the full 65-word `ctCodeCtx base memsetWords`. -/
public theorem memsetSmall_fullCtx_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 96)
    (hx0 : rb.x0 = dstPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  have hsm := memsetSmall_reachesEff_ct (onExit := onExit) (base := base) (dstPtr := dstPtr)
    (n := n) (rb := rb) (ct0 := ct0) hbase hn hx0 hx2
  have hdup : ctCodeCtx base memsetWords ⊢ ctCodeCtx base memsetSmallWords ∗ ctCodeCtx base memsetWords := by
    conv => lhs; rw [pers_dup (P := ctCodeCtx base memsetWords)]
    exact sepConj_mono_left _ (ctCodeCtx_take (ws := memsetWords) (k := 32) (by decide))
  refine (hsm.frame (ctCodeCtx base memsetWords)).conseq ?_ ?_
  · exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)
  · exact Entails.trans (by sep_perm) (sepConj_elim_right (ctCodeCtx base memsetSmallWords) _)

end VerifiedLibraries.Musl.Ct
