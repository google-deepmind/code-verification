/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.MemcpySmall
import VerifiedLibraries.Musl.Proofs.Ct.Step

/-!
# Full-Length Constant-Time Contracts for Musl `memcpy` (`VerifiedLibraries.Musl.Proofs.Ct.Memcpy`)

Position-independent strict-`FEAT_DIT` (`ReachesEffAt` / `ctTraceOwn`) constant-time contracts for
musl 1.2.5 AArch64 `memcpy` (`memcpyWords`, 99 words = 396 B, 0 B stack) across arbitrary
`0 ≤ n ≤ 2 ^ 24` and arbitrary `(dstPtr, srcPtr)` alignment:
- Reuses `memcpySmall_ptsTo_reachesEff_ct` via `ctCodeCtx_take` for `n ≤ 128`;
- Proves the `128 < n ≤ 2 ^ 24` destination-aligned 64-byte `STP`/`LDP` loop (`words 64..98`),
  matching `memcpyLoopDelta` and `memcpyCtDelta` verbatim;
- Exports `memcpy_ptsTo_reachesEff_ct`, `memcpy_ro_reachesEff_ct`, `memcpy_reachesEff_ct`, and
  `memcpy_ct_ok` (`CalleeSavedPreservedFor .sysv`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep AtomSep.Effects AtomSep.ABI.V2

attribute [local simp] BitVec.add_assoc

/-! ## 1. Local BitVec, Register-Mask, & Framed Stepping Helpers -/

private def regAvoidsMask (keepMask : BitVec 32) : Reg → Bool
  | .gpr idx => if idx == 31#5 then true else !keepMask.getLsbD idx.toNat
  | .sp => !keepMask.getLsbD 31
  | .xzr => true

private theorem writeGpr_sp_eq (rb : MachineRegs) (idx : BitVec 5) (v : BitVec 64) :
    (rb.writeGpr idx v).sp = rb.sp := by
  let s : CpuState Unit Unit := rb.applyToState default
  have h1 : rb.writeGpr idx v = MachineRegs.ofState (s.writeReg64 (.gpr idx) v) := by
    rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_applyToState]; rfl
  rw [h1, MachineRegs.sp_ofState]; rfl

private theorem gprMaskEq_writeReg64 {keepMask : BitVec 32} {rb : MachineRegs} {rd : Reg}
    (v : BitVec 64) (hav : regAvoidsMask keepMask rd = true) :
    GprMaskEq keepMask rb (rb.writeReg64 rd v) := by
  cases rd with
  | xzr => exact gprMaskEq_refl keepMask rb
  | sp =>
    simp only [regAvoidsMask, Bool.not_eq_true'] at hav
    exact ⟨fun _ _ _ => rfl, fun h => by rw [hav] at h; cases h⟩
  | gpr idx =>
    simp only [regAvoidsMask] at hav
    refine ⟨fun i _ hm => ?_, fun _ => writeGpr_sp_eq rb idx v⟩
    change (rb.writeGpr idx v).readGpr i = rb.readGpr i
    rw [MachineRegs.readGpr_writeGpr]
    by_cases h31 : (idx == 31#5) = true
    · simp only [h31, ↓reduceIte]
    · have h31f : (idx == 31#5) = false := Bool.eq_false_iff.mpr h31
      simp only [h31f, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hav ⊢
      have hne : i ≠ idx := fun heq => by subst heq; rw [hav] at hm; cases hm
      simp only [hne, ↓reduceIte]

private theorem gprMaskEq_to_callee {mask : BitVec 32} {rb rb' : MachineRegs}
    (hm : GprMaskEq mask rb rb')
    (hsub : (0xfff80000#32 : BitVec 32) &&& ~~~mask = 0#32 := by decide) :
    GprMaskEq 0xfff80000#32 rb rb' :=
  gprMaskEq_mono_sub hsub hm

private theorem bv_add_two (a b c : BitVec 64) : (a + b) + c = a + (b + c) :=
  BitVec.add_assoc a b c

private theorem bv_add_neg_nat (p imm : BitVec 64) (n k : Nat) (himm : imm = -BitVec.ofNat 64 k)
    (hk : k ≤ n) (hn : n < 2 ^ 64) :
    (p + BitVec.ofNat 64 n) + imm = p + BitVec.ofNat 64 (n - k) := by
  subst himm
  have h1 : BitVec.ofNat 64 n + (-BitVec.ofNat 64 k) = BitVec.ofNat 64 (n - k) := by
    rw [← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt hn]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64)]
  rw [BitVec.add_assoc, h1]

private theorem bv_ofNat64_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

private theorem bv_and15_eq_mod16 (a : BitVec 64) :
    a &&& 15#64 = BitVec.ofNat 64 (a.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem bv_and_align16_eq_sub (a : BitVec 64) :
    a &&& 0xfffffffffffffff0#64 = a - BitVec.ofNat 64 (a.toNat % 16) := by
  have hsub : a &&& 0xfffffffffffffff0#64 = a - (a &&& 15#64) := by bv_solve
  rw [hsub, bv_and15_eq_mod16]

private theorem bv_sub_mod16_add (a : BitVec 64) (r k : Nat) (hr : r ≤ k) (hk : k < 2 ^ 64) :
    (a - BitVec.ofNat 64 r) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k - r) := by
  have h1 : BitVec.ofNat 64 k - BitVec.ofNat 64 r = BitVec.ofNat 64 (k - r) :=
    bv_ofNat64_sub hr hk
  rw [← h1]; bv_omega

private theorem frame_heap {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc base : BitVec 64} {ws : List (BitVec 32)}
    {ct0 ct1 : List Effect} {rb rb' : MachineRegs} {H : SepProp}
    (h : ReachesEffAt onExit pc (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
           nextPc (ctCodeCtx base ws ∗ ctTraceOwn ct1 ∗ regsOwn rb')) :
    ReachesEffAt onExit pc (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ H)
      nextPc (ctCodeCtx base ws ∗ ctTraceOwn ct1 ∗ regsOwn rb' ∗ H) :=
  (h.frame H).conseq (by sep_perm) (by sep_perm)

private theorem pack_regs_post {C T H : SepProp} {rb' : MachineRegs} {P : MachineRegs → Prop}
    (hP : P rb') :
    (C ∗ T ∗ regsOwn rb' ∗ H) ⊢ (C ∗ T ∗ (∃ₛ r, ⌜P r⌝ ∗ regsOwn r) ∗ H) :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left hP Entails.rfl)
      (sepExists_intro (Φ := fun r => ⌜P r⌝ ∗ regsOwn r) rb'))))

private theorem reachesEffAt_post_trace_conseq {onExit : ProcessOutcome → List Effect → Prop}
    {pc0 pc1 : BitVec 64} {C P R1 R2 : SepProp} {ct1 ct2 : List Effect}
    (h : ReachesEffAt onExit pc0 P pc1 (C ∗ ctTraceOwn ct1 ∗ R1))
    (hR : R1 ⊢ R2) (heq : ct1 = ct2) :
    ReachesEffAt onExit pc0 P pc1 (C ∗ ctTraceOwn ct2 ∗ R2) :=
  heq ▸ h.conseq Entails.rfl (sepConj_mono_right _ (sepConj_mono_right _ hR))

private theorem lift_ctCodeCtx_take {onExit : ProcessOutcome → List Effect → Prop}
    {base pc endPc : BitVec 64} {ws : List (BitVec 32)} {k : Nat} {P Q : SepProp}
    (hlen : 4 * ws.length ≤ 2 ^ 64)
    (h : ReachesEffAt onExit pc (ctCodeCtx base (ws.take k) ∗ P) endPc
           (ctCodeCtx base (ws.take k) ∗ Q)) :
    ReachesEffAt onExit pc (ctCodeCtx base ws ∗ P) endPc (ctCodeCtx base ws ∗ Q) := by
  refine ReachesEffAt.conseq ?_ (h.frame (ctCodeCtx base ws)) ?_
  · conv => lhs; rw [pers_dup (ctCodeCtx base ws)]
    exact Entails.trans
      (sepConj_mono_left P (sepConj_mono_left (ctCodeCtx base ws) (ctCodeCtx_take (k := k) hlen)))
      (by sep_perm)
  · exact Entails.trans (by sep_perm : ((ctCodeCtx base (ws.take k) ∗ Q) ∗ ctCodeCtx base ws) ⊢
      (ctCodeCtx base (ws.take k) ∗ (ctCodeCtx base ws ∗ Q))) (sepConj_elim_right _ _)

private theorem step_pure_heap {onExit : ProcessOutcome → List Effect → Prop}
    {base : BitVec 64} {ws : List (BitVec 32)} {H : SepProp} {idx : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (heval : evalPureInstr? (base + BitVec.ofNat 64 (4 * idx)) inst rb =
      some ((base + BitVec.ofNat 64 (4 * idx)) + 4#64, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hnodit : isMsrDitInstr inst = false := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ H)
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗ ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))]) ∗ regsOwn rb' ∗ H) := by
  rw [pc_add_4_succ base idx] at heval
  exact frame_heap (step_pure_ct_w hbase hlen hidx hdec heval hpure hnodit)

private theorem step_pureSeq_heap {onExit : ProcessOutcome → List Effect → Prop}
    {base : BitVec 64} {ws : List (BitVec 32)} {H : SepProp} {idx n : Nat}
    {instrs : List Instr} {rb rb' : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64)
    (hbnd : idx + n ≤ ws.length)
    (hdec : decodePureWords ws idx n = some instrs)
    (heval : evalPureInstrs (base + BitVec.ofNat 64 (4 * idx)) instrs rb = some rb') :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ H)
      (base + BitVec.ofNat 64 (4 * (idx + n)))
      (ctCodeCtx base ws ∗ ctTraceOwn (ct0 ++ pcRange base idx n) ∗ regsOwn rb' ∗ H) :=
  frame_heap (step_pureSeq_ct hbase hlen hbnd hdec heval)

private theorem step_condBr_heap {onExit : ProcessOutcome → List Effect → Prop}
    {base nextPc : BitVec 64} {ws : List (BitVec 32)} {H : SepProp} {idx : Nat}
    {inst : Instr} {rb : MachineRegs} {taken : Bool} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (heval : evalPureInstr? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (nextPc, rb))
    (htaken : condBrTaken? inst rb = some taken) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ H)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .branch taken]) ∗
        regsOwn rb ∗ H) :=
  frame_heap (step_condBr_ct_w hbase hlen hidx hdec heval htaken)

private theorem step_ret_heap {onExit : ProcessOutcome → List Effect → Prop}
    {base retPc : BitVec 64} {ws : List (BitVec 32)} {H : SepProp} {idx : Nat}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ret .x30))
    (hx30 : rb.x30 = retPc) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ H)
      retPc
      (ctCodeCtx base ws ∗ ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))]) ∗ regsOwn rb ∗ H) :=
  frame_heap (step_ret_x30_ct_w hbase hlen hidx hdec hx30)

private theorem step_ldp64_src {onExit : ProcessOutcome → List Effect → Prop}
    {base srcPtr ea : BitVec 64} {ws : List (BitVec 32)} {H : SepProp}
    {idx off : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rt1 rt2 rn : Reg} {disp : BitVec 64} {keepMask : BitVec 32}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ldp .W64 false rt1 rt2 (.Offset rn disp)))
    (hsp : checkMemSPAligned (.ldp .W64 false rt1 rt2 (.Offset rn disp)) rb = true)
    (hea_rn : rb.readReg64 rn + disp = ea)
    (hea_off : ea = srcPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ srcBs.length) (h64 : srcBs.length ≤ 2 ^ 64)
    (hav1 : regAvoidsMask keepMask rt1 = true) (hav2 : regAvoidsMask keepMask rt2 = true) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H ∗ ptsTo srcPtr dqSrc srcBs))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)),
          .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
        (∃ₛ rb', ⌜GprMaskEq keepMask rb rb' ∧ rb'.simd = rb.simd⌝ ∗ regsOwn rb') ∗
        (H ∗ ptsTo srcPtr dqSrc srcBs)) := by
  have hs := step_memRead_slice_oblivious_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := srcPtr) (off := off) (width := 16) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (rb := rb) (ct0 := ct0)
    (dq := dqSrc) (fullBs := srcBs) (inst := .ldp .W64 false rt1 rt2 (.Offset rn disp))
    (effs := [.memRead ea 8, .memRead (ea + 8#64) 8])
    (P := fun rb' => GprMaskEq keepMask rb rb' ∧ rb'.simd = rb.simd)
    hbase hlen hidx hdec hsp
    (by simp [evalMemReadAddr?, evalAddrModePure, hea_rn]) hea_off hbnd h64
    (fun slice _ => by
      let rb1 := rb.writeReg64 rt1 (decodeMemSizedPure .X64 false slice 0)
      let rb2 := rb1.writeReg64 rt2 (decodeMemSizedPure .X64 false slice 8)
      refine ⟨rb2, ?_,
        gprMaskEq_trans (gprMaskEq_writeReg64 _ hav1) (gprMaskEq_writeReg64 _ hav2),
        (writeReg64_simd rb1 rt2 _).trans (writeReg64_simd rb rt1 _)⟩
      dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, MemWidth.bytes]
      rw [pc_add_4_succ]; rfl)
    (by simp [evalMemReadEff?, pairMemWidth, evalAddrModePure, hea_rn]) rfl
  exact (hs.frame H).conseq (by sep_perm) (by sep_perm)

private theorem step_ldp64_pre_src {onExit : ProcessOutcome → List Effect → Prop}
    {base srcPtr ea : BitVec 64} {ws : List (BitVec 32)} {H : SepProp}
    {idx off : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rt1 rt2 : Reg} {rnIdx : BitVec 5} {disp : BitVec 64} {keepMask : BitVec 32}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ldp .W64 false rt1 rt2 (.PreIndex (.gpr rnIdx) disp)))
    (hea_rn : rb.readGpr rnIdx + disp = ea)
    (hea_off : ea = srcPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ srcBs.length) (h64 : srcBs.length ≤ 2 ^ 64)
    (hrn31 : rnIdx ≠ 31#5)
    (havn : regAvoidsMask keepMask (.gpr rnIdx) = true)
    (hav1 : regAvoidsMask keepMask rt1 = true) (hav2 : regAvoidsMask keepMask rt2 = true)
    (hne1 : regAvoidsMask (1#32 <<< rnIdx.toNat) rt1 = true)
    (hne2 : regAvoidsMask (1#32 <<< rnIdx.toNat) rt2 = true) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H ∗ ptsTo srcPtr dqSrc srcBs))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)),
          .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
        (∃ₛ rb', ⌜GprMaskEq keepMask rb rb' ∧ rb'.simd = rb.simd ∧ rb'.readGpr rnIdx = ea⌝ ∗ regsOwn rb') ∗
        (H ∗ ptsTo srcPtr dqSrc srcBs)) := by
  have hs := step_memRead_slice_oblivious_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := srcPtr) (off := off) (width := 16) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (rb := rb) (ct0 := ct0)
    (dq := dqSrc) (fullBs := srcBs) (inst := .ldp .W64 false rt1 rt2 (.PreIndex (.gpr rnIdx) disp))
    (effs := [.memRead ea 8, .memRead (ea + 8#64) 8])
    (P := fun rb' => GprMaskEq keepMask rb rb' ∧ rb'.simd = rb.simd ∧ rb'.readGpr rnIdx = ea)
    hbase hlen hidx hdec rfl
    (by simp [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, hea_rn]) hea_off hbnd h64
    (fun slice _ => by
      let rb0 := rb.writeReg64 (.gpr rnIdx) ea
      let rb1 := rb0.writeReg64 rt1 (decodeMemSizedPure .X64 false slice 0)
      let rb2 := rb1.writeReg64 rt2 (decodeMemSizedPure .X64 false slice 8)
      have hrn0 : rb0.readGpr rnIdx = ea := by
        change (rb.writeGpr rnIdx ea).readGpr rnIdx = ea
        rw [MachineRegs.readGpr_writeGpr]
        have hf : (rnIdx == 31#5) = false := beq_false_of_ne hrn31
        simp [hf]
      have hbit : (1#32 <<< rnIdx.toNat).getLsbD rnIdx.toNat = true := by
        have hlt : rnIdx.toNat < 32 := rnIdx.isLt
        rw [BitVec.getLsbD_shiftLeft]; simp [hlt]
      have hlt31 : rnIdx.toNat < 31 := by
        have := rnIdx.isLt
        have : rnIdx.toNat ≠ 31 := fun heq => hrn31 (BitVec.eq_of_toNat_eq heq)
        omega
      have hm12 : GprMaskEq (1#32 <<< rnIdx.toNat) rb0 rb2 :=
        gprMaskEq_trans (gprMaskEq_writeReg64 _ hne1) (gprMaskEq_writeReg64 _ hne2)
      have hrn2 : rb2.readGpr rnIdx = ea := (hm12.1 rnIdx hlt31 hbit).trans hrn0
      refine ⟨rb2, ?_,
        gprMaskEq_trans (gprMaskEq_writeReg64 _ havn)
          (gprMaskEq_trans (gprMaskEq_writeReg64 _ hav1) (gprMaskEq_writeReg64 _ hav2)),
        (writeReg64_simd rb1 rt2 _).trans ((writeReg64_simd rb0 rt1 _).trans (writeReg64_simd rb (.gpr rnIdx) _)),
        hrn2⟩
      dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, MemWidth.bytes]
      rw [pc_add_4_succ]
      simp only [Bool.false_eq_true, ↓reduceIte, MachineRegs.readReg64, hea_rn,
        MachineRegs.writeReg, rb2, rb1, rb0])
    (by simp [evalMemReadEff?, pairMemWidth, evalAddrModePure, MachineRegs.readReg64, hea_rn]) rfl
  exact (hs.frame H).conseq (by sep_perm) (by sep_perm)

private theorem step_stp64_dst {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr ea : BitVec 64} {ws : List (BitVec 32)} {H : SepProp}
    {idx off n : Nat} {rt1 rt2 rn : Reg} {disp : BitVec 64}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.stp .W64 rt1 rt2 (.Offset rn disp)))
    (hsp : checkMemSPAligned (.stp .W64 rt1 rt2 (.Offset rn disp)) rb = true)
    (hea_rn : rb.readReg64 rn + disp = ea)
    (hea_off : ea = dstPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ n) (h64 : n ≤ 2 ^ 64) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (ptsToAny dstPtr n ∗ H))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)),
          .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
        regsOwn rb ∗ (ptsToAny dstPtr n ∗ H)) := by
  have hs := step_memWrite_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := dstPtr) (off := off) (totalLen := n) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (ct0 := ct0)
    (inst := .stp .W64 rt1 rt2 (.Offset rn disp))
    (newBs := encodeMemSizedPure .X64 (rb.readReg64 rt1) ++ encodeMemSizedPure .X64 (rb.readReg64 rt2))
    (rb' := rb) (effs := [.memWrite ea 8, .memWrite (ea + 8#64) 8])
    hbase hlen hidx hdec hsp
    (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hea_rn])
    hea_off (by simp [encodeMemSizedPure, leBytes64]; omega) h64
    (by simp [evalMemWriteEff?, pairMemWidth, evalAddrModePure, hea_rn])
  exact (hs.frame H).conseq (by sep_perm) (by sep_perm)

private theorem step_stp64_pre_dst {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr ea : BitVec 64} {ws : List (BitVec 32)} {H : SepProp}
    {idx off n : Nat} {rt1 rt2 rn : Reg} {disp : BitVec 64}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.stp .W64 rt1 rt2 (.PreIndex rn disp)))
    (hsp : checkMemSPAligned (.stp .W64 rt1 rt2 (.PreIndex rn disp)) rb = true)
    (hea_rn : rb.readReg64 rn + disp = ea)
    (hea_off : ea = dstPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ n) (h64 : n ≤ 2 ^ 64) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (ptsToAny dstPtr n ∗ H))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)),
          .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
        regsOwn (rb.writeReg64 rn ea) ∗ (ptsToAny dstPtr n ∗ H)) := by
  have hs := step_memWrite_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := dstPtr) (off := off) (totalLen := n) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (ct0 := ct0)
    (inst := .stp .W64 rt1 rt2 (.PreIndex rn disp))
    (newBs := encodeMemSizedPure .X64 (rb.readReg64 rt1) ++ encodeMemSizedPure .X64 (rb.readReg64 rt2))
    (rb' := rb.writeReg64 rn ea) (effs := [.memWrite ea 8, .memWrite (ea + 8#64) 8])
    hbase hlen hidx hdec hsp
    (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hea_rn])
    hea_off (by simp [encodeMemSizedPure, leBytes64]; omega) h64
    (by simp [evalMemWriteEff?, pairMemWidth, evalAddrModePure, hea_rn])
  exact (hs.frame H).conseq (by sep_perm) (by sep_perm)

private theorem memcpy_4len : 4 * memcpyWords.length ≤ 2 ^ 64 := by
  rw [memcpyWords_length]; omega

/-! ## 2. Aligned 64-Byte Copy Loop (`words 76..85`) & Epilogue (`words 86..98`) for `n > 128` -/

private theorem memcpy_loop_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64) :
    ∀ (iters rem off : Nat) (rb : MachineRegs) (ct0 : List Effect),
      0 < iters → 0 < rem → iters = (rem - 1) / 64 + 1 →
      off + rem + 128 = n →
      rb.x3 + 0x10#64 = dstPtr + BitVec.ofNat 64 off →
      rb.x1 + 0x10#64 = srcPtr + BitVec.ofNat 64 (off + 64) →
      rb.x2 = BitVec.ofNat 64 rem →
      ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 76))
        (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
        (base + BitVec.ofNat 64 (4 * 86))
        (ctCodeCtx base memcpyWords ∗
          ctTraceOwn (ct0 ++ memcpyLoopDelta base dstPtr srcPtr off iters) ∗
          (∃ₛ rb', ⌜GprMaskEq 0xfff80031#32 rb rb' ∧ rb'.simd = rb.simd ∧
            rb'.x3 + 0x10#64 = dstPtr + BitVec.ofNat 64 (off + 64 * iters)⌝ ∗ regsOwn rb') ∗
          (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)) := by
  intro iters
  induction iters with
  | zero => intro _ _ _ _ hpos; omega
  | succ k ih =>
    intro rem off rb ct0 _ hremPos hiters hinv hdstOff hsrcOff hx2
    have hlen : 4 * memcpyWords.length ≤ 2 ^ 64 := memcpy_4len
    have hn64 : n ≤ 2 ^ 64 := by omega
    have hd20 : rb.x3 + 0x20#64 = dstPtr + BitVec.ofNat 64 (off + 16) := by
      rw [show rb.x3 + 0x20#64 = (rb.x3 + 0x10#64) + 16#64 from (bv_add_two rb.x3 0x10#64 16#64).symm,
        hdstOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hd30 : rb.x3 + 0x30#64 = dstPtr + BitVec.ofNat 64 (off + 32) := by
      rw [show rb.x3 + 0x30#64 = (rb.x3 + 0x10#64) + 32#64 from (bv_add_two rb.x3 0x10#64 32#64).symm,
        hdstOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hd40 : rb.x3 + 0x40#64 = dstPtr + BitVec.ofNat 64 (off + 48) := by
      rw [show rb.x3 + 0x40#64 = (rb.x3 + 0x10#64) + 48#64 from (bv_add_two rb.x3 0x10#64 48#64).symm,
        hdstOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs20 : rb.x1 + 0x20#64 = srcPtr + BitVec.ofNat 64 (off + 80) := by
      rw [show rb.x1 + 0x20#64 = (rb.x1 + 0x10#64) + 16#64 from (bv_add_two rb.x1 0x10#64 16#64).symm,
        hsrcOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs30 : rb.x1 + 0x30#64 = srcPtr + BitVec.ofNat 64 (off + 96) := by
      rw [show rb.x1 + 0x30#64 = (rb.x1 + 0x10#64) + 32#64 from (bv_add_two rb.x1 0x10#64 32#64).symm,
        hsrcOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs40 : rb.x1 + 0x40#64 = srcPtr + BitVec.ofNat 64 (off + 112) := by
      rw [show rb.x1 + 0x40#64 = (rb.x1 + 0x10#64) + 48#64 from (bv_add_two rb.x1 0x10#64 48#64).symm,
        hsrcOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    -- idx 76: stp x6, x7, [x3, #0x10]
    refine (step_stp64_dst (idx := 76) (off := off) (rt1 := .x6) (rt2 := .x7) (rn := .x3) (disp := 0x10#64)
      (ea := dstPtr + BitVec.ofNat 64 off) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hdstOff]) rfl (by omega) hn64).bind ?_
    -- idx 77: ldp x6, x7, [x1, #0x10]
    refine bind_exists_reg (step_ldp64_src (idx := 77) (off := off + 64)
      (rt1 := .x6) (rt2 := .x7) (rn := .x1) (disp := 0x10#64) (ea := srcPtr + BitVec.ofNat 64 (off + 64))
      (keepMask := 0xfff8003f#32) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hsrcOff]) rfl (by omega) hsrc64
      (by decide) (by decide)) fun rb78 ⟨hm78, hsim78⟩ => ?_
    have hx1_78 : rb78.x1 = rb.x1 := gprMaskEq_readGpr hm78 1#5
    have hx2_78 : rb78.x2 = BitVec.ofNat 64 rem := (gprMaskEq_readGpr hm78 2#5).trans hx2
    have hx3_78 : rb78.x3 = rb.x3 := gprMaskEq_readGpr hm78 3#5
    -- idx 78: stp x8, x9, [x3, #0x20]
    refine (step_stp64_dst (idx := 78) (off := off + 16) (rt1 := .x8) (rt2 := .x9) (rn := .x3) (disp := 0x20#64)
      (ea := dstPtr + BitVec.ofNat 64 (off + 16)) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx3_78, hd20]) rfl (by omega) hn64).bind ?_
    -- idx 79: ldp x8, x9, [x1, #0x20]
    refine bind_exists_reg (step_ldp64_src (idx := 79) (off := off + 80)
      (rt1 := .x8) (rt2 := .x9) (rn := .x1) (disp := 0x20#64) (ea := srcPtr + BitVec.ofNat 64 (off + 80))
      (keepMask := 0xfff8003f#32) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1_78, hs20]) rfl (by omega) hsrc64
      (by decide) (by decide)) fun rb80 ⟨hm80, hsim80⟩ => ?_
    have hm78_80 := gprMaskEq_trans hm78 hm80
    have hsim78_80 : rb80.simd = rb.simd := hsim80.trans hsim78
    have hx1_80 : rb80.x1 = rb.x1 := (gprMaskEq_readGpr hm80 1#5).trans hx1_78
    have hx2_80 : rb80.x2 = BitVec.ofNat 64 rem := (gprMaskEq_readGpr hm80 2#5).trans hx2_78
    have hx3_80 : rb80.x3 = rb.x3 := (gprMaskEq_readGpr hm80 3#5).trans hx3_78
    -- idx 80: stp x10, x11, [x3, #0x30]
    refine (step_stp64_dst (idx := 80) (off := off + 32) (rt1 := .x10) (rt2 := .x11) (rn := .x3) (disp := 0x30#64)
      (ea := dstPtr + BitVec.ofNat 64 (off + 32)) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx3_80, hd30]) rfl (by omega) hn64).bind ?_
    -- idx 81: ldp x10, x11, [x1, #0x30]
    refine bind_exists_reg (step_ldp64_src (idx := 81) (off := off + 96)
      (rt1 := .x10) (rt2 := .x11) (rn := .x1) (disp := 0x30#64) (ea := srcPtr + BitVec.ofNat 64 (off + 96))
      (keepMask := 0xfff8003f#32) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1_80, hs30]) rfl (by omega) hsrc64
      (by decide) (by decide)) fun rb82 ⟨hm82, hsim82⟩ => ?_
    have hm78_82 := gprMaskEq_trans hm78_80 hm82
    have hsim78_82 : rb82.simd = rb.simd := hsim82.trans hsim78_80
    have hx1_82 : rb82.x1 = rb.x1 := (gprMaskEq_readGpr hm82 1#5).trans hx1_80
    have hx2_82 : rb82.x2 = BitVec.ofNat 64 rem := (gprMaskEq_readGpr hm82 2#5).trans hx2_80
    have hx3_82 : rb82.x3 = rb.x3 := (gprMaskEq_readGpr hm82 3#5).trans hx3_80
    -- idx 82: stp x12, x13, [x3, #0x40]!
    refine (step_stp64_pre_dst (idx := 82) (off := off + 48) (rt1 := .x12) (rt2 := .x13) (rn := .x3) (disp := 0x40#64)
      (ea := dstPtr + BitVec.ofNat 64 (off + 48)) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx3_82, hd40]) rfl (by omega) hn64).bind ?_
    let rb83 := rb82.writeReg64 .x3 (dstPtr + BitVec.ofNat 64 (off + 48))
    have hrb83_m : GprMaskEq 0xfff80037#32 rb82 rb83 := gprMaskEq_writeReg64 _ (by decide)
    have hrb83_sim : rb83.simd = rb.simd := (writeReg64_simd rb82 .x3 _).trans hsim78_82
    have hx1_83 : rb83.x1 = rb.x1 := (gprMaskEq_readGpr hrb83_m 1#5).trans hx1_82
    have hx2_83 : rb83.x2 = BitVec.ofNat 64 rem := (gprMaskEq_readGpr hrb83_m 2#5).trans hx2_82
    have hx3_83 : rb83.x3 = dstPtr + BitVec.ofNat 64 (off + 48) := rfl
    -- idx 83: ldp x12, x13, [x1, #0x40]!
    refine bind_exists_reg (step_ldp64_pre_src (idx := 83) (off := off + 112)
      (rt1 := .x12) (rt2 := .x13) (rnIdx := 1#5) (disp := 0x40#64) (ea := srcPtr + BitVec.ofNat 64 (off + 112))
      (keepMask := 0xfff8003d#32) hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
      (by change rb83.x1 + 0x40#64 = _; rw [hx1_83]; exact hs40) rfl (by omega) hsrc64
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      fun rb84 ⟨hm84, hsim84, hx1_84⟩ => ?_
    have hm_to_84 : GprMaskEq 0xfff80035#32 rb rb84 :=
      gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm78_82)
        (gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hrb83_m) (gprMaskEq_mono_sub (by decide) hm84))
    have hsim_84 : rb84.simd = rb.simd := hsim84.trans hrb83_sim
    have hx2_84 : rb84.x2 = BitVec.ofNat 64 rem := (gprMaskEq_readGpr hm84 2#5).trans hx2_83
    have hx3_84 : rb84.x3 = dstPtr + BitVec.ofNat 64 (off + 48) := (gprMaskEq_readGpr hm84 3#5).trans hx3_83
    -- idx 84: subs x2, x2, #0x40
    let ps84 := subPState (BitVec.ofNat 64 rem) 0x40#64
    let rb85 : MachineRegs := (rb84.writeReg64 .x2 (BitVec.ofNat 64 rem - 0x40#64)).setPState ps84
    refine (step_pure_heap (idx := 84) (inst := .addSubImm .W64 .SUBS .x2 .x2 0x40#12 false) (rb' := rb85)
      hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
      (by ct_eval; simp [hx2_84, ps84, rb85, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.setPState])
      (by decide) (by decide)).bind ?_
    have hhi_iff : ConditionHolds .HI ps84 = decide (0 < k) := by
      dsimp only [ps84]
      have h64c : (0x40#64 : BitVec 64).toNat = 64 := rfl
      rw [condHolds_hi_sub64, h64c, bv_ofNat64_toNat (by omega)]
      cases k with
      | zero => simp [show ¬(64 < rem) by omega]
      | succ m => simp [show 64 < rem by omega]
    have hm_84_85 : GprMaskEq 0xfff80031#32 rb84 rb85 :=
      gprMaskEq_trans (gprMaskEq_writeReg64 _ (by decide)) (gprMaskEq_refl _ _)
    have hm_to_85 : GprMaskEq 0xfff80031#32 rb rb85 :=
      gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm_to_84) hm_84_85
    have hsim_85 : rb85.simd = rb.simd :=
      (writeReg64_simd rb84 .x2 (BitVec.ofNat 64 rem - 0x40#64)).trans hsim_84
    have hdstNext : rb85.x3 + 0x10#64 = dstPtr + BitVec.ofNat 64 (off + 64) := by
      have hx3_85 : rb85.x3 = dstPtr + BitVec.ofNat 64 (off + 48) := by
        simpa [rb85, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.setPState] using hx3_84
      rw [hx3_85, BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    cases k with
    | zero =>
      refine reachesEffAt_post_trace
        ((step_condBr_heap (idx := 85) (taken := false) (inst := .bCond .HI 0xffffffffffffffdc#64)
          (nextPc := base + BitVec.ofNat 64 (4 * 86))
          hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
          (by simp [evalPureInstr?, rb85, MachineRegs.setPState, hhi_iff])
          (by simp [condBrTaken?, rb85, MachineRegs.setPState, hhi_iff])).conseq Entails.rfl
          (pack_regs_post ⟨hm_to_85, hsim_85, by simpa using hdstNext⟩)) ?_
      simp only [memcpyLoopDelta, List.append_assoc, List.append_nil]; rfl
    | succ m =>
      refine (step_condBr_heap (idx := 85) (taken := true) (inst := .bCond .HI 0xffffffffffffffdc#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 76))
        hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
        (by simp [evalPureInstr?, rb85, MachineRegs.setPState, hhi_iff])
        (by simp [condBrTaken?, rb85, MachineRegs.setPState, hhi_iff])).bind ?_
      have hremSub : BitVec.ofNat 64 rem - 0x40#64 = BitVec.ofNat 64 (rem - 64) :=
        bv_ofNat64_sub (by omega) (by omega)
      have hsrcNext : rb85.x1 + 0x10#64 = srcPtr + BitVec.ofNat 64 (off + 64 + 64) := by
        have hx1_85 : rb85.x1 = srcPtr + BitVec.ofNat 64 (off + 112) := by
          simpa [rb85, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.setPState, MachineRegs.readGpr] using hx1_84
        rw [hx1_85, BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      refine reachesEffAt_post_trace_conseq
        (ih (rem - 64) (off + 64) rb85 _
          (Nat.succ_pos m) (by omega) (by omega) (by omega) hdstNext hsrcNext
          (by simpa [rb85, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.setPState] using hremSub)) ?_ ?_
      · refine sepConj_mono_left _ ?_
        refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hsim', hx3'⟩ => ?_
        have hx3Eq : dstPtr + BitVec.ofNat 64 (off + 64 + 64 * (m + 1)) =
            dstPtr + BitVec.ofNat 64 (off + 64 * (m + 2)) := by
          congr 2; omega
        exact Entails.trans
          (pure_sepConj_intro_left ⟨gprMaskEq_trans hm_to_85 hm', hsim'.trans hsim_85, hx3'.trans hx3Eq⟩ Entails.rfl)
          (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')
      · simp only [memcpyLoopDelta, Nat.zero_lt_succ, decide_true, List.append_assoc]; rfl

private theorem memcpy_tail_gt128_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n offEnd : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (hgt : 128 < n)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hendOff : rb.x3 + 0x10#64 = dstPtr + BitVec.ofNat 64 offEnd) (hoffBnd : offEnd + 64 ≤ n)
    (hx0 : rb.x0 = dstPtr)
    (hx4 : rb.x4 = srcPtr + BitVec.ofNat 64 n) (hx5 : rb.x5 = dstPtr + BitVec.ofNat 64 n) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 86))
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
      rb.x30
      (ctCodeCtx base memcpyWords ∗
        ctTraceOwn (ct0 ++
          [Effect.pc (base + 344#64),
            .memRead (srcPtr + BitVec.ofNat 64 (n - 64)) 8,
            .memRead (srcPtr + BitVec.ofNat 64 (n - 64) + 8#64) 8,
           Effect.pc (base + 348#64),
            .memWrite (dstPtr + BitVec.ofNat 64 offEnd) 8,
            .memWrite (dstPtr + BitVec.ofNat 64 offEnd + 8#64) 8,
           Effect.pc (base + 352#64),
            .memRead (srcPtr + BitVec.ofNat 64 (n - 48)) 8,
            .memRead (srcPtr + BitVec.ofNat 64 (n - 48) + 8#64) 8,
           Effect.pc (base + 356#64),
            .memWrite (dstPtr + BitVec.ofNat 64 (offEnd + 16)) 8,
            .memWrite (dstPtr + BitVec.ofNat 64 (offEnd + 16) + 8#64) 8,
           Effect.pc (base + 360#64),
            .memRead (srcPtr + BitVec.ofNat 64 (n - 32)) 8,
            .memRead (srcPtr + BitVec.ofNat 64 (n - 32) + 8#64) 8,
           Effect.pc (base + 364#64),
            .memWrite (dstPtr + BitVec.ofNat 64 (offEnd + 32)) 8,
            .memWrite (dstPtr + BitVec.ofNat 64 (offEnd + 32) + 8#64) 8,
           Effect.pc (base + 368#64),
            .memRead (srcPtr + BitVec.ofNat 64 (n - 16)) 8,
            .memRead (srcPtr + BitVec.ofNat 64 (n - 16) + 8#64) 8,
           Effect.pc (base + 372#64),
            .memWrite (dstPtr + BitVec.ofNat 64 (offEnd + 48)) 8,
            .memWrite (dstPtr + BitVec.ofNat 64 (offEnd + 48) + 8#64) 8,
           Effect.pc (base + 376#64),
            .memWrite (dstPtr + BitVec.ofNat 64 (n - 64)) 8,
            .memWrite (dstPtr + BitVec.ofNat 64 (n - 64) + 8#64) 8,
           Effect.pc (base + 380#64),
            .memWrite (dstPtr + BitVec.ofNat 64 (n - 48)) 8,
            .memWrite (dstPtr + BitVec.ofNat 64 (n - 48) + 8#64) 8,
           Effect.pc (base + 384#64),
            .memWrite (dstPtr + BitVec.ofNat 64 (n - 32)) 8,
            .memWrite (dstPtr + BitVec.ofNat 64 (n - 32) + 8#64) 8,
           Effect.pc (base + 388#64),
            .memWrite (dstPtr + BitVec.ofNat 64 (n - 16)) 8,
            .memWrite (dstPtr + BitVec.ofNat 64 (n - 16) + 8#64) 8,
           Effect.pc (base + 392#64)]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)) := by
  have hlen : 4 * memcpyWords.length ≤ 2 ^ 64 := memcpy_4len
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hsrc64m := bv_add_neg_nat srcPtr 0xffffffffffffffc0#64 n 64 (by decide) (by omega) (by omega)
  have hsrc48m := bv_add_neg_nat srcPtr 0xffffffffffffffd0#64 n 48 (by decide) (by omega) (by omega)
  have hsrc32m := bv_add_neg_nat srcPtr 0xffffffffffffffe0#64 n 32 (by decide) (by omega) (by omega)
  have hsrc16m := bv_add_neg_nat srcPtr 0xfffffffffffffff0#64 n 16 (by decide) (by omega) (by omega)
  have hdst64m := bv_add_neg_nat dstPtr 0xffffffffffffffc0#64 n 64 (by decide) (by omega) (by omega)
  have hdst48m := bv_add_neg_nat dstPtr 0xffffffffffffffd0#64 n 48 (by decide) (by omega) (by omega)
  have hdst32m := bv_add_neg_nat dstPtr 0xffffffffffffffe0#64 n 32 (by decide) (by omega) (by omega)
  have hdst16m := bv_add_neg_nat dstPtr 0xfffffffffffffff0#64 n 16 (by decide) (by omega) (by omega)
  have he20 : rb.x3 + 0x20#64 = dstPtr + BitVec.ofNat 64 (offEnd + 16) := by
    rw [show rb.x3 + 0x20#64 = (rb.x3 + 0x10#64) + 16#64 from (bv_add_two rb.x3 0x10#64 16#64).symm,
      hendOff, BitVec.add_assoc, ← BitVec.ofNat_add]
  have he30 : rb.x3 + 0x30#64 = dstPtr + BitVec.ofNat 64 (offEnd + 32) := by
    rw [show rb.x3 + 0x30#64 = (rb.x3 + 0x10#64) + 32#64 from (bv_add_two rb.x3 0x10#64 32#64).symm,
      hendOff, BitVec.add_assoc, ← BitVec.ofNat_add]
  have he40 : rb.x3 + 0x40#64 = dstPtr + BitVec.ofNat 64 (offEnd + 48) := by
    rw [show rb.x3 + 0x40#64 = (rb.x3 + 0x10#64) + 48#64 from (bv_add_two rb.x3 0x10#64 48#64).symm,
      hendOff, BitVec.add_assoc, ← BitVec.ofNat_add]
  -- idx 86: ldp x14, x15, [x4, #-0x40]
  refine bind_exists_reg (step_ldp64_src (idx := 86) (off := n - 64)
    (rt1 := .x14) (rt2 := .x15) (rn := .x4) (disp := 0xffffffffffffffc0#64)
    (ea := srcPtr + BitVec.ofNat 64 (n - 64)) (keepMask := 0xfff80039#32)
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4, hsrc64m]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb87 ⟨hm87, hsim87⟩ => ?_
  have hx3_87 : rb87.x3 = rb.x3 := gprMaskEq_readGpr hm87 3#5
  have hx4_87 : rb87.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm87 4#5).trans hx4
  -- idx 87: stp x6, x7, [x3, #0x10]
  refine (step_stp64_dst (idx := 87) (off := offEnd) (rt1 := .x6) (rt2 := .x7) (rn := .x3) (disp := 0x10#64)
    (ea := dstPtr + BitVec.ofNat 64 offEnd) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx3_87, hendOff]) rfl (by omega) hn64).bind ?_
  -- idx 88: ldp x6, x7, [x4, #-0x30]
  refine bind_exists_reg (step_ldp64_src (idx := 88) (off := n - 48)
    (rt1 := .x6) (rt2 := .x7) (rn := .x4) (disp := 0xffffffffffffffd0#64)
    (ea := srcPtr + BitVec.ofNat 64 (n - 48)) (keepMask := 0xfff80039#32)
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4_87, hsrc48m]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb89 ⟨hm89, hsim89⟩ => ?_
  have hm_89 := gprMaskEq_trans hm87 hm89
  have hsim_89 : rb89.simd = rb.simd := hsim89.trans hsim87
  have hx3_89 : rb89.x3 = rb.x3 := gprMaskEq_readGpr hm_89 3#5
  have hx4_89 : rb89.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_89 4#5).trans hx4
  -- idx 89: stp x8, x9, [x3, #0x20]
  refine (step_stp64_dst (idx := 89) (off := offEnd + 16) (rt1 := .x8) (rt2 := .x9) (rn := .x3) (disp := 0x20#64)
    (ea := dstPtr + BitVec.ofNat 64 (offEnd + 16)) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx3_89, he20]) rfl (by omega) hn64).bind ?_
  -- idx 90: ldp x8, x9, [x4, #-0x20]
  refine bind_exists_reg (step_ldp64_src (idx := 90) (off := n - 32)
    (rt1 := .x8) (rt2 := .x9) (rn := .x4) (disp := 0xffffffffffffffe0#64)
    (ea := srcPtr + BitVec.ofNat 64 (n - 32)) (keepMask := 0xfff80039#32)
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4_89, hsrc32m]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb91 ⟨hm91, hsim91⟩ => ?_
  have hm_91 := gprMaskEq_trans hm_89 hm91
  have hsim_91 : rb91.simd = rb.simd := hsim91.trans hsim_89
  have hx3_91 : rb91.x3 = rb.x3 := gprMaskEq_readGpr hm_91 3#5
  have hx4_91 : rb91.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_91 4#5).trans hx4
  -- idx 91: stp x10, x11, [x3, #0x30]
  refine (step_stp64_dst (idx := 91) (off := offEnd + 32) (rt1 := .x10) (rt2 := .x11) (rn := .x3) (disp := 0x30#64)
    (ea := dstPtr + BitVec.ofNat 64 (offEnd + 32)) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx3_91, he30]) rfl (by omega) hn64).bind ?_
  -- idx 92: ldp x10, x11, [x4, #-0x10]
  refine bind_exists_reg (step_ldp64_src (idx := 92) (off := n - 16)
    (rt1 := .x10) (rt2 := .x11) (rn := .x4) (disp := 0xfffffffffffffff0#64)
    (ea := srcPtr + BitVec.ofNat 64 (n - 16)) (keepMask := 0xfff80039#32)
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4_91, hsrc16m]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb93 ⟨hm93, hsim93⟩ => ?_
  have hm_93 := gprMaskEq_trans hm_91 hm93
  have hsim_93 : rb93.simd = rb.simd := hsim93.trans hsim_91
  have hx0_93 : rb93.x0 = dstPtr := (gprMaskEq_readGpr hm_93 0#5).trans hx0
  have hx3_93 : rb93.x3 = rb.x3 := gprMaskEq_readGpr hm_93 3#5
  have hx5_93 : rb93.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_93 5#5).trans hx5
  have hx30_93 : rb93.x30 = rb.x30 := gprMaskEq_readGpr hm_93 30#5
  -- idx 93..97: 5 consecutive stp to dstPtr, then idx 98: ret
  refine (step_stp64_dst (idx := 93) (off := offEnd + 48) (rt1 := .x12) (rt2 := .x13) (rn := .x3) (disp := 0x40#64)
    (ea := dstPtr + BitVec.ofNat 64 (offEnd + 48)) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx3_93, he40]) rfl (by omega) hn64).bind ?_
  refine (step_stp64_dst (idx := 94) (off := n - 64) (rt1 := .x14) (rt2 := .x15) (rn := .x5)
    (disp := 0xffffffffffffffc0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 64))
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_93, hdst64m]) rfl (by omega) hn64).bind ?_
  refine (step_stp64_dst (idx := 95) (off := n - 48) (rt1 := .x6) (rt2 := .x7) (rn := .x5)
    (disp := 0xffffffffffffffd0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 48))
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_93, hdst48m]) rfl (by omega) hn64).bind ?_
  refine (step_stp64_dst (idx := 96) (off := n - 32) (rt1 := .x8) (rt2 := .x9) (rn := .x5)
    (disp := 0xffffffffffffffe0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 32))
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_93, hdst32m]) rfl (by omega) hn64).bind ?_
  refine (step_stp64_dst (idx := 97) (off := n - 16) (rt1 := .x10) (rt2 := .x11) (rn := .x5)
    (disp := 0xfffffffffffffff0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 16))
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_93, hdst16m]) rfl (by omega) hn64).bind ?_
  refine reachesEffAt_post_trace
    ((step_ret_heap (idx := 98) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) hx30_93).conseq
      Entails.rfl (pack_regs_post ⟨gprMaskEq_to_callee hm_93, hsim_93, hx0_93⟩)) ?_
  simp only [List.append_assoc]; rfl

private theorem memcpy_gt128_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb3 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (hgt : 128 < n)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb3.x0 = dstPtr) (hx1 : rb3.x1 = srcPtr) (hx2 : rb3.x2 = BitVec.ofNat 64 n)
    (hx4 : rb3.x4 = srcPtr + BitVec.ofNat 64 n) (hx5 : rb3.x5 = dstPtr + BitVec.ofNat 64 n) :
    let ct3 := (ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch true]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 64))
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct3 ∗ regsOwn rb3 ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
      rb3.x30
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb3 rb' ∧ rb'.simd = rb3.simd ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)) := by
  intro ct3
  have hlen : 4 * memcpyWords.length ≤ 2 ^ 64 := memcpy_4len
  have hn64 : n ≤ 2 ^ 64 := by omega
  let r := dstPtr.toNat % 16
  have hrLt : r < 16 := Nat.mod_lt _ (by decide)
  let a16 := dstPtr &&& 0xfffffffffffffff0#64
  let s16 := srcPtr - BitVec.ofNat 64 r
  let a := 16 - r
  have ha16_eq : a16 = dstPtr - BitVec.ofNat 64 r := bv_and_align16_eq_sub dstPtr
  have ha16_off : a16 + 0x10#64 = dstPtr + BitVec.ofNat 64 a := by
    rw [ha16_eq]; exact bv_sub_mod16_add dstPtr r 16 (by omega) (by decide)
  have hs16_10 : s16 + 0x10#64 = srcPtr + BitVec.ofNat 64 a :=
    bv_sub_mod16_add srcPtr r 16 (by omega) (by decide)
  have hs16_20 : s16 + 0x20#64 = srcPtr + BitVec.ofNat 64 (a + 16) := by
    have := bv_sub_mod16_add srcPtr r 32 (by omega) (by decide)
    simpa [a, show 32 - r = 16 - r + 16 by omega] using this
  have hs16_30 : s16 + 0x30#64 = srcPtr + BitVec.ofNat 64 (a + 32) := by
    have := bv_sub_mod16_add srcPtr r 48 (by omega) (by decide)
    simpa [a, show 48 - r = 16 - r + 32 by omega] using this
  have hs16_40 : s16 + 0x40#64 = srcPtr + BitVec.ofNat 64 (a + 48) := by
    have := bv_sub_mod16_add srcPtr r 64 (by omega) (by decide)
    simpa [a, show 64 - r = 16 - r + 48 by omega] using this
  -- idx 64: ldp x12, x13, [x1]
  refine bind_exists_reg (step_ldp64_src (idx := 64) (off := 0)
    (rt1 := .x12) (rt2 := .x13) (rn := .x1) (disp := 0#64) (ea := srcPtr) (keepMask := 0xfff80037#32)
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1]) (by simp) (by omega) hsrc64
    (by decide) (by decide)) fun rb65 ⟨hm65, hsim65⟩ => ?_
  have hx0_65 : rb65.x0 = dstPtr := (gprMaskEq_readGpr hm65 0#5).trans hx0
  have hx1_65 : rb65.x1 = srcPtr := (gprMaskEq_readGpr hm65 1#5).trans hx1
  have hx2_65 : rb65.x2 = BitVec.ofNat 64 n := (gprMaskEq_readGpr hm65 2#5).trans hx2
  have hx4_65 : rb65.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm65 4#5).trans hx4
  have hx5_65 : rb65.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm65 5#5).trans hx5
  -- idx 65..68
  let rb69 : MachineRegs := { rb65 with
    x14 := BitVec.ofNat 64 r, x3 := a16, x1 := s16, x2 := BitVec.ofNat 64 (n + r) }
  refine (step_pureSeq_heap (idx := 65) (n := 4)
    (instrs := [.logicalImm .W64 .AND .x14 .x0 0xf#64,
      .logicalImm .W64 .AND .x3 .x0 0xfffffffffffffff0#64,
      .addSubShift .W64 .SUB .x1 .x1 .x14 .LSL 0,
      .addSubShift .W64 .ADD .x2 .x2 .x14 .LSL 0]) (rb' := rb69)
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
    (by ct_eval; simp [hx0_65, hx1_65, hx2_65, bv_and15_eq_mod16, ← BitVec.ofNat_add, r, a16, s16, rb69])).bind ?_
  -- idx 69: ldp x6, x7, [x1, #0x10]
  refine bind_exists_reg (step_ldp64_src (idx := 69) (off := a)
    (rt1 := .x6) (rt2 := .x7) (rn := .x1) (disp := 0x10#64) (ea := srcPtr + BitVec.ofNat 64 a)
    (keepMask := 0xfff8003f#32) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb69, hs16_10]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb70 ⟨hm70, hsim70⟩ => ?_
  have hx0_70 : rb70.x0 = dstPtr := (gprMaskEq_readGpr hm70 0#5).trans hx0_65
  have hx1_70 : rb70.x1 = s16 := gprMaskEq_readGpr hm70 1#5
  -- idx 70: stp x12, x13, [x0]
  refine (step_stp64_dst (idx := 70) (off := 0) (rt1 := .x12) (rt2 := .x13) (rn := .x0) (disp := 0#64)
    (ea := dstPtr) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0_70]) (by simp) (by omega) hn64).bind ?_
  -- idx 71: ldp x8, x9, [x1, #0x20]
  refine bind_exists_reg (step_ldp64_src (idx := 71) (off := a + 16)
    (rt1 := .x8) (rt2 := .x9) (rn := .x1) (disp := 0x20#64) (ea := srcPtr + BitVec.ofNat 64 (a + 16))
    (keepMask := 0xfff8003f#32) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1_70, hs16_20]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb72 ⟨hm72, hsim72⟩ => ?_
  have hm_72 := gprMaskEq_trans hm70 hm72
  have hx1_72 : rb72.x1 = s16 := (gprMaskEq_readGpr hm72 1#5).trans hx1_70
  -- idx 72: ldp x10, x11, [x1, #0x30]
  refine bind_exists_reg (step_ldp64_src (idx := 72) (off := a + 32)
    (rt1 := .x10) (rt2 := .x11) (rn := .x1) (disp := 0x30#64) (ea := srcPtr + BitVec.ofNat 64 (a + 32))
    (keepMask := 0xfff8003f#32) hbase hlen (by rw [memcpyWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1_72, hs16_30]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb73 ⟨hm73, hsim73⟩ => ?_
  have hm_73 := gprMaskEq_trans hm_72 hm73
  have hx1_73 : rb73.x1 = s16 := (gprMaskEq_readGpr hm73 1#5).trans hx1_72
  -- idx 73: ldp x12, x13, [x1, #0x40]!
  refine bind_exists_reg (step_ldp64_pre_src (idx := 73) (off := a + 48)
    (rt1 := .x12) (rt2 := .x13) (rnIdx := 1#5) (disp := 0x40#64) (ea := srcPtr + BitVec.ofNat 64 (a + 48))
    (keepMask := 0xfff8003d#32) hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
    (by simpa [MachineRegs.readGpr, hx1_73] using hs16_40) rfl (by omega) hsrc64
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    fun rb74 ⟨hm74, hsim74, hx1_74⟩ => ?_
  have hm_69_74 : GprMaskEq 0xfff8003d#32 rb69 rb74 :=
    gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm_73) hm74
  have hsim_74 : rb74.simd = rb3.simd :=
    hsim74.trans (hsim73.trans (hsim72.trans (hsim70.trans hsim65)))
  have hx0_74 : rb74.x0 = dstPtr := (gprMaskEq_readGpr hm_69_74 0#5).trans hx0_65
  have hx2_74 : rb74.x2 = BitVec.ofNat 64 (n + r) := gprMaskEq_readGpr hm_69_74 2#5
  have hx3_74 : rb74.x3 = a16 := gprMaskEq_readGpr hm_69_74 3#5
  have hx4_74 : rb74.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_69_74 4#5).trans hx4_65
  have hx5_74 : rb74.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_69_74 5#5).trans hx5_65
  -- idx 74: subs x2, x2, #0x90
  let ps74 := subPState (BitVec.ofNat 64 (n + r)) 0x90#64
  let rb75 : MachineRegs := { rb74 with x2 := BitVec.ofNat 64 (n + r) - 0x90#64, pstate := ps74 }
  refine (step_pure_heap (idx := 74) (inst := .addSubImm .W64 .SUBS .x2 .x2 0x90#12 false) (rb' := rb75)
    hbase hlen (by rw [memcpyWords_length]; decide) (by decide) (by ct_eval; simp [hx2_74, ps74, rb75])
    (by decide) (by decide)).bind ?_
  have hls_iff : ConditionHolds .LS ps74 = decide (n + r ≤ 144) := by
    dsimp only [ps74]
    have h144 : (0x90#64 : BitVec 64).toNat = 144 := rfl
    rw [condHolds_ls_sub64, h144, bv_ofNat64_toNat (by omega)]
  have hm_65_69 : GprMaskEq 0xfff80000#32 rb65 rb69 :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hm_74_75 : GprMaskEq 0xfff80000#32 rb74 rb75 :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hm_3_75 : GprMaskEq 0xfff80000#32 rb3 rb75 :=
    gprMaskEq_trans (gprMaskEq_to_callee hm65)
      (gprMaskEq_trans hm_65_69 (gprMaskEq_trans (gprMaskEq_to_callee hm_69_74) hm_74_75))
  have hx30_75 : rb75.x30 = rb3.x30 := gprMaskEq_readGpr hm_3_75 30#5
  by_cases hle144 : n + r ≤ 144
  · refine (step_condBr_heap (idx := 75) (taken := true) (inst := .bCond .LS 0x2c#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 86))
      hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, rb75, hls_iff, hle144])
      (by simp [condBrTaken?, rb75, hls_iff, hle144])).bind ?_
    rw [← hx30_75]
    refine reachesEffAt_post_trace_conseq
      (memcpy_tail_gt128_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (srcPtr := srcPtr)
        (n := n) (offEnd := a) (dqSrc := dqSrc) (srcBs := srcBs) (rb := rb75)
        hbase hn hgt hsrcLen hsrc64 (by simpa [rb75, hx3_74] using ha16_off) (by omega)
        hx0_74 hx4_74 hx5_74) ?_ ?_
    · refine sepConj_mono_left _ ?_
      refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hsim', hx0'⟩ => ?_
      exact Entails.trans
        (pure_sepConj_intro_left ⟨gprMaskEq_trans hm_3_75 hm', hsim'.trans hsim_74, hx0'⟩ Entails.rfl)
        (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')
    · have hle144' : n + dstPtr.toNat % 16 ≤ 144 := hle144
      dsimp only [ct3, memcpyCtDelta, a, r]
      simp only [hgt, hle144', ↓reduceIte, decide_true, Nat.mul_zero, Nat.add_zero,
        memcpyLoopDelta, List.append_nil, List.append_assoc]; rfl
  · let rem0 := n + r - 144
    let iters := (n + r - 145) / 64 + 1
    have hremSub : BitVec.ofNat 64 (n + r) - 0x90#64 = BitVec.ofNat 64 rem0 :=
      bv_ofNat64_sub (by omega) (by omega)
    refine (step_condBr_heap (idx := 75) (taken := false) (inst := .bCond .LS 0x2c#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 76))
      hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, rb75, hls_iff, hle144])
      (by simp [condBrTaken?, rb75, hls_iff, hle144])).bind ?_
    have hs16_loop : rb75.x1 + 0x10#64 = srcPtr + BitVec.ofNat 64 (a + 64) := by
      have hx1_75 : rb75.x1 = srcPtr + BitVec.ofNat 64 (a + 48) := by
        simpa [rb75, MachineRegs.readGpr] using hx1_74
      rw [hx1_75, BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    refine bind_exists_reg (memcpy_loop_ct (onExit := onExit) (base := base) (dstPtr := dstPtr)
      (srcPtr := srcPtr) (n := n) (dqSrc := dqSrc) (srcBs := srcBs) hbase hn hsrcLen hsrc64
      iters rem0 a rb75 _
      (by dsimp only [iters]; omega) (by dsimp only [rem0]; omega)
      (by dsimp only [iters, rem0]; omega) (by dsimp only [rem0, a]; omega)
      (by simpa [rb75, hx3_74] using ha16_off) hs16_loop
      (by simpa [rb75] using hremSub)) fun rb86 ⟨hm86, hsim86, hx3_86⟩ => ?_
    have hx0_86 : rb86.x0 = dstPtr := (gprMaskEq_readGpr hm86 0#5).trans hx0_74
    have hx4_86 : rb86.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm86 4#5).trans hx4_74
    have hx5_86 : rb86.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm86 5#5).trans hx5_74
    have hx30_86 : rb86.x30 = rb3.x30 := (gprMaskEq_readGpr hm86 30#5).trans hx30_75
    have hoffBnd : (a + 64 * iters) + 64 ≤ n := by
      dsimp only [iters, a]; omega
    rw [← hx30_86]
    refine reachesEffAt_post_trace_conseq
      (memcpy_tail_gt128_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (srcPtr := srcPtr)
        (n := n) (offEnd := a + 64 * iters) (dqSrc := dqSrc) (srcBs := srcBs) (rb := rb86)
        hbase hn hgt hsrcLen hsrc64 hx3_86 hoffBnd hx0_86 hx4_86 hx5_86) ?_ ?_
    · refine sepConj_mono_left _ ?_
      refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hsim', hx0'⟩ => ?_
      exact Entails.trans
        (pure_sepConj_intro_left ⟨gprMaskEq_trans (gprMaskEq_trans hm_3_75 (gprMaskEq_to_callee hm86)) hm',
          hsim'.trans (hsim86.trans hsim_74), hx0'⟩ Entails.rfl)
        (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')
    · have hle144' : ¬(n + dstPtr.toNat % 16 ≤ 144) := hle144
      dsimp only [ct3, memcpyCtDelta, iters, a, r]
      simp only [hgt, hle144', ↓reduceIte, decide_true, decide_false, List.append_assoc]; rfl

/-! ## 3. Unified Full-Length `memcpy` Contracts (`0 ≤ n ≤ 2 ^ 24`) -/

/-- Full-length constant-time `memcpy(dstPtr, srcPtr, n)` (`0 ≤ n ≤ 2 ^ 24`, 0 B stack) over any
    fractional/discarded source `ptsTo srcPtr dqSrc srcBs` (`n ≤ srcBs.length`). -/
public theorem memcpy_ptsTo_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)
      rb.x30
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) := by
  by_cases hgt128 : 128 < n
  · have hlen : 4 * memcpyWords.length ≤ 2 ^ 64 := memcpy_4len
    have h0eq : base + BitVec.ofNat 64 (4 * 0) = base := by simp
    conv => arg 2; rw [← h0eq]
    refine ReachesEffAt.conseq
      (P := ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
      (Q := ctCodeCtx base memcpyWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
      (by sep_perm) ?_ (by sep_perm)
    let rb3 : MachineRegs := { rb with
      x4 := srcPtr + BitVec.ofNat 64 n,
      x5 := dstPtr + BitVec.ofNat 64 n,
      pstate := subPState (BitVec.ofNat 64 n) 0x80#64 }
    refine (step_pureSeq_heap (idx := 0) (n := 3)
      (instrs := [.addSubShift .W64 .ADD .x4 .x1 .x2 .LSL 0,
        .addSubShift .W64 .ADD .x5 .x0 .x2 .LSL 0,
        .addSubImm .W64 .SUBS .xzr .x2 0x80#12 false]) (rb' := rb3)
      hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
      (by ct_eval; simp [hx0, hx1, hx2, rb3])).bind ?_
    have hhi80 : ConditionHolds .HI rb3.pstate = true := by
      dsimp only [rb3]
      have h128 : (0x80#64 : BitVec 64).toNat = 128 := rfl
      rw [condHolds_hi_sub64, h128, bv_ofNat64_toNat (by omega)]
      simp [hgt128]
    have hrb3_cal : GprMaskEq 0xfff80000#32 rb rb3 :=
      gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine (step_condBr_heap (idx := 3) (taken := true) (inst := .bCond .HI 0xf4#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 64))
      hbase hlen (by rw [memcpyWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, hhi80])
      (by simp [condBrTaken?, hhi80])).bind ?_
    refine (memcpy_gt128_ct (rb3 := rb3) (ct0 := ct0) hbase hn hgt128 hsrcLen hsrc64
      hx0 hx1 hx2 rfl rfl).conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨h', hs', hx'⟩ => ?_
    exact Entails.trans
      (pure_sepConj_intro_left ⟨gprMaskEq_trans hrb3_cal h', hs', hx'⟩ Entails.rfl)
      (sepExists_intro (Φ := fun r => ⌜GprMaskEq 0xfff80000#32 rb r ∧ r.simd = rb.simd ∧ r.x0 = dstPtr⌝ ∗ regsOwn r) rb')
  · have htake : memcpyWords.take 64 = memcpySmallWords := rfl
    have hsm := memcpySmall_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (n := n) (dqSrc := dqSrc) (srcBs := srcBs)
      (rb := rb) (ct0 := ct0) hbase (by omega) hsrcLen hsrc64 hx0 hx1 hx2
    rw [← htake] at hsm
    exact lift_ctCodeCtx_take memcpy_4len hsm

/-- Full-length constant-time `memcpy(dstPtr, srcPtr, n)` (`0 ≤ n ≤ 2 ^ 24`, 0 B stack) for a
    read-only (`.discarded`) source buffer `ptsTo srcPtr .discarded srcBs`. -/
public theorem memcpy_ro_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .discarded srcBs)
      rb.x30
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .discarded srcBs) :=
  memcpy_ptsTo_reachesEff_ct hbase hn hsrcLen hsrc64 hx0 hx1 hx2

/-- Full-length constant-time `memcpy(dstPtr, srcPtr, n)` (`0 ≤ n ≤ 2 ^ 24`, 0 B stack) for
    disjoint `ptsToAny dstPtr n ∗ ptsToAny srcPtr n`. -/
public theorem memcpy_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n)
      rb.x30
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n) := by
  refine ReachesEffAt.conseq (P := ∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .full srcBs)) ?_ ?_ Entails.rfl
  · refine Entails.trans (by sep_perm :
        _ ⊢ ptsToAny srcPtr n ∗
          (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) ?_
    have hsplit : (ptsToAny srcPtr n ∗
        (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) =
      ((∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗ ptsTo srcPtr .full srcBs) ∗
        (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) := rfl
    rw [hsplit, sepExists_sepConj_left]
    refine sepExists_elim fun srcBs =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hlen => ?_)
    exact Entails.trans (pure_sepConj_intro_left hlen (by sep_perm))
      (sepExists_intro (Φ := fun b => ⌜b.length = n⌝ ∗ _) srcBs)
  · refine ReachesEffAt.exists_left fun srcBs => ReachesEffAt.pure_left fun hlen => ?_
    have hcore := memcpy_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (n := n) (dqSrc := .full) (srcBs := srcBs)
      (rb := rb) (ct0 := ct0) hbase hn (by omega) (by omega) hx0 hx1 hx2
    refine hcore.conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [← hlen]
    exact ptsTo_to_ptsToAny srcPtr srcBs

/-- AAPCS64 `.sysv` `CalleeSavedPreservedFor` corollary of `memcpy_ptsTo_reachesEff_ct`. -/
public theorem memcpy_ct_ok {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)
      rb.x30
      (ctCodeCtx base memcpyWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb' ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) := by
  refine (memcpy_ptsTo_reachesEff_ct hbase hn hsrcLen hsrc64 hx0 hx1 hx2).conseq Entails.rfl ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm, hsim, hx0'⟩ => ?_
  exact Entails.trans
    (pure_sepConj_intro_left
      ⟨calleeSavedPreservedFor_sysv_of_masks hm (vregMaskEq_of_simd_eq hsim), hx0'⟩ Entails.rfl)
    (sepExists_intro
      (Φ := fun r => ⌜CalleeSavedPreservedFor .sysv rb r ∧ r.x0 = dstPtr⌝ ∗ regsOwn r) rb')

end VerifiedLibraries.Musl.Ct
