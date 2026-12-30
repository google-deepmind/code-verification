/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.MemcpyDelta
import VerifiedLibraries.Musl.Proofs.Ct.Step

/-!
# Small-Buffer Constant-Time Contracts for Musl `memcpy` (`VerifiedLibraries.Musl.Proofs.Ct.MemcpySmall`)

Position-independent strict-`FEAT_DIT` (`ReachesEffAt` / `ctTraceOwn`) constant-time contracts for
musl 1.2.5 AArch64 `memcpy` on small buffers (0 B stack, preserving `0xfff80000#32` and
`rb'.simd = rb.simd`, returning `rb'.x0 = dstPtr`):
- `memcpyLe32_ptsTo_reachesEff_ct` / `memcpyLe32_reachesEff_ct`: `n ≤ 32` over the 35-word prefix
  `memcpyLe32Words` (regimes `0`, `1..3`, `4..7`, `8..15`, `16..32`);
- `memcpySmall_ptsTo_reachesEff_ct` / `memcpySmall_ro_reachesEff_ct` / `memcpySmall_reachesEff_ct`:
  `n ≤ 128` over the 64-word prefix `memcpySmallWords` (reusing `memcpyLe32` via `ctCodeCtx_take`
  for `n ≤ 32`, and stepping words `36..62` for `33..64`, `65..96`, and `97..128`).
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

private theorem gprMaskEq_writeReg {keepMask : BitVec 32} {rb : MachineRegs} {w : Width}
    {rd : Reg} (v : BitVec 64) (hav : regAvoidsMask keepMask rd = true) :
    GprMaskEq keepMask rb (rb.writeReg w rd v) := by
  cases w <;> exact gprMaskEq_writeReg64 _ hav

private theorem gprMaskEq_to_callee {mask : BitVec 32} {rb rb' : MachineRegs}
    (hm : GprMaskEq mask rb rb')
    (hsub : (0xfff80000#32 : BitVec 32) &&& ~~~mask = 0#32 := by decide) :
    GprMaskEq 0xfff80000#32 rb rb' :=
  gprMaskEq_mono_sub hsub hm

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

private theorem bv_ofNat64_getElem_eq_testBit (n b : Nat) (hb : b < 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n)[b]'hb = n.testBit b := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv_ushiftRight_ofNat (m k : Nat) (hm : m < 2 ^ 64) :
    (BitVec.ofNat 64 m) >>> k = BitVec.ofNat 64 (m / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm)]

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

private theorem step_ldr_src {onExit : ProcessOutcome → List Effect → Prop}
    {base srcPtr ea : BitVec 64} {ws : List (BitVec 32)} {H : SepProp}
    {idx off : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {w : Width} {sz : MemWidth} {rt : Reg} {addr : AddrMode} {keepMask : BitVec 32}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ldr w sz false rt addr))
    (hsp : checkMemSPAligned (.ldr w sz false rt addr) rb = true)
    (haddr : evalAddrModePure rb addr = (ea, none))
    (hea_off : ea = srcPtr + BitVec.ofNat 64 off)
    (hbnd : off + sz.bytes ≤ srcBs.length) (h64 : srcBs.length ≤ 2 ^ 64)
    (hav : regAvoidsMask keepMask rt = true) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H ∗ ptsTo srcPtr dqSrc srcBs))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memRead ea sz.bytes]) ∗
        (∃ₛ rb', ⌜GprMaskEq keepMask rb rb' ∧ rb'.simd = rb.simd⌝ ∗ regsOwn rb') ∗
        (H ∗ ptsTo srcPtr dqSrc srcBs)) := by
  have hs := step_memRead_slice_oblivious_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := srcPtr) (off := off) (width := sz.bytes) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (rb := rb) (ct0 := ct0)
    (dq := dqSrc) (fullBs := srcBs) (inst := .ldr w sz false rt addr)
    (effs := [.memRead ea sz.bytes])
    (P := fun rb' => GprMaskEq keepMask rb rb' ∧ rb'.simd = rb.simd)
    hbase hlen hidx hdec hsp
    (by simp [evalMemReadAddr?, haddr]) hea_off hbnd h64
    (fun slice _ => by
      let rb' := rb.writeReg w rt (decodeMemSizedPure sz false slice 0)
      refine ⟨rb', ?_, gprMaskEq_writeReg _ hav, writeReg_simd rb w rt _⟩
      dsimp only [evalMemReadFinish?]
      rw [haddr, pc_add_4_succ]
      rfl)
    (by simp [evalMemReadEff?, haddr]) rfl
  exact (hs.frame H).conseq (by sep_perm) (by sep_perm)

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

private theorem step_str_dst {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr ea : BitVec 64} {ws : List (BitVec 32)} {H : SepProp}
    {idx off n : Nat} {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.str sz rt addr))
    (hsp : checkMemSPAligned (.str sz rt addr) rb = true)
    (haddr : evalAddrModePure rb addr = (ea, none))
    (hea_off : ea = dstPtr + BitVec.ofNat 64 off)
    (hbnd : off + sz.bytes ≤ n) (h64 : n ≤ 2 ^ 64) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (ptsToAny dstPtr n ∗ H))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memWrite ea sz.bytes]) ∗
        regsOwn rb ∗ (ptsToAny dstPtr n ∗ H)) := by
  have hlenBs : (encodeMemSizedPure sz (rb.readReg64 rt)).length = sz.bytes := by
    cases sz <;> simp [encodeMemSizedPure, MemWidth.bytes, leBytes16, leBytes32, leBytes64]
  have hs := step_memWrite_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := dstPtr) (off := off) (totalLen := n) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (ct0 := ct0)
    (inst := .str sz rt addr) (newBs := encodeMemSizedPure sz (rb.readReg64 rt))
    (rb' := rb) (effs := [.memWrite ea sz.bytes])
    hbase hlen hidx hdec hsp
    (by dsimp only [evalMemWrite?]; rw [haddr, pc_add_4_succ]; rfl)
    hea_off (by rw [hlenBs]; exact hbnd) h64
    (by simp [evalMemWriteEff?, haddr])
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

private theorem memcpyLe32_4len : 4 * memcpyLe32Words.length ≤ 2 ^ 64 := by
  rw [memcpyLe32Words_length]; omega

private theorem memcpySmall_4len : 4 * memcpySmallWords.length ≤ 2 ^ 64 := by
  rw [memcpySmallWords_length]; omega

/-! ## 2. Tiny-Buffer Regime (`0 ≤ n ≤ 32`, `memcpyLe32Words`) -/

private theorem memcpy_le32_tail_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb7 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hle32 : n ≤ 32)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb7.x0 = dstPtr) (hx1 : rb7.x1 = srcPtr) (hx2 : rb7.x2 = BitVec.ofNat 64 n)
    (hx4 : rb7.x4 = srcPtr + BitVec.ofNat 64 n) (hx5 : rb7.x5 = dstPtr + BitVec.ofNat 64 n)
    (hps : rb7.pstate = subPState (BitVec.ofNat 64 n) 0x10#64) :
    let ct6 := ((((ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch false]) ++
      [Effect.pc (base + 16#64)]) ++ [Effect.pc (base + 20#64), Effect.branch false]) ++
      [Effect.pc (base + 24#64)]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 7))
      (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn ct6 ∗ regsOwn rb7 ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
      rb7.x30
      (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb7 rb' ∧ rb'.simd = rb7.simd ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)) := by
  intro ct6
  have hlen : 4 * memcpyLe32Words.length ≤ 2 ^ 64 := memcpyLe32_4len
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hnotGt128 : ¬(128 < n) := by omega
  have hnotGt32 : ¬(32 < n) := by omega
  have hcc16 : ConditionHolds .CC rb7.pstate = decide (n < 16) := by
    rw [hps, condHolds_cc_sub64, bv_ofNat64_toNat (by omega)]; rfl
  by_cases h16 : 16 ≤ n
  · have hccF : ConditionHolds .CC rb7.pstate = false := by rw [hcc16]; simp [show ¬(n < 16) by omega]
    have hsrcM16 := bv_add_neg_nat srcPtr 0xfffffffffffffff0#64 n 16 (by decide) h16 (by omega)
    have hdstM16 := bv_add_neg_nat dstPtr 0xfffffffffffffff0#64 n 16 (by decide) h16 (by omega)
    refine (step_condBr_heap (idx := 7) (taken := false) (inst := .bCond .CC 0x18#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 8))
      hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
      (by simp [evalPureInstr?, hccF]) (by simp [condBrTaken?, hccF])).bind ?_
    refine bind_exists_reg (step_ldp64_src (idx := 8) (off := 0)
      (rt1 := .x6) (rt2 := .x7) (rn := .x1) (disp := 0#64) (ea := srcPtr) (keepMask := 0xfff80031#32)
      hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1]) (by simp) (by omega) hsrc64
      (by decide) (by decide)) fun rb9 ⟨hm9, hsim9⟩ => ?_
    have hx4_9 : rb9.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm9 4#5).trans hx4
    refine bind_exists_reg (step_ldp64_src (idx := 9) (off := n - 16)
      (rt1 := .x12) (rt2 := .x13) (rn := .x4) (disp := 0xfffffffffffffff0#64)
      (ea := srcPtr + BitVec.ofNat 64 (n - 16)) (keepMask := 0xfff80021#32)
      hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4_9, hsrcM16]) rfl (by omega) hsrc64
      (by decide) (by decide)) fun rb10 ⟨hm10, hsim10⟩ => ?_
    have hm_10 : GprMaskEq 0xfff80021#32 rb7 rb10 := gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm9) hm10
    have hsim_10 : rb10.simd = rb7.simd := hsim10.trans hsim9
    have hx0_10 : rb10.x0 = dstPtr := (gprMaskEq_readGpr hm_10 0#5).trans hx0
    have hx5_10 : rb10.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_10 5#5).trans hx5
    have hx30_10 : rb10.x30 = rb7.x30 := gprMaskEq_readGpr hm_10 30#5
    refine (step_stp64_dst (idx := 10) (off := 0) (rt1 := .x6) (rt2 := .x7) (rn := .x0) (disp := 0#64)
      (ea := dstPtr) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0_10]) (by simp) (by omega) hn64).bind ?_
    refine (step_stp64_dst (idx := 11) (off := n - 16) (rt1 := .x12) (rt2 := .x13) (rn := .x5)
      (disp := 0xfffffffffffffff0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 16))
      hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_10, hdstM16]) rfl (by omega) hn64).bind ?_
    refine reachesEffAt_post_trace
      ((step_ret_heap (idx := 12) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) hx30_10).conseq
        Entails.rfl (pack_regs_post ⟨gprMaskEq_to_callee hm_10, hsim_10, hx0_10⟩)) ?_
    dsimp only [ct6, memcpyCtDelta]
    simp only [hnotGt128, hnotGt32, h16, ↓reduceIte, decide_false, List.append_assoc]; rfl
  · have hccT : ConditionHolds .CC rb7.pstate = true := by rw [hcc16]; simp [show n < 16 by omega]
    refine (step_condBr_heap (idx := 7) (taken := true) (inst := .bCond .CC 0x18#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 13))
      hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
      (by simp [evalPureInstr?, hccT])
      (by simp [condBrTaken?, hccT])).bind ?_
    by_cases h8 : 8 ≤ n
    · have hbit3 : (BitVec.ofNat 64 n)[3]'(by decide) = true := by
        rw [bv_ofNat64_getElem_eq_testBit n 3 (by decide) (by omega), Nat.testBit_eq_decide_div_mod_eq]
        simp [show n / 8 % 2 = 1 by omega]
      have hsrcM8 := bv_add_neg_nat srcPtr 0xfffffffffffffff8#64 n 8 (by decide) h8 (by omega)
      have hdstM8 := bv_add_neg_nat dstPtr 0xfffffffffffffff8#64 n 8 (by decide) h8 (by omega)
      refine (step_condBr_heap (idx := 13) (taken := false) (inst := .tbz .W32 false .x2 3 0x1c#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 14))
        hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
        (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx2, hbit3])
        (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, hx2, hbit3])).bind ?_
      refine bind_exists_reg (step_ldr_src (idx := 14) (off := 0) (w := .W64) (sz := .X64) (rt := .x6)
        (addr := .Offset .x1 0#64) (ea := srcPtr) (keepMask := 0xfff80031#32)
        hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx1])
        (by simp) (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb15 ⟨hm15, hsim15⟩ => ?_
      have hx4_15 : rb15.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm15 4#5).trans hx4
      refine bind_exists_reg (step_ldr_src (idx := 15) (off := n - 8) (w := .W64) (sz := .X64) (rt := .x7)
        (addr := .UnscaledOffset .x4 0xfffffffffffffff8#64) (ea := srcPtr + BitVec.ofNat 64 (n - 8))
        (keepMask := 0xfff80021#32) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx4_15, hsrcM8])
        rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb16 ⟨hm16, hsim16⟩ => ?_
      have hm_16 : GprMaskEq 0xfff80021#32 rb7 rb16 := gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm15) hm16
      have hsim_16 : rb16.simd = rb7.simd := hsim16.trans hsim15
      have hx0_16 : rb16.x0 = dstPtr := (gprMaskEq_readGpr hm_16 0#5).trans hx0
      have hx5_16 : rb16.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_16 5#5).trans hx5
      have hx30_16 : rb16.x30 = rb7.x30 := gprMaskEq_readGpr hm_16 30#5
      refine (step_str_dst (idx := 16) (off := 0) (sz := .X64) (rt := .x6) (addr := .Offset .x0 0#64)
        (ea := dstPtr) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0_16])
        (by simp) (by simp [MemWidth.bytes]; omega) hn64).bind ?_
      refine (step_str_dst (idx := 17) (off := n - 8) (sz := .X64) (rt := .x7)
        (addr := .UnscaledOffset .x5 0xfffffffffffffff8#64) (ea := dstPtr + BitVec.ofNat 64 (n - 8))
        hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx5_16, hdstM8])
        rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
      refine reachesEffAt_post_trace
        ((step_ret_heap (idx := 18) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) hx30_16).conseq
          Entails.rfl (pack_regs_post ⟨gprMaskEq_to_callee hm_16, hsim_16, hx0_16⟩)) ?_
      dsimp only [ct6, memcpyCtDelta]
      simp only [hnotGt128, hnotGt32, h16, h8, ↓reduceIte, decide_false, List.append_assoc]; rfl
    · have hbit3 : (BitVec.ofNat 64 n)[3]'(by decide) = false := by
        rw [bv_ofNat64_getElem_eq_testBit n 3 (by decide) (by omega), Nat.testBit_eq_decide_div_mod_eq]
        simp [show n / 8 % 2 = 0 by omega]
      refine (step_condBr_heap (idx := 13) (taken := true) (inst := .tbz .W32 false .x2 3 0x1c#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 20))
        hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
        (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx2, hbit3])
        (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, hx2, hbit3])).bind ?_
      by_cases h4 : 4 ≤ n
      · have hbit2 : (BitVec.ofNat 64 n)[2]'(by decide) = true := by
          rw [bv_ofNat64_getElem_eq_testBit n 2 (by decide) (by omega), Nat.testBit_eq_decide_div_mod_eq]
          simp [show n / 4 % 2 = 1 by omega]
        have hsrcM4 := bv_add_neg_nat srcPtr 0xfffffffffffffffc#64 n 4 (by decide) h4 (by omega)
        have hdstM4 := bv_add_neg_nat dstPtr 0xfffffffffffffffc#64 n 4 (by decide) h4 (by omega)
        refine (step_condBr_heap (idx := 20) (taken := false) (inst := .tbz .W32 false .x2 2 0x18#64)
          (nextPc := base + BitVec.ofNat 64 (4 * 21))
          hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
          (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx2, hbit2])
          (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, hx2, hbit2])).bind ?_
        refine bind_exists_reg (step_ldr_src (idx := 21) (off := 0) (w := .W32) (sz := .W32) (rt := .x6)
          (addr := .Offset .x1 0#64) (ea := srcPtr) (keepMask := 0xfff80031#32)
          hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
          (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx1])
          (by simp) (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb22 ⟨hm22, hsim22⟩ => ?_
        have hx4_22 : rb22.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm22 4#5).trans hx4
        refine bind_exists_reg (step_ldr_src (idx := 22) (off := n - 4) (w := .W32) (sz := .W32) (rt := .x8)
          (addr := .UnscaledOffset .x4 0xfffffffffffffffc#64) (ea := srcPtr + BitVec.ofNat 64 (n - 4))
          (keepMask := 0xfff80021#32) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
          (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx4_22, hsrcM4])
          rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb23 ⟨hm23, hsim23⟩ => ?_
        have hm_23 : GprMaskEq 0xfff80021#32 rb7 rb23 := gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm22) hm23
        have hsim_23 : rb23.simd = rb7.simd := hsim23.trans hsim22
        have hx0_23 : rb23.x0 = dstPtr := (gprMaskEq_readGpr hm_23 0#5).trans hx0
        have hx5_23 : rb23.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_23 5#5).trans hx5
        have hx30_23 : rb23.x30 = rb7.x30 := gprMaskEq_readGpr hm_23 30#5
        refine (step_str_dst (idx := 23) (off := 0) (sz := .W32) (rt := .x6) (addr := .Offset .x0 0#64)
          (ea := dstPtr) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
          (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0_23])
          (by simp) (by simp [MemWidth.bytes]; omega) hn64).bind ?_
        refine (step_str_dst (idx := 24) (off := n - 4) (sz := .W32) (rt := .x8)
          (addr := .UnscaledOffset .x5 0xfffffffffffffffc#64) (ea := dstPtr + BitVec.ofNat 64 (n - 4))
          hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
          (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx5_23, hdstM4])
          rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
        refine reachesEffAt_post_trace
          ((step_ret_heap (idx := 25) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) hx30_23).conseq
            Entails.rfl (pack_regs_post ⟨gprMaskEq_to_callee hm_23, hsim_23, hx0_23⟩)) ?_
        dsimp only [ct6, memcpyCtDelta]
        simp only [hnotGt128, hnotGt32, h16, h8, h4, ↓reduceIte, decide_false, List.append_assoc]; rfl
      · have hbit2 : (BitVec.ofNat 64 n)[2]'(by decide) = false := by
          rw [bv_ofNat64_getElem_eq_testBit n 2 (by decide) (by omega), Nat.testBit_eq_decide_div_mod_eq]
          simp [show n / 4 % 2 = 0 by omega]
        refine (step_condBr_heap (idx := 20) (taken := true) (inst := .tbz .W32 false .x2 2 0x18#64)
          (nextPc := base + BitVec.ofNat 64 (4 * 26))
          hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
          (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx2, hbit2])
          (by simp [condBrTaken?, MachineRegs.readReg64, MachineRegs.readGpr, hx2, hbit2])).bind ?_
        by_cases h1 : 1 ≤ n
        · have hne0 : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
            have ht := congrArg BitVec.toNat h
            rw [bv_ofNat64_toNat (by omega)] at ht
            have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
            omega
          refine (step_condBr_heap (idx := 26) (taken := false) (inst := .cbz .W64 false .x2 0x20#64)
            (nextPc := base + BitVec.ofNat 64 (4 * 27))
            hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
            (by simp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
                  hx2, hne0])
            (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
                  hx2, hne0])).bind ?_
          let rb28 : MachineRegs := { rb7 with x14 := BitVec.ofNat 64 (n / 2) }
          have hlsr : (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := bv_ushiftRight_ofNat n 1 (by omega)
          refine (step_pure_heap (idx := 27) (inst := .bitfield .W64 .UBFM .x14 .x2 1 63) (rb' := rb28)
            hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
            (by ct_eval; simp only [hx2, evalBitfield, hlsr, rb28]; rfl) (by decide) (by decide)).bind ?_
          have hsrcM1 := bv_add_neg_nat srcPtr 0xffffffffffffffff#64 n 1 (by decide) h1 (by omega)
          have hdstM1 := bv_add_neg_nat dstPtr 0xffffffffffffffff#64 n 1 (by decide) h1 (by omega)
          refine bind_exists_reg (step_ldr_src (idx := 28) (off := 0) (w := .W32) (sz := .B8) (rt := .x6)
            (addr := .Offset .x1 0#64) (ea := srcPtr) (keepMask := 0xfff84033#32)
            hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
            (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb28, hx1])
            (by simp) (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb29 ⟨hm29, hsim29⟩ => ?_
          have hx4_29 : rb29.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm29 4#5).trans hx4
          refine bind_exists_reg (step_ldr_src (idx := 29) (off := n - 1) (w := .W32) (sz := .B8) (rt := .x10)
            (addr := .UnscaledOffset .x4 0xffffffffffffffff#64) (ea := srcPtr + BitVec.ofNat 64 (n - 1))
            (keepMask := 0xfff84033#32) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
            (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx4_29, hsrcM1])
            rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb30 ⟨hm30, hsim30⟩ => ?_
          have hm_30 := gprMaskEq_trans hm29 hm30
          have hx1_30 : rb30.x1 = srcPtr := (gprMaskEq_readGpr hm_30 1#5).trans hx1
          have hx14_30 : rb30.x14 = BitVec.ofNat 64 (n / 2) := gprMaskEq_readGpr hm_30 14#5
          refine bind_exists_reg (step_ldr_src (idx := 30) (off := n / 2) (w := .W32) (sz := .B8) (rt := .x8)
            (addr := .RegOffset .x1 .x14 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 (n / 2))
            (keepMask := 0xfff84021#32) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
            (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx1_30, hx14_30])
            rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb31 ⟨hm31, hsim31⟩ => ?_
          have hm_31 : GprMaskEq 0xfff84021#32 rb28 rb31 := gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm_30) hm31
          have hsim_31 : rb31.simd = rb7.simd := hsim31.trans (hsim30.trans hsim29)
          have hx0_31 : rb31.x0 = dstPtr := (gprMaskEq_readGpr hm_31 0#5).trans hx0
          have hx5_31 : rb31.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_31 5#5).trans hx5
          have hx14_31 : rb31.x14 = BitVec.ofNat 64 (n / 2) := gprMaskEq_readGpr hm_31 14#5
          have hx30_31 : rb31.x30 = rb7.x30 := gprMaskEq_readGpr hm_31 30#5
          refine (step_str_dst (idx := 31) (off := 0) (sz := .B8) (rt := .x6) (addr := .Offset .x0 0#64)
            (ea := dstPtr) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
            (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0_31])
            (by simp) (by simp [MemWidth.bytes]; omega) hn64).bind ?_
          refine (step_str_dst (idx := 32) (off := n / 2) (sz := .B8) (rt := .x8)
            (addr := .RegOffset .x0 .x14 .UXTX 0) (ea := dstPtr + BitVec.ofNat 64 (n / 2))
            hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
            (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_31, hx14_31])
            rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
          refine (step_str_dst (idx := 33) (off := n - 1) (sz := .B8) (rt := .x10)
            (addr := .UnscaledOffset .x5 0xffffffffffffffff#64) (ea := dstPtr + BitVec.ofNat 64 (n - 1))
            hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl
            (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx5_31, hdstM1])
            rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
          have hm_7_28 : GprMaskEq 0xfff80000#32 rb7 rb28 :=
            gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          have hmCal : GprMaskEq 0xfff80000#32 rb7 rb31 :=
            gprMaskEq_trans hm_7_28 (gprMaskEq_to_callee hm_31)
          refine reachesEffAt_post_trace
            ((step_ret_heap (idx := 34) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) hx30_31).conseq
              Entails.rfl (pack_regs_post ⟨hmCal, hsim_31, hx0_31⟩)) ?_
          dsimp only [ct6, memcpyCtDelta]
          simp only [hnotGt128, hnotGt32, h16, h8, h4, h1, ↓reduceIte, decide_false, List.append_assoc]; rfl
        · have h0 : n = 0 := by omega
          have hx2_0 : rb7.x2 = 0#64 := by simpa [h0] using hx2
          refine (step_condBr_heap (idx := 26) (taken := true) (inst := .cbz .W64 false .x2 0x20#64)
            (nextPc := base + BitVec.ofNat 64 (4 * 34))
            hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
            (by simp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
                  hx2_0])
            (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
                  hx2_0])).bind ?_
          refine reachesEffAt_post_trace
            ((step_ret_heap (idx := 34) hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) rfl).conseq
              Entails.rfl (pack_regs_post ⟨gprMaskEq_refl _ _, rfl, hx0⟩)) ?_
          dsimp only [ct6, memcpyCtDelta]
          simp only [hnotGt128, hnotGt32, h16, h8, h4, h1, ↓reduceIte, decide_false, List.append_assoc]; rfl

/-- Constant-time `memcpy(dstPtr, srcPtr, n)` for `n ≤ 32` over the 35-word prefix `memcpyLe32Words`
    and arbitrary fractional/discarded source `ptsTo srcPtr dqSrc srcBs` (`n ≤ srcBs.length`). -/
public theorem memcpyLe32_ptsTo_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 32)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)
      rb.x30
      (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb') ∗ ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) := by
  have hlen : 4 * memcpyLe32Words.length ≤ 2 ^ 64 := memcpyLe32_4len
  have h0eq : base + BitVec.ofNat 64 (4 * 0) = base := by simp
  conv => arg 2; rw [← h0eq]
  refine ReachesEffAt.conseq
    (P := ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
      (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
    (Q := ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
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
    hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
    (by ct_eval; simp [hx0, hx1, hx2, rb3])).bind ?_
  have hhi80 : ConditionHolds .HI rb3.pstate = false := by
    dsimp only [rb3]
    have h128 : (0x80#64 : BitVec 64).toNat = 128 := rfl
    rw [condHolds_hi_sub64, h128, bv_ofNat64_toNat (by omega)]
    simp [show ¬(128 < n) by omega]
  refine (step_condBr_heap (idx := 3) (taken := false) (inst := .bCond .HI 0xf4#64)
    (nextPc := base + BitVec.ofNat 64 (4 * 4))
    hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
    (by simp [evalPureInstr?, hhi80]) (by simp [condBrTaken?, hhi80])).bind ?_
  let rb5 : MachineRegs := { rb3 with pstate := subPState (BitVec.ofNat 64 n) 0x20#64 }
  refine (step_pure_heap (idx := 4) (inst := .addSubImm .W64 .SUBS .xzr .x2 0x20#12 false) (rb' := rb5)
    hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) (by ct_eval; simp [rb3, rb5, hx2])
    (by decide) (by decide)).bind ?_
  have hhi20 : ConditionHolds .HI rb5.pstate = false := by
    dsimp only [rb5]
    have h32 : (0x20#64 : BitVec 64).toNat = 32 := rfl
    rw [condHolds_hi_sub64, h32, bv_ofNat64_toNat (by omega)]
    simp [show ¬(32 < n) by omega]
  refine (step_condBr_heap (idx := 5) (taken := false) (inst := .bCond .HI 0x7c#64)
    (nextPc := base + BitVec.ofNat 64 (4 * 6))
    hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide)
    (by simp [evalPureInstr?, hhi20]) (by simp [condBrTaken?, hhi20])).bind ?_
  let rb7 : MachineRegs := { rb5 with pstate := subPState (BitVec.ofNat 64 n) 0x10#64 }
  have hrb7_cal : GprMaskEq 0xfff80000#32 rb rb7 :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine (step_pure_heap (idx := 6) (inst := .addSubImm .W64 .SUBS .xzr .x2 0x10#12 false) (rb' := rb7)
    hbase hlen (by rw [memcpyLe32Words_length]; decide) (by decide) (by ct_eval; simp [rb5, rb3, rb7, hx2])
    (by decide) (by decide)).bind ?_
  refine (memcpy_le32_tail_ct (rb7 := rb7) (ct0 := ct0) hbase hn hsrcLen hsrc64 hx0 hx1 hx2 rfl rfl rfl).conseq
    Entails.rfl ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨h', hs', hx'⟩ => ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨gprMaskEq_trans hrb7_cal h', hs', hx'⟩ Entails.rfl)
    (sepExists_intro (Φ := fun r => ⌜GprMaskEq 0xfff80000#32 rb r ∧ r.simd = rb.simd ∧ r.x0 = dstPtr⌝ ∗ regsOwn r) rb')

/-- Constant-time `memcpy(dstPtr, srcPtr, n)` for `n ≤ 32` over `memcpyLe32Words` and disjoint
    `ptsToAny dstPtr n ∗ ptsToAny srcPtr n`. -/
public theorem memcpyLe32_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 32)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n)
      rb.x30
      (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb') ∗ ptsToAny dstPtr n ∗ ptsToAny srcPtr n) := by
  refine ReachesEffAt.conseq (P := ∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗
      (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .full srcBs)) ?_ ?_ Entails.rfl
  · refine Entails.trans (by sep_perm :
        _ ⊢ ptsToAny srcPtr n ∗
          (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) ?_
    have hsplit : (ptsToAny srcPtr n ∗
        (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) =
      ((∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗ ptsTo srcPtr .full srcBs) ∗
        (ctCodeCtx base memcpyLe32Words ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) := rfl
    rw [hsplit, sepExists_sepConj_left]
    refine sepExists_elim fun srcBs =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hlen => ?_)
    exact Entails.trans (pure_sepConj_intro_left hlen (by sep_perm))
      (sepExists_intro (Φ := fun b => ⌜b.length = n⌝ ∗ _) srcBs)
  · refine ReachesEffAt.exists_left fun srcBs => ReachesEffAt.pure_left fun hlen => ?_
    have hcore := memcpyLe32_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (n := n) (dqSrc := .full) (srcBs := srcBs)
      (rb := rb) (ct0 := ct0) hbase hn (by omega) (by omega) hx0 hx1 hx2
    refine hcore.conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [← hlen]
    exact ptsTo_to_ptsToAny srcPtr srcBs

/-! ## 3. Medium-Buffer Regime (`33 ≤ n ≤ 128`, `memcpySmallWords`) -/

private theorem memcpy_33_128_tail_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb5 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hgt32 : 32 < n) (hle128 : n ≤ 128)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb5.x0 = dstPtr) (hx1 : rb5.x1 = srcPtr) (hx2 : rb5.x2 = BitVec.ofNat 64 n)
    (hx4 : rb5.x4 = srcPtr + BitVec.ofNat 64 n) (hx5 : rb5.x5 = dstPtr + BitVec.ofNat 64 n) :
    let ct5 := (((ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch false]) ++
      [Effect.pc (base + 16#64)]) ++ [Effect.pc (base + 20#64), Effect.branch true]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 36))
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct5 ∗ regsOwn rb5 ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
      rb5.x30
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb5 rb' ∧ rb'.simd = rb5.simd ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)) := by
  intro ct5
  have hlen : 4 * memcpySmallWords.length ≤ 2 ^ 64 := memcpySmall_4len
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hnotGt128 : ¬(128 < n) := by omega
  have hsrc32m := bv_add_neg_nat srcPtr 0xffffffffffffffe0#64 n 32 (by decide) (by omega) (by omega)
  have hsrc16m := bv_add_neg_nat srcPtr 0xfffffffffffffff0#64 n 16 (by decide) (by omega) (by omega)
  have hdst32m := bv_add_neg_nat dstPtr 0xffffffffffffffe0#64 n 32 (by decide) (by omega) (by omega)
  have hdst16m := bv_add_neg_nat dstPtr 0xfffffffffffffff0#64 n 16 (by decide) (by omega) (by omega)
  -- idx 36..39: 4 ldp reads
  refine bind_exists_reg (step_ldp64_src (idx := 36) (off := 0)
    (rt1 := .x6) (rt2 := .x7) (rn := .x1) (disp := 0#64) (ea := srcPtr) (keepMask := 0xfff80037#32)
    hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1]) (by simp) (by omega) hsrc64
    (by decide) (by decide)) fun rb37 ⟨hm37, hsim37⟩ => ?_
  have hx1_37 : rb37.x1 = srcPtr := (gprMaskEq_readGpr hm37 1#5).trans hx1
  refine bind_exists_reg (step_ldp64_src (idx := 37) (off := 16)
    (rt1 := .x8) (rt2 := .x9) (rn := .x1) (disp := 0x10#64) (ea := srcPtr + 16#64) (keepMask := 0xfff80037#32)
    hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1_37]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb38 ⟨hm38, hsim38⟩ => ?_
  have hm_38 := gprMaskEq_trans hm37 hm38
  have hx4_38 : rb38.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_38 4#5).trans hx4
  refine bind_exists_reg (step_ldp64_src (idx := 38) (off := n - 32)
    (rt1 := .x10) (rt2 := .x11) (rn := .x4) (disp := 0xffffffffffffffe0#64)
    (ea := srcPtr + BitVec.ofNat 64 (n - 32)) (keepMask := 0xfff80037#32)
    hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4_38, hsrc32m]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb39 ⟨hm39, hsim39⟩ => ?_
  have hm_39 := gprMaskEq_trans hm_38 hm39
  have hx4_39 : rb39.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_39 4#5).trans hx4
  refine bind_exists_reg (step_ldp64_src (idx := 39) (off := n - 16)
    (rt1 := .x12) (rt2 := .x13) (rn := .x4) (disp := 0xfffffffffffffff0#64)
    (ea := srcPtr + BitVec.ofNat 64 (n - 16)) (keepMask := 0xfff80037#32)
    hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4_39, hsrc16m]) rfl (by omega) hsrc64
    (by decide) (by decide)) fun rb40 ⟨hm40, hsim40⟩ => ?_
  have hm_40 := gprMaskEq_trans hm_39 hm40
  have hsim_40 : rb40.simd = rb5.simd := hsim40.trans (hsim39.trans (hsim38.trans hsim37))
  have hx0_40 : rb40.x0 = dstPtr := (gprMaskEq_readGpr hm_40 0#5).trans hx0
  have hx1_40 : rb40.x1 = srcPtr := (gprMaskEq_readGpr hm_40 1#5).trans hx1
  have hx2_40 : rb40.x2 = BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_40 2#5).trans hx2
  have hx4_40 : rb40.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_40 4#5).trans hx4
  have hx5_40 : rb40.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_40 5#5).trans hx5
  have hx30_40 : rb40.x30 = rb5.x30 := gprMaskEq_readGpr hm_40 30#5
  -- idx 40: cmp x2, #0x40
  let ps40 := subPState (BitVec.ofNat 64 n) 0x40#64
  let rb41 : MachineRegs := { rb40 with pstate := ps40 }
  refine (step_pure_heap (idx := 40) (inst := .addSubImm .W64 .SUBS .xzr .x2 0x40#12 false) (rb' := rb41)
    hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) (by ct_eval; simp [hx2_40, ps40, rb41])
    (by decide) (by decide)).bind ?_
  have hhi64 : ConditionHolds .HI ps40 = decide (64 < n) := by
    dsimp only [ps40]
    have h64c : (0x40#64 : BitVec 64).toNat = 64 := rfl
    rw [condHolds_hi_sub64, h64c, bv_ofNat64_toNat (by omega)]
  by_cases hgt64 : 64 < n
  · have hhiT : ConditionHolds .HI ps40 = true := by rw [hhi64]; simp [hgt64]
    refine (step_condBr_heap (idx := 41) (taken := true) (inst := .bCond .HI 0x1c#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 48))
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, rb41, hhiT])
      (by simp [condBrTaken?, rb41, hhiT])).bind ?_
    refine bind_exists_reg (step_ldp64_src (idx := 48) (off := 32)
      (rt1 := .x14) (rt2 := .x15) (rn := .x1) (disp := 0x20#64) (ea := srcPtr + 32#64) (keepMask := 0xfff80037#32)
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb41, hx1_40]) rfl (by omega) hsrc64
      (by decide) (by decide)) fun rb49 ⟨hm49, hsim49⟩ => ?_
    have hm_49 := gprMaskEq_trans hm_40 hm49
    have hx1_49 : rb49.x1 = srcPtr := (gprMaskEq_readGpr hm_49 1#5).trans hx1
    refine bind_exists_reg (step_ldp64_src (idx := 49) (off := 48)
      (rt1 := .x16) (rt2 := .x17) (rn := .x1) (disp := 0x30#64) (ea := srcPtr + 48#64) (keepMask := 0xfff80037#32)
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1_49]) rfl (by omega) hsrc64
      (by decide) (by decide)) fun rb50 ⟨hm50, hsim50⟩ => ?_
    have hm_50 := gprMaskEq_trans hm_49 hm50
    have hsim_50 : rb50.simd = rb5.simd := hsim50.trans (hsim49.trans hsim_40)
    have hx0_50 : rb50.x0 = dstPtr := (gprMaskEq_readGpr hm_50 0#5).trans hx0
    have hx2_50 : rb50.x2 = BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_50 2#5).trans hx2
    have hx4_50 : rb50.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_50 4#5).trans hx4
    have hx5_50 : rb50.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_50 5#5).trans hx5
    let ps50 := subPState (BitVec.ofNat 64 n) 0x60#64
    let rb51 : MachineRegs := { rb50 with pstate := ps50 }
    refine (step_pure_heap (idx := 50) (inst := .addSubImm .W64 .SUBS .xzr .x2 0x60#12 false) (rb' := rb51)
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) (by ct_eval; simp [hx2_50, ps50, rb51])
      (by decide) (by decide)).bind ?_
    have hls96 : ConditionHolds .LS ps50 = decide (n ≤ 96) := by
      dsimp only [ps50]
      have h96c : (0x60#64 : BitVec 64).toNat = 96 := rfl
      rw [condHolds_ls_sub64, h96c, bv_ofNat64_toNat (by omega)]
    have htail56 : ∀ (rb56 : MachineRegs) (ct56 : List Effect),
        GprMaskEq 0xfff80000#32 rb5 rb56 → rb56.simd = rb5.simd →
        rb56.x0 = dstPtr → rb56.x5 = dstPtr + BitVec.ofNat 64 n →
        ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 56))
          (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct56 ∗ regsOwn rb56 ∗
            (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
          rb5.x30
          (ctCodeCtx base memcpySmallWords ∗
            ctTraceOwn (ct56 ++
              [Effect.pc (base + 224#64), .memWrite dstPtr 8, .memWrite (dstPtr + 8#64) 8,
               Effect.pc (base + 228#64), .memWrite (dstPtr + 16#64) 8, .memWrite (dstPtr + 16#64 + 8#64) 8,
               Effect.pc (base + 232#64), .memWrite (dstPtr + 32#64) 8, .memWrite (dstPtr + 32#64 + 8#64) 8,
               Effect.pc (base + 236#64), .memWrite (dstPtr + 48#64) 8, .memWrite (dstPtr + 48#64 + 8#64) 8,
               Effect.pc (base + 240#64),
                .memWrite (dstPtr + BitVec.ofNat 64 (n - 32)) 8,
                .memWrite (dstPtr + BitVec.ofNat 64 (n - 32) + 8#64) 8,
               Effect.pc (base + 244#64),
                .memWrite (dstPtr + BitVec.ofNat 64 (n - 16)) 8,
                .memWrite (dstPtr + BitVec.ofNat 64 (n - 16) + 8#64) 8,
               Effect.pc (base + 248#64)]) ∗
            (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb5 rb' ∧ rb'.simd = rb5.simd ∧ rb'.x0 = dstPtr⌝ ∗
              regsOwn rb') ∗
            (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)) := by
      intro rb56 ct56 hm56 hsim56 hx0_56 hx5_56
      have hx30_56 : rb56.x30 = rb5.x30 := gprMaskEq_readGpr hm56 30#5
      refine (step_stp64_dst (idx := 56) (off := 0) (rt1 := .x6) (rt2 := .x7) (rn := .x0) (disp := 0#64)
        (ea := dstPtr) hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0_56]) (by simp) (by omega) hn64).bind ?_
      refine (step_stp64_dst (idx := 57) (off := 16) (rt1 := .x8) (rt2 := .x9) (rn := .x0) (disp := 0x10#64)
        (ea := dstPtr + 16#64) hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0_56]) rfl (by omega) hn64).bind ?_
      refine (step_stp64_dst (idx := 58) (off := 32) (rt1 := .x14) (rt2 := .x15) (rn := .x0) (disp := 0x20#64)
        (ea := dstPtr + 32#64) hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0_56]) rfl (by omega) hn64).bind ?_
      refine (step_stp64_dst (idx := 59) (off := 48) (rt1 := .x16) (rt2 := .x17) (rn := .x0) (disp := 0x30#64)
        (ea := dstPtr + 48#64) hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0_56]) rfl (by omega) hn64).bind ?_
      refine (step_stp64_dst (idx := 60) (off := n - 32) (rt1 := .x10) (rt2 := .x11) (rn := .x5)
        (disp := 0xffffffffffffffe0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 32))
        hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_56, hdst32m]) rfl (by omega) hn64).bind ?_
      refine (step_stp64_dst (idx := 61) (off := n - 16) (rt1 := .x12) (rt2 := .x13) (rn := .x5)
        (disp := 0xfffffffffffffff0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 16))
        hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_56, hdst16m]) rfl (by omega) hn64).bind ?_
      refine reachesEffAt_post_trace
        ((step_ret_heap (idx := 62) hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) hx30_56).conseq
          Entails.rfl (pack_regs_post ⟨hm56, hsim56, hx0_56⟩)) ?_
      simp only [List.append_assoc]; rfl
    by_cases hle96 : n ≤ 96
    · refine (step_condBr_heap (idx := 51) (taken := true) (inst := .bCond .LS 0x14#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 56))
        hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide)
        (by simp [evalPureInstr?, rb51, hls96, hle96])
        (by simp [condBrTaken?, rb51, hls96, hle96])).bind ?_
      refine reachesEffAt_post_trace (htail56 rb51 _ (gprMaskEq_to_callee hm_50) hsim_50 hx0_50 hx5_50) ?_
      dsimp only [ct5, memcpyCtDelta]
      simp only [hnotGt128, hgt32, hgt64, hle96, ↓reduceIte, decide_false, decide_true,
        List.append_nil, List.append_assoc]; rfl
    · have hsrc64m := bv_add_neg_nat srcPtr 0xffffffffffffffc0#64 n 64 (by decide) (by omega) (by omega)
      have hsrc48m := bv_add_neg_nat srcPtr 0xffffffffffffffd0#64 n 48 (by decide) (by omega) (by omega)
      have hdst64m := bv_add_neg_nat dstPtr 0xffffffffffffffc0#64 n 64 (by decide) (by omega) (by omega)
      have hdst48m := bv_add_neg_nat dstPtr 0xffffffffffffffd0#64 n 48 (by decide) (by omega) (by omega)
      refine (step_condBr_heap (idx := 51) (taken := false) (inst := .bCond .LS 0x14#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 52))
        hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide)
        (by simp [evalPureInstr?, rb51, hls96, hle96])
        (by simp [condBrTaken?, rb51, hls96, hle96])).bind ?_
      refine bind_exists_reg (step_ldp64_src (idx := 52) (off := n - 64)
        (rt1 := .x2) (rt2 := .x3) (rn := .x4) (disp := 0xffffffffffffffc0#64)
        (ea := srcPtr + BitVec.ofNat 64 (n - 64)) (keepMask := 0xfff80031#32)
        hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb51, hx4_50, hsrc64m]) rfl (by omega) hsrc64
        (by decide) (by decide)) fun rb53 ⟨hm53, hsim53⟩ => ?_
      have hx4_53 : rb53.x4 = srcPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm53 4#5).trans hx4_50
      refine bind_exists_reg (step_ldp64_src (idx := 53) (off := n - 48)
        (rt1 := .x1) (rt2 := .x4) (rn := .x4) (disp := 0xffffffffffffffd0#64)
        (ea := srcPtr + BitVec.ofNat 64 (n - 48)) (keepMask := 0xfff80021#32)
        hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4_53, hsrc48m]) rfl (by omega) hsrc64
        (by decide) (by decide)) fun rb54 ⟨hm54, hsim54⟩ => ?_
      have hm_54 : GprMaskEq 0xfff80021#32 rb5 rb54 :=
        gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm_50)
          (gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm53) hm54)
      have hsim_54 : rb54.simd = rb5.simd := hsim54.trans (hsim53.trans hsim_50)
      have hx0_54 : rb54.x0 = dstPtr := (gprMaskEq_readGpr hm_54 0#5).trans hx0
      have hx5_54 : rb54.x5 = dstPtr + BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_54 5#5).trans hx5
      refine (step_stp64_dst (idx := 54) (off := n - 64) (rt1 := .x2) (rt2 := .x3) (rn := .x5)
        (disp := 0xffffffffffffffc0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 64))
        hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_54, hdst64m]) rfl (by omega) hn64).bind ?_
      refine (step_stp64_dst (idx := 55) (off := n - 48) (rt1 := .x1) (rt2 := .x4) (rn := .x5)
        (disp := 0xffffffffffffffd0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 48))
        hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx5_54, hdst48m]) rfl (by omega) hn64).bind ?_
      refine reachesEffAt_post_trace (htail56 rb54 _ (gprMaskEq_to_callee hm_54) hsim_54 hx0_54 hx5_54) ?_
      dsimp only [ct5, memcpyCtDelta]
      simp only [hnotGt128, hgt32, hgt64, hle96, ↓reduceIte, decide_false, decide_true,
        List.append_assoc]; rfl
  · have hhiF : ConditionHolds .HI ps40 = false := by rw [hhi64]; simp [hgt64]
    refine (step_condBr_heap (idx := 41) (taken := false) (inst := .bCond .HI 0x1c#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 42))
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, rb41, hhiF]) (by simp [condBrTaken?, rb41, hhiF])).bind ?_
    refine (step_stp64_dst (idx := 42) (off := 0) (rt1 := .x6) (rt2 := .x7) (rn := .x0) (disp := 0#64)
      (ea := dstPtr) hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb41, hx0_40]) (by simp) (by omega) hn64).bind ?_
    refine (step_stp64_dst (idx := 43) (off := 16) (rt1 := .x8) (rt2 := .x9) (rn := .x0) (disp := 0x10#64)
      (ea := dstPtr + 16#64) hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb41, hx0_40]) rfl (by omega) hn64).bind ?_
    refine (step_stp64_dst (idx := 44) (off := n - 32) (rt1 := .x10) (rt2 := .x11) (rn := .x5)
      (disp := 0xffffffffffffffe0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 32))
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb41, hx5_40, hdst32m]) rfl (by omega) hn64).bind ?_
    refine (step_stp64_dst (idx := 45) (off := n - 16) (rt1 := .x12) (rt2 := .x13) (rn := .x5)
      (disp := 0xfffffffffffffff0#64) (ea := dstPtr + BitVec.ofNat 64 (n - 16))
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) rfl
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb41, hx5_40, hdst16m]) rfl (by omega) hn64).bind ?_
    have hm_40_41 : GprMaskEq 0xfff80000#32 rb40 rb41 :=
      gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine reachesEffAt_post_trace
      ((step_ret_heap (idx := 46) (rb := rb41) hbase hlen (by rw [memcpySmallWords_length]; decide)
        (by decide) hx30_40).conseq
        Entails.rfl (pack_regs_post ⟨gprMaskEq_trans (gprMaskEq_to_callee hm_40) hm_40_41, hsim_40, hx0_40⟩)) ?_
    dsimp only [ct5, memcpyCtDelta]
    simp only [hnotGt128, hgt32, hgt64, ↓reduceIte, decide_false, decide_true, List.append_assoc]; rfl

/-- Constant-time `memcpy(dstPtr, srcPtr, n)` for `n ≤ 128` over the 64-word prefix `memcpySmallWords`
    and arbitrary fractional/discarded source `ptsTo srcPtr dqSrc srcBs` (`n ≤ srcBs.length`). -/
public theorem memcpySmall_ptsTo_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 128)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)
      rb.x30
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb') ∗ ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) := by
  by_cases hgt32 : 32 < n
  · have hlen : 4 * memcpySmallWords.length ≤ 2 ^ 64 := memcpySmall_4len
    have h0eq : base + BitVec.ofNat 64 (4 * 0) = base := by simp
    conv => arg 2; rw [← h0eq]
    refine ReachesEffAt.conseq
      (P := ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
      (Q := ctCodeCtx base memcpySmallWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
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
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide)
      (by ct_eval; simp [hx0, hx1, hx2, rb3])).bind ?_
    have hhi80 : ConditionHolds .HI rb3.pstate = false := by
      dsimp only [rb3]
      have h128 : (0x80#64 : BitVec 64).toNat = 128 := rfl
      rw [condHolds_hi_sub64, h128, bv_ofNat64_toNat (by omega)]
      simp [show ¬(128 < n) by omega]
    refine (step_condBr_heap (idx := 3) (taken := false) (inst := .bCond .HI 0xf4#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 4))
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, hhi80]) (by simp [condBrTaken?, hhi80])).bind ?_
    let rb5 : MachineRegs := { rb3 with pstate := subPState (BitVec.ofNat 64 n) 0x20#64 }
    have hrb5_cal : GprMaskEq 0xfff80000#32 rb rb5 :=
      gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine (step_pure_heap (idx := 4) (inst := .addSubImm .W64 .SUBS .xzr .x2 0x20#12 false) (rb' := rb5)
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide) (by ct_eval; simp [rb3, rb5, hx2])
      (by decide) (by decide)).bind ?_
    have hhi20 : ConditionHolds .HI rb5.pstate = true := by
      dsimp only [rb5]
      have h32 : (0x20#64 : BitVec 64).toNat = 32 := rfl
      rw [condHolds_hi_sub64, h32, bv_ofNat64_toNat (by omega)]
      simp [hgt32]
    refine (step_condBr_heap (idx := 5) (taken := true) (inst := .bCond .HI 0x7c#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 36))
      hbase hlen (by rw [memcpySmallWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, hhi20])
      (by simp [condBrTaken?, hhi20])).bind ?_
    refine (memcpy_33_128_tail_ct (rb5 := rb5) (ct0 := ct0) hbase hgt32 hn hsrcLen hsrc64
      hx0 hx1 hx2 rfl rfl).conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨h', hs', hx'⟩ => ?_
    exact Entails.trans
      (pure_sepConj_intro_left ⟨gprMaskEq_trans hrb5_cal h', hs', hx'⟩ Entails.rfl)
      (sepExists_intro (Φ := fun r => ⌜GprMaskEq 0xfff80000#32 rb r ∧ r.simd = rb.simd ∧ r.x0 = dstPtr⌝ ∗ regsOwn r) rb')
  · have htake : memcpySmallWords.take 35 = memcpyLe32Words := rfl
    have hle32 := memcpyLe32_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (n := n) (dqSrc := dqSrc) (srcBs := srcBs)
      (rb := rb) (ct0 := ct0) hbase (by omega) hsrcLen hsrc64 hx0 hx1 hx2
    rw [← htake] at hle32
    exact lift_ctCodeCtx_take memcpySmall_4len hle32

/-- Constant-time `memcpy(dstPtr, srcPtr, n)` for `n ≤ 128` over `memcpySmallWords` and a read-only
    (`.discarded`) source buffer `ptsTo srcPtr .discarded srcBs`. -/
public theorem memcpySmall_ro_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 128)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .discarded srcBs)
      rb.x30
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb') ∗ ptsToAny dstPtr n ∗ ptsTo srcPtr .discarded srcBs) :=
  memcpySmall_ptsTo_reachesEff_ct hbase hn hsrcLen hsrc64 hx0 hx1 hx2

/-- Constant-time `memcpy(dstPtr, srcPtr, n)` for `n ≤ 128` over `memcpySmallWords` and disjoint
    `ptsToAny dstPtr n ∗ ptsToAny srcPtr n`. -/
public theorem memcpySmall_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 128)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n)
      rb.x30
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn (ct0 ++ memcpyCtDelta base dstPtr srcPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.simd = rb.simd ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb') ∗ ptsToAny dstPtr n ∗ ptsToAny srcPtr n) := by
  refine ReachesEffAt.conseq (P := ∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗
      (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .full srcBs)) ?_ ?_ Entails.rfl
  · refine Entails.trans (by sep_perm :
        _ ⊢ ptsToAny srcPtr n ∗
          (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) ?_
    have hsplit : (ptsToAny srcPtr n ∗
        (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) =
      ((∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗ ptsTo srcPtr .full srcBs) ∗
        (ctCodeCtx base memcpySmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)) := rfl
    rw [hsplit, sepExists_sepConj_left]
    refine sepExists_elim fun srcBs =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hlen => ?_)
    exact Entails.trans (pure_sepConj_intro_left hlen (by sep_perm))
      (sepExists_intro (Φ := fun b => ⌜b.length = n⌝ ∗ _) srcBs)
  · refine ReachesEffAt.exists_left fun srcBs => ReachesEffAt.pure_left fun hlen => ?_
    have hcore := memcpySmall_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (n := n) (dqSrc := .full) (srcBs := srcBs)
      (rb := rb) (ct0 := ct0) hbase hn (by omega) (by omega) hx0 hx1 hx2
    refine hcore.conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [← hlen]
    exact ptsTo_to_ptsToAny srcPtr srcBs

end VerifiedLibraries.Musl.Ct
