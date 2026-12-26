/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.MemmoveSmall
import VerifiedLibraries.Musl.Proofs.Ct.Step

/-!
# Full-Length Constant-Time `memmove` Contracts (`VerifiedLibraries.Musl.Proofs.Ct.Memmove`)

Position-independent strict-`FEAT_DIT` (`ctTraceOwn`, zero `.nonDit`) constant-time `ReachesEffAt`
contracts for the full 95-word (`380` B) Zig/musl AArch64 `memmove` (`memmoveWords`) across
`0 ≤ n ≤ 2 ^ 24` (144 B stack), parameterized over arbitrary 4-byte-aligned `base : BitVec 64`:
- `n ≤ 63` delegated directly to `MemmoveSmall` via `ctCodeCtx_take`;
- `64 ≤ n ≤ 2 ^ 24` forward (`dstPtr.toNat ≤ srcPtr.toNat`, words `75..94`) and backward
  (`srcPtr.toNat < dstPtr.toNat`, words `51..74`) 16-byte SIMD loops matching
  `memmoveFwdLoopDelta`, `memmoveBackLoopDelta`, and `memmoveCtDelta`.
- Exports `memmove_ptsTo_reachesEff_ct`, `memmove_ro_reachesEff_ct`, `memmove_reachesEff_ct`,
  and `memmove_ct_ok` (`CalleeSavedPreservedFor .sysv`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep AtomSep.Effects AtomSep.ABI.V2

attribute [local simp] BitVec.add_assoc

/-! ## 1. BitVec, Register-Mask, & Framed Stepping Helpers -/

private def regAvoidsMask (keepMask : BitVec 32) : Reg → Bool
  | .gpr idx => if idx == 31#5 then true else !keepMask.getLsbD idx.toNat
  | .sp => !keepMask.getLsbD 31
  | .xzr => true

private theorem writeGpr_sp (rb : MachineRegs) (idx : BitVec 5) (v : BitVec 64) :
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
    refine ⟨fun i _ hm => ?_, fun _ => writeGpr_sp rb idx v⟩
    change (rb.writeGpr idx v).readGpr i = rb.readGpr i
    rw [MachineRegs.readGpr_writeGpr]
    by_cases h31 : (idx == 31#5) = true
    · simp only [h31, ↓reduceIte]
    · have h31f : (idx == 31#5) = false := Bool.eq_false_iff.mpr h31
      simp only [h31f, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hav ⊢
      have hne : i ≠ idx := fun heq => by subst heq; rw [hav] at hm; cases hm
      simp only [hne, ↓reduceIte]

private theorem vregMaskEq_writeReg64 (vkeep : BitVec 32) (rb : MachineRegs) (rd : Reg) (v : BitVec 64) :
    VregMaskEq vkeep rb (rb.writeReg64 rd v) :=
  vregMaskEq_of_simd_eq (writeReg64_simd rb rd v)

private theorem gprMaskEq_sp {mask : BitVec 32} {rb rb' : MachineRegs}
    (hm : GprMaskEq mask rb rb') (hbit : mask.getLsbD 31 = true := by decide) :
    rb'.sp = rb.sp :=
  hm.2 hbit

private theorem gprMaskEq_callee_of_body {rb rb' : MachineRegs}
    (hbody : GprMaskEq 0x1ff80000#32 rb rb')
    (hfp : rb'.x29 = rb.x29) (hlr : rb'.x30 = rb.x30) (hsp : rb'.sp = rb.sp) :
    GprMaskEq 0xfff80000#32 rb rb' := by
  refine ⟨fun i hi hm => ?_, fun _ => hsp⟩
  by_cases h29 : i = 29#5
  · subst h29; exact hfp
  · by_cases h30 : i = 30#5
    · subst h30; exact hlr
    · refine hbody.1 i hi ?_
      have hbit : ∀ p : Fin 32, p.val < 31 → p.val ≠ 29 → p.val ≠ 30 →
          (0xfff80000#32 : BitVec 32).getLsbD p.val = true →
          (0x1ff80000#32 : BitVec 32).getLsbD p.val = true := by decide
      exact hbit ⟨i.toNat, by omega⟩ hi
        (fun h => h29 (BitVec.eq_of_toNat_eq h))
        (fun h => h30 (BitVec.eq_of_toNat_eq h)) hm

private theorem bv_ofNat64_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

private theorem bv_ushiftRight_ofNat (m k : Nat) (hm : m < 2 ^ 64) :
    (BitVec.ofNat 64 m) >>> k = BitVec.ofNat 64 (m / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm)]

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

private theorem bv_align16_add_ofNat (p : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) (h16 : 16 ≤ n) :
    (p + BitVec.ofNat 64 n) &&& 0xfffffffffffffff0#64 =
      p + BitVec.ofNat 64 (n - (p + BitVec.ofNat 64 n).toNat % 16) := by
  rw [bv_and_align16_eq_sub]
  have hrem : (p + BitVec.ofNat 64 n).toNat % 16 ≤ n :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) h16
  rw [← bv_ofNat64_sub hrem hn]; bv_omega

private theorem bv_add_sub_cancel_left (a b : BitVec 64) : (a + b) - a = b := by bv_omega

private theorem bv_add_ofNat_sub (p : BitVec 64) {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    (p + BitVec.ofNat 64 a) - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  rw [← bv_ofNat64_sub hba ha]; bv_omega

private theorem bv_add_neg16 (a : BitVec 64) : a + 0xfffffffffffffff0#64 = a - 0x10#64 := by bv_omega

private theorem bv_word64_pair_decode (v1 v2 : BitVec 64) :
    decodeMemSizedPure .X64 false (leBytes64 v1 ++ leBytes64 v2) 0 = v1 ∧
    decodeMemSizedPure .X64 false (leBytes64 v1 ++ leBytes64 v2) 8 = v2 := by
  constructor
  · change AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1) 0 = v1
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 v1
  · change AsmCore.word64OfBytesLE (AsmCore.leBytes64 v2) 0 = v2
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 v2

private theorem encodeSimdQ128_length (v : BitVec 128) :
    (encodeSimdSizedPure .Q128 v).length = 16 := by
  simp [encodeSimdSizedPure]

private theorem evalBitfield_ubfm4 (old v : BitVec 64) :
    evalBitfield .W64 .UBFM old v 4 63 = v >>> 4 := by
  simp only [evalBitfield, beq_self_eq_true, Bool.and_true]; rfl

private theorem frame_heap {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc base : BitVec 64} {ws : List (BitVec 32)}
    {ct0 ct1 : List Effect} {rb rb' : MachineRegs} {H : SepProp}
    (h : ReachesEffAt onExit pc (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
           nextPc (ctCodeCtx base ws ∗ ctTraceOwn ct1 ∗ regsOwn rb')) :
    ReachesEffAt onExit pc (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ H)
      nextPc (ctCodeCtx base ws ∗ ctTraceOwn ct1 ∗ regsOwn rb' ∗ H) :=
  (h.frame H).conseq (by sep_perm) (by sep_perm)

private theorem reachesEffAt_post_trace_conseq {onExit : ProcessOutcome → List Effect → Prop}
    {pc0 pc1 : BitVec 64} {C P R1 R2 : SepProp} {ct1 ct2 : List Effect}
    (h : ReachesEffAt onExit pc0 P pc1 (C ∗ ctTraceOwn ct1 ∗ R1))
    (hR : R1 ⊢ R2) (heq : ct1 = ct2) :
    ReachesEffAt onExit pc0 P pc1 (C ∗ ctTraceOwn ct2 ∗ R2) :=
  heq ▸ h.conseq Entails.rfl (sepConj_mono_right _ (sepConj_mono_right _ hR))

private theorem pack_regs_post {C T H : SepProp} {rb' : MachineRegs} {P : MachineRegs → Prop}
    (hP : P rb') :
    (C ∗ T ∗ regsOwn rb' ∗ H) ⊢ (C ∗ T ∗ (∃ₛ r, ⌜P r⌝ ∗ regsOwn r) ∗ H) :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left hP Entails.rfl)
      (sepExists_intro (Φ := fun r => ⌜P r⌝ ∗ regsOwn r) rb'))))

private theorem frame_body_exists {onExit : ProcessOutcome → List Effect → Prop}
    {pc0 pc1 : BitVec 64} {C T0 T1 H1 H2 : SepProp} {rb : MachineRegs} {P : MachineRegs → Prop}
    (h : ReachesEffAt onExit pc0 (C ∗ T0 ∗ regsOwn rb ∗ H1) pc1
           (C ∗ T1 ∗ (∃ₛ rb', ⌜P rb'⌝ ∗ regsOwn rb') ∗ H1)) :
    ReachesEffAt onExit pc0 (C ∗ T0 ∗ regsOwn rb ∗ (H1 ∗ H2)) pc1
      (C ∗ T1 ∗ (∃ₛ rb', ⌜P rb'⌝ ∗ regsOwn rb') ∗ (H1 ∗ H2)) :=
  (h.frame H2).conseq (by sep_perm) (by sep_perm)

private theorem withStackFrame {onExit : ProcessOutcome → List Effect → Prop}
    {pc0 pc1 : BitVec 64} {sp : BitVec 64} {cap frame : Nat} {P Q : SepProp}
    (hle : frame ≤ cap)
    (hbody : cap ≤ sp.toNat → ReachesEffAt onExit pc0
      (P ∗ StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
        ptsToAny (sp - BitVec.ofNat 64 frame) frame)
      pc1
      (Q ∗ StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
        ptsToAny (sp - BitVec.ofNat 64 frame) frame)) :
    ReachesEffAt onExit pc0 (P ∗ StackAny sp cap) pc1 (Q ∗ StackAny sp cap) := by
  refine ReachesEffAt.conseq (P := ⌜cap ≤ sp.toNat ∧ frame ≤ sp.toNat⌝ ∗
      (P ∗ StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
        ptsToAny (sp - BitVec.ofNat 64 frame) frame)) ?_ ?_ Entails.rfl
  · refine Entails.trans (sepConj_mono_right _ (stackAny_split (sp := sp) (cap := cap) (frame := frame) hle)) ?_
    sep_perm
  · refine ReachesEffAt.pure_left fun ⟨hcap, _⟩ => ?_
    refine (hbody hcap).conseq Entails.rfl ?_
    refine Entails.trans (by sep_perm :
      (Q ∗ StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
        ptsToAny (sp - BitVec.ofNat 64 frame) frame) ⊢
      (Q ∗ (StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
        ptsToAny (sp - BitVec.ofNat 64 frame) frame))) ?_
    exact sepConj_mono_right _ (stackAny_join (sp := sp) (cap := cap) (frame := frame) hle hcap)

private theorem lift_ctCodeCtx_take {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc base : BitVec 64} {ws : List (BitVec 32)} {k : Nat} {P Q : SepProp}
    (hlen : 4 * ws.length ≤ 2 ^ 64)
    (h : ReachesEffAt onExit pc (ctCodeCtx base (ws.take k) ∗ P) nextPc (ctCodeCtx base (ws.take k) ∗ Q)) :
    ReachesEffAt onExit pc (ctCodeCtx base ws ∗ P) nextPc (ctCodeCtx base ws ∗ Q) := by
  refine ReachesEffAt.conseq ?_ (h.frame (ctCodeCtx base ws)) ?_
  · conv => lhs; rw [pers_dup (ctCodeCtx base ws)]
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (ctCodeCtx_take (k := k) hlen))) ?_
    sep_perm
  · exact Entails.trans (by sep_perm :
      ((ctCodeCtx base (ws.take k) ∗ Q) ∗ ctCodeCtx base ws) ⊢
      (ctCodeCtx base (ws.take k) ∗ (ctCodeCtx base ws ∗ Q))) (sepConj_elim_right _ _)

private theorem step_pure_heap {onExit : ProcessOutcome → List Effect → Prop}
    {base : BitVec 64} {ws : List (BitVec 32)} {H : SepProp} {idx : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (heval : evalPureInstr? (base + BitVec.ofNat 64 (4 * idx)) inst rb =
      some (base + BitVec.ofNat 64 (4 * (idx + 1)), rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hnodit : isMsrDitInstr inst = false := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ H)
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗ ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))]) ∗ regsOwn rb' ∗ H) :=
  frame_heap (step_pure_ct_w hbase hlen hidx hdec heval hpure hnodit)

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

private theorem step_ldrSimdQ_src {onExit : ProcessOutcome → List Effect → Prop}
    {base srcPtr ea : BitVec 64} {ws : List (BitVec 32)} {H1 H2 : SepProp}
    {idx off : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {vt : VReg} {addr : AddrMode} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ldrSimd .Q128 vt addr))
    (hsp : checkMemSPAligned (.ldrSimd .Q128 vt addr) rb = true)
    (haddr : evalAddrModePure rb addr = (ea, none))
    (hea_off : ea = srcPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ srcBs.length) (h64 : srcBs.length ≤ 2 ^ 64)
    (hav : calleeSavedVregMask.getLsbD vt.toNat = false := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H1 ∗ ptsTo srcPtr dqSrc srcBs ∗ H2))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memRead ea 16]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xffffffff#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb'⌝ ∗ regsOwn rb') ∗
        (H1 ∗ ptsTo srcPtr dqSrc srcBs ∗ H2)) := by
  have hs := step_memRead_slice_oblivious_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := srcPtr) (off := off) (width := 16) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (rb := rb) (ct0 := ct0)
    (dq := dqSrc) (fullBs := srcBs) (inst := .ldrSimd .Q128 vt addr)
    (effs := [.memRead ea 16])
    (P := fun rb' => GprMaskEq 0xffffffff#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb')
    hbase hlen hidx hdec hsp
    (by simp [evalMemReadAddr?, haddr, SimdMemSize.bytes]) hea_off hbnd h64
    (fun slice _ => by
      let rb' := rb.writeVReg128 vt (decodeSimdSizedPure .Q128 slice 0)
      refine ⟨rb', ?_, gprMaskEq_writeVReg128 _ _ _ _, vregMaskEq_writeVReg128 hav _⟩
      dsimp only [evalMemReadFinish?, rb']
      rw [haddr, pc_add_4_succ]; rfl)
    (by simp [evalMemReadEff?, haddr, SimdMemSize.bytes]) rfl
  exact (hs.frame (H1 ∗ H2)).conseq (by sep_perm) (by sep_perm)

private theorem step_ldrSimdQ_post_src {onExit : ProcessOutcome → List Effect → Prop}
    {base srcPtr ea : BitVec 64} {ws : List (BitVec 32)} {H1 H2 : SepProp}
    {idx off : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {vt : VReg} {rnIdx : BitVec 5} {disp : BitVec 64} {keepMask : BitVec 32}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ldrSimd .Q128 vt (.PostIndex (.gpr rnIdx) disp)))
    (hea_rn : rb.readGpr rnIdx = ea)
    (hea_off : ea = srcPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ srcBs.length) (h64 : srcBs.length ≤ 2 ^ 64)
    (hrn31 : rnIdx ≠ 31#5 := by decide)
    (havn : regAvoidsMask keepMask (.gpr rnIdx) = true := by decide)
    (havv : calleeSavedVregMask.getLsbD vt.toNat = false := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H1 ∗ ptsTo srcPtr dqSrc srcBs ∗ H2))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memRead ea 16]) ∗
        (∃ₛ rb', ⌜GprMaskEq keepMask rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.readGpr rnIdx = ea + disp⌝ ∗ regsOwn rb') ∗
        (H1 ∗ ptsTo srcPtr dqSrc srcBs ∗ H2)) := by
  have hs := step_memRead_slice_oblivious_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := srcPtr) (off := off) (width := 16) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (rb := rb) (ct0 := ct0)
    (dq := dqSrc) (fullBs := srcBs) (inst := .ldrSimd .Q128 vt (.PostIndex (.gpr rnIdx) disp))
    (effs := [.memRead ea 16])
    (P := fun rb' => GprMaskEq keepMask rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
      rb'.readGpr rnIdx = ea + disp)
    hbase hlen hidx hdec rfl
    (by simp [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, hea_rn, SimdMemSize.bytes])
    hea_off hbnd h64
    (fun slice _ => by
      let rb1 := rb.writeReg64 (.gpr rnIdx) (ea + disp)
      let rb2 := rb1.writeVReg128 vt (decodeSimdSizedPure .Q128 slice 0)
      have hrn2 : rb2.readGpr rnIdx = ea + disp := by
        change (rb.writeGpr rnIdx (ea + disp)).readGpr rnIdx = ea + disp
        rw [MachineRegs.readGpr_writeGpr]
        have hf : (rnIdx == 31#5) = false := beq_false_of_ne hrn31
        simp [hf]
      refine ⟨rb2, ?_,
        gprMaskEq_trans (gprMaskEq_writeReg64 _ havn) (gprMaskEq_writeVReg128 _ _ _ _),
        vregMaskEq_trans (vregMaskEq_writeReg64 _ _ _ _) (vregMaskEq_writeVReg128 havv _),
        hrn2⟩
      dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, rb2, rb1]
      rw [pc_add_4_succ]
      simp only [MachineRegs.readReg64, hea_rn])
    (by simp [evalMemReadEff?, evalAddrModePure, MachineRegs.readReg64, hea_rn, SimdMemSize.bytes]) rfl
  exact (hs.frame (H1 ∗ H2)).conseq (by sep_perm) (by sep_perm)

private theorem step_ldrSimdQ_stack {onExit : ProcessOutcome → List Effect → Prop}
    {base stackPtr ea : BitVec 64} {ws : List (BitVec 32)} {H1 H2 : SepProp}
    {idx off : Nat} {vt : VReg} {addr : AddrMode} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ldrSimd .Q128 vt addr))
    (hsp : checkMemSPAligned (.ldrSimd .Q128 vt addr) rb = true)
    (haddr : evalAddrModePure rb addr = (ea, none))
    (hea_off : ea = stackPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ 128)
    (hav : calleeSavedVregMask.getLsbD vt.toNat = false := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H1 ∗ H2 ∗ ptsToAny stackPtr 128))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memRead ea 16]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xffffffff#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb'⌝ ∗ regsOwn rb') ∗
        (H1 ∗ H2 ∗ ptsToAny stackPtr 128)) := by
  have hs := step_memRead_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := stackPtr) (off := off) (width := 16) (totalLen := 128) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (rb := rb) (ct0 := ct0)
    (inst := .ldrSimd .Q128 vt addr) (effs := [.memRead ea 16])
    (P := fun rb' => GprMaskEq 0xffffffff#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb')
    hbase hlen hidx hdec hsp
    (by simp [evalMemReadAddr?, haddr, SimdMemSize.bytes]) hea_off hbnd (by omega)
    (fun slice _ => by
      let rb' := rb.writeVReg128 vt (decodeSimdSizedPure .Q128 slice 0)
      refine ⟨rb', ?_, gprMaskEq_writeVReg128 _ _ _ _, vregMaskEq_writeVReg128 hav _⟩
      dsimp only [evalMemReadFinish?, rb']
      rw [haddr, pc_add_4_succ]; rfl)
    (by simp [evalMemReadEff?, haddr, SimdMemSize.bytes]) rfl
  exact (hs.frame (H1 ∗ H2)).conseq (by sep_perm) (by sep_perm)

private theorem step_ldpSimdQ_stack {onExit : ProcessOutcome → List Effect → Prop}
    {base stackPtr ea : BitVec 64} {ws : List (BitVec 32)} {H1 H2 : SepProp}
    {idx off : Nat} {vt1 vt2 : VReg} {rn : Reg} {disp : BitVec 64}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ldpSimd .Q128 vt1 vt2 (.Offset rn disp)))
    (hsp : checkMemSPAligned (.ldpSimd .Q128 vt1 vt2 (.Offset rn disp)) rb = true)
    (hea_rn : rb.readReg64 rn + disp = ea)
    (hea_off : ea = stackPtr + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ 128)
    (hav1 : calleeSavedVregMask.getLsbD vt1.toNat = false := by decide)
    (hav2 : calleeSavedVregMask.getLsbD vt2.toNat = false := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H1 ∗ H2 ∗ ptsToAny stackPtr 128))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)),
          .memRead ea 16, .memRead (ea + 16#64) 16]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xffffffff#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb'⌝ ∗ regsOwn rb') ∗
        (H1 ∗ H2 ∗ ptsToAny stackPtr 128)) := by
  have hs := step_memRead_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := stackPtr) (off := off) (width := 32) (totalLen := 128) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (rb := rb) (ct0 := ct0)
    (inst := .ldpSimd .Q128 vt1 vt2 (.Offset rn disp))
    (effs := [.memRead ea 16, .memRead (ea + 16#64) 16])
    (P := fun rb' => GprMaskEq 0xffffffff#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb')
    hbase hlen hidx hdec hsp
    (by simp [evalMemReadAddr?, evalAddrModePure, hea_rn, SimdMemSize.bytes]) hea_off hbnd (by omega)
    (fun slice _ => by
      let rb1 := rb.writeVReg128 vt1 (decodeSimdSizedPure .Q128 slice 0)
      let rb2 := rb1.writeVReg128 vt2 (decodeSimdSizedPure .Q128 slice 16)
      refine ⟨rb2, ?_,
        gprMaskEq_trans (gprMaskEq_writeVReg128 _ _ _ _) (gprMaskEq_writeVReg128 _ _ _ _),
        vregMaskEq_trans (vregMaskEq_writeVReg128 hav1 _) (vregMaskEq_writeVReg128 hav2 _)⟩
      dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, SimdMemSize.bytes, rb2, rb1]
      rw [pc_add_4_succ])
    (by simp [evalMemReadEff?, evalAddrModePure, hea_rn, SimdMemSize.bytes]) rfl
  exact (hs.frame (H1 ∗ H2)).conseq (by sep_perm) (by sep_perm)

private theorem step_strSimdQ_dst {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr ea : BitVec 64} {ws : List (BitVec 32)} {H : SepProp}
    {idx off n : Nat} {vt : VReg} {addr : AddrMode}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.strSimd .Q128 vt addr))
    (hsp : checkMemSPAligned (.strSimd .Q128 vt addr) rb = true)
    (haddr : evalAddrModePure rb addr = (ea, none))
    (hea_off : ea = dstPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ n) (h64 : n ≤ 2 ^ 64) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (ptsToAny dstPtr n ∗ H))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memWrite ea 16]) ∗
        regsOwn rb ∗ (ptsToAny dstPtr n ∗ H)) := by
  have hs := step_memWrite_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := dstPtr) (off := off) (totalLen := n) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (ct0 := ct0)
    (inst := .strSimd .Q128 vt addr) (newBs := encodeSimdSizedPure .Q128 (rb.readVReg128 vt))
    (rb' := rb) (effs := [.memWrite ea 16])
    hbase hlen hidx hdec hsp
    (by dsimp only [evalMemWrite?]; rw [haddr, pc_add_4_succ]; rfl)
    hea_off (by rw [encodeSimdQ128_length]; exact hbnd) h64
    (by simp [evalMemWriteEff?, haddr, SimdMemSize.bytes])
  exact (hs.frame H).conseq (by sep_perm) (by sep_perm)

private theorem step_strSimdQ_post_dst {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr ea : BitVec 64} {ws : List (BitVec 32)} {H : SepProp}
    {idx off n : Nat} {vt : VReg} {rnIdx : BitVec 5} {disp : BitVec 64}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.strSimd .Q128 vt (.PostIndex (.gpr rnIdx) disp)))
    (hea_rn : rb.readGpr rnIdx = ea)
    (hea_off : ea = dstPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ n) (h64 : n ≤ 2 ^ 64) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (ptsToAny dstPtr n ∗ H))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memWrite ea 16]) ∗
        regsOwn (rb.writeReg64 (.gpr rnIdx) (ea + disp)) ∗ (ptsToAny dstPtr n ∗ H)) := by
  have hs := step_memWrite_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := dstPtr) (off := off) (totalLen := n) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (rb := rb) (ct0 := ct0)
    (inst := .strSimd .Q128 vt (.PostIndex (.gpr rnIdx) disp))
    (newBs := encodeSimdSizedPure .Q128 (rb.readVReg128 vt))
    (rb' := rb.writeReg64 (.gpr rnIdx) (ea + disp)) (effs := [.memWrite ea 16])
    hbase hlen hidx hdec rfl
    (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]; simp [MachineRegs.readReg64, hea_rn])
    hea_off (by rw [encodeSimdQ128_length]; exact hbnd) h64
    (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, hea_rn, SimdMemSize.bytes])
  exact (hs.frame H).conseq (by sep_perm) (by sep_perm)

private theorem step_strSimdQ_stack {onExit : ProcessOutcome → List Effect → Prop}
    {base stackPtr ea : BitVec 64} {ws : List (BitVec 32)} {H1 H2 : SepProp}
    {idx off : Nat} {vt : VReg} {addr : AddrMode}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.strSimd .Q128 vt addr))
    (hsp : checkMemSPAligned (.strSimd .Q128 vt addr) rb = true)
    (haddr : evalAddrModePure rb addr = (ea, none))
    (hea_off : ea = stackPtr + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ 128) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H1 ∗ H2 ∗ ptsToAny stackPtr 128))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memWrite ea 16]) ∗
        regsOwn rb ∗ (H1 ∗ H2 ∗ ptsToAny stackPtr 128)) := by
  have hs := step_memWrite_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := stackPtr) (off := off) (totalLen := 128) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (ct0 := ct0)
    (inst := .strSimd .Q128 vt addr) (newBs := encodeSimdSizedPure .Q128 (rb.readVReg128 vt))
    (rb' := rb) (effs := [.memWrite ea 16])
    hbase hlen hidx hdec hsp
    (by dsimp only [evalMemWrite?]; rw [haddr, pc_add_4_succ]; rfl)
    hea_off (by rw [encodeSimdQ128_length]; exact hbnd) (by omega)
    (by simp [evalMemWriteEff?, haddr, SimdMemSize.bytes])
  exact (hs.frame (H1 ∗ H2)).conseq (by sep_perm) (by sep_perm)

private theorem step_stpSimdQ_stack {onExit : ProcessOutcome → List Effect → Prop}
    {base stackPtr ea : BitVec 64} {ws : List (BitVec 32)} {H1 H2 : SepProp}
    {idx off : Nat} {vt1 vt2 : VReg} {rn : Reg} {disp : BitVec 64}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.stpSimd .Q128 vt1 vt2 (.Offset rn disp)))
    (hsp : checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset rn disp)) rb = true)
    (hea_rn : rb.readReg64 rn + disp = ea)
    (hea_off : ea = stackPtr + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ 128) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ (H1 ∗ H2 ∗ ptsToAny stackPtr 128))
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)),
          .memWrite ea 16, .memWrite (ea + 16#64) 16]) ∗
        regsOwn rb ∗ (H1 ∗ H2 ∗ ptsToAny stackPtr 128)) := by
  have hs := step_memWrite_anySlice_ct_w (onExit := onExit) (base := base) (ws := ws)
    (idx := idx) (bufBase := stackPtr) (off := off) (totalLen := 128) (ea := ea)
    (nextPc := base + BitVec.ofNat 64 (4 * (idx + 1))) (ct0 := ct0)
    (inst := .stpSimd .Q128 vt1 vt2 (.Offset rn disp))
    (newBs := encodeSimdSizedPure .Q128 (rb.readVReg128 vt1) ++ encodeSimdSizedPure .Q128 (rb.readVReg128 vt2))
    (rb' := rb) (effs := [.memWrite ea 16, .memWrite (ea + 16#64) 16])
    hbase hlen hidx hdec hsp
    (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hea_rn])
    hea_off (by simp only [List.length_append, encodeSimdQ128_length]; omega) (by omega)
    (by simp [evalMemWriteEff?, evalAddrModePure, hea_rn, SimdMemSize.bytes])
  exact (hs.frame (H1 ∗ H2)).conseq (by sep_perm) (by sep_perm)

/-! ## 2. Shared Epilogue & 16-Byte SIMD Copy Loops (`64 ≤ n ≤ 2 ^ 24`) -/

private theorem memmove_4len : 4 * memmoveWords.length ≤ 2 ^ 64 := by
  rw [memmoveWords_length]; omega

private theorem memmove_epilogue_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {H : SepProp} {idx0 : Nat} {origRb rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0)
    (hidx0 : idx0 < memmoveWords.length)
    (hidx1 : idx0 + 1 < memmoveWords.length)
    (hidx2 : idx0 + 2 < memmoveWords.length)
    (hdec0 : Arm64.decode (memmoveWords[idx0]'hidx0) = some (.ldp .W64 false .x29 .x30 (.Offset .sp 0x80#64)))
    (hdec1 : Arm64.decode (memmoveWords[idx0 + 1]'hidx1) = some (.addSubImm .W64 .ADD .sp .sp 0x90#12 false))
    (hdec2 : Arm64.decode (memmoveWords[idx0 + 2]'hidx2) = some (.ret .x30))
    (hsp_al : origRb.sp.toNat % 16 = 0)
    (hbody : GprMaskEq 0x1ff80000#32 origRb rb)
    (hvbody : VregMaskEq calleeSavedVregMask origRb rb)
    (hx0 : rb.x0 = dstPtr)
    (hsp_rb : rb.sp = origRb.sp - 0x90#64) :
    let sp' := origRb.sp - 0x90#64
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx0))
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (H ∗ ptsTo (sp' + 0x80#64) .full (leBytes64 origRb.x29 ++ leBytes64 origRb.x30)))
      origRb.x30
      (ctCodeCtx base memmoveWords ∗
        ctTraceOwn (ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * idx0)),
          Effect.memRead (sp' + 0x80#64) 8, Effect.memRead (sp' + 0x88#64) 8,
          Effect.pc (base + BitVec.ofNat 64 (4 * (idx0 + 1))),
          Effect.pc (base + BitVec.ofNat 64 (4 * (idx0 + 2)))]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 origRb rb' ∧ VregMaskEq calleeSavedVregMask origRb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        (H ∗ ptsToAny (sp' + 0x80#64) 16)) := by
  intro sp'
  have hlen : 4 * memmoveWords.length ≤ 2 ^ 64 := memmove_4len
  have hsp'_al : sp'.toNat % 16 = 0 := bv_sp_sub_aligned hsp_al 144 (by decide)
  have hsp'_mask : ((sp' &&& 0b1111#64) == 0#64) = true := beq_iff_eq.mpr (bv_aligned16_mask hsp'_al)
  have hpair := bv_word64_pair_decode origRb.x29 origRb.x30
  have hlen16 : (leBytes64 origRb.x29 ++ leBytes64 origRb.x30).length = 16 := by simp [leBytes64]
  let rb1 : MachineRegs := (rb.writeReg64 .x29 origRb.x29).writeReg64 .x30 origRb.x30
  have hldp : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx0))
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (H ∗ ptsTo (sp' + 0x80#64) .full (leBytes64 origRb.x29 ++ leBytes64 origRb.x30)))
      (base + BitVec.ofNat 64 (4 * (idx0 + 1)))
      (ctCodeCtx base memmoveWords ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx0)),
          .memRead (sp' + 0x80#64) 8, .memRead ((sp' + 0x80#64) + 8#64) 8]) ∗
        regsOwn rb1 ∗
        (H ∗ ptsTo (sp' + 0x80#64) .full (leBytes64 origRb.x29 ++ leBytes64 origRb.x30))) := by
    have hs := step_memRead_ct_w (onExit := onExit) (base := base) (ws := memmoveWords)
      (idx := idx0) (width := 16) (ea := sp' + 0x80#64)
      (nextPc := base + BitVec.ofNat 64 (4 * (idx0 + 1)))
      (inst := .ldp .W64 false .x29 .x30 (.Offset .sp 0x80#64))
      (rb := rb) (rb' := rb1) (dq := .full) (bs := leBytes64 origRb.x29 ++ leBytes64 origRb.x30)
      (ct0 := ct0) (effs := [.memRead (sp' + 0x80#64) 8, .memRead ((sp' + 0x80#64) + 8#64) 8])
      hbase hlen hidx0 hdec0
      (by simp [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg,
        MachineRegs.spAligned, hsp_rb, sp', hsp'_mask])
      (by simp [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, hsp_rb, sp'])
      hlen16
      (by
        dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, pairMemWidth,
          MemWidth.bytes, MachineRegs.writeReg]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [pc_add_4_succ, hpair.1, hpair.2])
      (by simp [evalMemReadEff?, pairMemWidth, evalAddrModePure, MachineRegs.readReg64, hsp_rb, sp'])
      rfl
    exact (hs.frame H).conseq (by sep_perm) (by sep_perm)
  refine hldp.bind ?_
  have hrb1_sp : rb1.sp = sp' := by
    have hm : GprMaskEq 0x80000000#32 rb rb1 :=
      gprMaskEq_trans (gprMaskEq_writeReg64 _ (by decide)) (gprMaskEq_writeReg64 _ (by decide))
    exact (gprMaskEq_sp hm).trans hsp_rb
  have hrb1_x0 : rb1.x0 = dstPtr := by
    have hm : GprMaskEq 0x00000001#32 rb rb1 :=
      gprMaskEq_trans (gprMaskEq_writeReg64 _ (by decide)) (gprMaskEq_writeReg64 _ (by decide))
    exact (gprMaskEq_readGpr hm 0#5).trans hx0
  have hrb1_body : GprMaskEq 0x1ff80000#32 origRb rb1 :=
    gprMaskEq_trans hbody
      (gprMaskEq_trans (gprMaskEq_writeReg64 _ (by decide)) (gprMaskEq_writeReg64 _ (by decide)))
  have hrb1_vbody : VregMaskEq calleeSavedVregMask origRb rb1 :=
    vregMaskEq_trans hvbody
      (vregMaskEq_trans (vregMaskEq_writeReg64 _ _ _ _) (vregMaskEq_writeReg64 _ _ _ _))
  have hrb1_x29 : rb1.x29 = origRb.x29 := by
    have hm : GprMaskEq (1#32 <<< 29) (rb.writeReg64 .x29 origRb.x29) rb1 :=
      gprMaskEq_writeReg64 _ (by decide)
    have h1 : rb1.readGpr 29#5 = (rb.writeReg64 .x29 origRb.x29).readGpr 29#5 :=
      gprMaskEq_readGpr hm 29#5
    have h2 : (rb.writeReg64 .x29 origRb.x29).readGpr 29#5 = origRb.x29 := by
      change (rb.writeGpr 29#5 origRb.x29).readGpr 29#5 = origRb.x29
      rw [MachineRegs.readGpr_writeGpr]; simp
    simpa [MachineRegs.readGpr] using h1.trans h2
  have hrb1_x30 : rb1.x30 = origRb.x30 := by
    change ((rb.writeReg64 .x29 origRb.x29).writeGpr 30#5 origRb.x30).readGpr 30#5 = origRb.x30
    rw [MachineRegs.readGpr_writeGpr]; rfl
  let rb2 : MachineRegs := { rb1 with sp := origRb.sp }
  have hspBack : sp' + 0x90#64 = origRb.sp := bv_sp_sub_add_cancel origRb.sp 144
  refine (step_pure_heap (idx := idx0 + 1) (inst := .addSubImm .W64 .ADD .sp .sp 0x90#12 false) (rb' := rb2)
    hbase hlen hidx1 hdec1
    (by
      dsimp only [evalPureInstr?, evalAddSubImmPure]
      rw [pc_add_4_succ]
      simp [evalAddSubNoCarry, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, hrb1_sp, hspBack, rb2])
    (by decide) (by decide)).bind ?_
  have hrb2_cal : GprMaskEq 0xfff80000#32 origRb rb2 :=
    gprMaskEq_callee_of_body (gprMaskEq_trans hrb1_body
      ⟨fun _ _ _ => rfl, fun h => by simp at h⟩) hrb1_x29 hrb1_x30 rfl
  have hidx2_eq : idx0 + 1 + 1 = idx0 + 2 := by omega
  rw [hidx2_eq]
  refine reachesEffAt_post_trace_conseq
    (step_ret_heap (idx := idx0 + 2) (rb := rb2) hbase hlen hidx2 hdec2 hrb1_x30) ?_ ?_
  · refine sepConj_mono
      (Entails.trans (pure_sepConj_intro_left ⟨hrb2_cal, hrb1_vbody, hrb1_x0⟩ Entails.rfl)
        (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb2)) ?_
    refine sepConj_mono_right _ ?_
    rw [← hlen16]
    exact ptsTo_to_ptsToAny (sp' + 0x80#64) (leBytes64 origRb.x29 ++ leBytes64 origRb.x30)
  · have h88 : (sp' + 0x80#64) + 8#64 = sp' + 0x88#64 := by bv_omega
    simp only [h88, List.append_assoc]; rfl

/-- Backward 16-byte SIMD copy loop (words `64..67`, offsets `0x100..0x10c`) for `memmove`. -/
private theorem memmove_back_loop_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr sp' : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    (hbase : base.toNat % 4 = 0)
    (hn : n ≤ 2 ^ 24) (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64) :
    ∀ (k off : Nat) (curDst curSrc : BitVec 64) (rb : MachineRegs) (ct0 : List Effect),
      0 < k →
      16 * (k - 1) ≤ off →
      off + 16 ≤ n →
      curDst = dstPtr + BitVec.ofNat 64 off →
      curSrc = srcPtr + BitVec.ofNat 64 off →
      rb.x9 = BitVec.ofNat 64 k →
      rb.x10 = curDst →
      rb.x11 = curSrc →
      ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 64))
        (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))
        (base + BitVec.ofNat 64 (4 * 68))
        (ctCodeCtx base memmoveWords ∗
          ctTraceOwn (ct0 ++ memmoveBackLoopDelta base curDst curSrc k) ∗
          (∃ₛ rb', ⌜GprMaskEq 0xfffff1ff#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb'⌝ ∗ regsOwn rb') ∗
          (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hk; omega
  | succ j ih =>
    intro off curDst curSrc rb ct0 _ hoffLo hoffHi hcurDst hcurSrc hx9 hx10 hx11
    have hlen : 4 * memmoveWords.length ≤ 2 ^ 64 := memmove_4len
    have hn64 : n ≤ 2 ^ 64 := by omega
    have hkLt : j + 1 < 2 ^ 64 := by omega
    refine bind_exists_reg (step_ldrSimdQ_post_src (idx := 64) (off := off)
      (vt := 0#5) (rnIdx := 11#5) (disp := 0xfffffffffffffff0#64) (ea := curSrc) (keepMask := 0xfffff7ff#32)
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
      (by simpa [MachineRegs.readGpr] using hx11) hcurSrc (by omega) hsrc64)
      fun rb65 ⟨hm65, hv65, hx11_65⟩ => ?_
    have hx9_65 : rb65.x9 = BitVec.ofNat 64 (j + 1) := (gprMaskEq_readGpr hm65 9#5).trans hx9
    have hx10_65 : rb65.x10 = curDst := (gprMaskEq_readGpr hm65 10#5).trans hx10
    let ps65 := subPState (BitVec.ofNat 64 (j + 1)) 1#64
    let rb66 : MachineRegs := { rb65 with x9 := BitVec.ofNat 64 j, pstate := ps65 }
    have hsub1 : BitVec.ofNat 64 (j + 1) - 1#64 = BitVec.ofNat 64 j := bv_ofNat64_sub (by omega) hkLt
    refine (step_pure_heap (idx := 65) (inst := .addSubImm .W64 .SUBS .x9 .x9 1#12 false) (rb' := rb66)
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
      (by ct_eval; simp [hx9_65, hsub1, ps65, rb66]) (by decide) (by decide)).bind ?_
    have hne_iff : ConditionHolds .NE ps65 = decide (j ≠ 0) := by
      dsimp only [ps65]; rw [condHolds_ne_sub64]
      by_cases hj : j = 0
      · subst hj; decide
      · have hne : BitVec.ofNat 64 (j + 1) ≠ 1#64 := fun heq => by
          have ht := congrArg BitVec.toNat heq
          rw [bv_ofNat64_toNat hkLt] at ht
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
        simp [hj, hne]
    let rb67 : MachineRegs := rb66.writeReg64 .x10 (curDst + 0xfffffffffffffff0#64)
    refine (step_strSimdQ_post_dst (idx := 66) (off := off)
      (vt := 0#5) (rnIdx := 10#5) (disp := 0xfffffffffffffff0#64) (ea := curDst)
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
      (by simpa [rb66, MachineRegs.readGpr] using hx10_65) hcurDst (by omega) hn64).bind ?_
    have hm_to_67 : GprMaskEq 0xfffff1ff#32 rb rb67 := by
      have hm66 : GprMaskEq 0xfffff1ff#32 rb65 rb66 := by
        have h1 : rb66 = (rb65.writeReg64 .x9 (BitVec.ofNat 64 j)).setPState ps65 := rfl
        rw [h1]
        exact gprMaskEq_trans (gprMaskEq_writeReg64 _ (by decide)) (gprMaskEq_refl _ _)
      exact gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm65)
        (gprMaskEq_trans hm66 (gprMaskEq_writeReg64 _ (by decide)))
    have hv_to_67 : VregMaskEq calleeSavedVregMask rb rb67 :=
      vregMaskEq_trans hv65 (vregMaskEq_writeReg64 _ _ _ _)
    cases j with
    | zero =>
      refine reachesEffAt_post_trace
        ((step_condBr_heap (idx := 67) (taken := false) (inst := .bCond .NE 0xfffffffffffffff4#64)
          (nextPc := base + BitVec.ofNat 64 (4 * 68))
          hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
          (by simp [evalPureInstr?, rb66, MachineRegs.writeReg64, MachineRegs.writeGpr,
            hne_iff])
          (by simp [condBrTaken?, rb66, MachineRegs.writeReg64, MachineRegs.writeGpr,
            hne_iff])).conseq
          Entails.rfl (pack_regs_post ⟨hm_to_67, hv_to_67⟩)) ?_
      simp only [memmoveBackLoopDelta, List.append_assoc, List.append_nil]; rfl
    | succ m =>
      refine (step_condBr_heap (idx := 67) (taken := true) (inst := .bCond .NE 0xfffffffffffffff4#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 64))
        hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
        (by simp [evalPureInstr?, rb66, MachineRegs.writeReg64, MachineRegs.writeGpr,
          hne_iff])
        (by simp [condBrTaken?, rb66, MachineRegs.writeReg64, MachineRegs.writeGpr,
          hne_iff])).bind ?_
      have hdstPrev : curDst - 0x10#64 = dstPtr + BitVec.ofNat 64 (off - 16) := by
        rw [hcurDst]; exact bv_add_ofNat_sub dstPtr (by omega) (by omega)
      have hsrcPrev : curSrc - 0x10#64 = srcPtr + BitVec.ofNat 64 (off - 16) := by
        rw [hcurSrc]; exact bv_add_ofNat_sub srcPtr (by omega) (by omega)
      have hx9_67 : rb67.x9 = BitVec.ofNat 64 (m + 1) := by
        have hm : GprMaskEq (1#32 <<< 9) rb66 rb67 := gprMaskEq_writeReg64 _ (by decide)
        exact (gprMaskEq_readGpr hm 9#5).trans rfl
      have hx10_67 : rb67.x10 = curDst - 0x10#64 := by
        have h : rb67.readGpr 10#5 = curDst + 0xfffffffffffffff0#64 := by
          change (rb66.writeGpr 10#5 (curDst + 0xfffffffffffffff0#64)).readGpr 10#5 = _
          rw [MachineRegs.readGpr_writeGpr]; rfl
        simpa [MachineRegs.readGpr, bv_add_neg16] using h
      have hx11_67 : rb67.x11 = curSrc - 0x10#64 := by
        have hm1 : GprMaskEq (1#32 <<< 11) rb65 rb66 := by
          have h1 : rb66 = (rb65.writeReg64 .x9 (BitVec.ofNat 64 (m + 1))).setPState ps65 := rfl
          rw [h1]; exact gprMaskEq_writeReg64 _ (by decide)
        have hm2 : GprMaskEq (1#32 <<< 11) rb66 rb67 := gprMaskEq_writeReg64 _ (by decide)
        have h := (gprMaskEq_readGpr (gprMaskEq_trans hm1 hm2) 11#5).trans hx11_65
        simpa [MachineRegs.readGpr, bv_add_neg16] using h
      refine reachesEffAt_post_trace_conseq
        (ih (off - 16) (curDst - 0x10#64) (curSrc - 0x10#64) rb67 _
          (Nat.succ_pos m) (by omega) (by omega) hdstPrev hsrcPrev hx9_67 hx10_67 hx11_67) ?_ ?_
      · refine sepConj_mono_left _ ?_
        refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hv'⟩ => ?_
        exact Entails.trans
          (pure_sepConj_intro_left ⟨gprMaskEq_trans hm_to_67 hm', vregMaskEq_trans hv_to_67 hv'⟩ Entails.rfl)
          (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')
      · simp only [memmoveBackLoopDelta, List.append_assoc]; rfl

/-- Forward 16-byte SIMD copy loop (words `84..88`, offsets `0x150..0x160`) for `memmove`. -/
private theorem memmove_fwd_loop_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr sp' : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    (hbase : base.toNat % 4 = 0)
    (hn : n ≤ 2 ^ 24) (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64) :
    ∀ (k off : Nat) (rb : MachineRegs) (ct0 : List Effect),
      0 < k →
      off + 16 * k ≤ n →
      rb.x0 = dstPtr →
      rb.x1 = srcPtr →
      rb.x9 = BitVec.ofNat 64 off →
      rb.x10 = BitVec.ofNat 64 k →
      ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 84))
        (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))
        (base + BitVec.ofNat 64 (4 * 89))
        (ctCodeCtx base memmoveWords ∗
          ctTraceOwn (ct0 ++ memmoveFwdLoopDelta base dstPtr srcPtr off k) ∗
          (∃ₛ rb', ⌜GprMaskEq 0xfffff9ff#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb'⌝ ∗ regsOwn rb') ∗
          (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128)) := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ j ih =>
    intro off rb ct0 _ hoffBnd hx0 hx1 hx9 hx10
    have hlen : 4 * memmoveWords.length ≤ 2 ^ 64 := memmove_4len
    have hn64 : n ≤ 2 ^ 64 := by omega
    have hkLt : j + 1 < 2 ^ 64 := by omega
    refine bind_exists_reg (step_ldrSimdQ_src (idx := 84) (off := off)
      (vt := 0#5) (addr := .RegOffset .x1 .x9 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 off)
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx1, hx9])
      rfl (by omega) hsrc64) fun rb85 ⟨hm85, hv85⟩ => ?_
    have hx0_85 : rb85.x0 = dstPtr := (gprMaskEq_readGpr hm85 0#5).trans hx0
    have hx1_85 : rb85.x1 = srcPtr := (gprMaskEq_readGpr hm85 1#5).trans hx1
    have hx9_85 : rb85.x9 = BitVec.ofNat 64 off := (gprMaskEq_readGpr hm85 9#5).trans hx9
    have hx10_85 : rb85.x10 = BitVec.ofNat 64 (j + 1) := (gprMaskEq_readGpr hm85 10#5).trans hx10
    let ps85 := subPState (BitVec.ofNat 64 (j + 1)) 1#64
    let rb86 : MachineRegs := { rb85 with x10 := BitVec.ofNat 64 j, pstate := ps85 }
    have hsub1 : BitVec.ofNat 64 (j + 1) - 1#64 = BitVec.ofNat 64 j := bv_ofNat64_sub (by omega) hkLt
    refine (step_pure_heap (idx := 85) (inst := .addSubImm .W64 .SUBS .x10 .x10 1#12 false) (rb' := rb86)
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
      (by ct_eval; simp [hx10_85, hsub1, ps85, rb86]) (by decide) (by decide)).bind ?_
    have hne_iff : ConditionHolds .NE ps85 = decide (j ≠ 0) := by
      dsimp only [ps85]; rw [condHolds_ne_sub64]
      by_cases hj : j = 0
      · subst hj; decide
      · have hne : BitVec.ofNat 64 (j + 1) ≠ 1#64 := fun heq => by
          have ht := congrArg BitVec.toNat heq
          rw [bv_ofNat64_toNat hkLt] at ht
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
        simp [hj, hne]
    refine (step_strSimdQ_dst (idx := 86) (off := off)
      (vt := 0#5) (addr := .RegOffset .x0 .x9 .UXTX 0) (ea := dstPtr + BitVec.ofNat 64 off)
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, rb86, hx0_85, hx9_85])
      rfl (by omega) hn64).bind ?_
    have hadd16 : BitVec.ofNat 64 off + 0x10#64 = BitVec.ofNat 64 (off + 16) := by
      rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    let rb88 : MachineRegs := { rb86 with x9 := BitVec.ofNat 64 (off + 16) }
    refine (step_pure_heap (idx := 87) (inst := .addSubImm .W64 .ADD .x9 .x9 0x10#12 false) (rb' := rb88)
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
      (by ct_eval; simp [rb86, hx9_85, hadd16, rb88]) (by decide) (by decide)).bind ?_
    have hm_to_88 : GprMaskEq 0xfffff9ff#32 rb rb88 := by
      have hm1 : GprMaskEq 0xfffff9ff#32 rb85 rb86 := by
        have h1 : rb86 = (rb85.writeReg64 .x10 (BitVec.ofNat 64 j)).setPState ps85 := rfl
        rw [h1]; exact gprMaskEq_writeReg64 _ (by decide)
      have hm2 : GprMaskEq 0xfffff9ff#32 rb86 rb88 := by
        have h2 : rb88 = rb86.writeReg64 .x9 (BitVec.ofNat 64 (off + 16)) := rfl
        rw [h2]; exact gprMaskEq_writeReg64 _ (by decide)
      exact gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm85) (gprMaskEq_trans hm1 hm2)
    have hv_to_88 : VregMaskEq calleeSavedVregMask rb rb88 := hv85
    cases j with
    | zero =>
      refine reachesEffAt_post_trace
        ((step_condBr_heap (idx := 88) (taken := false) (inst := .bCond .NE 0xfffffffffffffff0#64)
          (nextPc := base + BitVec.ofNat 64 (4 * 89))
          hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
          (by simp [evalPureInstr?, rb88, rb86, hne_iff])
          (by simp [condBrTaken?, rb88, rb86, hne_iff])).conseq
          Entails.rfl (pack_regs_post ⟨hm_to_88, hv_to_88⟩)) ?_
      simp only [memmoveFwdLoopDelta, List.append_assoc, List.append_nil]; rfl
    | succ m =>
      refine (step_condBr_heap (idx := 88) (taken := true) (inst := .bCond .NE 0xfffffffffffffff0#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 84))
        hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
        (by simp [evalPureInstr?, rb88, rb86, hne_iff])
        (by simp [condBrTaken?, rb88, rb86, hne_iff])).bind ?_
      refine reachesEffAt_post_trace_conseq
        (ih (off + 16) rb88 _ (Nat.succ_pos m) (by omega) hx0_85 hx1_85 rfl rfl) ?_ ?_
      · refine sepConj_mono_left _ ?_
        refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hv'⟩ => ?_
        exact Entails.trans
          (pure_sepConj_intro_left ⟨gprMaskEq_trans hm_to_88 hm', vregMaskEq_trans hv_to_88 hv'⟩ Entails.rfl)
          (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')
      · simp only [memmoveFwdLoopDelta, List.append_assoc]; rfl

/-! ## 3. Large-Buffer Backward & Forward Bodies (`64 ≤ n ≤ 2 ^ 24`) -/

/-- `memmove` large backward body (`64 ≤ n ≤ 2 ^ 24`, `srcPtr < dstPtr`, words `51..71`), exiting to `idx 72`. -/
private theorem memmove_back_body_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr sp' : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0)
    (hn : n ≤ 2 ^ 24) (h64 : 64 ≤ n) (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hsp'_al : sp'.toNat % 16 = 0)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n)
    (hx29 : rb.x29 = sp' + 0x80#64) (hsp_rb : rb.sp = sp') :
    let remEnd := (dstPtr + BitVec.ofNat 64 n).toNat % 16
    let m := n - remEnd
    let cnt := m / 16
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 51))
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))
      (base + BitVec.ofNat 64 (4 * 72))
      (ctCodeCtx base memmoveWords ∗
        ctTraceOwn (ct0 ++
          [Effect.pc (base + 0xcc#64),
           Effect.pc (base + 0xd0#64),
           Effect.pc (base + 0xd4#64), Effect.memRead srcPtr 16,
           Effect.pc (base + 0xd8#64),
           Effect.pc (base + 0xdc#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n - 16)) 16,
           Effect.pc (base + 0xe0#64),
           Effect.pc (base + 0xe4#64), Effect.memWrite (sp' + 0x50#64) 16,
           Effect.pc (base + 0xe8#64),
           Effect.pc (base + 0xec#64), Effect.memWrite (sp' + 0x40#64) 16,
           Effect.pc (base + 0xf0#64), Effect.branch false,
           Effect.pc (base + 0xf4#64),
           Effect.pc (base + 0xf8#64),
           Effect.pc (base + 0xfc#64)] ++
          memmoveBackLoopDelta base (dstPtr + BitVec.ofNat 64 (m - 16)) (srcPtr + BitVec.ofNat 64 (m - 16)) cnt ++
          [Effect.pc (base + 0x110#64), Effect.memRead (sp' + 0x50#64) 16,
           Effect.pc (base + 0x114#64), Effect.memRead (sp' + 0x40#64) 16,
           Effect.pc (base + 0x118#64), Effect.memWrite dstPtr 16,
           Effect.pc (base + 0x11c#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n - 16)) 16]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0x1ff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr ∧ rb'.sp = sp'⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128)) := by
  intro remEnd m cnt
  have hlen : 4 * memmoveWords.length ≤ 2 ^ 64 := memmove_4len
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hremLt : remEnd < 16 := Nat.mod_lt _ (by decide)
  have hsp'_mask : ((sp' &&& 0b1111#64) == 0#64) = true := beq_iff_eq.mpr (bv_aligned16_mask hsp'_al)
  have hsub16 : BitVec.ofNat 64 n - 0x10#64 = BitVec.ofNat 64 (n - 16) := bv_ofNat64_sub (by omega) (by omega)
  let rb53 : MachineRegs := { rb with x9 := dstPtr + BitVec.ofNat 64 n, x8 := BitVec.ofNat 64 (n - 16) }
  refine (step_pureSeq_heap (idx := 51) (n := 2)
    (instrs := [.addSubShift .W64 .ADD .x9 .x2 .x0 .LSL 0, .addSubImm .W64 .SUB .x8 .x2 0x10#12 false]) (rb' := rb53)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by ct_eval; simp [hx0, hx2, hsub16, BitVec.add_comm, rb53])).bind ?_
  refine bind_exists_reg (step_ldrSimdQ_src (idx := 53) (off := 0) (vt := 1#5) (addr := .Offset .x1 0#64)
    (ea := srcPtr) hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb53, hx1])
    (by simp) (by omega) hsrc64) fun rb54 ⟨hm54, hv54⟩ => ?_
  have hx0_54 : rb54.x0 = dstPtr := (gprMaskEq_readGpr hm54 0#5).trans hx0
  have hx1_54 : rb54.x1 = srcPtr := (gprMaskEq_readGpr hm54 1#5).trans hx1
  have hx8_54 : rb54.x8 = BitVec.ofNat 64 (n - 16) := gprMaskEq_readGpr hm54 8#5
  have hx9_54 : rb54.x9 = dstPtr + BitVec.ofNat 64 n := gprMaskEq_readGpr hm54 9#5
  have hx29_54 : rb54.x29 = sp' + 0x80#64 := (gprMaskEq_readGpr hm54 29#5).trans hx29
  have hsp_54 : rb54.sp = sp' := (gprMaskEq_sp hm54).trans hsp_rb
  have halign : (dstPtr + BitVec.ofNat 64 n) &&& 0xfffffffffffffff0#64 = dstPtr + BitVec.ofNat 64 m :=
    bv_align16_add_ofNat dstPtr (by omega) (by omega)
  let rb55 : MachineRegs := { rb54 with x10 := dstPtr + BitVec.ofNat 64 m }
  refine (step_pure_heap (idx := 54) (inst := .logicalImm .W64 .AND .x10 .x9 0xfffffffffffffff0#64) (rb' := rb55)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by ct_eval; simp [hx9_54, halign, rb55]) (by decide) (by decide)).bind ?_
  refine bind_exists_reg (step_ldrSimdQ_src (idx := 55) (off := n - 16) (vt := 0#5)
    (addr := .RegOffset .x1 .x8 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 (n - 16))
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, rb55, hx1_54, hx8_54])
    rfl (by omega) hsrc64) fun rb56 ⟨hm56, hv56⟩ => ?_
  have hx0_56 : rb56.x0 = dstPtr := (gprMaskEq_readGpr hm56 0#5).trans hx0_54
  have hx1_56 : rb56.x1 = srcPtr := (gprMaskEq_readGpr hm56 1#5).trans hx1_54
  have hx8_56 : rb56.x8 = BitVec.ofNat 64 (n - 16) := (gprMaskEq_readGpr hm56 8#5).trans hx8_54
  have hx10_56 : rb56.x10 = dstPtr + BitVec.ofNat 64 m := gprMaskEq_readGpr hm56 10#5
  have hx29_56 : rb56.x29 = sp' + 0x80#64 := (gprMaskEq_readGpr hm56 29#5).trans hx29_54
  have hsp_56 : rb56.sp = sp' := (gprMaskEq_sp hm56).trans hsp_54
  let rb57 : MachineRegs := { rb56 with x9 := BitVec.ofNat 64 m }
  refine (step_pure_heap (idx := 56) (inst := .addSubShift .W64 .SUB .x9 .x10 .x0 .LSL 0) (rb' := rb57)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by ct_eval; simp [hx10_56, hx0_56, bv_add_sub_cancel_left, rb57]) (by decide) (by decide)).bind ?_
  refine (step_strSimdQ_stack (idx := 57) (off := 80) (vt := 1#5)
    (addr := .UnscaledOffset .x29 0xffffffffffffffd0#64) (ea := sp' + 0x50#64)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb57, hx29_56])
    rfl (by omega)).bind ?_
  have hlsr4 : (BitVec.ofNat 64 m) >>> 4 = BitVec.ofNat 64 cnt := bv_ushiftRight_ofNat m 4 (by omega)
  let rb59 : MachineRegs := { rb57 with x9 := BitVec.ofNat 64 cnt }
  refine (step_pure_heap (idx := 58) (inst := .bitfield .W64 .UBFM .x9 .x9 4 63) (rb' := rb59)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by ct_eval; simp [rb57, evalBitfield_ubfm4, hlsr4, rb59]) (by decide) (by decide)).bind ?_
  refine (step_strSimdQ_stack (idx := 59) (off := 64) (vt := 0#5)
    (addr := .Offset .sp 0x40#64) (ea := sp' + 0x40#64)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by simp [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg,
      MachineRegs.spAligned, rb59, rb57, hsp_56, hsp'_mask])
    (by simp [evalAddrModePure, MachineRegs.readReg64, rb59, rb57, hsp_56]) rfl (by omega)).bind ?_
  have hcntNe0 : BitVec.ofNat 64 cnt ≠ 0#64 := fun heq => by
    have ht := congrArg BitVec.toNat heq
    rw [bv_ofNat64_toNat (by omega)] at ht
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    dsimp only [cnt, m] at ht; omega
  refine (step_condBr_heap (idx := 60) (taken := false) (inst := .cbz .W64 false .x9 0x20#64)
    (nextPc := base + BitVec.ofNat 64 (4 * 61))
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by simp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      rb59, hcntNe0])
    (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      rb59, hcntNe0])).bind ?_
  have hmSub16 : (dstPtr + BitVec.ofNat 64 m) - 0x10#64 = dstPtr + BitVec.ofNat 64 (m - 16) :=
    bv_add_ofNat_sub dstPtr (by dsimp only [m]; omega) (by omega)
  let rb64 : MachineRegs := { rb59 with
    x10 := dstPtr + BitVec.ofNat 64 (m - 16),
    x11 := srcPtr + BitVec.ofNat 64 (m - 16) }
  refine (step_pureSeq_heap (idx := 61) (n := 3)
    (instrs := [.addSubImm .W64 .SUB .x10 .x10 0x10#12 false,
      .addSubShift .W64 .SUB .x11 .x10 .x0 .LSL 0,
      .addSubShift .W64 .ADD .x11 .x1 .x11 .LSL 0]) (rb' := rb64)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by ct_eval; simp [rb59, rb57, hx10_56, hx0_56, hx1_56, hmSub16, bv_add_sub_cancel_left, rb64])).bind ?_
  refine bind_exists_reg (memmove_back_loop_ct (onExit := onExit) (base := base) (dstPtr := dstPtr)
    (srcPtr := srcPtr) (sp' := sp') (n := n) (dqSrc := dqSrc) (srcBs := srcBs) hbase hn hsrcLen hsrc64
    cnt (m - 16) (dstPtr + BitVec.ofNat 64 (m - 16)) (srcPtr + BitVec.ofNat 64 (m - 16)) rb64 _
    (by dsimp only [cnt, m]; omega) (by dsimp only [cnt, m]; omega) (by dsimp only [m]; omega)
    rfl rfl rfl rfl rfl) fun rb68 ⟨hm68, hv68⟩ => ?_
  have hx0_68 : rb68.x0 = dstPtr := (gprMaskEq_readGpr hm68 0#5).trans hx0_56
  have hx8_68 : rb68.x8 = BitVec.ofNat 64 (n - 16) := (gprMaskEq_readGpr hm68 8#5).trans hx8_56
  have hx29_68 : rb68.x29 = sp' + 0x80#64 := (gprMaskEq_readGpr hm68 29#5).trans hx29_56
  have hsp_68 : rb68.sp = sp' := (gprMaskEq_sp hm68).trans hsp_56
  refine bind_exists_reg (step_ldrSimdQ_stack (idx := 68) (off := 80) (vt := 0#5)
    (addr := .UnscaledOffset .x29 0xffffffffffffffd0#64) (ea := sp' + 0x50#64)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx29_68])
    rfl (by omega)) fun rb69 ⟨hm69, hv69⟩ => ?_
  have hsp_69 : rb69.sp = sp' := (gprMaskEq_sp hm69).trans hsp_68
  refine bind_exists_reg (step_ldrSimdQ_stack (idx := 69) (off := 64) (vt := 1#5)
    (addr := .Offset .sp 0x40#64) (ea := sp' + 0x40#64)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by simp [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg,
      MachineRegs.spAligned, hsp_69, hsp'_mask])
    (by simp [evalAddrModePure, MachineRegs.readReg64, hsp_69]) rfl (by omega)) fun rb70 ⟨hm70, hv70⟩ => ?_
  have hm_68_70 : GprMaskEq 0xffffffff#32 rb68 rb70 := gprMaskEq_trans hm69 hm70
  have hx0_70 : rb70.x0 = dstPtr := (gprMaskEq_readGpr hm_68_70 0#5).trans hx0_68
  have hx8_70 : rb70.x8 = BitVec.ofNat 64 (n - 16) := (gprMaskEq_readGpr hm_68_70 8#5).trans hx8_68
  have hsp_70 : rb70.sp = sp' := (gprMaskEq_sp hm_68_70).trans hsp_68
  have hm_body : GprMaskEq 0x1ff80000#32 rb rb70 := by
    have h1 : GprMaskEq 0x1ff80000#32 rb rb53 :=
      gprMaskEq_mono_sub (by decide) (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    have h2 : GprMaskEq 0x1ff80000#32 rb54 rb55 :=
      gprMaskEq_mono_sub (by decide) (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    have h3 : GprMaskEq 0x1ff80000#32 rb56 rb64 :=
      gprMaskEq_mono_sub (by decide) (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    exact gprMaskEq_trans h1 (gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm54)
      (gprMaskEq_trans h2 (gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm56)
        (gprMaskEq_trans h3 (gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm68)
          (gprMaskEq_mono_sub (by decide) hm_68_70))))))
  have hv_body : VregMaskEq calleeSavedVregMask rb rb70 :=
    vregMaskEq_trans hv54 (vregMaskEq_trans hv56 (vregMaskEq_trans hv68 (vregMaskEq_trans hv69 hv70)))
  refine (step_strSimdQ_dst (idx := 70) (off := 0) (vt := 0#5) (addr := .Offset .x0 0#64) (ea := dstPtr)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0_70])
    (by simp) (by omega) hn64).bind ?_
  refine reachesEffAt_post_trace
    ((step_strSimdQ_dst (idx := 71) (off := n - 16) (vt := 1#5) (addr := .RegOffset .x0 .x8 .UXTX 0)
      (ea := dstPtr + BitVec.ofNat 64 (n - 16))
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_70, hx8_70])
      rfl (by omega) hn64).conseq Entails.rfl (pack_regs_post ⟨hm_body, hv_body, hx0_70, hsp_70⟩)) ?_
  dsimp only [pcRange]; simp only [List.append_assoc]; rfl

/-- `memmove` large forward body (`64 ≤ n ≤ 2 ^ 24`, `dstPtr ≤ srcPtr`, words `75..91`), exiting to `idx 92`. -/
private theorem memmove_fwd_body_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr sp' : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0)
    (hn : n ≤ 2 ^ 24) (h64 : 64 ≤ n) (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n)
    (hx29 : rb.x29 = sp' + 0x80#64) (hsp_rb : rb.sp = sp') :
    let off0 := 16 - srcPtr.toNat % 16
    let cnt := (n - off0) / 16
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 75))
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))
      (base + BitVec.ofNat 64 (4 * 92))
      (ctCodeCtx base memmoveWords ∗
        ctTraceOwn (ct0 ++
          [Effect.pc (base + 0x12c#64),
           Effect.pc (base + 0x130#64),
           Effect.pc (base + 0x134#64),
           Effect.pc (base + 0x138#64),
           Effect.pc (base + 0x13c#64), Effect.memRead srcPtr 16,
           Effect.pc (base + 0x140#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n - 16)) 16,
           Effect.pc (base + 0x144#64),
           Effect.pc (base + 0x148#64),
           Effect.pc (base + 0x14c#64), Effect.memWrite (sp' + 0x60#64) 16, Effect.memWrite (sp' + 0x70#64) 16] ++
          memmoveFwdLoopDelta base dstPtr srcPtr off0 cnt ++
          [Effect.pc (base + 0x164#64), Effect.memRead (sp' + 0x60#64) 16, Effect.memRead (sp' + 0x70#64) 16,
           Effect.pc (base + 0x168#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n - 16)) 16,
           Effect.pc (base + 0x16c#64), Effect.memWrite dstPtr 16]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0x1ff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr ∧ rb'.sp = sp'⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128)) := by
  intro off0 cnt
  have hlen : 4 * memmoveWords.length ≤ 2 ^ 64 := memmove_4len
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hmodLt : srcPtr.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hsub16 : BitVec.ofNat 64 n - 0x10#64 = BitVec.ofNat 64 (n - 16) := bv_ofNat64_sub (by omega) (by omega)
  have hoff0Eq : 0x10#64 - (srcPtr &&& 15#64) = BitVec.ofNat 64 off0 := by
    rw [bv_and15_eq_mod16]
    exact bv_ofNat64_sub (by omega) (by decide)
  let rb79 : MachineRegs := { rb with
    x8 := BitVec.ofNat 64 (n - 16),
    x9 := BitVec.ofNat 64 off0,
    x10 := 0x10#64 }
  refine (step_pureSeq_heap (idx := 75) (n := 4)
    (instrs := [.logicalImm .W64 .AND .x9 .x1 15#64,
      .moveWide .W32 .MOVZ .x10 0x10#16 0,
      .addSubImm .W64 .SUB .x8 .x2 0x10#12 false,
      .addSubShift .W64 .SUB .x9 .x10 .x9 .LSL 0]) (rb' := rb79)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by ct_eval; simp [hx1, hx2, hsub16, hoff0Eq, rb79])).bind ?_
  refine bind_exists_reg (step_ldrSimdQ_src (idx := 79) (off := 0) (vt := 0#5) (addr := .Offset .x1 0#64)
    (ea := srcPtr) hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb79, hx1])
    (by simp) (by omega) hsrc64) fun rb80 ⟨hm80, hv80⟩ => ?_
  have hx1_80 : rb80.x1 = srcPtr := (gprMaskEq_readGpr hm80 1#5).trans hx1
  have hx8_80 : rb80.x8 = BitVec.ofNat 64 (n - 16) := gprMaskEq_readGpr hm80 8#5
  refine bind_exists_reg (step_ldrSimdQ_src (idx := 80) (off := n - 16) (vt := 1#5)
    (addr := .RegOffset .x1 .x8 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 (n - 16))
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx1_80, hx8_80])
    rfl (by omega) hsrc64) fun rb81 ⟨hm81, hv81⟩ => ?_
  have hm_79_81 : GprMaskEq 0xffffffff#32 rb79 rb81 := gprMaskEq_trans hm80 hm81
  have hv_81 : VregMaskEq calleeSavedVregMask rb rb81 := vregMaskEq_trans hv80 hv81
  have hx0_81 : rb81.x0 = dstPtr := (gprMaskEq_readGpr hm_79_81 0#5).trans hx0
  have hx1_81 : rb81.x1 = srcPtr := (gprMaskEq_readGpr hm_79_81 1#5).trans hx1
  have hx2_81 : rb81.x2 = BitVec.ofNat 64 n := (gprMaskEq_readGpr hm_79_81 2#5).trans hx2
  have hx8_81 : rb81.x8 = BitVec.ofNat 64 (n - 16) := gprMaskEq_readGpr hm_79_81 8#5
  have hx9_81 : rb81.x9 = BitVec.ofNat 64 off0 := gprMaskEq_readGpr hm_79_81 9#5
  have hx29_81 : rb81.x29 = sp' + 0x80#64 := (gprMaskEq_readGpr hm_79_81 29#5).trans hx29
  have hsp_81 : rb81.sp = sp' := (gprMaskEq_sp hm_79_81).trans hsp_rb
  have hsubOff0 : BitVec.ofNat 64 n - BitVec.ofNat 64 off0 = BitVec.ofNat 64 (n - off0) :=
    bv_ofNat64_sub (by dsimp only [off0]; omega) (by omega)
  have hlsr4 : (BitVec.ofNat 64 (n - off0)) >>> 4 = BitVec.ofNat 64 cnt := bv_ushiftRight_ofNat (n - off0) 4 (by omega)
  let rb83 : MachineRegs := { rb81 with x10 := BitVec.ofNat 64 cnt }
  refine (step_pureSeq_heap (idx := 81) (n := 2)
    (instrs := [.addSubShift .W64 .SUB .x10 .x2 .x9 .LSL 0, .bitfield .W64 .UBFM .x10 .x10 4 63]) (rb' := rb83)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by ct_eval; simp only [hx2_81, hx9_81, hsubOff0, evalBitfield_ubfm4, hlsr4, rb83])).bind ?_
  refine (step_stpSimdQ_stack (idx := 83) (off := 96) (vt1 := 0#5) (vt2 := 1#5)
    (rn := .x29) (disp := 0xffffffffffffffe0#64) (ea := sp' + 0x60#64)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb83, hx29_81]) rfl (by omega)).bind ?_
  refine bind_exists_reg (memmove_fwd_loop_ct (onExit := onExit) (base := base) (dstPtr := dstPtr)
    (srcPtr := srcPtr) (sp' := sp') (n := n) (dqSrc := dqSrc) (srcBs := srcBs) hbase hn hsrcLen hsrc64
    cnt off0 rb83 _ (by dsimp only [cnt, off0]; omega) (by dsimp only [cnt, off0]; omega)
    hx0_81 hx1_81 hx9_81 rfl) fun rb89 ⟨hm89, hv89⟩ => ?_
  have hx0_89 : rb89.x0 = dstPtr := (gprMaskEq_readGpr hm89 0#5).trans hx0_81
  have hx8_89 : rb89.x8 = BitVec.ofNat 64 (n - 16) := (gprMaskEq_readGpr hm89 8#5).trans hx8_81
  have hx29_89 : rb89.x29 = sp' + 0x80#64 := (gprMaskEq_readGpr hm89 29#5).trans hx29_81
  have hsp_89 : rb89.sp = sp' := (gprMaskEq_sp hm89).trans hsp_81
  refine bind_exists_reg (step_ldpSimdQ_stack (idx := 89) (off := 96) (vt1 := 1#5) (vt2 := 0#5)
    (rn := .x29) (disp := 0xffffffffffffffe0#64) (ea := sp' + 0x60#64)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx29_89]) rfl (by omega))
    fun rb90 ⟨hm90, hv90⟩ => ?_
  have hx0_90 : rb90.x0 = dstPtr := (gprMaskEq_readGpr hm90 0#5).trans hx0_89
  have hx8_90 : rb90.x8 = BitVec.ofNat 64 (n - 16) := (gprMaskEq_readGpr hm90 8#5).trans hx8_89
  have hsp_90 : rb90.sp = sp' := (gprMaskEq_sp hm90).trans hsp_89
  have hm_body : GprMaskEq 0x1ff80000#32 rb rb90 := by
    have h1 : GprMaskEq 0x1ff80000#32 rb rb79 :=
      gprMaskEq_mono_sub (by decide) (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    have h2 : GprMaskEq 0x1ff80000#32 rb81 rb83 :=
      gprMaskEq_mono_sub (by decide) (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    exact gprMaskEq_trans h1 (gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm_79_81)
      (gprMaskEq_trans h2 (gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm89)
        (gprMaskEq_mono_sub (by decide) hm90))))
  have hv_body : VregMaskEq calleeSavedVregMask rb rb90 :=
    vregMaskEq_trans hv_81 (vregMaskEq_trans hv89 hv90)
  refine (step_strSimdQ_dst (idx := 90) (off := n - 16) (vt := 0#5) (addr := .RegOffset .x0 .x8 .UXTX 0)
    (ea := dstPtr + BitVec.ofNat 64 (n - 16))
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_90, hx8_90])
    rfl (by omega) hn64).bind ?_
  refine reachesEffAt_post_trace
    ((step_strSimdQ_dst (idx := 91) (off := 0) (vt := 1#5) (addr := .Offset .x0 0#64) (ea := dstPtr)
      hbase hlen (by rw [memmoveWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0_90])
      (by simp) (by omega) hn64).conseq Entails.rfl (pack_regs_post ⟨hm_body, hv_body, hx0_90, hsp_90⟩)) ?_
  have h70 : (sp' + 0x60#64) + 16#64 = sp' + 0x70#64 := by bv_omega
  dsimp only [pcRange]; simp only [h70, List.append_assoc]; rfl

/-- `memmove` large regime (`64 ≤ n ≤ 2 ^ 24`, 144 B stack) over `memmoveWords`. -/
private theorem memmove_ge64_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n cap : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (h64 : 64 ≤ n)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 144 ≤ cap)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap)
      rb.x30
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap) := by
  have hlen : 4 * memmoveWords.length ≤ 2 ^ 64 := memmove_4len
  have h0eq : base + BitVec.ofNat 64 (4 * 0) = base := BitVec.add_zero base
  have h16 : 16 ≤ n := by omega
  conv => arg 2; rw [← h0eq]
  refine ReachesEffAt.conseq
    (P := ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
      (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap))
    (Q := ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
      (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
        rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
      (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap))
    (by sep_perm) ?_ (by sep_perm)
  let ps0 := subPState (BitVec.ofNat 64 n) 0xf#64
  let rb1 : MachineRegs := { rb with pstate := ps0 }
  refine (step_pure_heap (idx := 0) (inst := .addSubImm .W64 .SUBS .xzr .x2 0xf#12 false) (rb' := rb1)
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by ct_eval; simp [hx2, ps0, rb1]) (by decide) (by decide)).bind ?_
  have hhi0f : ConditionHolds .HI ps0 = true := by
    dsimp only [ps0]
    have h15 : (0xf#64 : BitVec 64).toNat = 15 := rfl
    rw [condHolds_hi_sub64, h15, bv_ofNat64_toNat (by omega)]
    simp [show 15 < n by omega]
  refine (step_condBr_heap (idx := 1) (taken := true) (inst := .bCond .HI 0x34#64)
    (nextPc := base + BitVec.ofNat 64 (4 * 14))
    hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
    (by simp [evalPureInstr?, rb1, hhi0f])
    (by simp [condBrTaken?, rb1, hhi0f])).bind ?_
  rw [h0eq]
  let ct14 := (ct0 ++ [Effect.pc base]) ++ [Effect.pc (base + 4#64), Effect.branch true]
  let sp' := rb.sp - 0x90#64
  have hsp'_al : sp'.toNat % 16 = 0 := bv_sp_sub_aligned hsp 144 (by decide)
  have hsp'_mask : ((sp' &&& 0b1111#64) == 0#64) = true := beq_iff_eq.mpr (bv_aligned16_mask hsp'_al)
  refine ReachesEffAt.conseq
    (P := (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
      ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) ∗ StackAny rb.sp cap)
    (Q := (ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
      (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
        rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
      ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) ∗ StackAny rb.sp cap)
    (by sep_perm) ?_ (by sep_perm)
  refine withStackFrame (frame := 144) hcap fun _ => ?_
  refine ReachesEffAt.conseq
    (P := (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
      (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
      ptsToAny (sp' + 0x80#64) 16) ∗ StackAny sp' (cap - 144))
    (Q := (ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
      (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
        rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
      (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
      ptsToAny (sp' + 0x80#64) 16) ∗ StackAny sp' (cap - 144))
    ?_ ?_ ?_
  · refine Entails.trans (by sep_perm :
        _ ⊢ ptsToAny sp' 144 ∗
          ((ctCodeCtx base memmoveWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
            ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) ∗ StackAny sp' (cap - 144))) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsToAny_split (addr := sp') (m := 128) (n := 16) (by decide))) ?_
    sep_perm
  · refine ReachesEffAt.frame _ ?_
    refine ReachesEffAt.conseq (P := ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 16⌝ ∗
        (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
          ((ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
            ptsTo (sp' + 0x80#64) .full oldBs))) ?_ ?_ Entails.rfl
    · refine Entails.trans (by sep_perm :
          _ ⊢ ptsToAny (sp' + 0x80#64) 16 ∗
            (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
              (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))) ?_
      have hunf : (ptsToAny (sp' + 0x80#64) 16 ∗
          (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
            (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))) =
        ((∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 16⌝ ∗ ptsTo (sp' + 0x80#64) .full oldBs) ∗
          (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
            (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))) := rfl
      rw [hunf, sepExists_sepConj_left]
      refine sepExists_elim fun oldBs =>
        Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun h16b => ?_)
      exact Entails.trans (pure_sepConj_intro_left h16b (by sep_perm))
        (sepExists_intro (Φ := fun b => ⌜b.length = 16⌝ ∗ _) oldBs)
    · refine ReachesEffAt.exists_left fun oldBs => ReachesEffAt.pure_left fun hold16 => ?_
      let rb15 : MachineRegs := { rb1 with sp := sp' }
      refine (step_pure_heap (idx := 14) (inst := .addSubImm .W64 .SUB .sp .sp 0x90#12 false) (rb' := rb15)
        hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
        (by ct_eval; simp [rb1, sp', rb15]) (by decide) (by decide)).bind ?_
      have hstp15 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 15))
          (ctCodeCtx base memmoveWords ∗
            ctTraceOwn (ct14 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 14))]) ∗
            regsOwn rb15 ∗
            ((ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
              ptsTo (sp' + 0x80#64) .full oldBs))
          (base + BitVec.ofNat 64 (4 * 16))
          (ctCodeCtx base memmoveWords ∗
            ctTraceOwn ((ct14 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 14))]) ++
              [Effect.pc (base + BitVec.ofNat 64 (4 * 15)),
               Effect.memWrite (sp' + 0x80#64) 8, Effect.memWrite ((sp' + 0x80#64) + 8#64) 8]) ∗
            regsOwn rb15 ∗
            ((ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
              ptsTo (sp' + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))) := by
        have hs := step_memWrite_ct_w (onExit := onExit) (base := base) (ws := memmoveWords)
          (idx := 15) (ea := sp' + 0x80#64) (nextPc := base + BitVec.ofNat 64 (4 * 16))
          (inst := .stp .W64 .x29 .x30 (.Offset .sp 0x80#64)) (rb := rb15) (rb' := rb15)
          (oldBs := oldBs) (newBs := leBytes64 rb.x29 ++ leBytes64 rb.x30)
          (ct0 := ct14 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 14))])
          (effs := [.memWrite (sp' + 0x80#64) 8, .memWrite ((sp' + 0x80#64) + 8#64) 8])
          hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
          (by simp [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg,
            MachineRegs.spAligned, rb15, hsp'_mask])
          (by
            dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure]
            rw [pc_add_4_succ]
            simp [MachineRegs.readReg64, MachineRegs.readGpr, rb15, rb1])
          (by simp [hold16, leBytes64])
          (by simp [evalMemWriteEff?, pairMemWidth, evalAddrModePure, MachineRegs.readReg64, rb15])
        exact (hs.frame (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128)).conseq
          (by sep_perm) (by sep_perm)
      refine hstp15.bind ?_
      let ps17 := subPState (BitVec.ofNat 64 n) 0x3f#64
      let rb18 : MachineRegs := { rb15 with x29 := sp' + 0x80#64, pstate := ps17 }
      refine (step_pureSeq_heap (idx := 16) (n := 2)
        (instrs := [.addSubImm .W64 .ADD .x29 .sp 0x80#12 false,
          .addSubImm .W64 .SUBS .xzr .x2 0x3f#12 false]) (rb' := rb18)
        hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
        (by ct_eval; simp [rb15, rb1, hx2, ps17, rb18])).bind ?_
      have hhiT : ConditionHolds .HI ps17 = true := by
        dsimp only [ps17]
        have h63 : (0x3f#64 : BitVec 64).toNat = 63 := rfl
        rw [condHolds_hi_sub64, h63, bv_ofNat64_toNat (by omega)]
        simp [show 63 < n by omega]
      have hm_orig_18 : GprMaskEq 0x1ff80000#32 rb rb18 := by
        refine ⟨fun i _ hbit => ?_, fun h => by simp at h⟩
        have hne29 : i ≠ 29#5 := fun heq => by subst heq; simp at hbit
        have h1 : rb18.readGpr i = rb15.readGpr i := by
          change (rb15.writeGpr 29#5 (sp' + 0x80#64)).readGpr i = rb15.readGpr i
          rw [MachineRegs.readGpr_writeGpr]; simp [hne29]
        exact h1
      have h88 : (sp' + 0x80#64) + 8#64 = sp' + 0x88#64 := by bv_omega
      refine (step_condBr_heap (idx := 18) (taken := true) (inst := .bCond .HI 0x7c#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 49))
        hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
        (by simp [evalPureInstr?, rb18, hhiT])
        (by simp [condBrTaken?, rb18, hhiT])).bind ?_
      let ps49 := subPState srcPtr dstPtr
      let rb50 : MachineRegs := { rb18 with pstate := ps49 }
      refine (step_pure_heap (idx := 49) (inst := .addSubShift .W64 .SUBS .xzr .x1 .x0 .LSL 0) (rb' := rb50)
        hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
        (by ct_eval; simp [rb18, rb15, rb1, hx0, hx1, ps49, rb50]) (by decide) (by decide)).bind ?_
      have hcs : ConditionHolds .CS ps49 = decide (dstPtr.toNat ≤ srcPtr.toNat) :=
        condHolds_cs_sub64 srcPtr dstPtr
      by_cases hlePtr : dstPtr.toNat ≤ srcPtr.toNat
      · have hcsT : ConditionHolds .CS ps49 = true := by rw [hcs]; simp [hlePtr]
        refine (step_condBr_heap (idx := 50) (taken := true) (inst := .bCond .CS 0x64#64)
          (nextPc := base + BitVec.ofNat 64 (4 * 75))
          hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
          (by simp [evalPureInstr?, rb50, hcsT])
          (by simp [condBrTaken?, rb50, hcsT])).bind ?_
        refine bind_exists_reg (frame_body_exists (memmove_fwd_body_ct (onExit := onExit)
          (base := base) (dstPtr := dstPtr) (srcPtr := srcPtr) (sp' := sp') (n := n)
          (dqSrc := dqSrc) (srcBs := srcBs) (rb := rb50)
          hbase hn h64 hsrcLen hsrc64 hx0 hx1 hx2 rfl rfl))
          fun rb92 ⟨hm92, hv92, hx0_92, hsp_92⟩ => ?_
        refine reachesEffAt_post_trace
          (memmove_epilogue_ct (base := base) (idx0 := 92) (origRb := rb) (rb := rb92)
            hbase (by rw [memmoveWords_length]; decide) (by rw [memmoveWords_length]; decide)
            (by rw [memmoveWords_length]; decide)
            (by decide) (by decide) (by decide) hsp
            (gprMaskEq_trans hm_orig_18 hm92) hv92 hx0_92 hsp_92) ?_
        simp only [h88]
        dsimp only [ct14, pcRange, memmoveCtDelta, sp']
        simp only [h16, h64, hlePtr, ↓reduceIte, List.append_assoc]; rfl
      · have hcsF : ConditionHolds .CS ps49 = false := by rw [hcs]; simp [hlePtr]
        refine (step_condBr_heap (idx := 50) (taken := false) (inst := .bCond .CS 0x64#64)
          (nextPc := base + BitVec.ofNat 64 (4 * 51))
          hbase hlen (by rw [memmoveWords_length]; decide) (by decide)
          (by simp [evalPureInstr?, rb50, hcsF])
          (by simp [condBrTaken?, rb50, hcsF])).bind ?_
        refine bind_exists_reg (frame_body_exists (memmove_back_body_ct (onExit := onExit)
          (base := base) (dstPtr := dstPtr) (srcPtr := srcPtr) (sp' := sp') (n := n)
          (dqSrc := dqSrc) (srcBs := srcBs) (rb := rb50)
          hbase hn h64 hsrcLen hsrc64 hsp'_al hx0 hx1 hx2 rfl rfl))
          fun rb72 ⟨hm72, hv72, hx0_72, hsp_72⟩ => ?_
        refine reachesEffAt_post_trace
          (memmove_epilogue_ct (base := base) (idx0 := 72) (origRb := rb) (rb := rb72)
            hbase (by rw [memmoveWords_length]; decide) (by rw [memmoveWords_length]; decide)
            (by rw [memmoveWords_length]; decide)
            (by decide) (by decide) (by decide) hsp
            (gprMaskEq_trans hm_orig_18 hm72) hv72 hx0_72 hsp_72) ?_
        simp only [h88]
        dsimp only [ct14, pcRange, memmoveCtDelta, sp']
        simp only [h16, h64, hlePtr, ↓reduceIte, List.append_assoc]; rfl
  · refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToAny sp' 128 ∗ ptsToAny (sp' + 0x80#64) 16) ∗
          ((ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
            (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
              rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
            ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) ∗ StackAny sp' (cap - 144))) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsToAny_join (addr := sp') (m := 128) (n := 16) (by decide))) ?_
    sep_perm

/-! ## 4. Public Full-Length `memmove` CT Contracts -/

/-- Full-length constant-time `memmove(dstPtr, srcPtr, n)` (`0 ≤ n ≤ 2 ^ 24`, 144 B stack) for a
    disjoint source buffer `ptsTo srcPtr dqSrc srcBs` with arbitrary `dqSrc` (`.full` or `.discarded`). -/
public theorem memmove_ptsTo_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n cap : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 144 ≤ cap)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap)
      rb.x30
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap) := by
  by_cases h64 : 64 ≤ n
  · exact memmove_ge64_ct hbase hn h64 hsrcLen hsrc64 hsp hcap hx0 hx1 hx2
  · exact lift_ctCodeCtx_take (k := 49) memmove_4len
      (memmove_small_ptsTo_reachesEff_ct hbase (by omega) hsrcLen hsrc64 hsp hcap hx0 hx1 hx2)

/-- Full-length constant-time `memmove(dstPtr, srcPtr, n)` (`0 ≤ n ≤ 2 ^ 24`, 144 B stack) for a
    read-only (`.discarded`) source buffer `ptsTo srcPtr .discarded srcBs`. -/
public theorem memmove_ro_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n cap : Nat} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 144 ≤ cap)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .discarded srcBs ∗ StackAny rb.sp cap)
      rb.x30
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .discarded srcBs ∗ StackAny rb.sp cap) :=
  memmove_ptsTo_reachesEff_ct hbase hn hsrcLen hsrc64 hsp hcap hx0 hx1 hx2

/-- Full-length constant-time `memmove(dstPtr, srcPtr, n)` (`0 ≤ n ≤ 2 ^ 24`, 144 B stack) for
    disjoint `ptsToAny dstPtr n ∗ ptsToAny srcPtr n`. -/
public theorem memmove_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n cap : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 144 ≤ cap)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n ∗ StackAny rb.sp cap)
      rb.x30
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n ∗ StackAny rb.sp cap) := by
  refine ReachesEffAt.conseq (P := ∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .full srcBs ∗ StackAny rb.sp cap)) ?_ ?_ Entails.rfl
  · refine Entails.trans (by sep_perm :
        _ ⊢ ptsToAny srcPtr n ∗
          (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
            ptsToAny dstPtr n ∗ StackAny rb.sp cap)) ?_
    have hsplit : (ptsToAny srcPtr n ∗
        (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          ptsToAny dstPtr n ∗ StackAny rb.sp cap)) =
      ((∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗ ptsTo srcPtr .full srcBs) ∗
        (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          ptsToAny dstPtr n ∗ StackAny rb.sp cap)) := rfl
    rw [hsplit, sepExists_sepConj_left]
    refine sepExists_elim fun srcBs =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hlen => ?_)
    exact Entails.trans (pure_sepConj_intro_left hlen (by sep_perm))
      (sepExists_intro (Φ := fun b => ⌜b.length = n⌝ ∗ _) srcBs)
  · refine ReachesEffAt.exists_left fun srcBs => ReachesEffAt.pure_left fun hlen => ?_
    have hcore := memmove_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (n := n) (cap := cap) (dqSrc := .full)
      (srcBs := srcBs) (rb := rb) (ct0 := ct0)
      hbase hn (by omega) (by omega) hsp hcap hx0 hx1 hx2
    refine hcore.conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ ?_))))
    rw [← hlen]
    exact ptsTo_to_ptsToAny srcPtr srcBs

/-- Full-length constant-time `memmove` corollary with AAPCS64 `.sysv` `CalleeSavedPreservedFor`. -/
public theorem memmove_ct_ok {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n cap : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 144 ≤ cap)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap)
      rb.x30
      (ctCodeCtx base memmoveWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb' ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap) := by
  refine (memmove_ptsTo_reachesEff_ct hbase hn hsrcLen hsrc64 hsp hcap hx0 hx1 hx2).conseq Entails.rfl ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hg, hv, hx0'⟩ => ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨calleeSavedPreservedFor_sysv_of_masks hg hv, hx0'⟩ Entails.rfl)
    (sepExists_intro (Φ := fun r => ⌜CalleeSavedPreservedFor .sysv rb r ∧ r.x0 = dstPtr⌝ ∗ regsOwn r) rb')

end VerifiedLibraries.Musl.Ct
