/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.MemmoveDelta
import VerifiedLibraries.Musl.Proofs.Ct.Step

/-!
# Small-Buffer Constant-Time `memmove` Contracts (`VerifiedLibraries.Musl.Proofs.Ct.MemmoveSmall`)

Position-independent strict-`FEAT_DIT` (`ctTraceOwn`, zero `.nonDit`) constant-time `ReachesEffAt`
contracts for the 49-word (`196` B) small-buffer prefix `memmoveSmallWords` of Zig/musl AArch64
`memmove`, parameterized over arbitrary 4-byte-aligned `base : BitVec 64`:
- `memmove_lt16_ptsTo_reachesEff_ct` & `memmove_lt16_reachesEff_ct` (`0 ≤ n < 16`, 0 B stack);
- `memmove_small_ptsTo_reachesEff_ct`, `memmove_small_ro_reachesEff_ct`, &
  `memmove_small_reachesEff_ct` (`0 ≤ n ≤ 63`, 144 B stack).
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

private theorem gprMaskEq_writeReg {keepMask : BitVec 32} {rb : MachineRegs} {w : Width}
    {rd : Reg} (v : BitVec 64) (hav : regAvoidsMask keepMask rd = true) :
    GprMaskEq keepMask rb (rb.writeReg w rd v) := by
  cases w <;> exact gprMaskEq_writeReg64 _ hav

private theorem vregMaskEq_writeReg64 (vkeep : BitVec 32) (rb : MachineRegs) (rd : Reg) (v : BitVec 64) :
    VregMaskEq vkeep rb (rb.writeReg64 rd v) :=
  vregMaskEq_of_simd_eq (writeReg64_simd rb rd v)

private theorem gprMaskEq_sp {mask : BitVec 32} {rb rb' : MachineRegs}
    (hm : GprMaskEq mask rb rb') (hbit : mask.getLsbD 31 = true := by decide) :
    rb'.sp = rb.sp :=
  hm.2 hbit

private theorem gprMaskEq_to_callee {mask : BitVec 32} {rb rb' : MachineRegs}
    (hm : GprMaskEq mask rb rb')
    (hsub : 0xfff80000#32 &&& ~~~mask = 0#32 := by decide) :
    GprMaskEq 0xfff80000#32 rb rb' :=
  gprMaskEq_mono_sub hsub hm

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

private theorem bv_and4_half {n : Nat} (hn : n < 16) :
    (BitVec.ofNat 64 (n / 2)) &&& 4#64 = BitVec.ofNat 64 (if 8 ≤ n then 4 else 0) := by
  have hfin : ∀ m : Fin 8, (BitVec.ofNat 64 m.val) &&& 4#64 = BitVec.ofNat 64 (if 4 ≤ m.val then 4 else 0) := by
    decide
  have hlt : n / 2 < 8 := by omega
  have hiff : (4 ≤ n / 2) ↔ (8 ≤ n) := by omega
  simpa [hiff] using hfin ⟨n / 2, hlt⟩

private theorem bv_and16_half {n : Nat} (hn : n < 64) :
    (BitVec.ofNat 64 (n / 2)) &&& 16#64 = BitVec.ofNat 64 (if 32 ≤ n then 16 else 0) := by
  have hfin : ∀ m : Fin 32, (BitVec.ofNat 64 m.val) &&& 16#64 = BitVec.ofNat 64 (if 16 ≤ m.val then 16 else 0) := by
    decide
  have hlt : n / 2 < 32 := by omega
  have hiff : (16 ≤ n / 2) ↔ (32 ≤ n) := by omega
  simpa [hiff] using hfin ⟨n / 2, hlt⟩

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

private theorem evalBitfield_ubfm1 (old v : BitVec 64) :
    evalBitfield .W64 .UBFM old v 1 63 = v >>> 1 := by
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

/-! ## 2. Small-Buffer `memmove` Regimes (`n < 16` & `16 ≤ n ≤ 63`) -/

private theorem memmoveSmall_4len : 4 * memmoveSmallWords.length ≤ 2 ^ 64 := by
  rw [memmoveSmallWords_length]; omega

private theorem memmoveSmall_epilogue_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {H : SepProp} {origRb rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0)
    (hsp_al : origRb.sp.toNat % 16 = 0)
    (hbody : GprMaskEq 0x1ff80000#32 origRb rb)
    (hvbody : VregMaskEq calleeSavedVregMask origRb rb)
    (hx0 : rb.x0 = dstPtr)
    (hsp_rb : rb.sp = origRb.sp - 0x90#64) :
    let sp' := origRb.sp - 0x90#64
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 33))
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (H ∗ ptsTo (sp' + 0x80#64) .full (leBytes64 origRb.x29 ++ leBytes64 origRb.x30)))
      origRb.x30
      (ctCodeCtx base memmoveSmallWords ∗
        ctTraceOwn (ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 33)),
          Effect.memRead (sp' + 0x80#64) 8, Effect.memRead (sp' + 0x88#64) 8,
          Effect.pc (base + BitVec.ofNat 64 (4 * 34)),
          Effect.pc (base + BitVec.ofNat 64 (4 * 35))]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 origRb rb' ∧ VregMaskEq calleeSavedVregMask origRb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        (H ∗ ptsToAny (sp' + 0x80#64) 16)) := by
  intro sp'
  have hlen : 4 * memmoveSmallWords.length ≤ 2 ^ 64 := memmoveSmall_4len
  have hsp'_al : sp'.toNat % 16 = 0 := bv_sp_sub_aligned hsp_al 144 (by decide)
  have hsp'_mask : ((sp' &&& 0b1111#64) == 0#64) = true := beq_iff_eq.mpr (bv_aligned16_mask hsp'_al)
  have hpair := bv_word64_pair_decode origRb.x29 origRb.x30
  have hlen16 : (leBytes64 origRb.x29 ++ leBytes64 origRb.x30).length = 16 := by simp [leBytes64]
  let rb1 : MachineRegs := (rb.writeReg64 .x29 origRb.x29).writeReg64 .x30 origRb.x30
  have hldp : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 33))
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (H ∗ ptsTo (sp' + 0x80#64) .full (leBytes64 origRb.x29 ++ leBytes64 origRb.x30)))
      (base + BitVec.ofNat 64 (4 * 34))
      (ctCodeCtx base memmoveSmallWords ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * 33)),
          .memRead (sp' + 0x80#64) 8, .memRead ((sp' + 0x80#64) + 8#64) 8]) ∗
        regsOwn rb1 ∗
        (H ∗ ptsTo (sp' + 0x80#64) .full (leBytes64 origRb.x29 ++ leBytes64 origRb.x30))) := by
    have hs := step_memRead_ct_w (onExit := onExit) (base := base) (ws := memmoveSmallWords)
      (idx := 33) (width := 16) (ea := sp' + 0x80#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 34))
      (inst := .ldp .W64 false .x29 .x30 (.Offset .sp 0x80#64))
      (rb := rb) (rb' := rb1) (dq := .full) (bs := leBytes64 origRb.x29 ++ leBytes64 origRb.x30)
      (ct0 := ct0) (effs := [.memRead (sp' + 0x80#64) 8, .memRead ((sp' + 0x80#64) + 8#64) 8])
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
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
  refine (step_pure_heap (idx := 34) (inst := .addSubImm .W64 .ADD .sp .sp 0x90#12 false) (rb' := rb2)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
    (by
      dsimp only [evalPureInstr?, evalAddSubImmPure]
      rw [pc_add_4_succ]
      simp [evalAddSubNoCarry, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, hrb1_sp, hspBack, rb2])
    (by decide) (by decide)).bind ?_
  have hrb2_cal : GprMaskEq 0xfff80000#32 origRb rb2 :=
    gprMaskEq_callee_of_body (gprMaskEq_trans hrb1_body
      ⟨fun _ _ _ => rfl, fun h => by simp at h⟩) hrb1_x29 hrb1_x30 rfl
  refine reachesEffAt_post_trace_conseq
    (step_ret_heap (idx := 35) (rb := rb2) hbase hlen
      (by rw [memmoveSmallWords_length]; decide) (by decide) hrb1_x30) ?_ ?_
  · refine sepConj_mono
      (Entails.trans (pure_sepConj_intro_left ⟨hrb2_cal, hrb1_vbody, hrb1_x0⟩ Entails.rfl)
        (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb2)) ?_
    refine sepConj_mono_right _ ?_
    rw [← hlen16]
    exact ptsTo_to_ptsToAny (sp' + 0x80#64) (leBytes64 origRb.x29 ++ leBytes64 origRb.x30)
  · have h88 : (sp' + 0x80#64) + 8#64 = sp' + 0x88#64 := by bv_omega
    simp only [h88, List.append_assoc]; rfl

/-- `memmove` small regime (`0 ≤ n < 16`, 0 B stack, no SIMD touched) over `memmoveSmallWords`,
    starting at word `idx 2`. -/
private theorem memmove_lt16_body_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr sp : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb2 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0)
    (hlt16 : n < 16) (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb2.x0 = dstPtr) (hx1 : rb2.x1 = srcPtr) (hx2 : rb2.x2 = BitVec.ofNat 64 n) :
    let ct2 := (ct0 ++ [Effect.pc base]) ++ [Effect.pc (base + 4#64), Effect.branch false]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 2))
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct2 ∗ regsOwn rb2 ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
      rb2.x30
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb2 rb' ∧ VregMaskEq calleeSavedVregMask rb2 rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)) := by
  intro ct2
  have hlen : 4 * memmoveSmallWords.length ≤ 2 ^ 64 := memmoveSmall_4len
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hnot16 : ¬(16 ≤ n) := by omega
  let ps2 := subPState (BitVec.ofNat 64 n) 3#64
  let rb3 : MachineRegs := { rb2 with pstate := ps2 }
  refine (step_pure_heap (idx := 2) (inst := .addSubImm .W64 .SUBS .xzr .x2 3#12 false) (rb' := rb3)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
    (by ct_eval; simp [hx2, ps2, rb3]) (by decide) (by decide)).bind ?_
  have hhi3 : ConditionHolds .HI ps2 = decide (3 < n) := by
    dsimp only [ps2]
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    rw [condHolds_hi_sub64, h3, bv_ofNat64_toNat (by omega)]
  by_cases h4 : 4 ≤ n
  · have hhiT : ConditionHolds .HI ps2 = true := by rw [hhi3]; simp [show 3 < n by omega]
    refine (step_condBr_heap (idx := 3) (taken := true) (inst := .bCond .HI 0x84#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 36))
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, rb3, hhiT])
      (by simp [condBrTaken?, rb3, hhiT])).bind ?_
    let mid4 := if 8 ≤ n then 4 else 0
    let end4 := (n - 4) - mid4
    have hmid4Le : mid4 ≤ n - 4 := by dsimp only [mid4]; by_cases h8 : 8 ≤ n <;> simp [h8] <;> omega
    have hmid4Bnd : mid4 + 4 ≤ n := by omega
    have hend4Bnd : end4 + 4 ≤ n := by dsimp only [end4]; omega
    have hlsr1 : (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := bv_ushiftRight_ofNat n 1 (by omega)
    have hsub4 : BitVec.ofNat 64 n - 4#64 = BitVec.ofNat 64 (n - 4) := bv_ofNat64_sub h4 (by omega)
    let rb38 : MachineRegs := { rb3 with x8 := BitVec.ofNat 64 (n / 2), x9 := BitVec.ofNat 64 (n - 4) }
    refine (step_pureSeq_heap (idx := 36) (n := 2)
      (instrs := [.bitfield .W64 .UBFM .x8 .x2 1 63, .addSubImm .W64 .SUB .x9 .x2 4#12 false]) (rb' := rb38)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
      (by
        have hz4 : BitVec.zeroExtend 64 4#12 = 4#64 := rfl
        ct_eval; simp only [rb3, hx2, evalBitfield_ubfm1, hlsr1, hz4, hsub4, rb38])).bind ?_
    refine bind_exists_reg (step_ldr_src (idx := 38) (off := 0) (w := .W32) (sz := .W32) (rt := .x10)
      (addr := .Offset .x1 0#64) (ea := srcPtr) (keepMask := 0xfff80307#32)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb38, rb3, hx1])
      (by simp) (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb39 ⟨hm39, hsim39⟩ => ?_
    have hx1_39 : rb39.x1 = srcPtr := (gprMaskEq_readGpr hm39 1#5).trans hx1
    have hx9_39 : rb39.x9 = BitVec.ofNat 64 (n - 4) := gprMaskEq_readGpr hm39 9#5
    refine bind_exists_reg (step_ldr_src (idx := 39) (off := n - 4) (w := .W32) (sz := .W32) (rt := .x11)
      (addr := .RegOffset .x1 .x9 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 (n - 4)) (keepMask := 0xfff80707#32)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx1_39, hx9_39])
      rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb40 ⟨hm40, hsim40⟩ => ?_
    have hm_38_40 : GprMaskEq 0xfff80307#32 rb38 rb40 :=
      gprMaskEq_trans hm39 (gprMaskEq_mono_sub (by decide) hm40)
    have hsim_40 : rb40.simd = rb2.simd := hsim40.trans hsim39
    have hx0_40 : rb40.x0 = dstPtr := (gprMaskEq_readGpr hm_38_40 0#5).trans hx0
    have hx1_40 : rb40.x1 = srcPtr := (gprMaskEq_readGpr hm_38_40 1#5).trans hx1
    have hx8_40 : rb40.x8 = BitVec.ofNat 64 (n / 2) := gprMaskEq_readGpr hm_38_40 8#5
    have hx9_40 : rb40.x9 = BitVec.ofNat 64 (n - 4) := gprMaskEq_readGpr hm_38_40 9#5
    have hand4 : (BitVec.ofNat 64 (n / 2)) &&& 4#64 = BitVec.ofNat 64 mid4 := bv_and4_half hlt16
    have hsubMid4 : BitVec.ofNat 64 (n - 4) - BitVec.ofNat 64 mid4 = BitVec.ofNat 64 end4 :=
      bv_ofNat64_sub hmid4Le (by omega)
    let rb42 : MachineRegs := { rb40 with x8 := BitVec.ofNat 64 mid4, x12 := BitVec.ofNat 64 end4 }
    refine (step_pureSeq_heap (idx := 40) (n := 2)
      (instrs := [.logicalImm .W64 .AND .x8 .x8 4#64, .addSubShift .W64 .SUB .x12 .x9 .x8 .LSL 0]) (rb' := rb42)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
      (by ct_eval; simp [hx8_40, hx9_40, hand4, hsubMid4, rb42])).bind ?_
    refine bind_exists_reg (step_ldr_src (idx := 42) (off := mid4) (w := .W32) (sz := .W32) (rt := .x13)
      (addr := .RegOffset .x1 .x8 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 mid4) (keepMask := 0xfff81f07#32)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, rb42, hx1_40])
      rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb43 ⟨hm43, hsim43⟩ => ?_
    have hx1_43 : rb43.x1 = srcPtr := (gprMaskEq_readGpr hm43 1#5).trans hx1_40
    have hx12_43 : rb43.x12 = BitVec.ofNat 64 end4 := gprMaskEq_readGpr hm43 12#5
    refine bind_exists_reg (step_ldr_src (idx := 43) (off := end4) (w := .W32) (sz := .W32) (rt := .x14)
      (addr := .RegOffset .x1 .x12 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 end4) (keepMask := 0xfff81f07#32)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx1_43, hx12_43])
      rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb44 ⟨hm44, hsim44⟩ => ?_
    have hm_42_44 : GprMaskEq 0xfff81f07#32 rb42 rb44 := gprMaskEq_trans hm43 hm44
    have hsim_44 : rb44.simd = rb2.simd := hsim44.trans (hsim43.trans hsim_40)
    have hx0_44 : rb44.x0 = dstPtr := (gprMaskEq_readGpr hm_42_44 0#5).trans hx0_40
    have hx8_44 : rb44.x8 = BitVec.ofNat 64 mid4 := gprMaskEq_readGpr hm_42_44 8#5
    have hx9_44 : rb44.x9 = BitVec.ofNat 64 (n - 4) := (gprMaskEq_readGpr hm_42_44 9#5).trans hx9_40
    have hx12_44 : rb44.x12 = BitVec.ofNat 64 end4 := gprMaskEq_readGpr hm_42_44 12#5
    have hm_2_38 : GprMaskEq 0xfff80000#32 rb2 rb38 :=
      gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hm_40_42 : GprMaskEq 0xfff80000#32 rb40 rb42 :=
      gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hm_cal : GprMaskEq 0xfff80000#32 rb2 rb44 :=
      gprMaskEq_trans hm_2_38 (gprMaskEq_trans (gprMaskEq_to_callee hm_38_40)
        (gprMaskEq_trans hm_40_42 (gprMaskEq_to_callee hm_42_44)))
    have hx30_44 : rb44.x30 = rb2.x30 := gprMaskEq_readGpr hm_cal 30#5
    refine (step_str_dst (idx := 44) (off := 0) (sz := .W32) (rt := .x10) (addr := .Offset .x0 0#64)
      (ea := dstPtr) hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0_44])
      (by simp) (by simp [MemWidth.bytes]; omega) hn64).bind ?_
    refine (step_str_dst (idx := 45) (off := mid4) (sz := .W32) (rt := .x13)
      (addr := .RegOffset .x0 .x8 .UXTX 0) (ea := dstPtr + BitVec.ofNat 64 mid4)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_44, hx8_44])
      rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
    refine (step_str_dst (idx := 46) (off := end4) (sz := .W32) (rt := .x14)
      (addr := .RegOffset .x0 .x12 .UXTX 0) (ea := dstPtr + BitVec.ofNat 64 end4)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_44, hx12_44])
      rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
    refine (step_str_dst (idx := 47) (off := n - 4) (sz := .W32) (rt := .x11)
      (addr := .RegOffset .x0 .x9 .UXTX 0) (ea := dstPtr + BitVec.ofNat 64 (n - 4))
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_44, hx9_44])
      rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
    refine reachesEffAt_post_trace
      ((step_ret_heap (idx := 48) (rb := rb44) hbase hlen
        (by rw [memmoveSmallWords_length]; decide) (by decide) hx30_44).conseq
        Entails.rfl (pack_regs_post ⟨hm_cal, vregMaskEq_of_simd_eq hsim_44, hx0_44⟩)) ?_
    dsimp only [ct2, pcRange, memmoveCtDelta, mid4, end4]
    simp only [hnot16, h4, ↓reduceIte, List.append_assoc]; rfl
  · have hhiF : ConditionHolds .HI ps2 = false := by rw [hhi3]; simp [show ¬(3 < n) by omega]
    refine (step_condBr_heap (idx := 3) (taken := false) (inst := .bCond .HI 0x84#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 4))
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
      (by simp only [evalPureInstr?, rb3, hhiF, Bool.false_eq_true, ↓reduceIte, pc_add_4_succ])
      (by simp [condBrTaken?, rb3, hhiF])).bind ?_
    by_cases h1 : 1 ≤ n
    · have hne0 : BitVec.ofNat 64 n ≠ 0#64 := fun heq => by
        have ht := congrArg BitVec.toNat heq
        rw [bv_ofNat64_toNat (by omega)] at ht
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        omega
      refine (step_condBr_heap (idx := 4) (taken := false) (inst := .cbz .W64 false .x2 0xb0#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 5))
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
        (by simp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
          rb3, hx2, hne0])
        (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
          rb3, hx2, hne0])).bind ?_
      have hlsr1 : (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := bv_ushiftRight_ofNat n 1 (by omega)
      let rb6 : MachineRegs := { rb3 with x8 := BitVec.ofNat 64 (n / 2) }
      refine (step_pure_heap (idx := 5) (inst := .bitfield .W64 .UBFM .x8 .x2 1 63) (rb' := rb6)
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
        (by ct_eval; simp [rb3, hx2, evalBitfield_ubfm1, hlsr1, rb6])
        (by decide) (by decide)).bind ?_
      refine bind_exists_reg (step_ldr_src (idx := 6) (off := 0) (w := .W32) (sz := .B8) (rt := .x9)
        (addr := .Offset .x1 0#64) (ea := srcPtr) (keepMask := 0xfff80107#32)
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb6, rb3, hx1])
        (by simp) (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb7 ⟨hm7, hsim7⟩ => ?_
      have hx0_7 : rb7.x0 = dstPtr := (gprMaskEq_readGpr hm7 0#5).trans hx0
      have hx1_7 : rb7.x1 = srcPtr := (gprMaskEq_readGpr hm7 1#5).trans hx1
      have hx2_7 : rb7.x2 = BitVec.ofNat 64 n := (gprMaskEq_readGpr hm7 2#5).trans hx2
      have hx8_7 : rb7.x8 = BitVec.ofNat 64 (n / 2) := gprMaskEq_readGpr hm7 8#5
      have hsub1 : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := bv_ofNat64_sub h1 (by omega)
      let rb8 : MachineRegs := { rb7 with x10 := BitVec.ofNat 64 (n - 1) }
      refine (step_pure_heap (idx := 7) (inst := .addSubImm .W64 .SUB .x10 .x2 1#12 false) (rb' := rb8)
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
        (by ct_eval; simp [hx2_7, hsub1, rb8]) (by decide) (by decide)).bind ?_
      refine bind_exists_reg (step_ldr_src (idx := 8) (off := n - 1) (w := .W32) (sz := .B8) (rt := .x11)
        (addr := .RegOffset .x1 .x10 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 (n - 1)) (keepMask := 0xfff80707#32)
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, rb8, hx1_7])
        rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb9 ⟨hm9, hsim9⟩ => ?_
      have hx1_9 : rb9.x1 = srcPtr := (gprMaskEq_readGpr hm9 1#5).trans hx1_7
      have hx8_9 : rb9.x8 = BitVec.ofNat 64 (n / 2) := (gprMaskEq_readGpr hm9 8#5).trans hx8_7
      refine bind_exists_reg (step_ldr_src (idx := 9) (off := n / 2) (w := .W32) (sz := .B8) (rt := .x12)
        (addr := .RegOffset .x1 .x8 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 (n / 2)) (keepMask := 0xfff80707#32)
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx1_9, hx8_9])
        rfl (by simp [MemWidth.bytes]; omega) hsrc64 (by decide)) fun rb10 ⟨hm10, hsim10⟩ => ?_
      have hm_8_10 : GprMaskEq 0xfff80707#32 rb8 rb10 := gprMaskEq_trans hm9 hm10
      have hsim_10 : rb10.simd = rb2.simd := hsim10.trans (hsim9.trans hsim7)
      have hx0_10 : rb10.x0 = dstPtr := (gprMaskEq_readGpr hm_8_10 0#5).trans hx0_7
      have hx8_10 : rb10.x8 = BitVec.ofNat 64 (n / 2) := (gprMaskEq_readGpr hm_8_10 8#5).trans hx8_7
      have hx10_10 : rb10.x10 = BitVec.ofNat 64 (n - 1) := gprMaskEq_readGpr hm_8_10 10#5
      have hm_2_6 : GprMaskEq 0xfff80000#32 rb2 rb6 :=
        gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hm_7_8 : GprMaskEq 0xfff80000#32 rb7 rb8 :=
        gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hm_cal : GprMaskEq 0xfff80000#32 rb2 rb10 :=
        gprMaskEq_trans hm_2_6 (gprMaskEq_trans (gprMaskEq_to_callee hm7)
          (gprMaskEq_trans hm_7_8 (gprMaskEq_to_callee hm_8_10)))
      have hx30_10 : rb10.x30 = rb2.x30 := gprMaskEq_readGpr hm_cal 30#5
      refine (step_str_dst (idx := 10) (off := 0) (sz := .B8) (rt := .x9) (addr := .Offset .x0 0#64)
        (ea := dstPtr) hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0_10])
        (by simp) (by simp [MemWidth.bytes]; omega) hn64).bind ?_
      refine (step_str_dst (idx := 11) (off := n / 2) (sz := .B8) (rt := .x12)
        (addr := .RegOffset .x0 .x8 .UXTX 0) (ea := dstPtr + BitVec.ofNat 64 (n / 2))
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_10, hx8_10])
        rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
      refine (step_str_dst (idx := 12) (off := n - 1) (sz := .B8) (rt := .x11)
        (addr := .RegOffset .x0 .x10 .UXTX 0) (ea := dstPtr + BitVec.ofNat 64 (n - 1))
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
        (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_10, hx10_10])
        rfl (by simp [MemWidth.bytes]; omega) hn64).bind ?_
      refine reachesEffAt_post_trace
        ((step_ret_heap (idx := 13) (rb := rb10) hbase hlen
          (by rw [memmoveSmallWords_length]; decide) (by decide) hx30_10).conseq
          Entails.rfl (pack_regs_post ⟨hm_cal, vregMaskEq_of_simd_eq hsim_10, hx0_10⟩)) ?_
      dsimp only [ct2, memmoveCtDelta]
      simp only [hnot16, h4, h1, ↓reduceIte, List.append_assoc]; rfl
    · have h0 : n = 0 := by omega
      have hx2_0 : rb3.x2 = 0#64 := by simpa [rb3, h0] using hx2
      refine (step_condBr_heap (idx := 4) (taken := true) (inst := .cbz .W64 false .x2 0xb0#64)
        (nextPc := base + BitVec.ofNat 64 (4 * 48))
        hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
        (by simp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
          hx2_0])
        (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
          hx2_0])).bind ?_
      have hm_cal : GprMaskEq 0xfff80000#32 rb2 rb3 :=
        gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      refine reachesEffAt_post_trace
        ((step_ret_heap (idx := 48) (rb := rb3) hbase hlen
          (by rw [memmoveSmallWords_length]; decide) (by decide) rfl).conseq
          Entails.rfl (pack_regs_post ⟨hm_cal, vregMaskEq_refl _ _, hx0⟩)) ?_
      dsimp only [ct2, memmoveCtDelta]
      simp only [hnot16, h4, h1, ↓reduceIte, List.append_assoc]; rfl

/-- Constant-time `memmove(dstPtr, srcPtr, n)` for tiny buffers (`0 ≤ n < 16`, 0 B stack,
    49-word prefix `memmoveSmallWords`) with arbitrary `dqSrc`. -/
public theorem memmove_lt16_ptsTo_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr sp : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n < 16)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs)
      rb.x30
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) := by
  have hlen : 4 * memmoveSmallWords.length ≤ 2 ^ 64 := memmoveSmall_4len
  have h0eq : base + BitVec.ofNat 64 (4 * 0) = base := BitVec.add_zero base
  conv => arg 2; rw [← h0eq]
  refine ReachesEffAt.conseq
    (P := ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
      (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
    (Q := ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr sp n) ∗
      (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
        rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
      (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs))
    (by sep_perm) ?_ (by sep_perm)
  let ps0 := subPState (BitVec.ofNat 64 n) 0xf#64
  let rb1 : MachineRegs := { rb with pstate := ps0 }
  refine (step_pure_heap (idx := 0) (inst := .addSubImm .W64 .SUBS .xzr .x2 0xf#12 false) (rb' := rb1)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
    (by ct_eval; simp [hx2, ps0, rb1]) (by decide) (by decide)).bind ?_
  have hhi0f : ConditionHolds .HI ps0 = false := by
    dsimp only [ps0]
    have h15 : (0xf#64 : BitVec 64).toNat = 15 := rfl
    rw [condHolds_hi_sub64, h15, bv_ofNat64_toNat (by omega)]
    simp [show ¬(15 < n) by omega]
  have hm_0_1 : GprMaskEq 0xfff80000#32 rb rb1 :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine (step_condBr_heap (idx := 1) (taken := false) (inst := .bCond .HI 0x34#64)
    (nextPc := base + BitVec.ofNat 64 (4 * 2))
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
    (by simp only [evalPureInstr?, rb1, hhi0f, Bool.false_eq_true, ↓reduceIte, pc_add_4_succ])
    (by simp [condBrTaken?, rb1, hhi0f])).bind ?_
  rw [h0eq]
  refine (memmove_lt16_body_ct (onExit := onExit) (base := base) (sp := sp) (dqSrc := dqSrc)
    (rb2 := rb1) (ct0 := ct0) hbase hn hsrcLen hsrc64 hx0 hx1 hx2).conseq Entails.rfl ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hv', hx'⟩ => ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨gprMaskEq_trans hm_0_1 hm', hv', hx'⟩ Entails.rfl)
    (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')

/-- `memmove` medium body (`16 ≤ n < 64`, words `19..32`) over `memmoveSmallWords`, exiting to `idx 33`. -/
private theorem memmove_16_63_body_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr sp' : BitVec 64} {n : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0)
    (h16 : 16 ≤ n) (hlt64 : n < 64) (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hsp'_al : sp'.toNat % 16 = 0)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n)
    (hsp_rb : rb.sp = sp') :
    let mid16 := if 32 ≤ n then 16 else 0
    let end16 := (n - 16) - mid16
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 19))
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))
      (base + BitVec.ofNat 64 (4 * 33))
      (ctCodeCtx base memmoveSmallWords ∗
        ctTraceOwn (ct0 ++
          [Effect.pc (base + 0x4c#64),
           Effect.pc (base + 0x50#64),
           Effect.pc (base + 0x54#64), Effect.memRead srcPtr 16,
           Effect.pc (base + 0x58#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n - 16)) 16,
           Effect.pc (base + 0x5c#64),
           Effect.pc (base + 0x60#64),
           Effect.pc (base + 0x64#64), Effect.memRead (srcPtr + BitVec.ofNat 64 mid16) 16,
           Effect.pc (base + 0x68#64), Effect.memRead (srcPtr + BitVec.ofNat 64 end16) 16,
           Effect.pc (base + 0x6c#64), Effect.memWrite dstPtr 16,
           Effect.pc (base + 0x70#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 mid16) 16,
           Effect.pc (base + 0x74#64), Effect.memWrite sp' 16, Effect.memWrite (sp' + 0x10#64) 16,
           Effect.pc (base + 0x78#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 end16) 16,
           Effect.pc (base + 0x7c#64), Effect.memWrite (sp' + 0x20#64) 16, Effect.memWrite (sp' + 0x30#64) 16,
           Effect.pc (base + 0x80#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n - 16)) 16]) ∗
        (∃ₛ rb', ⌜GprMaskEq 0x1ff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr ∧ rb'.sp = sp'⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128)) := by
  intro mid16 end16
  have hlen : 4 * memmoveSmallWords.length ≤ 2 ^ 64 := memmoveSmall_4len
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hsp'_mask : ((sp' &&& 0b1111#64) == 0#64) = true := beq_iff_eq.mpr (bv_aligned16_mask hsp'_al)
  have hmid16Le : mid16 ≤ n - 16 := by dsimp only [mid16]; by_cases h32 : 32 ≤ n <;> simp [h32] <;> omega
  have hmid16Bnd : mid16 + 16 ≤ n := by omega
  have hend16Bnd : end16 + 16 ≤ n := by dsimp only [end16]; omega
  have hlsr1 : (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := bv_ushiftRight_ofNat n 1 (by omega)
  have hsub16 : BitVec.ofNat 64 n - 0x10#64 = BitVec.ofNat 64 (n - 16) := bv_ofNat64_sub h16 (by omega)
  let rb21 : MachineRegs := { rb with x8 := BitVec.ofNat 64 (n / 2), x9 := BitVec.ofNat 64 (n - 16) }
  refine (step_pureSeq_heap (idx := 19) (n := 2)
    (instrs := [.bitfield .W64 .UBFM .x8 .x2 1 63, .addSubImm .W64 .SUB .x9 .x2 0x10#12 false]) (rb' := rb21)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
    (by
      have hz16 : BitVec.zeroExtend 64 0x10#12 = 0x10#64 := rfl
      ct_eval; simp only [hx2, evalBitfield_ubfm1, hlsr1, hz16, hsub16, rb21])).bind ?_
  refine bind_exists_reg (step_ldrSimdQ_src (idx := 21) (off := 0)
    (vt := 0#5) (addr := .Offset .x1 0#64) (ea := srcPtr)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb21, hx1])
    (by simp) (by omega) hsrc64) fun rb22 ⟨hm22, hv22⟩ => ?_
  have hx1_22 : rb22.x1 = srcPtr := (gprMaskEq_readGpr hm22 1#5).trans hx1
  have hx9_22 : rb22.x9 = BitVec.ofNat 64 (n - 16) := gprMaskEq_readGpr hm22 9#5
  refine bind_exists_reg (step_ldrSimdQ_src (idx := 22) (off := n - 16)
    (vt := 1#5) (addr := .RegOffset .x1 .x9 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 (n - 16))
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx1_22, hx9_22])
    rfl (by omega) hsrc64) fun rb23 ⟨hm23, hv23⟩ => ?_
  have hm_21_23 : GprMaskEq 0xffffffff#32 rb21 rb23 := gprMaskEq_trans hm22 hm23
  have hv_23 : VregMaskEq calleeSavedVregMask rb rb23 := vregMaskEq_trans hv22 hv23
  have hx0_23 : rb23.x0 = dstPtr := (gprMaskEq_readGpr hm_21_23 0#5).trans hx0
  have hx1_23 : rb23.x1 = srcPtr := (gprMaskEq_readGpr hm_21_23 1#5).trans hx1
  have hx8_23 : rb23.x8 = BitVec.ofNat 64 (n / 2) := gprMaskEq_readGpr hm_21_23 8#5
  have hx9_23 : rb23.x9 = BitVec.ofNat 64 (n - 16) := gprMaskEq_readGpr hm_21_23 9#5
  have hsp_23 : rb23.sp = sp' := (gprMaskEq_sp hm_21_23).trans hsp_rb
  have hand16 : (BitVec.ofNat 64 (n / 2)) &&& 0x10#64 = BitVec.ofNat 64 mid16 := bv_and16_half hlt64
  have hsubMid16 : BitVec.ofNat 64 (n - 16) - BitVec.ofNat 64 mid16 = BitVec.ofNat 64 end16 :=
    bv_ofNat64_sub hmid16Le (by omega)
  let rb25 : MachineRegs := { rb23 with x8 := BitVec.ofNat 64 mid16, x10 := BitVec.ofNat 64 end16 }
  refine (step_pureSeq_heap (idx := 23) (n := 2)
    (instrs := [.logicalImm .W64 .AND .x8 .x8 0x10#64, .addSubShift .W64 .SUB .x10 .x9 .x8 .LSL 0]) (rb' := rb25)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
    (by ct_eval; simp [hx8_23, hx9_23, hand16, hsubMid16, rb25])).bind ?_
  refine bind_exists_reg (step_ldrSimdQ_src (idx := 25) (off := mid16)
    (vt := 2#5) (addr := .RegOffset .x1 .x8 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 mid16)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, rb25, hx1_23])
    rfl (by omega) hsrc64) fun rb26 ⟨hm26, hv26⟩ => ?_
  have hx1_26 : rb26.x1 = srcPtr := (gprMaskEq_readGpr hm26 1#5).trans hx1_23
  have hx10_26 : rb26.x10 = BitVec.ofNat 64 end16 := gprMaskEq_readGpr hm26 10#5
  refine bind_exists_reg (step_ldrSimdQ_src (idx := 26) (off := end16)
    (vt := 3#5) (addr := .RegOffset .x1 .x10 .UXTX 0) (ea := srcPtr + BitVec.ofNat 64 end16)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx1_26, hx10_26])
    rfl (by omega) hsrc64) fun rb27 ⟨hm27, hv27⟩ => ?_
  have hm_25_27 : GprMaskEq 0xffffffff#32 rb25 rb27 := gprMaskEq_trans hm26 hm27
  have hv_27 : VregMaskEq calleeSavedVregMask rb rb27 :=
    vregMaskEq_trans hv_23 (vregMaskEq_trans hv26 hv27)
  have hx0_27 : rb27.x0 = dstPtr := (gprMaskEq_readGpr hm_25_27 0#5).trans hx0_23
  have hx8_27 : rb27.x8 = BitVec.ofNat 64 mid16 := gprMaskEq_readGpr hm_25_27 8#5
  have hx9_27 : rb27.x9 = BitVec.ofNat 64 (n - 16) := (gprMaskEq_readGpr hm_25_27 9#5).trans hx9_23
  have hx10_27 : rb27.x10 = BitVec.ofNat 64 end16 := gprMaskEq_readGpr hm_25_27 10#5
  have hsp_27 : rb27.sp = sp' := (gprMaskEq_sp hm_25_27).trans hsp_23
  have hm_body : GprMaskEq 0x1ff80000#32 rb rb27 := by
    have hm1 : GprMaskEq 0x1ff80000#32 rb rb21 :=
      gprMaskEq_mono_sub (by decide) (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    have hm2 : GprMaskEq 0x1ff80000#32 rb23 rb25 :=
      gprMaskEq_mono_sub (by decide) (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    exact gprMaskEq_trans hm1 (gprMaskEq_trans (gprMaskEq_mono_sub (by decide) hm_21_23)
      (gprMaskEq_trans hm2 (gprMaskEq_mono_sub (by decide) hm_25_27)))
  refine (step_strSimdQ_dst (idx := 27) (off := 0) (vt := 0#5) (addr := .Offset .x0 0#64) (ea := dstPtr)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0_27])
    (by simp) (by omega) hn64).bind ?_
  refine (step_strSimdQ_dst (idx := 28) (off := mid16) (vt := 2#5) (addr := .RegOffset .x0 .x8 .UXTX 0)
    (ea := dstPtr + BitVec.ofNat 64 mid16)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_27, hx8_27])
    rfl (by omega) hn64).bind ?_
  refine (step_stpSimdQ_stack (idx := 29) (off := 0) (vt1 := 0#5) (vt2 := 2#5) (rn := .sp) (disp := 0#64)
    (ea := sp') hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
    (by simp [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg,
      MachineRegs.spAligned, hsp_27, hsp'_mask])
    (by simp [MachineRegs.readReg64, hsp_27]) (by simp) (by omega)).bind ?_
  refine (step_strSimdQ_dst (idx := 30) (off := end16) (vt := 3#5) (addr := .RegOffset .x0 .x10 .UXTX 0)
    (ea := dstPtr + BitVec.ofNat 64 end16)
    hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
    (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_27, hx10_27])
    rfl (by omega) hn64).bind ?_
  refine (step_stpSimdQ_stack (idx := 31) (off := 32) (vt1 := 3#5) (vt2 := 1#5) (rn := .sp) (disp := 0x20#64)
    (ea := sp' + 0x20#64) hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
    (by simp [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg,
      MachineRegs.spAligned, hsp_27, hsp'_mask])
    (by simp [MachineRegs.readReg64, hsp_27]) rfl (by omega)).bind ?_
  refine reachesEffAt_post_trace
    ((step_strSimdQ_dst (idx := 32) (off := n - 16) (vt := 1#5) (addr := .RegOffset .x0 .x9 .UXTX 0)
      (ea := dstPtr + BitVec.ofNat 64 (n - 16))
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide) rfl
      (by simp [evalAddrModePure, extendVal, MachineRegs.readReg64, MachineRegs.readGpr, hx0_27, hx9_27])
      rfl (by omega) hn64).conseq Entails.rfl (pack_regs_post ⟨hm_body, hv_27, hx0_27, hsp_27⟩)) ?_
  have h30 : (sp' + 0x20#64) + 16#64 = sp' + 0x30#64 := by bv_omega
  dsimp only [pcRange]
  simp only [h30, List.append_assoc]; rfl

/-- Constant-time `memmove(dstPtr, srcPtr, n)` for small buffers (`0 ≤ n ≤ 63`, 144 B stack,
    49-word prefix `memmoveSmallWords`) with arbitrary `dqSrc`. -/
public theorem memmove_small_ptsTo_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n cap : Nat} {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 63)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 144 ≤ cap)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap)
      rb.x30
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap) := by
  by_cases h16 : 16 ≤ n
  · have hlen : 4 * memmoveSmallWords.length ≤ 2 ^ 64 := memmoveSmall_4len
    have h0eq : base + BitVec.ofNat 64 (4 * 0) = base := BitVec.add_zero base
    have hnot64 : ¬(64 ≤ n) := by omega
    conv => arg 2; rw [← h0eq]
    refine ReachesEffAt.conseq
      (P := ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap))
      (Q := ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ StackAny rb.sp cap))
      (by sep_perm) ?_ (by sep_perm)
    let ps0 := subPState (BitVec.ofNat 64 n) 0xf#64
    let rb1 : MachineRegs := { rb with pstate := ps0 }
    refine (step_pure_heap (idx := 0) (inst := .addSubImm .W64 .SUBS .xzr .x2 0xf#12 false) (rb' := rb1)
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
      (by ct_eval; simp [hx2, ps0, rb1]) (by decide) (by decide)).bind ?_
    have hhi0f : ConditionHolds .HI ps0 = true := by
      dsimp only [ps0]
      have h15 : (0xf#64 : BitVec 64).toNat = 15 := rfl
      rw [condHolds_hi_sub64, h15, bv_ofNat64_toNat (by omega)]
      simp [show 15 < n by omega]
    refine (step_condBr_heap (idx := 1) (taken := true) (inst := .bCond .HI 0x34#64)
      (nextPc := base + BitVec.ofNat 64 (4 * 14))
      hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
      (by simp [evalPureInstr?, rb1, hhi0f])
      (by simp [condBrTaken?, rb1, hhi0f])).bind ?_
    rw [h0eq]
    let ct14 := (ct0 ++ [Effect.pc base]) ++ [Effect.pc (base + 4#64), Effect.branch true]
    let sp' := rb.sp - 0x90#64
    have hsp'_al : sp'.toNat % 16 = 0 := bv_sp_sub_aligned hsp 144 (by decide)
    have hsp'_mask : ((sp' &&& 0b1111#64) == 0#64) = true := beq_iff_eq.mpr (bv_aligned16_mask hsp'_al)
    refine ReachesEffAt.conseq
      (P := (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) ∗ StackAny rb.sp cap)
      (Q := (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) ∗ StackAny rb.sp cap)
      (by sep_perm) ?_ (by sep_perm)
    refine withStackFrame (frame := 144) hcap fun _ => ?_
    refine ReachesEffAt.conseq
      (P := (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
        ptsToAny (sp' + 0x80#64) 16) ∗ StackAny sp' (cap - 144))
      (Q := (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
        ptsToAny (sp' + 0x80#64) 16) ∗ StackAny sp' (cap - 144))
      ?_ ?_ ?_
    · refine Entails.trans (by sep_perm :
          _ ⊢ ptsToAny sp' 144 ∗
            ((ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
              ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) ∗ StackAny sp' (cap - 144))) ?_
      refine Entails.trans (sepConj_mono_left _ (ptsToAny_split (addr := sp') (m := 128) (n := 16) (by decide))) ?_
      sep_perm
    · refine ReachesEffAt.frame _ ?_
      refine ReachesEffAt.conseq (P := ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 16⌝ ∗
          (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
            ((ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
              ptsTo (sp' + 0x80#64) .full oldBs))) ?_ ?_ Entails.rfl
      · refine Entails.trans (by sep_perm :
            _ ⊢ ptsToAny (sp' + 0x80#64) 16 ∗
              (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
                (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))) ?_
        have hunf : (ptsToAny (sp' + 0x80#64) 16 ∗
            (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
              (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))) =
          ((∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 16⌝ ∗ ptsTo (sp' + 0x80#64) .full oldBs) ∗
            (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct14 ∗ regsOwn rb1 ∗
              (ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128))) := rfl
        rw [hunf, sepExists_sepConj_left]
        refine sepExists_elim fun oldBs =>
          Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun h16b => ?_)
        exact Entails.trans (pure_sepConj_intro_left h16b (by sep_perm))
          (sepExists_intro (Φ := fun b => ⌜b.length = 16⌝ ∗ _) oldBs)
      · refine ReachesEffAt.exists_left fun oldBs => ReachesEffAt.pure_left fun hold16 => ?_
        let rb15 : MachineRegs := { rb1 with sp := sp' }
        refine (step_pure_heap (idx := 14) (inst := .addSubImm .W64 .SUB .sp .sp 0x90#12 false) (rb' := rb15)
          hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
          (by ct_eval; simp [rb1, sp', rb15]) (by decide) (by decide)).bind ?_
        have hstp15 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 15))
            (ctCodeCtx base memmoveSmallWords ∗
              ctTraceOwn (ct14 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 14))]) ∗
              regsOwn rb15 ∗
              ((ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
                ptsTo (sp' + 0x80#64) .full oldBs))
            (base + BitVec.ofNat 64 (4 * 16))
            (ctCodeCtx base memmoveSmallWords ∗
              ctTraceOwn ((ct14 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 14))]) ++
                [Effect.pc (base + BitVec.ofNat 64 (4 * 15)),
                 Effect.memWrite (sp' + 0x80#64) 8, Effect.memWrite ((sp' + 0x80#64) + 8#64) 8]) ∗
              regsOwn rb15 ∗
              ((ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs ∗ ptsToAny sp' 128) ∗
                ptsTo (sp' + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))) := by
          have hs := step_memWrite_ct_w (onExit := onExit) (base := base) (ws := memmoveSmallWords)
            (idx := 15) (ea := sp' + 0x80#64) (nextPc := base + BitVec.ofNat 64 (4 * 16))
            (inst := .stp .W64 .x29 .x30 (.Offset .sp 0x80#64)) (rb := rb15) (rb' := rb15)
            (oldBs := oldBs) (newBs := leBytes64 rb.x29 ++ leBytes64 rb.x30)
            (ct0 := ct14 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 14))])
            (effs := [.memWrite (sp' + 0x80#64) 8, .memWrite ((sp' + 0x80#64) + 8#64) 8])
            hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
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
          hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
          (by ct_eval; simp [rb15, rb1, hx2, ps17, rb18])).bind ?_
        have hhi3f : ConditionHolds .HI ps17 = false := by
          dsimp only [ps17]
          have h63 : (0x3f#64 : BitVec 64).toNat = 63 := rfl
          rw [condHolds_hi_sub64, h63, bv_ofNat64_toNat (by omega)]
          simp [show ¬(63 < n) by omega]
        have hm_orig_18 : GprMaskEq 0x1ff80000#32 rb rb18 := by
          refine ⟨fun i _ hbit => ?_, fun h => by simp at h⟩
          have hne29 : i ≠ 29#5 := fun heq => by subst heq; simp at hbit
          have h1 : rb18.readGpr i = rb15.readGpr i := by
            change (rb15.writeGpr 29#5 (sp' + 0x80#64)).readGpr i = rb15.readGpr i
            rw [MachineRegs.readGpr_writeGpr]; simp [hne29]
          exact h1
        have h88 : (sp' + 0x80#64) + 8#64 = sp' + 0x88#64 := by bv_omega
        refine (step_condBr_heap (idx := 18) (taken := false) (inst := .bCond .HI 0x7c#64)
          (nextPc := base + BitVec.ofNat 64 (4 * 19))
          hbase hlen (by rw [memmoveSmallWords_length]; decide) (by decide)
          (by simp only [evalPureInstr?, rb18, hhi3f, Bool.false_eq_true, ↓reduceIte, pc_add_4_succ])
          (by simp [condBrTaken?, rb18, hhi3f])).bind ?_
        refine bind_exists_reg (frame_body_exists (memmove_16_63_body_ct (onExit := onExit)
          (base := base) (dstPtr := dstPtr) (srcPtr := srcPtr) (sp' := sp') (n := n)
          (dqSrc := dqSrc) (srcBs := srcBs) (rb := rb18)
          hbase h16 (by omega) hsrcLen hsrc64 hsp'_al hx0 hx1 hx2 rfl))
          fun rb33 ⟨hm33, hv33, hx0_33, hsp_33⟩ => ?_
        refine reachesEffAt_post_trace
          (memmoveSmall_epilogue_ct (base := base) (origRb := rb) (rb := rb33)
            hbase hsp (gprMaskEq_trans hm_orig_18 hm33) hv33 hx0_33 hsp_33) ?_
        simp only [h88]
        dsimp only [ct14, pcRange, memmoveCtDelta, sp']
        simp only [h16, hnot64, ↓reduceIte, List.append_assoc]; rfl
    · refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToAny sp' 128 ∗ ptsToAny (sp' + 0x80#64) 16) ∗
            ((ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
              (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
                rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
              ptsToAny dstPtr n ∗ ptsTo srcPtr dqSrc srcBs) ∗ StackAny sp' (cap - 144))) ?_
      refine Entails.trans (sepConj_mono_left _ (ptsToAny_join (addr := sp') (m := 128) (n := 16) (by decide))) ?_
      sep_perm
  · have hlt := (memmove_lt16_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (sp := rb.sp) (n := n) (dqSrc := dqSrc)
      (srcBs := srcBs) (rb := rb) (ct0 := ct0)
      hbase (by omega) hsrcLen hsrc64 hx0 hx1 hx2).frame (StackAny rb.sp cap)
    exact hlt.conseq (by sep_perm) (by sep_perm)

/-- Constant-time `memmove(dstPtr, srcPtr, n)` for small buffers (`0 ≤ n ≤ 63`, 144 B stack,
    `memmoveSmallWords`) with read-only (`.discarded`) source buffer. -/
public theorem memmove_small_ro_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n cap : Nat} {srcBs : List (BitVec 8)}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 63)
    (hsrcLen : n ≤ srcBs.length) (hsrc64 : srcBs.length ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 144 ≤ cap)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .discarded srcBs ∗ StackAny rb.sp cap)
      rb.x30
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .discarded srcBs ∗ StackAny rb.sp cap) :=
  memmove_small_ptsTo_reachesEff_ct hbase hn hsrcLen hsrc64 hsp hcap hx0 hx1 hx2

/-- Constant-time `memmove(dstPtr, srcPtr, n)` for small buffers (`0 ≤ n ≤ 63`, 144 B stack,
    `memmoveSmallWords`) with disjoint `ptsToAny dstPtr n ∗ ptsToAny srcPtr n`. -/
public theorem memmove_small_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr : BitVec 64} {n cap : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 63)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 144 ≤ cap)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n ∗ StackAny rb.sp cap)
      rb.x30
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr rb.sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n ∗ StackAny rb.sp cap) := by
  refine ReachesEffAt.conseq (P := ∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .full srcBs ∗ StackAny rb.sp cap)) ?_ ?_ Entails.rfl
  · refine Entails.trans (by sep_perm :
        _ ⊢ ptsToAny srcPtr n ∗
          (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
            ptsToAny dstPtr n ∗ StackAny rb.sp cap)) ?_
    have hsplit : (ptsToAny srcPtr n ∗
        (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          ptsToAny dstPtr n ∗ StackAny rb.sp cap)) =
      ((∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗ ptsTo srcPtr .full srcBs) ∗
        (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          ptsToAny dstPtr n ∗ StackAny rb.sp cap)) := rfl
    rw [hsplit, sepExists_sepConj_left]
    refine sepExists_elim fun srcBs =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hlen => ?_)
    exact Entails.trans (pure_sepConj_intro_left hlen (by sep_perm))
      (sepExists_intro (Φ := fun b => ⌜b.length = n⌝ ∗ _) srcBs)
  · refine ReachesEffAt.exists_left fun srcBs => ReachesEffAt.pure_left fun hlen => ?_
    have hcore := memmove_small_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (n := n) (cap := cap) (dqSrc := .full)
      (srcBs := srcBs) (rb := rb) (ct0 := ct0)
      hbase hn (by omega) (by omega) hsp hcap hx0 hx1 hx2
    refine hcore.conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ ?_))))
    rw [← hlen]
    exact ptsTo_to_ptsToAny srcPtr srcBs

/-- Constant-time `memmove(dstPtr, srcPtr, n)` for tiny buffers (`0 ≤ n < 16`, 0 B stack,
    `memmoveSmallWords`) with disjoint `ptsToAny dstPtr n ∗ ptsToAny srcPtr n`. -/
public theorem memmove_lt16_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr srcPtr sp : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n < 16)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n)
      rb.x30
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn (ct0 ++ memmoveCtDelta base dstPtr srcPtr sp n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n ∗ ptsToAny srcPtr n) := by
  refine ReachesEffAt.conseq (P := ∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗
      (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny dstPtr n ∗ ptsTo srcPtr .full srcBs)) ?_ ?_ Entails.rfl
  · refine Entails.trans (by sep_perm :
        _ ⊢ ptsToAny srcPtr n ∗
          (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
            ptsToAny dstPtr n)) ?_
    have hsplit : (ptsToAny srcPtr n ∗
        (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          ptsToAny dstPtr n)) =
      ((∃ₛ srcBs : List (BitVec 8), ⌜srcBs.length = n⌝ ∗ ptsTo srcPtr .full srcBs) ∗
        (ctCodeCtx base memmoveSmallWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
          ptsToAny dstPtr n)) := rfl
    rw [hsplit, sepExists_sepConj_left]
    refine sepExists_elim fun srcBs =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hlen => ?_)
    exact Entails.trans (pure_sepConj_intro_left hlen (by sep_perm))
      (sepExists_intro (Φ := fun b => ⌜b.length = n⌝ ∗ _) srcBs)
  · refine ReachesEffAt.exists_left fun srcBs => ReachesEffAt.pure_left fun hlen => ?_
    have hcore := memmove_lt16_ptsTo_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (srcPtr := srcPtr) (sp := sp) (n := n) (dqSrc := .full)
      (srcBs := srcBs) (rb := rb) (ct0 := ct0)
      hbase hn (by omega) (by omega) hx0 hx1 hx2
    refine hcore.conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [← hlen]
    exact ptsTo_to_ptsToAny srcPtr srcBs

end VerifiedLibraries.Musl.Ct
