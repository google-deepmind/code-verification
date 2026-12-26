/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.Defs
public import ProofLib.Arm64.Effects.Tactics
import ProofLib.Arm64.Effects.SubroutineCt

/-!
# Persistent Strict-`FEAT_DIT` CT-Mode Steppers (`VerifiedLibraries.Musl.Proofs.Ct.Step`)

Reusable `ProofLib.Effects` stepping rules over `ctCodeCtx base ws`, parameterized over arbitrary
4-byte-aligned `base : BitVec 64`:
- Pure single-instruction and straight-line steppers (`step_pure_ct_w`, `step_pureSeq_ct`);
- Control-flow steppers (`step_condBr_ct_w`, `step_bl_ct_w`, `step_ret_ct_w`, `step_ret_x30_ct_w`);
- System/cache steppers (`step_mrs_dczid_ct_w`, `step_dcZva_ct_w`, `step_dcZva_anySlice_ct_w`);
- Data-oblivious subslice load/store steppers (`step_memRead_ct_w`, `step_memWrite_ct_w`,
  `step_memRead_slice_ct_w`, `step_memRead_slice_oblivious_ct_w`, `step_memRead_anySlice_ct_w`,
  `step_memWrite_anySlice_ct_w`);
- Condition-code and `ct_eval` normalization helpers.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep AtomSep.Effects AtomSep.ABI.V2

/-! ## 1. Pure-Sequence Evaluator & Straight-Line CT Steppers -/

/-- True when `inst` is an `MSR DIT, #imm` or `MSR DIT, Xt` instruction. -/
@[expose] public def isMsrDitInstr : Instr → Bool
  | .msrDitImm _ => true
  | .sysReg false 0x5a15#15 _ => true
  | _ => false

/-- Decode `n` consecutive DIT-safe pure instructions starting at word index `idx` of `ws`. -/
@[expose] public def decodePureWords (ws : List (BitVec 32)) (idx : Nat) : Nat → Option (List Instr)
  | 0 => some []
  | k + 1 =>
    match ws[idx]? with
    | some w =>
      match Arm64.decode w with
      | some inst =>
        if isCtPureNoEff inst && !isMsrDitInstr inst then
          match decodePureWords ws (idx + 1) k with
          | some rest => some (inst :: rest)
          | none => none
        else none
      | none => none
    | none => none

/-- Fold `evalPureInstr?` sequentially over a straight-line list of pure instructions. -/
@[expose] public def evalPureInstrs (pc : BitVec 64) : List Instr → MachineRegs → Option MachineRegs
  | [], rb => some rb
  | inst :: rest, rb =>
    match evalPureInstr? pc inst rb with
    | some (nextPc, rb') =>
      if nextPc == pc + 4#64 then evalPureInstrs (pc + 4#64) rest rb'
      else none
    | none => none

/-- Single pure DIT-safe instruction step at word `idx`. -/
public theorem step_pure_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base nextPc : BitVec 64} {ws : List (BitVec 32)} {idx : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (heval : evalPureInstr? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hnodit : isMsrDitInstr inst = false := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))]) ∗ regsOwn rb') := by
  have hs := step_pure_ct_ctx (onExit := onExit) (base := base)
    (pc := base + BitVec.ofNat 64 (4 * idx)) (nextPc := nextPc)
    (bs := codeWords ws) (off := 4 * idx) (w := ws[idx]'hidx)
    (inst := inst) (rb := rb) (rb' := rb') (dq := .discarded) (ct0 := ct0)
    (by rw [codeWords_length]; exact hlen)
    (by rw [codeWords_length]; omega)
    rfl (pc_add_4_idx_align hbase idx)
    (codeWords_slice_word ws idx hidx)
    hdec heval hpure (AtomSep.Effects.execInstPure_dit_eq (by
      cases inst with
      | msrDitImm _ => cases hnodit
      | sysReg isRead sysreg _ =>
        cases isRead
        · by_cases h : sysreg = 0x5a15#15
          · subst h; cases hnodit
          · simp [AtomSep.Effects.isMsrDitInstr, h]
        · rfl
      | _ => rfl))
  exact ReachesEffAt.conseq (by unfold ctCodeCtx; sep_perm)
    (hs.frame memCreditsUnbounded) (by unfold ctCodeCtx; sep_perm)

/-- Step a straight-line run of `n` decoded DIT-safe pure instructions in CT mode. -/
public theorem step_pureSeq_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base : BitVec 64} {ws : List (BitVec 32)} {idx n : Nat}
    {instrs : List Instr} {rb rb' : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0)
    (hlen : 4 * ws.length ≤ 2 ^ 64)
    (hbnd : idx + n ≤ ws.length)
    (hdec : decodePureWords ws idx n = some instrs)
    (heval : evalPureInstrs (base + BitVec.ofNat 64 (4 * idx)) instrs rb = some rb') :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      (base + BitVec.ofNat 64 (4 * (idx + n)))
      (ctCodeCtx base ws ∗ ctTraceOwn (ct0 ++ pcRange base idx n) ∗ regsOwn rb') := by
  induction n generalizing idx instrs rb ct0 with
  | zero =>
    simp only [decodePureWords, Option.some.injEq] at hdec
    subst hdec
    simp only [evalPureInstrs, Option.some.injEq] at heval
    subst heval
    simp only [Nat.add_zero, pcRange, List.append_nil]
    exact ReachesEffAt.refl
  | succ k ih =>
    have hidx_lt : idx < ws.length := by omega
    simp only [decodePureWords, List.getElem?_eq_getElem hidx_lt] at hdec
    cases hw : Arm64.decode (ws[idx]'hidx_lt) with
    | none => rw [hw] at hdec; cases hdec
    | some inst =>
      rw [hw] at hdec; dsimp only [] at hdec
      cases hok : (isCtPureNoEff inst && !isMsrDitInstr inst) with
      | false => rw [hok] at hdec; cases hdec
      | true =>
        rw [hok] at hdec
        simp only [↓reduceIte] at hdec
        cases hrest : decodePureWords ws (idx + 1) k with
        | none => rw [hrest] at hdec; cases hdec
        | some rest =>
          rw [hrest] at hdec
          simp only [Option.some.injEq] at hdec
          subst hdec
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          simp only [evalPureInstrs] at heval
          cases hev : evalPureInstr? (base + BitVec.ofNat 64 (4 * idx)) inst rb with
          | none => rw [hev] at heval; cases heval
          | some p =>
            rcases p with ⟨nextPc, rb1⟩
            rw [hev] at heval; dsimp only [] at heval
            cases hnpc : (nextPc == (base + BitVec.ofNat 64 (4 * idx)) + 4#64) with
            | false => rw [hnpc] at heval; cases heval
            | true =>
              rw [hnpc] at heval
              simp only [↓reduceIte] at heval
              have hnpc_eq : nextPc = (base + BitVec.ofNat 64 (4 * idx)) + 4#64 :=
                beq_iff_eq.mp hnpc
              subst hnpc_eq
              have hs1 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
                  (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
                  (base + BitVec.ofNat 64 (4 * (idx + 1)))
                  (ctCodeCtx base ws ∗ ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))]) ∗
                    regsOwn rb1) := by
                rw [← pc_add_4_succ base idx]
                exact step_pure_ct_w hbase hlen hidx_lt hw hev hok.1 hok.2
              rw [pc_add_4_succ base idx] at heval
              have hs2 := ih (idx := idx + 1) (instrs := rest) (rb := rb1)
                (ct0 := ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))])
                (by omega) hrest heval
              have hadd_eq : idx + (k + 1) = idx + 1 + k := by omega
              have htr_eq :
                  (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))]) ++ pcRange base (idx + 1) k =
                    ct0 ++ pcRange base idx (k + 1) := by
                simp [pcRange, List.append_assoc]
              rw [hadd_eq]
              rw [htr_eq] at hs2
              exact hs1.bind hs2

/-! ## 2. Branch, `MRS DCZID_EL0`, Memory, `DC ZVA`, & `RET` CT Steppers -/

/-- Single conditional-branch CT step (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`) at word `idx`. -/
public theorem step_condBr_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base nextPc : BitVec 64} {ws : List (BitVec 32)} {idx : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {taken : Bool} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (heval : evalPureInstr? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (nextPc, rb'))
    (htaken : condBrTaken? inst rb = some taken) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .branch taken]) ∗
        regsOwn rb') := by
  have hs := step_condBr_ct_ctx (onExit := onExit) (base := base)
    (pc := base + BitVec.ofNat 64 (4 * idx)) (nextPc := nextPc)
    (bs := codeWords ws) (off := 4 * idx) (w := ws[idx]'hidx)
    (inst := inst) (rb := rb) (rb' := rb') (taken := taken)
    (dq := .discarded) (ct0 := ct0)
    (by rw [codeWords_length]; exact hlen)
    (by rw [codeWords_length]; omega)
    rfl (pc_add_4_idx_align hbase idx)
    (codeWords_slice_word ws idx hidx)
    hdec heval htaken
  exact ReachesEffAt.conseq (by unfold ctCodeCtx; sep_perm)
    (hs.frame memCreditsUnbounded) (by unfold ctCodeCtx; sep_perm)

/-- Single `MRS Xt, DCZID_EL0` CT step at word `idx`, writing constant `4#64` (`BS=4`, 64-byte
    `DC ZVA` block) and emitting `[.pc pc, .nonDit [4#64]]`. -/
public theorem step_mrs_dczid_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base : BitVec 64} {ws : List (BitVec 32)} {idx : Nat}
    {rt : Reg} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.sysReg true 0x5807#15 rt)) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .nonDit [4#64]]) ∗
        regsOwn (rb.writeReg64 rt 4#64)) := by
  let pc := base + BitVec.ofNat 64 (4 * idx)
  have hs0 : ReachesEffAt onExit pc
      (codeAt pc (leBytes32 (ws[idx]'hidx)) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗ regsOwn rb)
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit [4#64]]) ∗ ditOwn .discarded true) ∗
        regsOwn (rb.writeReg64 rt 4#64)) := by
    refine ReachesEff.step_pure_instr_eff (pc_add_4_idx_align hbase idx) hdec
      (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .nonDit [4#64]])
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
      ?_ (by intro h; cases h)
    intro s hrun hpc hrb _hdit
    have hst : execInstPure (.sysReg true 0x5807#15 rt) s = (s.writeReg64 rt 4#64).advancePC := by
      simp [execInstPure]
    have hie : instEffects s (execInstPure (.sysReg true 0x5807#15 rt) s)
        (.sysReg true 0x5807#15 rt) = [.nonDit [4#64]] := by
      simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, sysRegReadVal?]
    have hrb' : MachineRegs.ofState ((s.writeReg64 rt 4#64).advancePC) = rb.writeReg64 rt 4#64 := by
      rw [← hrb]
      exact MachineRegs.ofState_writeReg64 s rt 4#64
    have hpc' : ((s.writeReg64 rt 4#64).advancePC).pc = pc + 4#64 := by
      rw [← hpc]; cases rt <;> rfl
    dsimp only
    rw [hie, hst]
    refine ⟨by cases rt <;> exact hrun, hpc', hrb', rfl,
      by cases rt <;> rfl, by cases rt <;> rfl, by cases rt <;> rfl, by cases rt <;> rfl,
      by cases rt <;> rfl, by cases rt <;> rfl, by cases rt <;> rfl, by cases rt <;> rfl,
      by cases rt <;> rfl, by cases rt <;> rfl, by cases rt <;> rfl, by cases rt <;> rfl,
      by cases rt <;> rfl⟩
  have hs : ReachesEffAt onExit pc
      (codeAt base (codeWords ws) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗ regsOwn rb)
      (pc + 4#64)
      (codeAt base (codeWords ws) ∗
        (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit [4#64]]) ∗ ditOwn .discarded true) ∗
        regsOwn (rb.writeReg64 rt 4#64)) :=
    reachesEffAtG_with_codeWord (A := arm64EffHoareArch) arm64CodeSliceArch
      (base := base) (pc := pc) (nextPc := pc + 4#64)
      (codeBs := codeWords ws) (off := 4 * idx) (w := ws[idx]'hidx)
      (by rw [codeWords_length]; exact hlen) (by rw [codeWords_length]; omega)
      rfl (codeWords_slice_word ws idx hidx) hs0
  rw [← pc_add_4_succ base idx]
  exact ReachesEffAt.conseq (by unfold ctCodeCtx; sep_perm)
    (hs.frame memCreditsUnbounded) (by unfold ctCodeCtx; sep_perm)

/-- Single memory-read CT step at word `idx`, minting credits from `memCreditsUnbounded`. -/
public theorem step_memRead_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base nextPc ea : BitVec 64} {ws : List (BitVec 32)} {idx width : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {dq : Dfrac} {bs : List (BitVec 8)}
    {ct0 effs : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (ea, width))
    (hbs : bs.length = width)
    (hfin : evalMemReadFinish? (base + BitVec.ofNat 64 (4 * idx)) inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo ea dq bs)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
        regsOwn rb' ∗ ptsTo ea dq bs) := by
  have hs := step_mem_read_ct_spend_ctx (onExit := onExit) (base := base)
    (pc := base + BitVec.ofNat 64 (4 * idx)) (nextPc := nextPc) (ea := ea)
    (codeBs := codeWords ws) (off := 4 * idx) (w := ws[idx]'hidx)
    (inst := inst) (rb := rb) (rb' := rb') (dq := dq) (dqDit := .discarded)
    (width := width) (bs := bs) (ct0 := ct0) (effs := effs)
    (by rw [codeWords_length]; exact hlen)
    (by rw [codeWords_length]; omega)
    rfl (pc_add_4_idx_align hbase idx)
    (codeWords_slice_word ws idx hidx)
    hdec hsp had hbs hfin heff hditCov
  refine ReachesEffAt.conseq ?_ (hs.frame memCreditsUnbounded) ?_
  · unfold ctCodeCtx
    conv => lhs; rw [memCreditsUnbounded_split width]
    sep_perm
  · unfold ctCodeCtx
    have hperm :
        ((codeAt base (codeWords ws) ∗ effectsIgnored ∗
            ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
            ditOwn .discarded true ∗ memSpent width ∗ regsOwn rb' ∗ ptsTo ea dq bs) ∗
          memCreditsUnbounded) ⊢
        (memSpent width ∗
          ((codeAt base (codeWords ws) ∗ effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ∗
            ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
            regsOwn rb' ∗ ptsTo ea dq bs)) := by
      sep_perm
    exact Entails.trans hperm (sepConj_elim_right _ _)

/-- Single memory-write CT step overwriting `ptsTo ea .full oldBs` at word `idx`. -/
public theorem step_memWrite_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base nextPc ea : BitVec 64} {ws : List (BitVec 32)} {idx : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {oldBs newBs : List (BitVec 8)}
    {ct0 effs : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (ea, newBs, nextPc, rb'))
    (hold : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo ea .full oldBs)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
        regsOwn rb' ∗ ptsTo ea .full newBs) := by
  have hs := step_mem_write_ct_spend_ctx (onExit := onExit) (base := base)
    (pc := base + BitVec.ofNat 64 (4 * idx)) (nextPc := nextPc) (ea := ea)
    (codeBs := codeWords ws) (off := 4 * idx) (w := ws[idx]'hidx)
    (inst := inst) (rb := rb) (rb' := rb') (dqDit := .discarded)
    (oldBs := oldBs) (newBs := newBs) (ct0 := ct0) (effs := effs)
    (by rw [codeWords_length]; exact hlen)
    (by rw [codeWords_length]; omega)
    rfl (pc_add_4_idx_align hbase idx)
    (codeWords_slice_word ws idx hidx)
    hdec hsp heval hold heff
  refine ReachesEffAt.conseq ?_ (hs.frame memCreditsUnbounded) ?_
  · unfold ctCodeCtx
    conv => lhs; rw [memCreditsUnbounded_split newBs.length]
    sep_perm
  · unfold ctCodeCtx
    have hperm :
        ((codeAt base (codeWords ws) ∗ effectsIgnored ∗
            ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
            ditOwn .discarded true ∗ memSpent newBs.length ∗ regsOwn rb' ∗ ptsTo ea .full newBs) ∗
          memCreditsUnbounded) ⊢
        (memSpent newBs.length ∗
          ((codeAt base (codeWords ws) ∗ effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ∗
            ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
            regsOwn rb' ∗ ptsTo ea .full newBs)) := by
      sep_perm
    exact Entails.trans hperm (sepConj_elim_right _ _)

private theorem writeBytes_append_local (m : Memory) (ea : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    Mem.writeBytes m ea (bs1 ++ bs2) =
      Mem.writeBytes (Mem.writeBytes m ea bs1) (ea + BitVec.ofNat 64 bs1.length) bs2 := by
  induction bs1 generalizing m ea with
  | nil => simp [Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, Mem.writeBytes, List.length_cons]
    rw [ih (m.write8 ea b) (ea + 1#64)]
    have hadd : (ea + 1#64) + BitVec.ofNat 64 rest.length = ea + BitVec.ofNat 64 (rest.length + 1) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 rest.length =
        BitVec.ofNat 64 (rest.length + 1) by rw [BitVec.add_comm]; exact (BitVec.ofNat_add rest.length 1).symm]
    rw [hadd]

private theorem simdStoreRegs_zero_eq_writeBytes (ea : BitVec 64) (m : Memory) :
    simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 ea m =
      Mem.writeBytes m ea (List.replicate 64 0#8) := by
  have h64 : ∀ (a : BitVec 64) (mm : Memory),
      mm.write64 a 0#64 = Mem.writeBytes mm a (List.replicate 8 0#8) := by
    intro a mm
    simp only [Mem.write64, List.replicate, Mem.writeBytes]
    have h0 : a + 0#64 = a := by bv_omega
    have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
    have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
    have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
    have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
    have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
    have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
    rw [h0, h2, h3, h4, h5, h6, h7]
    rfl
  have hz0 : (0#128 : BitVec 128).extractLsb' 0 64 = 0#64 := rfl
  have hz1 : (0#128 : BitVec 128).extractLsb' 64 64 = 0#64 := rfl
  have h16 : ∀ (addr : BitVec 64) (mem : Memory),
      mem.write128 addr 0#128 = Mem.writeBytes mem addr (List.replicate 16 0#8) := by
    intro addr mem
    have hrep : List.replicate 16 (0#8 : BitVec 8) = List.replicate 8 0#8 ++ List.replicate 8 0#8 := rfl
    rw [hrep, writeBytes_append_local]
    simp only [Mem.write128, hz0, hz1, List.length_replicate, h64]
  have hrep64 : List.replicate 64 (0#8 : BitVec 8) =
      List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ List.replicate 16 0#8)) := rfl
  rw [hrep64, writeBytes_append_local, writeBytes_append_local, writeBytes_append_local]
  simp only [simdStoreRegs, Mem.writeSimdSized, SimdMemSize.bytes, h16, List.length_replicate]

/-- Single `DC ZVA, Xt` CT step at word `idx` zeroing a 64-byte block at `ea = rb.readReg64 rt &&& ~~~63#64`
    and emitting `[.pc pc, .memWrite ea 64, .nonDit [rb.readReg64 rt]]`. -/
public theorem step_dcZva_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base ea : BitVec 64} {ws : List (BitVec 32)} {idx : Nat}
    {rt : Reg} {rb : MachineRegs} {oldBs : List (BitVec 8)} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.dcZva rt))
    (hea : ea = rb.readReg64 rt &&& ~~~63#64)
    (hold : oldBs.length = 64) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo ea .full oldBs)
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memWrite ea 64,
          .nonDit [rb.readReg64 rt]]) ∗
        regsOwn rb ∗ ptsTo ea .full (List.replicate 64 0#8)) := by
  let pc := base + BitVec.ofNat 64 (4 * idx)
  have hlen64 : oldBs.length = (List.replicate 64 (0#8 : BitVec 8)).length := by simp [hold]
  have hs0 : ReachesEffAt onExit pc
      (codeAt pc (leBytes32 (ws[idx]'hidx)) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCredits 64) ∗
        (regsOwn rb ∗ ptsTo ea .full oldBs))
      (pc + 4#64)
      ((effectsIgnored ∗
          ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 64, .nonDit [rb.readReg64 rt]]) ∗
          ditOwn .discarded true ∗ memSpent 64) ∗
        (regsOwn rb ∗ ptsTo ea .full (List.replicate 64 0#8))) := by
    refine ReachesEff.step_mem_write_eff_va (pc_add_4_idx_align hbase idx) hdec hlen64
      (EffStep.ct_spend (Pdelta := fun d => d = [.pc pc, .memWrite ea 64, .nonDit [rb.readReg64 rt]])
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; simp [memAccessBytes]))
      ?_ (by intro h; cases h)
    intro s hrun hpc hrb _hdit hva _hfpcr hcan
    have hrt : s.readReg64 rt = rb.readReg64 rt := by
      rw [← hrb]; exact (MachineRegs.readReg64_ofState s rt).symm
    have hea_s : s.readReg64 rt &&& ~~~63#64 = ea := by rw [hrt, hea]
    have hcan64 : s.mem.canWrite ea 64 = true := by simpa using hcan
    have huntag_rt : s.untagDataAddr (s.readReg64 rt) &&& ~~~63#64 = ea := by
      have hmap : (s.mem.perm ea).mapped = true := by
        have h0 : (s.mem.perm ea).w = true := by
          have := hcan64
          simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at this
          exact this.1.1
        cases hp : s.mem.perm ea <;> simp [hp, Option.w, Option.mapped] at h0 ⊢
      have hlt56 : ea.toNat < 2 ^ 56 := by
        have := hva ea hmap
        have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
        omega
      unfold CpuState.untagDataAddr
      split
      · rw [BitVec.and_assoc, BitVec.and_comm 0x00ffffffffffffff#64 (~~~63#64),
          ← BitVec.and_assoc, hea_s]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        have hmask : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt56]
      · exact hea_s
    have hst : execInstPure (.dcZva rt) s =
        (s.setMem (Mem.writeBytes s.mem ea (List.replicate 64 0#8))).advancePC := by
      simp only [execInstPure, huntag_rt, hcan64, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        simdStoreRegs_zero_eq_writeBytes]
    have hie : instEffects s (execInstPure (.dcZva rt) s) (.dcZva rt) =
        [.memWrite ea 64, .nonDit [rb.readReg64 rt]] := by
      simp only [instEffects, instEffectsBase, isDitCovered, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, nonDitDataVals]
      rw [huntag_rt, hcan64, hrt]
      rfl
    dsimp only
    rw [hie, hst]
    refine ⟨hrun, by rw [← hpc]; rfl, by rw [← hrb]; rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs : ReachesEffAt onExit pc
      (codeAt base (codeWords ws) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCredits 64) ∗
        (regsOwn rb ∗ ptsTo ea .full oldBs))
      (pc + 4#64)
      (codeAt base (codeWords ws) ∗
        (effectsIgnored ∗
          ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 64, .nonDit [rb.readReg64 rt]]) ∗
          ditOwn .discarded true ∗ memSpent 64) ∗
        (regsOwn rb ∗ ptsTo ea .full (List.replicate 64 0#8))) :=
    reachesEffAtG_with_codeWord (A := arm64EffHoareArch) arm64CodeSliceArch
      (base := base) (pc := pc) (nextPc := pc + 4#64)
      (codeBs := codeWords ws) (off := 4 * idx) (w := ws[idx]'hidx)
      (by rw [codeWords_length]; exact hlen) (by rw [codeWords_length]; omega)
      rfl (codeWords_slice_word ws idx hidx) hs0
  rw [← pc_add_4_succ base idx]
  refine ReachesEffAt.conseq ?_ (hs.frame memCreditsUnbounded) ?_
  · unfold ctCodeCtx
    conv => lhs; rw [memCreditsUnbounded_split 64]
    sep_perm
  · unfold ctCodeCtx
    have hperm :
        ((codeAt base (codeWords ws) ∗
            (effectsIgnored ∗
              ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 64, .nonDit [rb.readReg64 rt]]) ∗
              ditOwn .discarded true ∗ memSpent 64) ∗
            (regsOwn rb ∗ ptsTo ea .full (List.replicate 64 0#8))) ∗
          memCreditsUnbounded) ⊢
        (memSpent 64 ∗
          ((codeAt base (codeWords ws) ∗ effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ∗
            ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 64, .nonDit [rb.readReg64 rt]]) ∗
            regsOwn rb ∗ ptsTo ea .full (List.replicate 64 0#8))) := by
      sep_perm
    exact Entails.trans hperm (sepConj_elim_right _ _)

/-- Direct `RET` return in CT mode at word `idx` inside `ctCodeCtx base ws`. -/
public theorem step_ret_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base : BitVec 64} {ws : List (BitVec 32)} {idx : Nat}
    {rn : Reg} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ret rn)) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      (rb.readReg64 rn)
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))]) ∗ regsOwn rb) := by
  have hs0 := step_ret_ct (onExit := onExit)
    (pc := base + BitVec.ofNat 64 (4 * idx)) (word := ws[idx]'hidx)
    (rn := rn) (rb := rb) (dq := .discarded) (ct0 := ct0)
    (pc_add_4_idx_align hbase idx) hdec
  have hs : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (codeAt base (codeWords ws) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗ regsOwn rb)
      (rb.readReg64 rn)
      (codeAt base (codeWords ws) ∗
        (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx))]) ∗
          ditOwn .discarded true) ∗ regsOwn rb) :=
    reachesEffAtG_with_codeWord (A := arm64EffHoareArch) arm64CodeSliceArch
      (base := base) (pc := base + BitVec.ofNat 64 (4 * idx)) (nextPc := rb.readReg64 rn)
      (codeBs := codeWords ws) (off := 4 * idx) (w := ws[idx]'hidx)
      (by rw [codeWords_length]; exact hlen) (by rw [codeWords_length]; omega)
      rfl (codeWords_slice_word ws idx hidx) hs0
  exact ReachesEffAt.conseq (by unfold ctCodeCtx; sep_perm)
    (hs.frame memCreditsUnbounded) (by unfold ctCodeCtx; sep_perm)

/-- Direct `RET X30` return in CT mode when `rb.x30 = retPc`. -/
public theorem step_ret_x30_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base retPc : BitVec 64} {ws : List (BitVec 32)} {idx : Nat}
    {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.ret .x30))
    (hx30 : rb.x30 = retPc) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      retPc
      (ctCodeCtx base ws ∗ ctTraceOwn (ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * idx))]) ∗ regsOwn rb) := by
  rw [← hx30]
  exact step_ret_ct_w (rn := .x30) hbase hlen hidx hdec

/-! ## 3. Subslice Data-Oblivious Load / Store / `DC ZVA` Steppers -/

private theorem ptsTo_split_three_local {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hbnd : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  have h1 := ptsTo_split_prefix (addr := base) (dq := dq) (bs := bs) (n := off) (by omega) h64
  have h2 := ptsTo_split_prefix (addr := base + BitVec.ofNat 64 off) (dq := dq)
    (bs := bs.drop off) (n := len) (by simp; omega) (by simp; omega)
  rw [h1, h2]
  have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadd, List.drop_drop]

/-- Memory read from subslice `[off, off + width)` of `ptsTo bufBase dq fullBs` in CT mode. -/
public theorem step_memRead_slice_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base nextPc bufBase ea : BitVec 64} {ws : List (BitVec 32)} {idx off width : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {ct0 effs : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (ea, width))
    (hea : ea = bufBase + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (h64 : fullBs.length ≤ 2 ^ 64)
    (hfin : evalMemReadFinish? (base + BitVec.ofNat 64 (4 * idx)) inst rb ((fullBs.drop off).take width) =
      some (nextPc, rb'))
    (heff : evalMemReadEff? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo bufBase dq fullBs)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
        regsOwn rb' ∗ ptsTo bufBase dq fullBs) := by
  subst hea
  have hsub_len : ((fullBs.drop off).take width).length = width := by simp; omega
  have hs := step_memRead_ct_w (onExit := onExit) (base := base) (ws := ws) (idx := idx)
    (dq := dq) (bs := (fullBs.drop off).take width) (ct0 := ct0)
    hbase hlen hidx hdec hsp had hsub_len hfin heff hditCov
  have hsplit := ptsTo_split_three_local (base := bufBase) (dq := dq) (bs := fullBs) hbnd h64
  refine ReachesEffAt.conseq ?_
    (hs.frame (ptsTo bufBase dq (fullBs.take off) ∗
      ptsTo (bufBase + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)))) ?_
  · rw [hsplit]; sep_perm
  · rw [hsplit]; sep_perm

/-- Data-oblivious memory read from subslice `[off, off + width)` of `ptsTo bufBase dq fullBs`. -/
public theorem step_memRead_slice_oblivious_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {P : MachineRegs → Prop} {base nextPc bufBase ea : BitVec 64} {ws : List (BitVec 32)}
    {idx off width : Nat} {inst : Instr} {rb : MachineRegs} {dq : Dfrac}
    {fullBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (ea, width))
    (hea : ea = bufBase + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (h64 : fullBs.length ≤ 2 ^ 64)
    (hfin : ∀ slice : List (BitVec 8), slice.length = width →
      ∃ rb', evalMemReadFinish? (base + BitVec.ofNat 64 (4 * idx)) inst rb slice = some (nextPc, rb') ∧ P rb')
    (heff : evalMemReadEff? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo bufBase dq fullBs)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
        (∃ₛ rb', ⌜P rb'⌝ ∗ regsOwn rb') ∗ ptsTo bufBase dq fullBs) := by
  obtain ⟨rb', hfin', hP⟩ := hfin ((fullBs.drop off).take width) (by simp; omega)
  have hs := step_memRead_slice_ct_w (onExit := onExit) (dq := dq) (ct0 := ct0)
    hbase hlen hidx hdec hsp had hea hbnd h64 hfin' heff hditCov
  refine hs.conseq Entails.rfl ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  exact Entails.trans
    (pure_sepConj_intro_left (φ := P rb') hP Entails.rfl)
    (sepExists_intro (Φ := fun r => ⌜P r⌝ ∗ regsOwn r) rb')

/-- Data-oblivious memory read from subslice `[off, off + width)` of `ptsToAny bufBase totalLen`. -/
public theorem step_memRead_anySlice_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {P : MachineRegs → Prop} {base nextPc bufBase ea : BitVec 64} {ws : List (BitVec 32)}
    {idx off width totalLen : Nat} {inst : Instr} {rb : MachineRegs} {ct0 effs : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (ea, width))
    (hea : ea = bufBase + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ totalLen)
    (h64 : totalLen ≤ 2 ^ 64)
    (hfin : ∀ slice : List (BitVec 8), slice.length = width →
      ∃ rb', evalMemReadFinish? (base + BitVec.ofNat 64 (4 * idx)) inst rb slice = some (nextPc, rb') ∧ P rb')
    (heff : evalMemReadEff? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny bufBase totalLen)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
        (∃ₛ rb', ⌜P rb'⌝ ∗ regsOwn rb') ∗ ptsToAny bufBase totalLen) := by
  refine ReachesEffAt.conseq (P := ∃ₛ bs : List (BitVec 8), ⌜bs.length = totalLen⌝ ∗
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo bufBase .full bs)) ?_ ?_ Entails.rfl
  · unfold ptsToAny
    rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun bs => ?_
    exact Entails.trans (by sep_perm)
      (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = totalLen⌝ ∗
        (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo bufBase .full b)) bs)
  · refine ReachesEffAt.exists_left fun bs => ReachesEffAt.pure_left fun hbs => ?_
    have hs := step_memRead_slice_oblivious_ct_w (onExit := onExit) (dq := .full) (fullBs := bs)
      (ct0 := ct0) hbase hlen hidx hdec hsp had hea (by omega) (by omega) hfin heff hditCov
    refine hs.conseq Entails.rfl ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    rw [← hbs]
    exact ptsTo_to_ptsToAny bufBase bs

/-- Data-oblivious memory write to subslice `[off, off + newBs.length)` of `ptsToAny bufBase totalLen`. -/
public theorem step_memWrite_anySlice_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base nextPc bufBase ea : BitVec 64} {ws : List (BitVec 32)} {idx off totalLen : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (base + BitVec.ofNat 64 (4 * idx)) inst rb = some (ea, newBs, nextPc, rb'))
    (hea : ea = bufBase + BitVec.ofNat 64 off)
    (hbnd : off + newBs.length ≤ totalLen)
    (h64 : totalLen ≤ 2 ^ 64)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny bufBase totalLen)
      nextPc
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
        regsOwn rb' ∗ ptsToAny bufBase totalLen) := by
  subst hea
  refine ReachesEffAt.conseq (P := ∃ₛ bs : List (BitVec 8), ⌜bs.length = totalLen⌝ ∗
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo bufBase .full bs)) ?_ ?_ Entails.rfl
  · unfold ptsToAny
    rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun bs => ?_
    exact Entails.trans (by sep_perm)
      (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = totalLen⌝ ∗
        (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo bufBase .full b)) bs)
  · refine ReachesEffAt.exists_left fun bs => ReachesEffAt.pure_left fun hbs => ?_
    have hsplit := ptsTo_split_three_local (base := bufBase) (dq := .full) (bs := bs)
      (off := off) (len := newBs.length) (by omega) (by omega)
    have hsub_len : ((bs.drop off).take newBs.length).length = newBs.length := by simp; omega
    have hs := step_memWrite_ct_w (onExit := onExit) (base := base) (ws := ws) (idx := idx)
      (oldBs := (bs.drop off).take newBs.length) (newBs := newBs) (ct0 := ct0)
      hbase hlen hidx hdec hsp heval hsub_len heff
    refine ReachesEffAt.conseq ?_
      (hs.frame (ptsTo bufBase .full (bs.take off) ∗
        ptsTo (bufBase + BitVec.ofNat 64 (off + newBs.length)) .full (bs.drop (off + newBs.length)))) ?_
    · rw [hsplit]; sep_perm
    · have hrec := ptsTo_writeSlice_recombine (base := bufBase) (dq := .full)
        (fullBs := bs) (newBs := newBs) (off := off) (by omega) (by omega)
      have hlen_ws : (AtomSep.Pure.writeSlice bs off newBs).length = totalLen := by
        simp [AtomSep.Pure.writeSlice]; omega
      have hperm :
          ((ctCodeCtx base ws ∗
              ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
              regsOwn rb' ∗ ptsTo (bufBase + BitVec.ofNat 64 off) .full newBs) ∗
            (ptsTo bufBase .full (bs.take off) ∗
              ptsTo (bufBase + BitVec.ofNat 64 (off + newBs.length)) .full (bs.drop (off + newBs.length)))) ⊢
          (ctCodeCtx base ws ∗
            ctTraceOwn (ct0 ++ (.pc (base + BitVec.ofNat 64 (4 * idx)) :: effs)) ∗
            regsOwn rb' ∗
            (ptsTo bufBase .full (bs.take off) ∗
              ptsTo (bufBase + BitVec.ofNat 64 off) .full newBs ∗
              ptsTo (bufBase + BitVec.ofNat 64 (off + newBs.length)) .full (bs.drop (off + newBs.length)))) := by
        sep_perm
      refine Entails.trans hperm ?_
      rw [hrec]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      rw [← hlen_ws]
      exact ptsTo_to_ptsToAny bufBase (AtomSep.Pure.writeSlice bs off newBs)

/-- Data-oblivious `DC ZVA, Xt` zeroing subslice `[off, off + 64)` of `ptsToAny bufBase totalLen`. -/
public theorem step_dcZva_anySlice_ct_w {onExit : ProcessOutcome → List Effect → Prop}
    {base bufBase ea : BitVec 64} {ws : List (BitVec 32)} {idx off totalLen : Nat}
    {rt : Reg} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hlen : 4 * ws.length ≤ 2 ^ 64) (hidx : idx < ws.length)
    (hdec : Arm64.decode (ws[idx]'hidx) = some (.dcZva rt))
    (hea : ea = rb.readReg64 rt &&& ~~~63#64)
    (hea_off : ea = bufBase + BitVec.ofNat 64 off)
    (hbnd : off + 64 ≤ totalLen) (h64 : totalLen ≤ 2 ^ 64) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx))
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny bufBase totalLen)
      (base + BitVec.ofNat 64 (4 * (idx + 1)))
      (ctCodeCtx base ws ∗
        ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)), .memWrite ea 64,
          .nonDit [rb.readReg64 rt]]) ∗
        regsOwn rb ∗ ptsToAny bufBase totalLen) := by
  subst hea_off
  refine ReachesEffAt.conseq (P := ∃ₛ bs : List (BitVec 8), ⌜bs.length = totalLen⌝ ∗
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo bufBase .full bs)) ?_ ?_ Entails.rfl
  · unfold ptsToAny
    rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun bs => ?_
    exact Entails.trans (by sep_perm)
      (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = totalLen⌝ ∗
        (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo bufBase .full b)) bs)
  · refine ReachesEffAt.exists_left fun bs => ReachesEffAt.pure_left fun hbs => ?_
    have hsplit := ptsTo_split_three_local (base := bufBase) (dq := .full) (bs := bs)
      (off := off) (len := 64) (by omega) (by omega)
    have hsub_len : ((bs.drop off).take 64).length = 64 := by simp; omega
    have hs := step_dcZva_ct_w (onExit := onExit) (base := base) (ws := ws) (idx := idx)
      (rt := rt) (rb := rb) (oldBs := (bs.drop off).take 64) (ct0 := ct0)
      hbase hlen hidx hdec hea hsub_len
    refine ReachesEffAt.conseq ?_
      (hs.frame (ptsTo bufBase .full (bs.take off) ∗
        ptsTo (bufBase + BitVec.ofNat 64 (off + 64)) .full (bs.drop (off + 64)))) ?_
    · rw [hsplit]; sep_perm
    · have hrec := ptsTo_writeSlice_recombine (base := bufBase) (dq := .full)
        (fullBs := bs) (newBs := List.replicate 64 0#8) (off := off) (by simp; omega) (by omega)
      have hlen_ws : (AtomSep.Pure.writeSlice bs off (List.replicate 64 0#8)).length = totalLen := by
        simp [AtomSep.Pure.writeSlice]; omega
      simp only [List.length_replicate] at hrec
      have hperm :
          ((ctCodeCtx base ws ∗
              ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)),
                .memWrite (bufBase + BitVec.ofNat 64 off) 64,
                .nonDit [rb.readReg64 rt]]) ∗
              regsOwn rb ∗ ptsTo (bufBase + BitVec.ofNat 64 off) .full (List.replicate 64 0#8)) ∗
            (ptsTo bufBase .full (bs.take off) ∗
              ptsTo (bufBase + BitVec.ofNat 64 (off + 64)) .full (bs.drop (off + 64)))) ⊢
          (ctCodeCtx base ws ∗
            ctTraceOwn (ct0 ++ [.pc (base + BitVec.ofNat 64 (4 * idx)),
              .memWrite (bufBase + BitVec.ofNat 64 off) 64,
              .nonDit [rb.readReg64 rt]]) ∗
            regsOwn rb ∗
            (ptsTo bufBase .full (bs.take off) ∗
              ptsTo (bufBase + BitVec.ofNat 64 off) .full (List.replicate 64 0#8) ∗
              ptsTo (bufBase + BitVec.ofNat 64 (off + 64)) .full (bs.drop (off + 64)))) := by
        sep_perm
      refine Entails.trans hperm ?_
      rw [hrec]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      rw [← hlen_ws]
      exact ptsTo_to_ptsToAny bufBase (AtomSep.Pure.writeSlice bs off (List.replicate 64 0#8))

/-! ## 4. Condition-Code, Register, & Composition Helpers -/

public theorem condHolds_hi_sub64 (a b : BitVec 64) :
    ConditionHolds .HI (subPState a b) = decide (b.toNat < a.toNat) := by
  have h1 : ConditionHolds .HI (subPState a b) = decide (b < a) := by
    simp only [ConditionHolds, subPState, AddWithCarry]; bv_solve
  rw [h1]; simp [BitVec.lt_def]

public theorem condHolds_cc_sub64 (a b : BitVec 64) :
    ConditionHolds .CC (subPState a b) = decide (a.toNat < b.toNat) := by
  have h1 : ConditionHolds .CC (subPState a b) = decide (a < b) := by
    simp only [ConditionHolds, subPState, AddWithCarry]; bv_solve
  rw [h1]; simp [BitVec.lt_def]

public theorem condHolds_ls_sub64 (a b : BitVec 64) :
    ConditionHolds .LS (subPState a b) = decide (a.toNat ≤ b.toNat) := by
  have h1 : ConditionHolds .LS (subPState a b) = decide (a ≤ b) := by
    simp only [ConditionHolds, subPState, AddWithCarry]; bv_solve
  rw [h1]; simp [BitVec.le_def]

public theorem condHolds_cs_sub64 (a b : BitVec 64) :
    ConditionHolds .CS (subPState a b) = decide (b.toNat ≤ a.toNat) := by
  have h1 : ConditionHolds .CS (subPState a b) = decide (b ≤ a) := by
    simp only [ConditionHolds, subPState, AddWithCarry]; bv_solve
  rw [h1]; simp [BitVec.le_def]

public theorem condHolds_ne_sub64 (a b : BitVec 64) :
    ConditionHolds .NE (subPState a b) = decide (a ≠ b) := by
  simp only [ConditionHolds, subPState, AddWithCarry]; bv_solve

public theorem condHolds_eq_sub64 (a b : BitVec 64) :
    ConditionHolds .EQ (subPState a b) = decide (a = b) := by
  simp only [ConditionHolds, subPState, AddWithCarry]; bv_solve

public theorem writeGpr_simd_eq (rb : MachineRegs) (idx : BitVec 5) (v : BitVec 64) :
    (rb.writeGpr idx v).simd = rb.simd := by
  let s : CpuState Unit Unit := rb.applyToState default
  have h1 : rb.writeGpr idx v = MachineRegs.ofState (s.writeReg64 (.gpr idx) v) := by
    rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_applyToState]; rfl
  rw [h1]
  have h2 : (s.writeReg64 (.gpr idx) v).vregs = s.vregs := rfl
  show SimdRegs.ofVRegFile (s.writeReg64 (.gpr idx) v).vregs = rb.simd
  rw [h2]; dsimp only [s, MachineRegs.applyToState]; cases rb.simd; rfl

public theorem writeReg64_simd (rb : MachineRegs) (r : Reg) (v : BitVec 64) :
    (rb.writeReg64 r v).simd = rb.simd := by
  cases r with
  | xzr | sp => rfl
  | gpr idx => exact writeGpr_simd_eq rb idx v

public theorem writeReg_simd (rb : MachineRegs) (w : Width) (r : Reg) (v : BitVec 64) :
    (rb.writeReg w r v).simd = rb.simd := by
  cases w <;> exact writeReg64_simd rb r _

public theorem reachesEffAt_post_trace {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc base : BitVec 64} {ws : List (BitVec 32)}
    {P R : SepProp} {tr1 tr2 : List Effect}
    (h : ReachesEffAt onExit pc P nextPc (ctCodeCtx base ws ∗ ctTraceOwn tr1 ∗ R))
    (heq : tr1 = tr2) :
    ReachesEffAt onExit pc P nextPc (ctCodeCtx base ws ∗ ctTraceOwn tr2 ∗ R) := by
  rwa [heq] at h

public theorem bind_exists_reg {onExit : ProcessOutcome → List Effect → Prop}
    {pc mid endPc base : BitVec 64} {ws : List (BitVec 32)}
    {P Q H : SepProp} {tr : List Effect} {Pred : MachineRegs → Prop}
    (h1 : ReachesEffAt onExit pc P mid
      (ctCodeCtx base ws ∗ ctTraceOwn tr ∗ (∃ₛ rb', ⌜Pred rb'⌝ ∗ regsOwn rb') ∗ H))
    (h2 : ∀ rb', Pred rb' →
      ReachesEffAt onExit mid (ctCodeCtx base ws ∗ ctTraceOwn tr ∗ regsOwn rb' ∗ H) endPc Q) :
    ReachesEffAt onExit pc P endPc Q := by
  refine h1.bind ?_
  refine ReachesEffAt.conseq (P := ∃ₛ rb', ⌜Pred rb'⌝ ∗
      (ctCodeCtx base ws ∗ ctTraceOwn tr ∗ regsOwn rb' ∗ H)) ?_ ?_ Entails.rfl
  · rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun rb' => ?_
    exact Entails.trans (by sep_perm)
      (sepExists_intro (Φ := fun r => ⌜Pred r⌝ ∗ (ctCodeCtx base ws ∗ ctTraceOwn tr ∗ regsOwn r ∗ H)) rb')
  · exact ReachesEffAt.exists_left fun rb' => ReachesEffAt.pure_left fun hp => h2 rb' hp

/-! ## 5. `ct_eval` Tactic & GPR Field Reduction Lemmas -/

public theorem readGpr_0  (rb : MachineRegs) : rb.readGpr 0#5  = rb.x0  := rfl
public theorem readGpr_1  (rb : MachineRegs) : rb.readGpr 1#5  = rb.x1  := rfl
public theorem readGpr_2  (rb : MachineRegs) : rb.readGpr 2#5  = rb.x2  := rfl
public theorem readGpr_3  (rb : MachineRegs) : rb.readGpr 3#5  = rb.x3  := rfl
public theorem readGpr_4  (rb : MachineRegs) : rb.readGpr 4#5  = rb.x4  := rfl
public theorem readGpr_5  (rb : MachineRegs) : rb.readGpr 5#5  = rb.x5  := rfl
public theorem readGpr_6  (rb : MachineRegs) : rb.readGpr 6#5  = rb.x6  := rfl
public theorem readGpr_7  (rb : MachineRegs) : rb.readGpr 7#5  = rb.x7  := rfl
public theorem readGpr_8  (rb : MachineRegs) : rb.readGpr 8#5  = rb.x8  := rfl
public theorem readGpr_9  (rb : MachineRegs) : rb.readGpr 9#5  = rb.x9  := rfl
public theorem readGpr_10 (rb : MachineRegs) : rb.readGpr 10#5 = rb.x10 := rfl
public theorem readGpr_11 (rb : MachineRegs) : rb.readGpr 11#5 = rb.x11 := rfl
public theorem readGpr_12 (rb : MachineRegs) : rb.readGpr 12#5 = rb.x12 := rfl
public theorem readGpr_13 (rb : MachineRegs) : rb.readGpr 13#5 = rb.x13 := rfl
public theorem readGpr_14 (rb : MachineRegs) : rb.readGpr 14#5 = rb.x14 := rfl
public theorem readGpr_15 (rb : MachineRegs) : rb.readGpr 15#5 = rb.x15 := rfl
public theorem readGpr_16 (rb : MachineRegs) : rb.readGpr 16#5 = rb.x16 := rfl
public theorem readGpr_17 (rb : MachineRegs) : rb.readGpr 17#5 = rb.x17 := rfl
public theorem readGpr_18 (rb : MachineRegs) : rb.readGpr 18#5 = rb.x18 := rfl
public theorem readGpr_19 (rb : MachineRegs) : rb.readGpr 19#5 = rb.x19 := rfl
public theorem readGpr_20 (rb : MachineRegs) : rb.readGpr 20#5 = rb.x20 := rfl
public theorem readGpr_21 (rb : MachineRegs) : rb.readGpr 21#5 = rb.x21 := rfl
public theorem readGpr_22 (rb : MachineRegs) : rb.readGpr 22#5 = rb.x22 := rfl
public theorem readGpr_23 (rb : MachineRegs) : rb.readGpr 23#5 = rb.x23 := rfl
public theorem readGpr_24 (rb : MachineRegs) : rb.readGpr 24#5 = rb.x24 := rfl
public theorem readGpr_25 (rb : MachineRegs) : rb.readGpr 25#5 = rb.x25 := rfl
public theorem readGpr_26 (rb : MachineRegs) : rb.readGpr 26#5 = rb.x26 := rfl
public theorem readGpr_27 (rb : MachineRegs) : rb.readGpr 27#5 = rb.x27 := rfl
public theorem readGpr_28 (rb : MachineRegs) : rb.readGpr 28#5 = rb.x28 := rfl
public theorem readGpr_29 (rb : MachineRegs) : rb.readGpr 29#5 = rb.x29 := rfl
public theorem readGpr_30 (rb : MachineRegs) : rb.readGpr 30#5 = rb.x30 := rfl

public theorem writeGpr_0  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 0#5  v = { rb with x0  := v } := rfl
public theorem writeGpr_1  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 1#5  v = { rb with x1  := v } := rfl
public theorem writeGpr_2  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 2#5  v = { rb with x2  := v } := rfl
public theorem writeGpr_3  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 3#5  v = { rb with x3  := v } := rfl
public theorem writeGpr_4  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 4#5  v = { rb with x4  := v } := rfl
public theorem writeGpr_5  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 5#5  v = { rb with x5  := v } := rfl
public theorem writeGpr_6  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 6#5  v = { rb with x6  := v } := rfl
public theorem writeGpr_7  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 7#5  v = { rb with x7  := v } := rfl
public theorem writeGpr_8  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 8#5  v = { rb with x8  := v } := rfl
public theorem writeGpr_9  (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 9#5  v = { rb with x9  := v } := rfl
public theorem writeGpr_10 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 10#5 v = { rb with x10 := v } := rfl
public theorem writeGpr_11 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 11#5 v = { rb with x11 := v } := rfl
public theorem writeGpr_12 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 12#5 v = { rb with x12 := v } := rfl
public theorem writeGpr_13 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 13#5 v = { rb with x13 := v } := rfl
public theorem writeGpr_14 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 14#5 v = { rb with x14 := v } := rfl
public theorem writeGpr_15 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 15#5 v = { rb with x15 := v } := rfl
public theorem writeGpr_16 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 16#5 v = { rb with x16 := v } := rfl
public theorem writeGpr_17 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 17#5 v = { rb with x17 := v } := rfl
public theorem writeGpr_18 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 18#5 v = { rb with x18 := v } := rfl
public theorem writeGpr_19 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 19#5 v = { rb with x19 := v } := rfl
public theorem writeGpr_20 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 20#5 v = { rb with x20 := v } := rfl
public theorem writeGpr_21 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 21#5 v = { rb with x21 := v } := rfl
public theorem writeGpr_22 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 22#5 v = { rb with x22 := v } := rfl
public theorem writeGpr_23 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 23#5 v = { rb with x23 := v } := rfl
public theorem writeGpr_24 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 24#5 v = { rb with x24 := v } := rfl
public theorem writeGpr_25 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 25#5 v = { rb with x25 := v } := rfl
public theorem writeGpr_26 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 26#5 v = { rb with x26 := v } := rfl
public theorem writeGpr_27 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 27#5 v = { rb with x27 := v } := rfl
public theorem writeGpr_28 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 28#5 v = { rb with x28 := v } := rfl
public theorem writeGpr_29 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 29#5 v = { rb with x29 := v } := rfl
public theorem writeGpr_30 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 30#5 v = { rb with x30 := v } := rfl

public theorem bv_trunc32_zext64 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  bv_solve

public theorem bv_zext64_trunc32_zext64_b8 (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
  bv_solve

public section

/-- Normalize `evalPureInstrs`, `evalPureInstr?`, and memory evaluators down to `MachineRegs`
    fields (`rb.x0..rb.x30`, `rb.sp`, `rb.pstate`). -/
macro "ct_eval" : tactic =>
  `(tactic| (
    try dsimp only [evalPureInstrs]
    try eff_eval
    try dsimp only [evalBitfieldPure, evalExtrPure, decodeMemSizedPure]
    try eff_eval
    try simp only [
      readGpr_0, readGpr_1, readGpr_2, readGpr_3, readGpr_4, readGpr_5, readGpr_6, readGpr_7,
      readGpr_8, readGpr_9, readGpr_10, readGpr_11, readGpr_12, readGpr_13, readGpr_14, readGpr_15,
      readGpr_16, readGpr_17, readGpr_18, readGpr_19, readGpr_20, readGpr_21, readGpr_22, readGpr_23,
      readGpr_24, readGpr_25, readGpr_26, readGpr_27, readGpr_28, readGpr_29, readGpr_30,
      writeGpr_0, writeGpr_1, writeGpr_2, writeGpr_3, writeGpr_4, writeGpr_5, writeGpr_6, writeGpr_7,
      writeGpr_8, writeGpr_9, writeGpr_10, writeGpr_11, writeGpr_12, writeGpr_13, writeGpr_14, writeGpr_15,
      writeGpr_16, writeGpr_17, writeGpr_18, writeGpr_19, writeGpr_20, writeGpr_21, writeGpr_22, writeGpr_23,
      writeGpr_24, writeGpr_25, writeGpr_26, writeGpr_27, writeGpr_28, writeGpr_29, writeGpr_30,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, shift64, MemWidth.bytes,
      bv_trunc32_zext64, bv_zext64_trunc32_zext64_b8]))

end

end VerifiedLibraries.Musl.Ct
