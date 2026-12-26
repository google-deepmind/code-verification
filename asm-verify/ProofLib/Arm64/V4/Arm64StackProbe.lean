/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64RulesMemExt

import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Sep.Tactics

/-!
# LLVM Inline Stack-Probe Loop Checker & Soundness (`Arm64StackProbe`)

Decidable Cert 1 checker (`checkArm64StackProbeLoopWords`) and L0 → L1 soundness proof
(`checkArm64StackProbeLoopWords_sound`) for LLVM's 5-instruction AArch64 inline stack-probe loop:

```asm
sub x_lim, sp, #<totalPages>, lsl #12
loop:
  sub sp, sp, #<stepPages>, lsl #12
  cmp sp, x_lim          ; or str xzr, [sp] first
  str xzr, [sp]          ; or cmp sp, x_lim second
  b.ne loop              ; #-12
```

Each iteration (`1 .. totalPages / stepPages`) lowers to the exact 3-op zero-store sequence
`[.pure (.allocaAddr 0 (probeOff - localBaseOff)) [], .pure (.const .w64 0#64) [], .store .w64 1 0]`,
matching unrolled `sub sp, sp, #0x1000; str xzr, [sp]` probes and keeping L0/L1 memory in lockstep
when the probed pages reside in `.localAlloca 0`.
-/

namespace ProofLib.Arm64.V4

open AtomSep
open AtomSep.Effects
open ProofLib.V4
open ProofLib.V4.L1
open _root_.Arm64

section

/-- Strip `iters` consecutive 3-op stack-probe zero-store sequences from `remOps`:
    for each step `i = 1, ..., iters`, consumes
    `[.pure (.allocaAddr 0 (probeOff - localBaseOff)) [], .pure (.const .w64 0#64) [], .store .w64 1 0]`
    where `probeOff = spOff - i * stepBytes`. -/
@[expose] public def stripStackProbeOps (localBaseOff : Int) (stepBytes : Int)
    (spOff : Int) : Nat → List Op → Option (List Op)
  | 0, remOps => some remOps
  | k + 1, .pure (.allocaAddr 0 allocaOff) [] :: .pure (.const .w64 0#64) [] :: .store .w64 1 0 :: rest =>
      let probeOff := spOff - stepBytes
      if decide (allocaOff = probeOff - localBaseOff) then
        stripStackProbeOps localBaseOff stepBytes probeOff k rest
      else none
  | _ + 1, _ => none

/-- Post-loop `LocMap` after a fused 5-instruction stack-probe loop of `iters` iterations:
    shifts existing bindings by `2 * iters` (one `allocaAddr` + one `const 0` per iteration)
    and kills `limLoc`, `sp`, and the four NZCV flags. -/
@[expose] public def stackProbeNextLocMap (lm : LocMap Arm64Loc) (limLoc : Arm64Loc)
    (iters : Nat) : LocMap Arm64Loc :=
  let lm1 := LocMap.shift lm (2 * iters)
  let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 limLoc
  let lm3 := @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp
  let lm4 := @LocMap.kill Arm64Loc arm64LocDecEq lm3 .flagN
  let lm5 := @LocMap.kill Arm64Loc arm64LocDecEq lm4 .flagZ
  let lm6 := @LocMap.kill Arm64Loc arm64LocDecEq lm5 .flagC
  @LocMap.kill Arm64Loc arm64LocDecEq lm6 .flagV

/-- Decidable Cert 1 checker for LLVM's 5-instruction inline stack-probe loop given the already
    decoded first instruction `insn0` and the four subsequent 32-bit instruction words
    `w1, w2, w3, w4` (with no relocations on any of the five words). -/
@[expose] public def checkArm64StackProbeLoopWords (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn0 : _root_.Arm64.Instr) (w1 w2 w3 w4 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match insn0 with
  | .addSubImm .W64 .SUB (.gpr limReg) .sp totalPages true =>
      if hLim : limReg.toNat < 31 then
        if decide (0 < totalPages.toNat) && decide (st.spOffset % 16 = 0) then
          let limLoc : Arm64Loc := .x ⟨limReg.toNat, hLim⟩
          if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap limLoc &&
             !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp &&
             !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .flagN &&
             !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .flagZ &&
             !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .flagC &&
             !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .flagV &&
             @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState
               [limLoc, .sp, .flagN, .flagZ, .flagC, .flagV] then
            match _root_.Arm64.decode w1 with
            | some (.addSubImm .W64 .SUB .sp .sp stepPages true) =>
                if decide (0 < stepPages.toNat) &&
                   decide (totalPages.toNat % stepPages.toNat = 0) then
                  let iters := totalPages.toNat / stepPages.toNat
                  let iCmp : _root_.Arm64.Instr :=
                    .addSubExt .W64 .SUBS .xzr .sp (.gpr limReg) .UXTX 0
                  let iStr : _root_.Arm64.Instr := .str .X64 .xzr (.Offset .sp 0#64)
                  let iBne : _root_.Arm64.Instr := .bCond .NE (-12#64)
                  let d2 := _root_.Arm64.decode w2
                  let d3 := _root_.Arm64.decode w3
                  let midOk :=
                    ((d2 == some iCmp) && (d3 == some iStr)) ||
                    ((d2 == some iStr) && (d3 == some iCmp))
                  if midOk && (_root_.Arm64.decode w4 == some iBne) then
                    let stepBytes : Int := Int.ofNat (stepPages.toNat * 4096)
                    match stripStackProbeOps localBaseOff stepBytes st.spOffset iters remOps with
                    | some opsRest =>
                        let newSpOff : Int := st.spOffset - Int.ofNat (totalPages.toNat * 4096)
                        let lm' := stackProbeNextLocMap st.locMap limLoc iters
                        some ({ st with locMap := lm', spOffset := newSpOff }, opsRest)
                    | none => none
                  else none
                else none
            | _ => none
          else none
        else none
      else none
  | _ => none

end

/-! ## Private Arithmetic, LocMap, & L0 Step Helpers -/

public theorem stripStackProbeOps_sub (localBaseOff stepBytes spOff : Int) :
    ∀ (k : Nat) (remOps opsRest : List Op),
      stripStackProbeOps localBaseOff stepBytes spOff k remOps = some opsRest →
      ∀ o, o ∈ opsRest → o ∈ remOps
  | 0, remOps, opsRest, h => by
      simp only [stripStackProbeOps, Option.some.injEq] at h
      subst h; exact fun _ ho => ho
  | k + 1, remOps, opsRest, h => by
      cases remOps with
      | nil => simp [stripStackProbeOps] at h
      | cons o0 r0 =>
          cases o0 with
          | pure pop0 args0 =>
              cases pop0 with
              | allocaAddr slot off0 =>
                  cases slot with
                  | zero =>
                      cases args0 with
                      | nil =>
                          cases r0 with
                          | nil => simp [stripStackProbeOps] at h
                          | cons o1 r1 =>
                              cases o1 with
                              | pure pop1 args1 =>
                                  cases pop1 with
                                  | const w1 c1 =>
                                      cases w1 with
                                      | w64 =>
                                          by_cases hc : c1 = 0#64
                                          · subst hc
                                            cases args1 with
                                            | nil =>
                                                cases r1 with
                                                | nil => simp [stripStackProbeOps] at h
                                                | cons o2 rest =>
                                                    cases o2 with
                                                    | store mw a2 v2 =>
                                                        cases mw with
                                                        | w64 =>
                                                            by_cases ha : a2 = 1 ∧ v2 = 0
                                                            · rcases ha with ⟨rfl, rfl⟩
                                                              simp only [stripStackProbeOps] at h
                                                              split at h
                                                              · intro o ho
                                                                exact List.mem_cons_of_mem _
                                                                  (List.mem_cons_of_mem _
                                                                    (List.mem_cons_of_mem _
                                                                      (stripStackProbeOps_sub localBaseOff stepBytes (spOff - stepBytes) k rest opsRest h o ho)))
                                                              · cases h
                                                            · unfold stripStackProbeOps at h
                                                              split at h <;> simp_all
                                                        | _ => simp [stripStackProbeOps] at h
                                                    | _ => simp [stripStackProbeOps] at h
                                            | cons _ _ => simp [stripStackProbeOps] at h
                                          · unfold stripStackProbeOps at h
                                            split at h <;> simp_all
                                      | _ => simp [stripStackProbeOps] at h
                                  | _ => simp [stripStackProbeOps] at h
                              | _ => simp [stripStackProbeOps] at h
                      | cons _ _ => simp [stripStackProbeOps] at h
                  | succ _ => simp [stripStackProbeOps] at h
              | _ => simp [stripStackProbeOps] at h
          | _ => simp [stripStackProbeOps] at h

private theorem intToBv64_sub (a b : Int) :
    intToBv64 (a - b) = intToBv64 a - intToBv64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [intToBv64, BitVec.toNat_ofInt, BitVec.toNat_sub]
  omega

private theorem intToBv64_ofNat (n : Nat) :
    intToBv64 (Int.ofNat n) = BitVec.ofNat 64 n := by
  simp [intToBv64, BitVec.ofInt_natCast]

private theorem intToBv64_sub_nat (a : Int) (n : Nat) :
    intToBv64 (a - Int.ofNat n) = intToBv64 a - BitVec.ofNat 64 n := by
  rw [intToBv64_sub, intToBv64_ofNat]

private theorem shift12_bv12_eq (p : BitVec 12) :
    BitVec.zeroExtend 64 p <<< 12 = BitVec.ofNat 64 (p.toNat * 4096) := by
  have hp : p.toNat < 4096 := p.isLt
  bv_omega

private theorem addWithCarry_sub_z (x y : BitVec 64) :
    (AddWithCarry x (~~~y) true).2.z = (x - y == 0#64) := by
  unfold AddWithCarry
  simp only [↓reduceIte]
  have hEq : BitVec.truncate 64
      (1#(64 + 1) + (BitVec.zeroExtend (64 + 1) (~~~y) + BitVec.zeroExtend (64 + 1) x)) = x - y := by
    bv_omega
  rw [hEq]

private theorem locMap_shift_kill (lm : LocMap Arm64Loc) (k : Nat) (l : Arm64Loc) :
    LocMap.shift (@LocMap.kill Arm64Loc arm64LocDecEq lm l) k =
      @LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift lm k) l := by
  induction lm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', v'⟩
      unfold LocMap.kill LocMap.shift at ih ⊢
      simp only [List.filter, List.map, decide_not] at ih ⊢
      by_cases h : l' = l
      · simp [h, ih]
      · simp [h, ih]

private theorem locMap_shift_add (lm : LocMap Arm64Loc) (a b : Nat) :
    LocMap.shift (LocMap.shift lm a) b = LocMap.shift lm (a + b) := by
  induction lm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', v'⟩
      simp only [LocMap.shift, List.map] at ih ⊢
      rw [ih]
      congr 1; simp [Nat.add_assoc]

private theorem locMap_lookup_shift_none {lm : LocMap Arm64Loc} {k : Nat} {l : Arm64Loc}
    (h : @LocMap.lookup Arm64Loc arm64LocDecEq lm l = none) :
    @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm k) l = none := by
  induction lm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', v'⟩
      simp only [LocMap.lookup, LocMap.shift, List.map] at h ⊢
      by_cases hEq : l' = l
      · simp [hEq] at h
      · simp [hEq] at h ⊢; exact ih h

private theorem locMap_lookup_kill_self (lm : LocMap Arm64Loc) (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq lm l) l = none := by
  induction lm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', v'⟩
      unfold LocMap.kill at ih ⊢
      simp only [List.filter, decide_not] at ih ⊢
      by_cases h : l' = l
      · simp [h, ih]
      · simp [h, LocMap.lookup, ih]

private theorem locMap_lookup_kill_none {lm : LocMap Arm64Loc} {l1 l2 : Arm64Loc}
    (h : @LocMap.lookup Arm64Loc arm64LocDecEq lm l1 = none) :
    @LocMap.lookup Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq lm l2) l1 = none := by
  induction lm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', v'⟩
      simp only [LocMap.lookup] at h
      by_cases h1 : l' = l1
      · simp [h1] at h
      · simp [h1] at h
        unfold LocMap.kill at ih ⊢
        simp only [List.filter, decide_not] at ih ⊢
        by_cases h2 : l' = l2
        · simp [h2, ih h]
        · simp [h2, LocMap.lookup, h1, ih h]

private theorem envMatches_ext {lm : LocMap Arm64Loc} {env : List Val}
    {s1 s2 : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s1)
    (hEq : ∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq lm l ≠ none →
      Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) :
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s2 := by
  intro l v hLu
  rw [hEq l (by rw [hLu]; simp)]
  exact hMatch l v hLu

private theorem preservedMap_interp_ext {fs : FrameState Arm64Loc} {pm : PreservedMap Arm64Loc}
    {s1 s2 : _root_.Arm64.State}
    (hEq : ∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
      Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) :
    PreservedMap.interp (arm64L0MachineOpt false) fs pm s2 =
      PreservedMap.interp (arm64L0MachineOpt false) fs pm s1 := by
  induction pm with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨l, st⟩
      cases st with
      | inReg =>
          have hL : Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
            apply hEq l
            simp [PreservedMap.hasInReg]
          have hRest := ih (fun l' hl' => hEq l' (by
            simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]
            exact Or.inr hl'))
          simp only [PreservedMap.interp]
          rw [hRest]
          congr 1
          simp only [PreservedMap.entryRes, arm64L0MachineOpt, hL]
      | spilled off w =>
          have hRest := ih (fun l' hl' => hEq l' (by
            simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]
            exact Or.inr hl'))
          simp only [PreservedMap.interp, PreservedMap.entryRes]
          rw [hRest]

private theorem retAddrRes_ext {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {rs : SavedLocState} {s1 s2 : _root_.Arm64.State}
    (hEq : rs = .inReg → cc.callerReturnSlot = false →
      Arm64Loc.readLoc s2 .x30 = Arm64Loc.readLoc s1 .x30) :
    retAddrRes (arm64L0MachineOpt false) cc fs rs s2 =
      retAddrRes (arm64L0MachineOpt false) cc fs rs s1 := by
  cases rs with
  | inReg =>
      cases hSlot : cc.callerReturnSlot
      · simp only [retAddrRes, arm64L0MachineOpt, hSlot, Bool.false_eq_true, ↓reduceIte,
          hEq rfl hSlot]
      · simp only [retAddrRes, hSlot, ↓reduceIte]
  | spilled _ _ => rfl

private theorem arm64ApplyRegs_sp (rb' : MachineRegs) (s : _root_.Arm64.State) :
    (arm64ApplyRegs rb' s).sp = rb'.sp := by
  have h := arm64ApplyRegs_readLoc rb' s .sp
  simpa [Arm64Loc.readLoc, Arm64Loc.readMachineRegs] using h

private theorem arm64ApplyRegs_pstate_z (rb' : MachineRegs) (s : _root_.Arm64.State) :
    (arm64ApplyRegs rb' s).pstate.z = rb'.pstate.z := by
  have h := arm64ApplyRegs_readLoc rb' s .flagZ
  simpa [Arm64Loc.readLoc, Arm64Loc.readMachineRegs] using h

private theorem arm64ApplyRegs_gpr (rb' : MachineRegs) (s : _root_.Arm64.State)
    (r : BitVec 5) (hr : r.toNat < 31) :
    (arm64ApplyRegs rb' s).regs.read r = rb'.readGpr r := by
  have h := arm64ApplyRegs_readLoc rb' s (.x ⟨r.toNat, hr⟩)
  have hbv : BitVec.ofNat 5 r.toNat = r := BitVec.eq_of_toNat_eq (by simp)
  simpa [Arm64Loc.readLoc, Arm64Loc.readMachineRegs, hbv] using h

private theorem readMachineRegs_writeReg64_gpr (rb : MachineRegs) (r : BitVec 5) (hr : r.toNat < 31)
    (v : BitVec 64) (l : Arm64Loc) :
    Arm64Loc.readMachineRegs (rb.writeReg64 (.gpr r) v) l =
      if l = .x ⟨r.toNat, hr⟩ then .int .w64 v else Arm64Loc.readMachineRegs rb l := by
  have hrNe : (r == 31#5) = false := by
    rw [beq_eq_false_iff_ne]
    intro h; subst h; simp at hr
  cases l with
  | x n =>
      by_cases hn : n.val = r.toNat
      · have hEq : n = ⟨r.toNat, hr⟩ := Fin.ext hn
        have hbv : BitVec.ofNat 5 n.val = r := by
          apply BitVec.eq_of_toNat_eq; simp [hn]
        simp [hEq, Arm64Loc.readMachineRegs, MachineRegs.writeReg64,
          MachineRegs.readGpr_writeGpr, hrNe]
      · have hNe : (Arm64Loc.x n = Arm64Loc.x ⟨r.toNat, hr⟩) ↔ False := by
          constructor
          · intro h; cases h; exact hn rfl
          · exact False.elim
        have hbv : BitVec.ofNat 5 n.val ≠ r := by
          intro h; apply hn; have := congrArg BitVec.toNat h; simp at this; omega
        simp [hNe, Arm64Loc.readMachineRegs, MachineRegs.writeReg64,
          MachineRegs.readGpr_writeGpr, hrNe, hbv]
  | sp => simp [Arm64Loc.readMachineRegs, MachineRegs.writeReg64, MachineRegs.writeGpr]; split <;> rfl
  | v n => simp [Arm64Loc.readMachineRegs, MachineRegs.writeReg64, MachineRegs.writeGpr]; split <;> rfl
  | flagN => simp [Arm64Loc.readMachineRegs, MachineRegs.writeReg64, MachineRegs.writeGpr]; split <;> rfl
  | flagZ => simp [Arm64Loc.readMachineRegs, MachineRegs.writeReg64, MachineRegs.writeGpr]; split <;> rfl
  | flagC => simp [Arm64Loc.readMachineRegs, MachineRegs.writeReg64, MachineRegs.writeGpr]; split <;> rfl
  | flagV => simp [Arm64Loc.readMachineRegs, MachineRegs.writeReg64, MachineRegs.writeGpr]; split <;> rfl

private theorem readMachineRegs_writeReg64_sp (rb : MachineRegs) (v : BitVec 64) (l : Arm64Loc) :
    Arm64Loc.readMachineRegs (rb.writeReg64 .sp v) l =
      if l = .sp then .int .w64 v else Arm64Loc.readMachineRegs rb l := by
  cases l with
  | x n =>
      simp [Arm64Loc.readMachineRegs, MachineRegs.writeReg64, MachineRegs.readGpr]
  | v n =>
      simp only [Arm64Loc.readMachineRegs, MachineRegs.writeReg64, reduceCtorEq, ↓reduceIte,
        MachineRegs.readVReg128]
  | _ => simp [Arm64Loc.readMachineRegs, MachineRegs.writeReg64]

private theorem readMachineRegs_setPState (rb : MachineRegs) (ps : PState) (l : Arm64Loc) :
    Arm64Loc.readMachineRegs { rb with pstate := ps } l =
      match l with
      | .flagN => .bool ps.n
      | .flagZ => .bool ps.z
      | .flagC => .bool ps.c
      | .flagV => .bool ps.v
      | _ => Arm64Loc.readMachineRegs rb l := by
  cases l <;> rfl

private theorem readGpr_ofState_lt (s : _root_.Arm64.State) (r : BitVec 5) (hr : r.toNat < 31) :
    (MachineRegs.ofState s).readGpr r = s.regs.read r := by
  rw [MachineRegs.readGpr_ofState]
  have hNe : (r == 31#5) = false := by
    rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hr
  simp [hNe]

private theorem l1Ctx_dup_decoded {ctx : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    {insn : _root_.Arm64.Instr} (hDec : ctx ⊢ arm64DecodedAt pc insn) :
    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) := by
  rw [l1Ctx_erased]
  have hEq : arm64V4Arch.logic.pers (effErased ∗ ctx) = (effErased ∗ ctx) :=
    arm64V4Arch.logic.pers_eq_self _ (inferInstance : SepPersistent (effErased ∗ ctx))
  rw [hEq]
  refine Entails.trans (Entails.of_eq (pers_dup (effErased ∗ ctx))) ?_
  refine sepConj_mono_right _ ?_
  exact Entails.trans (sepConj_mono_left _ effErased_to_channels) (sepConj_mono_right _ hDec)

private theorem preservedMap_interp_withSpOffset (fs : FrameState Arm64Loc) (spOff1 spOff2 : Int)
    (savedMap : PreservedMap Arm64Loc) (s : _root_.Arm64.State) :
    PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := spOff1 } savedMap s =
      PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := spOff2 } savedMap s := by
  induction savedMap with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨l, st⟩
      cases st <;> simp [PreservedMap.interp, PreservedMap.entryRes, ih]

private theorem l1StepRel_unfold
    (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (lm : LocMap Arm64Loc) (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect arm64V4Arch.DivW))
    (s : (arm64L0MachineOpt false).State) :
    L1StepRel (arm64L0MachineOpt false) .erased cfg cc fs lm savedMap retState env tr s =
      (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s ∧
          s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
       (arm64StateOwnOpt false s ∗
        ((arm64L0MachineOpt false).leakRes .erased tr ∗
         (PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s ∗
          retAddrRes (arm64L0MachineOpt false) cc fs retState s)))) := rfl

private theorem retAddrDisjoint_not_mem {cc : CallConv Arm64Loc} {rs : SavedLocState}
    {ls : List Arm64Loc} {l : Arm64Loc}
    (hDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc rs ls = true)
    (hMem : l ∈ ls) (hRs : rs = .inReg) (hSlot : cc.callerReturnSlot = false) :
    l ≠ .x30 := by
  subst hRs
  simp only [retAddrDisjoint, hSlot, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hDisj
  intro hEq; subst hEq
  have h := hDisj .x30 hMem
  simp at h

/-- Single-step helper for `sub x_lim, sp, #totalPages, lsl #12`. -/
private theorem step_sub_lim
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {cfg : Arm64CallCfg} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {limReg : BitVec 5} {totalPages : BitVec 12}
    {fs : FrameState Arm64Loc} {lm : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc}
    {retState : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {R : SepProp} {cont : BitVec 64 → SepProp}
    (hLimLt : limReg.toNat < 31)
    (hDec : ctx ⊢ arm64DecodedAt pc (.addSubImm .W64 .SUB (.gpr limReg) .sp totalPages true))
    (hNotInLm : @LocMap.lookup Arm64Loc arm64LocDecEq lm (.x ⟨limReg.toNat, hLimLt⟩) = none)
    (hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap (.x ⟨limReg.toNat, hLimLt⟩) = false)
    (hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc retState
      [.x ⟨limReg.toNat, hLimLt⟩, .sp, .flagN, .flagZ, .flagC, .flagV] = true)
    (hCont : ∀ s' tr',
      s'.sp = s.sp →
      s'.regs.read limReg = s.sp - BitVec.ofNat 64 (totalPages.toNat * 4096) →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc fs lm savedMap retState env tr' s' ∗ R) ⊢
      WpAtEff onExit (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc fs lm savedMap retState env tr s ∗ R) ⊢
    WpAtEff onExit pc cont := by
  let insn : _root_.Arm64.Instr := .addSubImm .W64 .SUB (.gpr limReg) .sp totalPages true
  let totalBv : BitVec 64 := BitVec.ofNat 64 (totalPages.toNat * 4096)
  let rb' : MachineRegs := (MachineRegs.ofState s).writeReg64 (.gpr limReg) (s.sp - totalBv)
  have hEval : evalPureInstr? pc insn (MachineRegs.ofState s) = some (pc + 4#64, rb') := by
    simp [insn, rb', totalBv, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
      applyOptPState, shift12_bv12_eq, MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.ofState]
  have hPure : AtomSep.Effects.isCtPureNoEff insn = true := rfl
  have hDit : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit :=
    AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl
  have hStep := arm64_step_pure_wp_opt false .erased (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (insn := insn) (s := s) (rb' := rb') (tr := tr) hEval hPure hDit
  let s' := arm64ApplyRegs rb' s
  have hSp' : s'.sp = s.sp := by
    rw [arm64ApplyRegs_sp]
    simp [rb', MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
    split <;> rfl
  have hTls' : s'.tpidrEl0 = s.tpidrEl0 := rfl
  have hLim' : s'.regs.read limReg = s.sp - totalBv := by
    rw [arm64ApplyRegs_gpr rb' s limReg hLimLt]
    have hNe31 : (limReg == 31#5) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hLimLt
    simp [rb', MachineRegs.writeReg64, MachineRegs.readGpr_writeGpr, hNe31]
  have hRead' : ∀ l, Arm64Loc.readLoc s' l =
      if l = .x ⟨limReg.toNat, hLimLt⟩ then .int .w64 (s.sp - totalBv) else Arm64Loc.readLoc s l := by
    intro l
    rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_gpr _ limReg hLimLt,
      Arm64Loc.readMachineRegs_ofState]
  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_decoded hDec)) ?_
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
    (mid := (arm64StateOwnOpt false s' ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc])) ∗
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s ∧
         s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
       PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s ∗
       retAddrRes (arm64L0MachineOpt false) cc fs retState s ∗ R)) ?_ ?_
  · erw [l1StepRel_unfold]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) _ hStep)
    simp only [L0Machine.ditCtx_erased, arm64V4Arch_logic_emp, arm64V4Arch_logic_sepConj, emp_sepConj]
    sep_perm
  · refine Entails.trans (Q := ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
        Arm64Loc.readLoc lm env s ∧ s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (arm64StateOwnOpt false s' ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc]) ∗
       l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s ∗
       retAddrRes (arm64L0MachineOpt false) cc fs retState s ∗ R)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hMatch, hSpCur, hTlsCur⟩ => ?_
    have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s' := by
      refine envMatches_ext hMatch fun l hNe => ?_
      rw [hRead' l]
      have hNeLim : l ≠ .x ⟨limReg.toNat, hLimLt⟩ := by
        intro hEq; subst hEq; exact hNe hNotInLm
      simp [hNeLim]
    have hPresEq : PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s' =
        PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s := by
      refine preservedMap_interp_ext fun l hIn => ?_
      rw [hRead' l]
      have hNeLim : l ≠ .x ⟨limReg.toNat, hLimLt⟩ := by
        intro hEq; subst hEq; rw [hIn] at hNotSaved; cases hNotSaved
      simp [hNeLim]
    have hRetEq : retAddrRes (arm64L0MachineOpt false) cc fs retState s' =
        retAddrRes (arm64L0MachineOpt false) cc fs retState s := by
      refine retAddrRes_ext fun hRs hSlot => ?_
      rw [hRead' .x30]
      have hNeLim : Arm64Loc.x30 ≠ .x ⟨limReg.toNat, hLimLt⟩ :=
        (retAddrDisjoint_not_mem hRetDisj (by simp) hRs hSlot).symm
      simp [hNeLim]
    refine Entails.trans ?_ (hCont s' (tr ++ [.pc pc]) hSp' hLim')
    erw [l1StepRel_unfold]
    rw [hPresEq, hRetEq]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpCur, hTls'.trans hTlsCur⟩ Entails.rfl)))
    sep_perm

/-- Single-step helper for `sub sp, sp, #stepPages, lsl #12`. -/
private theorem step_sub_sp
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {cfg : Arm64CallCfg} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {limReg : BitVec 5} {stepPages : BitVec 12} {curSpOff : Int}
    {fs : FrameState Arm64Loc} {lm : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc}
    {retState : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {R : SepProp} {cont : BitVec 64 → SepProp}
    (hLimLt : limReg.toNat < 31)
    (hDec : ctx ⊢ arm64DecodedAt pc (.addSubImm .W64 .SUB .sp .sp stepPages true))
    (hNotInLm : @LocMap.lookup Arm64Loc arm64LocDecEq lm .sp = none)
    (hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .sp = false)
    (hCont : ∀ s' tr',
      s'.sp = s.sp - BitVec.ofNat 64 (stepPages.toNat * 4096) →
      s'.regs.read limReg = s.regs.read limReg →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc
          { fs with spOffset := curSpOff - Int.ofNat (stepPages.toNat * 4096) }
          lm savedMap retState env tr' s' ∗ R) ⊢
      WpAtEff onExit (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc
        { fs with spOffset := curSpOff } lm savedMap retState env tr s ∗ R) ⊢
    WpAtEff onExit pc cont := by
  let insn : _root_.Arm64.Instr := .addSubImm .W64 .SUB .sp .sp stepPages true
  let stepN : Nat := stepPages.toNat * 4096
  let stepBv : BitVec 64 := BitVec.ofNat 64 stepN
  let rb' : MachineRegs := (MachineRegs.ofState s).writeReg64 .sp (s.sp - stepBv)
  have hEval : evalPureInstr? pc insn (MachineRegs.ofState s) = some (pc + 4#64, rb') := by
    simp [insn, rb', stepBv, stepN, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
      applyOptPState, shift12_bv12_eq, MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.ofState]
  have hPure : AtomSep.Effects.isCtPureNoEff insn = true := rfl
  have hDit : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit :=
    AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl
  have hStep := arm64_step_pure_wp_opt false .erased (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (insn := insn) (s := s) (rb' := rb') (tr := tr) hEval hPure hDit
  let s' := arm64ApplyRegs rb' s
  have hSp' : s'.sp = s.sp - stepBv := by
    rw [arm64ApplyRegs_sp]; simp [rb', MachineRegs.writeReg64]
  have hTls' : s'.tpidrEl0 = s.tpidrEl0 := rfl
  have hLim' : s'.regs.read limReg = s.regs.read limReg := by
    rw [arm64ApplyRegs_gpr rb' s limReg hLimLt]
    have hReadSp : ∀ (rb : MachineRegs) (v : BitVec 64), (rb.writeReg64 .sp v).readGpr limReg = rb.readGpr limReg := by
      intro rb v; simp [MachineRegs.writeReg64, MachineRegs.readGpr]
    rw [hReadSp, readGpr_ofState_lt s limReg hLimLt]
  have hRead' : ∀ l, Arm64Loc.readLoc s' l =
      if l = .sp then .int .w64 (s.sp - stepBv) else Arm64Loc.readLoc s l := by
    intro l
    rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp, Arm64Loc.readMachineRegs_ofState]
  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_decoded hDec)) ?_
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
    (mid := (arm64StateOwnOpt false s' ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc])) ∗
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s ∧
         s.sp = ({ fs with spOffset := curSpOff } : FrameState Arm64Loc).currentSp ∧
         s.tpidrEl0 = cfg.tlsBase⌝ ∗
       PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := curSpOff } savedMap s ∗
       retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := curSpOff } retState s ∗ R)) ?_ ?_
  · erw [l1StepRel_unfold]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) _ hStep)
    simp only [L0Machine.ditCtx_erased, arm64V4Arch_logic_emp, arm64V4Arch_logic_sepConj, emp_sepConj]
    sep_perm
  · refine Entails.trans (Q := ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
        Arm64Loc.readLoc lm env s ∧
        s.sp = ({ fs with spOffset := curSpOff } : FrameState Arm64Loc).currentSp ∧
        s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (arm64StateOwnOpt false s' ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc]) ∗
       l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := curSpOff } savedMap s ∗
       retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := curSpOff } retState s ∗ R))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hMatch, hSpCur, hTlsCur⟩ => ?_
    have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s' := by
      refine envMatches_ext hMatch fun l hNe => ?_
      rw [hRead' l]
      have hNeSp : l ≠ .sp := by intro hEq; subst hEq; exact hNe hNotInLm
      simp [hNeSp]
    have hPresEq : PreservedMap.interp (arm64L0MachineOpt false)
          { fs with spOffset := curSpOff - Int.ofNat stepN } savedMap s' =
        PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := curSpOff } savedMap s := by
      have hFs : PreservedMap.interp (arm64L0MachineOpt false)
            { fs with spOffset := curSpOff - Int.ofNat stepN } savedMap s' =
          PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := curSpOff } savedMap s' :=
        preservedMap_interp_withSpOffset fs _ _ savedMap s'
      rw [hFs]
      refine preservedMap_interp_ext fun l hIn => ?_
      rw [hRead' l]
      have hNeSp : l ≠ .sp := by intro hEq; subst hEq; rw [hIn] at hNotSaved; cases hNotSaved
      simp [hNeSp]
    have hRetEq : retAddrRes (arm64L0MachineOpt false) cc
          { fs with spOffset := curSpOff - Int.ofNat stepN } retState s' =
        retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := curSpOff } retState s := by
      have hFs : retAddrRes (arm64L0MachineOpt false) cc
            { fs with spOffset := curSpOff - Int.ofNat stepN } retState s' =
          retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := curSpOff } retState s' := by
        cases retState <;> simp [retAddrRes]
      rw [hFs]
      refine retAddrRes_ext fun _ _ => ?_
      simp [hRead' .x30]
    have hSpCur' : s'.sp = ({ fs with spOffset := curSpOff - Int.ofNat stepN } : FrameState Arm64Loc).currentSp := by
      rw [hSp', hSpCur]
      simp only [FrameState.currentSp]
      rw [intToBv64_sub_nat]
      dsimp only [stepBv]
      bv_omega
    refine Entails.trans ?_ (hCont s' (tr ++ [.pc pc]) hSp' hLim')
    erw [l1StepRel_unfold]
    rw [hPresEq, hRetEq]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hMatch', hSpCur', hTls'.trans hTlsCur⟩ Entails.rfl)))
    sep_perm

/-- Single-step helper for `cmp sp, x_lim` (`SUBS xzr, sp, x_lim, uxtx #0`). -/
private theorem step_cmp_sp_lim
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {cfg : Arm64CallCfg} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {limReg : BitVec 5}
    {fs : FrameState Arm64Loc} {lm : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc}
    {retState : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {R : SepProp} {cont : BitVec 64 → SepProp}
    (hLimLt : limReg.toNat < 31)
    (hDec : ctx ⊢ arm64DecodedAt pc (.addSubExt .W64 .SUBS .xzr .sp (.gpr limReg) .UXTX 0))
    (hNoFlags :
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagN = none ∧
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagZ = none ∧
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagC = none ∧
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagV = none)
    (hNoSavedFlags :
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .flagN = false ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .flagZ = false ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .flagC = false ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .flagV = false)
    (hCont : ∀ s' tr',
      s'.sp = s.sp →
      s'.regs.read limReg = s.regs.read limReg →
      s'.pstate.z = (s.sp - s.regs.read limReg == 0#64) →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc fs lm savedMap retState env tr' s' ∗ R) ⊢
      WpAtEff onExit (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc fs lm savedMap retState env tr s ∗ R) ⊢
    WpAtEff onExit pc cont := by
  let insn : _root_.Arm64.Instr := .addSubExt .W64 .SUBS .xzr .sp (.gpr limReg) .UXTX 0
  let ps : PState := subPState s.sp (s.regs.read limReg)
  let rb' : MachineRegs := { MachineRegs.ofState s with pstate := ps }
  have hEval : evalPureInstr? pc insn (MachineRegs.ofState s) = some (pc + 4#64, rb') := by
    simp only [insn, rb', ps, evalPureInstr?, evalAddSubExtPure, evalAddSubNoCarry,
      applyOptPState, extendVal, MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState,
      readGpr_ofState_lt s limReg hLimLt]
    simp [MachineRegs.ofState]
  have hPure : AtomSep.Effects.isCtPureNoEff insn = true := rfl
  have hDit : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit :=
    AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl
  have hStep := arm64_step_pure_wp_opt false .erased (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (insn := insn) (s := s) (rb' := rb') (tr := tr) hEval hPure hDit
  let s' := arm64ApplyRegs rb' s
  have hSp' : s'.sp = s.sp := by rw [arm64ApplyRegs_sp]; rfl
  have hTls' : s'.tpidrEl0 = s.tpidrEl0 := rfl
  have hLim' : s'.regs.read limReg = s.regs.read limReg := by
    rw [arm64ApplyRegs_gpr rb' s limReg hLimLt]
    exact readGpr_ofState_lt s limReg hLimLt
  have hZ' : s'.pstate.z = (s.sp - s.regs.read limReg == 0#64) := by
    rw [arm64ApplyRegs_pstate_z]
    dsimp only [rb', ps]
    rw [subPState_z]
    by_cases h : s.sp = s.regs.read limReg
    · rw [h]; simp
    · have h1 : (s.sp == s.regs.read limReg) = false := by
        rw [beq_eq_false_iff_ne]; exact h
      have h2 : (s.sp - s.regs.read limReg == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro hsub; apply h; bv_omega
      rw [h1, h2]
  have hRead' : ∀ l, Arm64Loc.readLoc s' l =
      match l with
      | .flagN => .bool ps.n
      | .flagZ => .bool ps.z
      | .flagC => .bool ps.c
      | .flagV => .bool ps.v
      | _ => Arm64Loc.readLoc s l := by
    intro l
    rw [arm64ApplyRegs_readLoc, readMachineRegs_setPState]
    cases l <;> simp [Arm64Loc.readMachineRegs_ofState]
  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_decoded hDec)) ?_
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
    (mid := (arm64StateOwnOpt false s' ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc])) ∗
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s ∧
         s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
       PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s ∗
       retAddrRes (arm64L0MachineOpt false) cc fs retState s ∗ R)) ?_ ?_
  · erw [l1StepRel_unfold]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) _ hStep)
    simp only [L0Machine.ditCtx_erased, arm64V4Arch_logic_emp, arm64V4Arch_logic_sepConj, emp_sepConj]
    sep_perm
  · refine Entails.trans (Q := ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
        Arm64Loc.readLoc lm env s ∧ s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (arm64StateOwnOpt false s' ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc]) ∗
       l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s ∗
       retAddrRes (arm64L0MachineOpt false) cc fs retState s ∗ R)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hMatch, hSpCur, hTlsCur⟩ => ?_
    have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s' := by
      refine envMatches_ext hMatch fun l hNe => ?_
      rw [hRead' l]
      cases l with
      | flagN => exact False.elim (hNe hNoFlags.1)
      | flagZ => exact False.elim (hNe hNoFlags.2.1)
      | flagC => exact False.elim (hNe hNoFlags.2.2.1)
      | flagV => exact False.elim (hNe hNoFlags.2.2.2)
      | _ => rfl
    have hPresEq : PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s' =
        PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s := by
      refine preservedMap_interp_ext fun l hIn => ?_
      rw [hRead' l]
      cases l with
      | flagN => rw [hIn] at hNoSavedFlags; cases hNoSavedFlags.1
      | flagZ => rw [hIn] at hNoSavedFlags; cases hNoSavedFlags.2.1
      | flagC => rw [hIn] at hNoSavedFlags; cases hNoSavedFlags.2.2.1
      | flagV => rw [hIn] at hNoSavedFlags; cases hNoSavedFlags.2.2.2
      | _ => rfl
    have hRetEq : retAddrRes (arm64L0MachineOpt false) cc fs retState s' =
        retAddrRes (arm64L0MachineOpt false) cc fs retState s := by
      refine retAddrRes_ext fun _ _ => hRead' .x30
    refine Entails.trans ?_ (hCont s' (tr ++ [.pc pc]) hSp' hLim' hZ')
    erw [l1StepRel_unfold]
    rw [hPresEq, hRetEq]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpCur, hTls'.trans hTlsCur⟩ Entails.rfl)))
    sep_perm

/-- Single-step helper for `str xzr, [sp]` consuming
    `[.pure (.allocaAddr 0 (probeOff - localBaseOff)) [], .pure (.const .w64 0#64) [], .store .w64 1 0]`
    while preserving `s'.sp`, `s'.regs.read limReg`, and `s'.pstate.z`. -/
private theorem step_str_probe
    {svcNoTpidr : Bool} {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {localBaseOff probeOff : Int} {pc : BitVec 64} {limReg : BitVec 5}
    {fs : FrameState Arm64Loc} {lm : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc}
    {retState : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {opsTail : List Op} {k : List Val → SepProp}
    {cont : BitVec 64 → SepProp}
    (hLimLt : limReg.toNat < 31)
    (hAb0 : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hSp0Al : fs.entrySp.toNat % 16 = 0)
    (hProbeMod : probeOff % 16 = 0)
    (hDec : ctx ⊢ arm64DecodedAt pc (.str .X64 .xzr (.Offset .sp 0#64)))
    (hCont : ∀ s' env' tr',
      s'.sp = s.sp →
      s'.regs.read limReg = s.regs.read limReg →
      s'.pstate.z = s.pstate.z →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc { fs with spOffset := probeOff }
          (LocMap.shift lm 2) savedMap retState env' tr' s' ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsTail env' k) ⊢
      WpAtEff onExit (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc { fs with spOffset := probeOff }
        lm savedMap retState env tr s ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit
        (.pure (.allocaAddr 0 (probeOff - localBaseOff)) [] ::
         .pure (.const .w64 0#64) [] ::
         .store .w64 1 0 :: opsTail) env k) ⊢
    WpAtEff onExit pc cont := by
  let insn : _root_.Arm64.Instr := .str .X64 .xzr (.Offset .sp 0#64)
  let eaVal : BitVec 64 := fs.ab 0 + intToBv64 (probeOff - localBaseOff)
  let env2 : List Val := .int .w64 0#64 :: .int .w64 eaVal :: env
  let newBs : List (BitVec 8) := Val.encodeLE .w64 (.int .w64 0#64)
  let s' := arm64ApplyRegs (MachineRegs.ofState s) s
  have hEaEq : eaVal = ({ fs with spOffset := probeOff } : FrameState Arm64Loc).currentSp := by
    simp only [eaVal, hAb0, FrameState.currentSp, intToBv64_sub]
    bv_omega
  have hSp' : s'.sp = s.sp := by rw [arm64ApplyRegs_sp]; rfl
  have hTls' : s'.tpidrEl0 = s.tpidrEl0 := rfl
  have hLim' : s'.regs.read limReg = s.regs.read limReg := by
    rw [arm64ApplyRegs_gpr _ s limReg hLimLt]
    exact readGpr_ofState_lt s limReg hLimLt
  have hZ' : s'.pstate.z = s.pstate.z := by rw [arm64ApplyRegs_pstate_z]; rfl
  have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
    intro l; rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_decoded hDec)) ?_
  erw [l1StepRel_unfold]
  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
      Arm64Loc.readLoc lm env s ∧
      s.sp = ({ fs with spOffset := probeOff } : FrameState Arm64Loc).currentSp ∧
      s.tpidrEl0 = cfg.tlsBase⌝ ∗
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
     arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
     arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes .erased tr ∗
     PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := probeOff } savedMap s ∗
     retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := probeOff } retState s ∗
     wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit
       (.pure (.allocaAddr 0 (probeOff - localBaseOff)) [] ::
        .pure (.const .w64 0#64) [] :: .store .w64 1 0 :: opsTail) env k)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hMatch, hSpCur, hTlsCur⟩ => ?_
  have hSpEa : s.sp = eaVal := hSpCur.trans hEaEq.symm
  have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
    have hMod : s.sp.toNat % 16 = 0 := by
      rw [hSpCur]
      simp only [FrameState.currentSp, intToBv64]
      have hOff : (BitVec.ofInt 64 probeOff).toNat % 16 = 0 := by
        rw [BitVec.toNat_ofInt]
        have hM : (probeOff % (2 ^ 64 : Int)) % 16 = 0 := by omega
        omega
      rw [BitVec.toNat_add]
      omega
    have hAnd : (s.sp &&& 0xf#64).toNat = 0 := by
      rw [BitVec.toNat_and]
      have : (0xf#64).toNat = 15 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod _ 4]
      simpa using hMod
    have hEq0 : s.sp &&& 0xf#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hAnd)
    simp [hEq0]
  have hSpAligned : checkMemSPAligned insn (MachineRegs.ofState s) = true := by
    simp [insn, checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure,
      AddrMode.baseReg, MachineRegs.spAligned, MachineRegs.ofState, hSpAl]
  have hEval : evalMemWrite? pc insn (MachineRegs.ofState s) =
      some (s.sp, newBs, pc + 4#64, MachineRegs.ofState s) := by
    have hBs : encodeMemSizedPure .X64 0#64 = newBs := by decide
    simp [insn, evalMemWrite?, evalAddrModePure, applyAddrWritebackPure,
      MachineRegs.readReg64, MachineRegs.ofState, hBs]
  have hEff : AtomSep.Effects.evalMemWriteEff? insn (MachineRegs.ofState s) =
      some [.memWrite s.sp 8] := by
    simp [insn, AtomSep.Effects.evalMemWriteEff?, evalAddrModePure,
      MachineRegs.readReg64, MachineRegs.ofState, MemWidth.bytes]
  have hEffCt : AsmCore.ctTrace? ([.memWrite s.sp 8] : List (AsmCore.Effect RegWidth)) =
      some [.memWrite s.sp 8] := rfl
  have hLenNew : newBs.length = 8 := by decide
  have hStep := arm64_step_mem_write_wp_opt false .erased (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (ea := s.sp) (insn := insn) (s := s) (rb' := MachineRegs.ofState s)
    (newBs := newBs) (tr := tr) hSpAligned hEval hEff hEffCt
  simp only [hLenNew] at hStep
  have hWpUnfold :
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit
        (.pure (.allocaAddr 0 (probeOff - localBaseOff)) [] ::
         .pure (.const .w64 0#64) [] ::
         .store .w64 1 0 :: opsTail) env k ⊢
      |==> (wpWritable arm64V4Arch.logic s.sp 8 ∗
            (ptsTo s.sp .full newBs -∗
              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsTail env2 k)) := by
    have hSpEa' : fs.ab 0 + BitVec.ofInt 64 (probeOff - localBaseOff) = s.sp := hSpEa.symm
    cases svcNoTpidr <;>
    · simp only [wpOps, wpOp, evalCorePureOp, envGet,
        List.getD_cons_zero, List.getD_cons_succ, Val.as64, arm64V4ArchOpt, arm64V4Arch,
        arm64EmitLeak, MemW.bytes, env2, eaVal, intToBv64]
      rw [hSpEa']
      exact Entails.trans (Entails.of_eq (emp_sepConj _)) Entails.rfl
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWpUnfold))))))) ?_
  refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes .erased tr ∗
      PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := probeOff } savedMap s ∗
      retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := probeOff } retState s) ∗
      |==> (wpWritable arm64V4Arch.logic s.sp 8 ∗
        (ptsTo s.sp .full newBs -∗
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsTail env2 k)))
    (by sep_perm) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  refine Entails.trans (bupd_mono ?_) (arm64L0MachineOpt false).wpAtEff_bupd
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
    (mid := (arm64StateOwnOpt false s' ∗
        (arm64L0MachineOpt false).leakRes .erased (tr ++ (.pc pc :: [.memWrite s.sp 8])) ∗
        ptsTo s.sp .full newBs) ∗
      (ptsTo s.sp .full newBs -∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsTail env2 k) ∗
      l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := probeOff } savedMap s ∗
      retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := probeOff } retState s) ?_ ?_
  · refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) _ hStep)
    simp only [L0Machine.ditCtx_erased, arm64V4Arch_logic_emp, arm64V4Arch_logic_sepConj, emp_sepConj]
    sep_perm
  · have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (LocMap.shift lm 2) env2 s' :=
      envMatches_ext
        (@LocMap.envMatches_shift _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          lm env [Val.int .w64 0#64, Val.int .w64 eaVal] s hMatch)
        fun l _ => hReadEq l
    have hPresEq : PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := probeOff } savedMap s' =
        PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := probeOff } savedMap s :=
      preservedMap_interp_ext fun l _ => hReadEq l
    have hRetEq : retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := probeOff } retState s' =
        retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := probeOff } retState s :=
      retAddrRes_ext fun _ _ => hReadEq .x30
    refine Entails.trans ?_ (hCont s' env2 (tr ++ (.pc pc :: [.memWrite s.sp 8])) hSp' hLim' hZ')
    erw [l1StepRel_unfold]
    rw [hPresEq, hRetEq]
    refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      (arm64StateOwnOpt false s' ∗
        (arm64L0MachineOpt false).leakRes .erased (tr ++ (.pc pc :: [.memWrite s.sp 8])) ∗
        PreservedMap.interp (arm64L0MachineOpt false) { fs with spOffset := probeOff } savedMap s ∗
        retAddrRes (arm64L0MachineOpt false) cc { fs with spOffset := probeOff } retState s) ∗
      ((ptsTo s.sp .full newBs -∗
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsTail env2 k) ∗
        ptsTo s.sp .full newBs))
      (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono ?_ (AtomSep.sepImp_elim Entails.rfl))
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpCur, hTls'.trans hTlsCur⟩ Entails.rfl)
    sep_perm

/-- Single-step helper for `b.ne #-12`. -/
private theorem step_bne_loop
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {cfg : Arm64CallCfg} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {limReg : BitVec 5}
    {fs : FrameState Arm64Loc} {lm : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc}
    {retState : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {R : SepProp} {cont : BitVec 64 → SepProp}
    (hLimLt : limReg.toNat < 31)
    (hDec : ctx ⊢ arm64DecodedAt (pc + 16#64) (.bCond .NE (-12#64)))
    (hCont : ∀ s' tr',
      s'.sp = s.sp →
      s'.regs.read limReg = s.regs.read limReg →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc fs lm savedMap retState env tr' s' ∗ R) ⊢
      WpAtEff onExit (if !s.pstate.z then pc + 4#64 else pc + 20#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc fs lm savedMap retState env tr s ∗ R) ⊢
    WpAtEff onExit (pc + 16#64) cont := by
  let insn : _root_.Arm64.Instr := .bCond .NE (-12#64)
  let taken : Bool := !s.pstate.z
  let nextPc : BitVec 64 := if taken then pc + 4#64 else pc + 20#64
  have hAddLoop : (pc + 16#64) + (-12#64) = pc + 4#64 := by bv_omega
  have hAddFall : (pc + 16#64) + 4#64 = pc + 20#64 := by bv_omega
  have hEval : evalPureInstr? (pc + 16#64) insn (MachineRegs.ofState s) =
      some (nextPc, MachineRegs.ofState s) := by
    simp only [insn, nextPc, taken, evalPureInstr?, AsmCore.ConditionHolds, MachineRegs.ofState,
      hAddLoop, hAddFall]
  have hTaken : AtomSep.Effects.condBrTaken? insn (MachineRegs.ofState s) = some taken := by
    simp [insn, taken, AtomSep.Effects.condBrTaken?, AsmCore.ConditionHolds, MachineRegs.ofState]
  have hStep := arm64_step_condBr_wp_opt false .erased (onExit := onExit) (pc := pc + 16#64)
    (nextPc := nextPc) (insn := insn) (s := s) (rb' := MachineRegs.ofState s) (taken := taken)
    (tr := tr) hEval hTaken
  let s' := arm64ApplyRegs (MachineRegs.ofState s) s
  have hSp' : s'.sp = s.sp := by rw [arm64ApplyRegs_sp]; rfl
  have hTls' : s'.tpidrEl0 = s.tpidrEl0 := rfl
  have hLim' : s'.regs.read limReg = s.regs.read limReg := by
    rw [arm64ApplyRegs_gpr _ s limReg hLimLt]
    exact readGpr_ofState_lt s limReg hLimLt
  have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
    intro l; rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_decoded hDec)) ?_
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := nextPc)
    (mid := (arm64StateOwnOpt false s' ∗
        (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc (pc + 16#64), .branch taken])) ∗
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s ∧
         s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
       PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s ∗
       retAddrRes (arm64L0MachineOpt false) cc fs retState s ∗ R)) ?_ ?_
  · erw [l1StepRel_unfold]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) _ hStep)
    simp only [L0Machine.ditCtx_erased, arm64V4Arch_logic_emp, arm64V4Arch_logic_sepConj, emp_sepConj]
    sep_perm
  · refine Entails.trans (Q := ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
        Arm64Loc.readLoc lm env s ∧ s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (arm64StateOwnOpt false s' ∗
       (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc (pc + 16#64), .branch taken]) ∗
       l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s ∗
       retAddrRes (arm64L0MachineOpt false) cc fs retState s ∗ R)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hMatch, hSpCur, hTlsCur⟩ => ?_
    have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s' :=
      envMatches_ext hMatch fun l _ => hReadEq l
    have hPresEq : PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s' =
        PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s :=
      preservedMap_interp_ext fun l _ => hReadEq l
    have hRetEq : retAddrRes (arm64L0MachineOpt false) cc fs retState s' =
        retAddrRes (arm64L0MachineOpt false) cc fs retState s :=
      retAddrRes_ext fun _ _ => hReadEq .x30
    refine Entails.trans ?_ (hCont s' (tr ++ [.pc (pc + 16#64), .branch taken]) hSp' hLim')
    erw [l1StepRel_unfold]
    rw [hPresEq, hRetEq]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpCur, hTls'.trans hTlsCur⟩ Entails.rfl)))
    sep_perm

/-- Inductive loop soundness for `r + 1` remaining stack-probe iterations starting at `pc + 4#64`. -/
private theorem stackProbeLoop_iter_sound
    {svcNoTpidr : Bool} {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {localBaseOff : Int} {pc : BitVec 64} {limReg : BitVec 5} {stepPages : BitVec 12}
    {strBeforeCmp : Bool}
    {fs : FrameState Arm64Loc} {savedMap : PreservedMap Arm64Loc} {retState : SavedLocState}
    {opsRest : List Op} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hLimLt : limReg.toNat < 31)
    (hStepPos : 0 < stepPages.toNat)
    (hAb0 : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hSp0Al : fs.entrySp.toNat % 16 = 0)
    (hNotSavedSp : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .sp = false)
    (hNoSavedFlags :
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .flagN = false ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .flagZ = false ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .flagC = false ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap .flagV = false)
    (hDecSub : ctx ⊢ arm64DecodedAt (pc + 4#64) (.addSubImm .W64 .SUB .sp .sp stepPages true))
    (hDecCmp : ctx ⊢ arm64DecodedAt (if strBeforeCmp then pc + 12#64 else pc + 8#64)
      (.addSubExt .W64 .SUBS .xzr .sp (.gpr limReg) .UXTX 0))
    (hDecStr : ctx ⊢ arm64DecodedAt (if strBeforeCmp then pc + 8#64 else pc + 12#64)
      (.str .X64 .xzr (.Offset .sp 0#64)))
    (hDecBne : ctx ⊢ arm64DecodedAt (pc + 16#64) (.bCond .NE (-12#64))) :
    ∀ (r : Nat) (curSpOff : Int) (lm : LocMap Arm64Loc) (opsCur : List Op)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      curSpOff % 16 = 0 →
      (r + 1) * (stepPages.toNat * 4096) < 2 ^ 64 →
      s.regs.read limReg = s.sp - BitVec.ofNat 64 ((r + 1) * (stepPages.toNat * 4096)) →
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .sp = none →
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagN = none →
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagZ = none →
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagC = none →
      @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagV = none →
      stripStackProbeOps localBaseOff (Int.ofNat (stepPages.toNat * 4096)) curSpOff (r + 1) opsCur =
        some opsRest →
      (∀ s' env' tr',
        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          L1StepRel (arm64L0MachineOpt false) .erased cfg cc
            { fs with spOffset := curSpOff - Int.ofNat ((r + 1) * (stepPages.toNat * 4096)) }
            (LocMap.shift lm (2 * (r + 1))) savedMap retState env' tr' s' ∗
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsRest env' k) ⊢
        WpAtEff onExit (pc + 20#64) cont) →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc
          { fs with spOffset := curSpOff } lm savedMap retState env tr s ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsCur env k) ⊢
      WpAtEff onExit (pc + 4#64) cont := by
  intro r
  induction r with
  | zero =>
      intro curSpOff lm opsCur env tr s hCurMod hBound hLimVal hNoSp hNoN hNoZ hNoC hNoV hStrip hCont
      let stepN : Nat := stepPages.toNat * 4096
      have hProbeMod : (curSpOff - Int.ofNat stepN) % 16 = 0 := by
        have hMul : Int.ofNat stepN = Int.ofNat stepPages.toNat * 4096 := by simp [stepN]
        omega
      have hOpsShape : ∃ opsNext,
          opsCur = .pure (.allocaAddr 0 (curSpOff - Int.ofNat stepN - localBaseOff)) [] ::
                   .pure (.const .w64 0#64) [] :: .store .w64 1 0 :: opsNext ∧
          opsNext = opsRest := by
        cases opsCur with
        | nil => simp [stripStackProbeOps] at hStrip
        | cons o0 r0 =>
            cases o0 with
            | pure p0 a0 =>
                cases p0 with
                | allocaAddr sl off0 =>
                    cases sl with
                    | zero =>
                        cases a0 with
                        | nil =>
                            cases r0 with
                            | nil => simp [stripStackProbeOps] at hStrip
                            | cons o1 r1 =>
                                cases o1 with
                                | pure p1 a1 =>
                                    cases p1 with
                                    | const w1 c1 =>
                                        cases w1 with
                                        | w64 =>
                                            by_cases hc : c1 = 0#64
                                            · subst hc
                                              cases a1 with
                                              | nil =>
                                                  cases r1 with
                                                  | nil => simp [stripStackProbeOps] at hStrip
                                                  | cons o2 rest =>
                                                      cases o2 with
                                                      | store mw a2 v2 =>
                                                          cases mw with
                                                          | w64 =>
                                                              by_cases ha : a2 = 1 ∧ v2 = 0
                                                              · rcases ha with ⟨rfl, rfl⟩
                                                                simp only [stripStackProbeOps] at hStrip
                                                                split at hStrip
                                                                · rename_i hOff
                                                                  simp only [decide_eq_true_eq] at hOff
                                                                  simp only [Option.some.injEq] at hStrip
                                                                  exact ⟨rest, by rw [hOff], hStrip⟩
                                                                · cases hStrip
                                                              · unfold stripStackProbeOps at hStrip
                                                                split at hStrip <;> simp_all
                                                          | _ => simp [stripStackProbeOps] at hStrip
                                                      | _ => simp [stripStackProbeOps] at hStrip
                                              | cons _ _ => simp [stripStackProbeOps] at hStrip
                                            · unfold stripStackProbeOps at hStrip
                                              split at hStrip <;> simp_all
                                        | _ => simp [stripStackProbeOps] at hStrip
                                    | _ => simp [stripStackProbeOps] at hStrip
                                | _ => simp [stripStackProbeOps] at hStrip
                        | cons _ _ => simp [stripStackProbeOps] at hStrip
                    | succ _ => simp [stripStackProbeOps] at hStrip
                | _ => simp [stripStackProbeOps] at hStrip
            | _ => simp [stripStackProbeOps] at hStrip
      rcases hOpsShape with ⟨opsNext, rfl, rfl⟩
      have hPc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by bv_omega
      have hPc12 : (pc + 8#64) + 4#64 = pc + 12#64 := by bv_omega
      have hPc16 : (pc + 12#64) + 4#64 = pc + 16#64 := by bv_omega
      refine step_sub_sp hLimLt hDecSub hNoSp hNotSavedSp fun s1 tr1 hSp1 hLim1 => ?_
      rw [hPc8]
      have hDiff0 : s1.sp - s1.regs.read limReg = 0#64 := by
        rw [hSp1, hLim1, hLimVal]
        have : 1 * stepN = stepN := Nat.one_mul stepN
        rw [this]; bv_omega
      have hNoFlags :
          @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagN = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagZ = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagC = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagV = none :=
        ⟨hNoN, hNoZ, hNoC, hNoV⟩
      have hNoFlags2 :
          @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 2) .flagN = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 2) .flagZ = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 2) .flagC = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 2) .flagV = none :=
        ⟨locMap_lookup_shift_none hNoN, locMap_lookup_shift_none hNoZ,
         locMap_lookup_shift_none hNoC, locMap_lookup_shift_none hNoV⟩
      cases strBeforeCmp with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hDecCmp hDecStr
          refine step_cmp_sp_lim hLimLt hDecCmp hNoFlags hNoSavedFlags fun s2 tr2 hSp2 hLim2 hZ2 => ?_
          rw [hPc12]
          refine step_str_probe hLimLt hAb0 hSp0Al hProbeMod hDecStr fun s3 env3 tr3 hSp3 hLim3 hZ3 => ?_
          rw [hPc16]
          refine step_bne_loop hLimLt hDecBne fun s4 tr4 _ _ => ?_
          have hZTrue : s3.pstate.z = true := by
            rw [hZ3, hZ2, hDiff0]; decide
          simp only [hZTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hFinalSp : curSpOff - Int.ofNat (1 * stepN) = curSpOff - Int.ofNat stepN := by
            simp [Nat.one_mul]
          simpa [stepN, Nat.one_mul, Nat.mul_one] using hCont s4 env3 tr4
      | true =>
          simp only [↓reduceIte] at hDecCmp hDecStr
          refine step_str_probe hLimLt hAb0 hSp0Al hProbeMod hDecStr fun s2 env2 tr2 hSp2 hLim2 _ => ?_
          rw [hPc12]
          refine step_cmp_sp_lim hLimLt hDecCmp hNoFlags2 hNoSavedFlags fun s3 tr3 hSp3 hLim3 hZ3 => ?_
          rw [hPc16]
          refine step_bne_loop hLimLt hDecBne fun s4 tr4 _ _ => ?_
          have hZTrue : s3.pstate.z = true := by
            rw [hZ3, hSp2, hLim2, hDiff0]; decide
          simp only [hZTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simpa [stepN, Nat.one_mul, Nat.mul_one] using hCont s4 env2 tr4
  | succ r' ih =>
      intro curSpOff lm opsCur env tr s hCurMod hBound hLimVal hNoSp hNoN hNoZ hNoC hNoV hStrip hCont
      let stepN : Nat := stepPages.toNat * 4096
      have hProbeMod : (curSpOff - Int.ofNat stepN) % 16 = 0 := by
        have hMul : Int.ofNat stepN = Int.ofNat stepPages.toNat * 4096 := by simp [stepN]
        omega
      have hOpsShape : ∃ opsNext,
          opsCur = .pure (.allocaAddr 0 (curSpOff - Int.ofNat stepN - localBaseOff)) [] ::
                   .pure (.const .w64 0#64) [] :: .store .w64 1 0 :: opsNext ∧
          stripStackProbeOps localBaseOff (Int.ofNat stepN) (curSpOff - Int.ofNat stepN) (r' + 1) opsNext =
            some opsRest := by
        cases opsCur with
        | nil => simp [stripStackProbeOps] at hStrip
        | cons o0 r0 =>
            cases o0 with
            | pure p0 a0 =>
                cases p0 with
                | allocaAddr sl off0 =>
                    cases sl with
                    | zero =>
                        cases a0 with
                        | nil =>
                            cases r0 with
                            | nil => simp [stripStackProbeOps] at hStrip
                            | cons o1 r1 =>
                                cases o1 with
                                | pure p1 a1 =>
                                    cases p1 with
                                    | const w1 c1 =>
                                        cases w1 with
                                        | w64 =>
                                            by_cases hc : c1 = 0#64
                                            · subst hc
                                              cases a1 with
                                              | nil =>
                                                  cases r1 with
                                                  | nil => simp [stripStackProbeOps] at hStrip
                                                  | cons o2 rest =>
                                                      cases o2 with
                                                      | store mw a2 v2 =>
                                                          cases mw with
                                                          | w64 =>
                                                              by_cases ha : a2 = 1 ∧ v2 = 0
                                                              · rcases ha with ⟨rfl, rfl⟩
                                                                simp only [stripStackProbeOps] at hStrip
                                                                split at hStrip
                                                                · rename_i hOff
                                                                  simp only [decide_eq_true_eq] at hOff
                                                                  exact ⟨rest, by rw [hOff], hStrip⟩
                                                                · cases hStrip
                                                              · unfold stripStackProbeOps at hStrip
                                                                split at hStrip <;> simp_all
                                                          | _ => simp [stripStackProbeOps] at hStrip
                                                      | _ => simp [stripStackProbeOps] at hStrip
                                              | cons _ _ => simp [stripStackProbeOps] at hStrip
                                            · unfold stripStackProbeOps at hStrip
                                              split at hStrip <;> simp_all
                                        | _ => simp [stripStackProbeOps] at hStrip
                                    | _ => simp [stripStackProbeOps] at hStrip
                                | _ => simp [stripStackProbeOps] at hStrip
                        | cons _ _ => simp [stripStackProbeOps] at hStrip
                    | succ _ => simp [stripStackProbeOps] at hStrip
                | _ => simp [stripStackProbeOps] at hStrip
            | _ => simp [stripStackProbeOps] at hStrip
      rcases hOpsShape with ⟨opsNext, rfl, hStripNext⟩
      have hPc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by bv_omega
      have hPc12 : (pc + 8#64) + 4#64 = pc + 12#64 := by bv_omega
      have hPc16 : (pc + 12#64) + 4#64 = pc + 16#64 := by bv_omega
      refine step_sub_sp hLimLt hDecSub hNoSp hNotSavedSp fun s1 tr1 hSp1 hLim1 => ?_
      rw [hPc8]
      have hRemPos : 0 < (r' + 1) * stepN := Nat.mul_pos (Nat.succ_pos r') (by omega)
      have hRemLt : (r' + 1) * stepN < 2 ^ 64 := by
        have hB : (r' + 1 + 1) * stepN < 2 ^ 64 := hBound
        have : (r' + 1) * stepN ≤ (r' + 1 + 1) * stepN := Nat.mul_le_mul_right stepN (by omega)
        omega
      have hLim1Eq : s1.regs.read limReg = s1.sp - BitVec.ofNat 64 ((r' + 1) * stepN) := by
        rw [hLim1, hSp1, hLimVal]
        have hMul : (r' + 1 + 1) * stepN = (r' + 1) * stepN + stepN := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hMul, BitVec.ofNat_add]; bv_omega
      have hDiffNe : (s1.sp - s1.regs.read limReg == 0#64) = false := by
        rw [hLim1Eq]
        have hSub : s1.sp - (s1.sp - BitVec.ofNat 64 ((r' + 1) * stepN)) =
            BitVec.ofNat 64 ((r' + 1) * stepN) := by bv_omega
        rw [hSub, beq_eq_false_iff_ne]
        intro hEq
        have hToNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at hToNat
        omega
      have hNoFlags :
          @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagN = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagZ = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagC = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagV = none :=
        ⟨hNoN, hNoZ, hNoC, hNoV⟩
      have hNoFlags2 :
          @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 2) .flagN = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 2) .flagZ = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 2) .flagC = none ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 2) .flagV = none :=
        ⟨locMap_lookup_shift_none hNoN, locMap_lookup_shift_none hNoZ,
         locMap_lookup_shift_none hNoC, locMap_lookup_shift_none hNoV⟩
      have hContNext : ∀ s' env' tr',
          (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            L1StepRel (arm64L0MachineOpt false) .erased cfg cc
              { fs with spOffset := (curSpOff - Int.ofNat stepN) - Int.ofNat ((r' + 1) * stepN) }
              (LocMap.shift (LocMap.shift lm 2) (2 * (r' + 1))) savedMap retState env' tr' s' ∗
            wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsRest env' k) ⊢
          WpAtEff onExit (pc + 20#64) cont := by
        intro s' env' tr'
        have hSpEq : (curSpOff - Int.ofNat stepN) - Int.ofNat ((r' + 1) * stepN) =
            curSpOff - Int.ofNat ((r' + 1 + 1) * stepN) := by
          have hMul : (r' + 1 + 1) * stepN = stepN + (r' + 1) * stepN := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hAdd : Int.ofNat ((r' + 1 + 1) * stepN) =
              Int.ofNat stepN + Int.ofNat ((r' + 1) * stepN) := by
            rw [hMul]; simp
          omega
        have hShEq : LocMap.shift (LocMap.shift lm 2) (2 * (r' + 1)) =
            LocMap.shift lm (2 * (r' + 1 + 1)) := by
          rw [locMap_shift_add]; congr 1; omega
        erw [hSpEq, hShEq]
        exact hCont s' env' tr'
      cases strBeforeCmp with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hDecCmp hDecStr
          refine step_cmp_sp_lim hLimLt hDecCmp hNoFlags hNoSavedFlags fun s2 tr2 hSp2 hLim2 hZ2 => ?_
          rw [hPc12]
          refine step_str_probe hLimLt hAb0 hSp0Al hProbeMod hDecStr fun s3 env3 tr3 hSp3 hLim3 hZ3 => ?_
          rw [hPc16]
          refine step_bne_loop hLimLt hDecBne fun s4 tr4 hSp4 hLim4 => ?_
          have hZFalse : s3.pstate.z = false := by rw [hZ3, hZ2, hDiffNe]
          simp only [hZFalse, Bool.not_false, ↓reduceIte]
          exact ih (curSpOff - Int.ofNat stepN) (LocMap.shift lm 2) opsNext env3 tr4 s4
            hProbeMod hRemLt (by rw [hLim4, hSp4, hLim3, hSp3, hLim2, hSp2, hLim1Eq])
            (locMap_lookup_shift_none hNoSp) hNoFlags2.1 hNoFlags2.2.1 hNoFlags2.2.2.1 hNoFlags2.2.2.2
            hStripNext hContNext
      | true =>
          simp only [↓reduceIte] at hDecCmp hDecStr
          refine step_str_probe hLimLt hAb0 hSp0Al hProbeMod hDecStr fun s2 env2 tr2 hSp2 hLim2 _ => ?_
          rw [hPc12]
          refine step_cmp_sp_lim hLimLt hDecCmp hNoFlags2 hNoSavedFlags fun s3 tr3 hSp3 hLim3 hZ3 => ?_
          rw [hPc16]
          refine step_bne_loop hLimLt hDecBne fun s4 tr4 hSp4 hLim4 => ?_
          have hZFalse : s3.pstate.z = false := by rw [hZ3, hSp2, hLim2, hDiffNe]
          simp only [hZFalse, Bool.not_false, ↓reduceIte]
          exact ih (curSpOff - Int.ofNat stepN) (LocMap.shift lm 2) opsNext env2 tr4 s4
            hProbeMod hRemLt (by rw [hLim4, hSp4, hLim3, hSp3, hLim2, hSp2, hLim1Eq])
            (locMap_lookup_shift_none hNoSp) hNoFlags2.1 hNoFlags2.2.1 hNoFlags2.2.2.1 hNoFlags2.2.2.2
            hStripNext hContNext

/-! ## Public Soundness Theorem -/

/-- End-to-end L0 → L1 soundness for `checkArm64StackProbeLoopWords`: executes the 5-instruction
    LLVM inline stack-probe loop (`pc .. pc + 20#64`) in lockstep with the `iters` 3-op zero-store
    sequences stripped from `remOps`. -/
public theorem checkArm64StackProbeLoopWords_sound
    {svcNoTpidr : Bool} {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {localBaseOff : Int} {pc : BitVec 64}
    {insn0 : _root_.Arm64.Instr} {w1 w2 w3 w4 : BitVec 32}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hChk : checkArm64StackProbeLoopWords cc localBaseOff insn0 w1 w2 w3 w4 st remOps =
      some (st', opsRest))
    (hAb0 : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hSp0Al : fs.entrySp.toNat % 16 = 0)
    (hDec0 : ctx ⊢ arm64DecodedAt pc insn0)
    (hDec1 : ∀ i1, _root_.Arm64.decode w1 = some i1 → ctx ⊢ arm64DecodedAt (pc + 4#64) i1)
    (hDec2 : ∀ i2, _root_.Arm64.decode w2 = some i2 → ctx ⊢ arm64DecodedAt (pc + 8#64) i2)
    (hDec3 : ∀ i3, _root_.Arm64.decode w3 = some i3 → ctx ⊢ arm64DecodedAt (pc + 12#64) i3)
    (hDec4 : ∀ i4, _root_.Arm64.decode w4 = some i4 → ctx ⊢ arm64DecodedAt (pc + 16#64) i4)
    (hCont : ∀ s' env' tr',
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsRest env' k) ⊢
      WpAtEff onExit (pc + 20#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit remOps env k) ⊢
    WpAtEff onExit pc cont := by
  cases insn0 with
  | addSubImm w0 op0 rd0 rn0 totalPages shift0 =>
      cases w0 <;> try (simp [checkArm64StackProbeLoopWords] at hChk)
      cases op0 <;> try (simp [] at hChk)
      cases rd0 with
      | gpr limReg =>
          cases rn0 <;> try (simp [] at hChk)
          cases shift0 <;> try (simp [] at hChk)
          rcases hChk with ⟨⟨hTotPos, hSpMod⟩, hLimLt,
            ⟨⟨⟨⟨⟨⟨hNotSavedLim, hNotSavedSp⟩, hNoSN⟩, hNoSZ⟩, hNoSC⟩, hNoSV⟩, hRetDisj⟩, hChk⟩
          have hNoSavedFlags :
              @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .flagN = false ∧
              @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .flagZ = false ∧
              @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .flagC = false ∧
              @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .flagV = false :=
            ⟨hNoSN, hNoSZ, hNoSC, hNoSV⟩
          cases hD1 : _root_.Arm64.decode w1 with
          | none => simp [hD1] at hChk
          | some i1 =>
              rw [hD1] at hChk
              cases i1 with
              | addSubImm w1' op1 rd1 rn1 stepPages shift1 =>
                  cases w1' <;> try (simp at hChk)
                  cases op1 <;> try (simp at hChk)
                  cases rd1 <;> try (simp at hChk)
                  cases rn1 <;> try (simp at hChk)
                  cases shift1 <;> try (simp at hChk)
                  rcases hChk with ⟨⟨hStepPos, hDiv⟩, ⟨hMid, hD4⟩, hChk⟩
                  cases hStrip' : stripStackProbeOps localBaseOff
                      (↑stepPages.toNat * 4096) st.spOffset
                      (totalPages.toNat / stepPages.toNat) remOps with
                  | none => simp [hStrip'] at hChk
                  | some opsRest' =>
                          simp only [hStrip', Option.some.injEq, Prod.mk.injEq] at hChk
                          rcases hChk with ⟨rfl, rfl⟩
                          have hStrip : stripStackProbeOps localBaseOff
                              (Int.ofNat (stepPages.toNat * 4096)) st.spOffset
                              (totalPages.toNat / stepPages.toNat) remOps = some opsRest' := by
                            simpa [Int.natCast_mul] using hStrip'
                          have hItersPos : 0 < totalPages.toNat / stepPages.toNat :=
                            Nat.div_pos (Nat.le_of_dvd hTotPos (Nat.dvd_of_mod_eq_zero hDiv)) hStepPos
                          have hMulTot : (totalPages.toNat / stepPages.toNat) * (stepPages.toNat * 4096) =
                              totalPages.toNat * 4096 := by
                            rw [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hDiv)]
                          have hBound : (totalPages.toNat / stepPages.toNat) * (stepPages.toNat * 4096) < 2 ^ 64 := by
                            rw [hMulTot]; have := totalPages.isLt; omega
                          let limLoc : Arm64Loc := .x ⟨limReg.toNat, hLimLt⟩
                          let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap limLoc
                          let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp
                          let lm3 := @LocMap.kill Arm64Loc arm64LocDecEq lm2 .flagN
                          let lm4 := @LocMap.kill Arm64Loc arm64LocDecEq lm3 .flagZ
                          let lm5 := @LocMap.kill Arm64Loc arm64LocDecEq lm4 .flagC
                          let lm0 := @LocMap.kill Arm64Loc arm64LocDecEq lm5 .flagV
                          have hKillAll :
                              L1StepRel (arm64L0MachineOpt false) .erased cfg cc
                                { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ⊢
                              L1StepRel (arm64L0MachineOpt false) .erased cfg cc
                                { fs with spOffset := st.spOffset } lm0 st.savedMap st.retState env tr s :=
                            Entails.trans (l1StepRel_kill (arm64L0MachineOpt false) .erased cfg cc _ _ _ _ _ _ _ limLoc) <|
                            Entails.trans (l1StepRel_kill (arm64L0MachineOpt false) .erased cfg cc _ _ _ _ _ _ _ .sp) <|
                            Entails.trans (l1StepRel_kill (arm64L0MachineOpt false) .erased cfg cc _ _ _ _ _ _ _ .flagN) <|
                            Entails.trans (l1StepRel_kill (arm64L0MachineOpt false) .erased cfg cc _ _ _ _ _ _ _ .flagZ) <|
                            Entails.trans (l1StepRel_kill (arm64L0MachineOpt false) .erased cfg cc _ _ _ _ _ _ _ .flagC) <|
                            l1StepRel_kill (arm64L0MachineOpt false) .erased cfg cc _ _ _ _ _ _ _ .flagV
                          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hKillAll)) ?_
                          have hNoLim0 : @LocMap.lookup Arm64Loc arm64LocDecEq lm0 limLoc = none :=
                            locMap_lookup_kill_none <| locMap_lookup_kill_none <|
                            locMap_lookup_kill_none <| locMap_lookup_kill_none <|
                            locMap_lookup_kill_none (locMap_lookup_kill_self _ _)
                          have hNoSp0 : @LocMap.lookup Arm64Loc arm64LocDecEq lm0 .sp = none :=
                            locMap_lookup_kill_none <| locMap_lookup_kill_none <|
                            locMap_lookup_kill_none <| locMap_lookup_kill_none
                            (locMap_lookup_kill_self _ _)
                          have hNoN0 : @LocMap.lookup Arm64Loc arm64LocDecEq lm0 .flagN = none :=
                            locMap_lookup_kill_none <| locMap_lookup_kill_none <|
                            locMap_lookup_kill_none (locMap_lookup_kill_self _ _)
                          have hNoZ0 : @LocMap.lookup Arm64Loc arm64LocDecEq lm0 .flagZ = none :=
                            locMap_lookup_kill_none <| locMap_lookup_kill_none
                            (locMap_lookup_kill_self _ _)
                          have hNoC0 : @LocMap.lookup Arm64Loc arm64LocDecEq lm0 .flagC = none :=
                            locMap_lookup_kill_none (locMap_lookup_kill_self _ _)
                          have hNoV0 : @LocMap.lookup Arm64Loc arm64LocDecEq lm0 .flagV = none :=
                            locMap_lookup_kill_self _ _
                          have hLmFinal :
                              LocMap.shift lm0 (2 * (totalPages.toNat / stepPages.toNat)) =
                              stackProbeNextLocMap st.locMap limLoc (totalPages.toNat / stepPages.toNat) := by
                            simp only [lm0, lm5, lm4, lm3, lm2, lm1, stackProbeNextLocMap,
                              locMap_shift_kill]
                          refine step_sub_lim hLimLt hDec0 hNoLim0 hNotSavedLim hRetDisj fun s1 tr1 hSp1 hLim1 => ?_
                          obtain ⟨r, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hItersPos)
                          have hr : totalPages.toNat / stepPages.toNat = r + 1 := hr0
                          have hContR : ∀ s' env' tr',
                              (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                L1StepRel (arm64L0MachineOpt false) .erased cfg cc
                                  { fs with spOffset := st.spOffset - Int.ofNat ((r + 1) * (stepPages.toNat * 4096)) }
                                  (LocMap.shift lm0 (2 * (r + 1))) st.savedMap st.retState env' tr' s' ∗
                                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit opsRest' env' k) ⊢
                              WpAtEff onExit (pc + 20#64) cont := by
                            intro s' env' tr'
                            have hSpEq : st.spOffset - Int.ofNat ((r + 1) * (stepPages.toNat * 4096)) =
                                st.spOffset - ↑totalPages.toNat * 4096 := by
                              rw [← hr, hMulTot]; simp
                            rw [hSpEq, ← hr]
                            erw [hLmFinal]
                            exact hCont s' env' tr'
                          have hD4' : _root_.Arm64.decode w4 = some (.bCond .NE (-12#64)) := hD4
                          rcases hMid with ⟨hD2, hD3⟩ | ⟨hD2, hD3⟩
                          · exact stackProbeLoop_iter_sound (strBeforeCmp := false)
                              hLimLt hStepPos hAb0 hSp0Al hNotSavedSp hNoSavedFlags
                              (hDec1 _ hD1) (hDec2 _ hD2) (hDec3 _ hD3) (hDec4 _ hD4')
                              r st.spOffset lm0 remOps env tr1 s1 hSpMod (hr ▸ hBound)
                              (by rw [← hr, hMulTot, hLim1, hSp1])
                              hNoSp0 hNoN0 hNoZ0 hNoC0 hNoV0 (hr ▸ hStrip) hContR
                          · exact stackProbeLoop_iter_sound (strBeforeCmp := true)
                              hLimLt hStepPos hAb0 hSp0Al hNotSavedSp hNoSavedFlags
                              (hDec1 _ hD1) (hDec3 _ hD3) (hDec2 _ hD2) (hDec4 _ hD4')
                              r st.spOffset lm0 remOps env tr1 s1 hSpMod (hr ▸ hBound)
                              (by rw [← hr, hMulTot, hLim1, hSp1])
                              hNoSp0 hNoN0 hNoZ0 hNoC0 hNoV0 (hr ▸ hStrip) hContR
              | _ => simp at hChk
      | _ => simp [] at hChk
  | _ => simp [checkArm64StackProbeLoopWords] at hChk

/-- Structural consequences of `checkArm64StackProbeLoopWords`: the remaining ops are a subset of
    `remOps`, and none of the four loop words decode to `SVC #0`. -/
public theorem checkArm64StackProbeLoopWords_props
    {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn0 : _root_.Arm64.Instr} {w1 w2 w3 w4 : BitVec 32}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    (hChk : checkArm64StackProbeLoopWords cc localBaseOff insn0 w1 w2 w3 w4 st remOps =
      some (st', opsRest)) :
    (∀ o ∈ opsRest, o ∈ remOps) ∧
    (_root_.Arm64.decode w1 ≠ some (.system false 0#16)) ∧
    (_root_.Arm64.decode w2 ≠ some (.system false 0#16)) ∧
    (_root_.Arm64.decode w3 ≠ some (.system false 0#16)) ∧
    (_root_.Arm64.decode w4 ≠ some (.system false 0#16)) := by
  unfold checkArm64StackProbeLoopWords at hChk
  split at hChk <;> try cases hChk
  split at hChk <;> try cases hChk
  split at hChk <;> try cases hChk
  dsimp only at hChk
  split at hChk <;> try cases hChk
  split at hChk <;> try cases hChk
  rename_i hD1
  split at hChk <;> try cases hChk
  split at hChk <;> try cases hChk
  rename_i hMidBne
  split at hChk
  · rename_i opsRest' hStrip
    simp only [Option.some.injEq, Prod.mk.injEq] at hChk
    rcases hChk with ⟨_, rfl⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hMidBne
    rcases hMidBne with ⟨hMid, hD4⟩
    refine ⟨stripStackProbeOps_sub _ _ _ _ _ _ hStrip, ?_, ?_, ?_, ?_⟩
    · rw [hD1]; intro h; cases h
    · rcases hMid with ⟨hD2, _⟩ | ⟨hD2, _⟩ <;> (rw [hD2]; intro h; cases h)
    · rcases hMid with ⟨_, hD3⟩ | ⟨_, hD3⟩ <;> (rw [hD3]; intro h; cases h)
    · rw [hD4]; intro h; cases h
  · cases hChk

end ProofLib.Arm64.V4
