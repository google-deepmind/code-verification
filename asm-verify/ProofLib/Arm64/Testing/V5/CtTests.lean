/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.Arm64CtBridge
public import ProofLib.Arm64.Testing.V4.Pilots.CtCert1
public import ProofLib.Arm64.Testing.V4.Pilots.CtCert2
public import ProofLib.Arm64.Effects.Process
public import ProofLib.Arm64.Effects.Tactics
public import ProofLib.Arm64.Sep.Tactics

import ProofLib.Arm64.IPM
import ProofLib.Arm64.Process.MtCompat
import ProofLib.Arm64.V5.Functionalize

/-!
# ProofLib V5 Trace-Threaded Constant-Time Regression & Soundness Suite (`ProofLib.Arm64.Testing.V5.CtTests`)

End-to-end positive and negative regression suite exercising `ProofLib.Core.V5.MidProg.TracedRules`
and `ProofLib.Arm64.V5.Arm64CtBridge` with zero Shallow V4 `Origins`/`MemState`
dependencies and **closed, zero-hypothesis** `Arm64FnLowerSoundTraced` inhabitants proved directly
from compiled AArch64 machine bytes (`codeAt` → `ReachesEff` → `CtFnSpecAt`):

1. **Closed Leaf Inhabitants**: `retAtom` (`RET`), `addAtom` (`ADD; RET`), and
   `fmovRoundTripAtom` (`FMOV D0, X0; FMOV X0, D0; RET` — positive test for reclassified bitwise
   `FMOV (general)` IDs `0x110..0x115, 0x127..0x128` emitting `.nonDit` instead of `.varTime`,
   plus all-8-ID classification checks).
2. **Closed 6-Instruction Crypto Atom (`fieldFromBytesCt`)**: compiled AArch64 machine words from
   `CtCert1.fieldFromBytesCt_l0`, proved directly into `Arm64FnLowerSoundTraced` (zero uninstantiated
   `hLower` hypothesis), exact `64`-byte `memCredits` + `ctUnboundedCtx` modes, `CtFnSpecAt`,
   and `Arm64CtWitness.ofV5Trace`.
3. **Closed Multi-Function 2-Call Composition (`Arm64ProgLinkedTraced`)**: 3-function compiled
   AArch64 binary (`twoCallWrapper` calling `fieldFromBytesCt` + `addAtom` on secret deserialized
   limbs) proved end-to-end with zero uninstantiated hypotheses via `prog_link_sound_traced` →
   `CtFnSpecAt`, plus a driver-parameterized whole-ELF composition harness
   (`twoCallWrapper_wholeElf_memExact`) lifting it to `ElfRunsTo (memAccessBytes = 128)` for any
   caller-supplied image loading `twoCallProg_bytes` at `entry`.
4. **Fuel-Free Loop Verification (`fieldSqrDitLoop`) & Tactic Regression Suite**:
   - 71-instruction, 3-block `FEAT_DIT` squaring loop (14 `UMULH` `.ditSafe` islands, 0B memory)
     via `wpTracedBlock_loop_gen` accumulating exact per-iteration IR trace delta strictly in
     public `n ≥ 1` (`fieldSqrDitLoop_ctFnSpecAt` is an IR-level lift parameterized by an
     uninstantiated `hLower : Arm64FnLowerSoundTraced`).
   - Regression tests exercising all five V5 traced tactics (`traced_pure`, `traced_pure_n`,
     `traced_nil`, `traced_br`, `traced_ret`).
5. **Closed Concrete-Image Whole-Process CT & Kernel-Checked Negative Impossibility Theorems (`→ False`)**:
   - `retTinyImg_closed_ct_and_memExact` (0-hypothesis concrete-image whole-process CT + 0B mem
     proof on `negTinyImg` invoking V5-verified `retAtom`)
   - `ditOwn_not_entails_false` (concrete exit-ELF soundness anchor)
   - `neg_leakyBranchDivFn_no_secret_indep_ctDelta` (arbitrary consistent `P`, secret branch + `UDIV`)
   - `neg_secretUdivFn_no_secret_indep_ctDelta` (arbitrary consistent `P`, branchless secret `UDIV`)
   - `neg_fdivF64_failClosed_traced` (arbitrary consistent `P`, `.rawVarTime` `fdivF64` fails closed)
   - `neg_retAtom_wrong_ctDelta_false` (anti-vacuity: empty `ctDelta = []` on compiled `RET` rejected)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep AtomSep.ABI.V2 AtomSep.Effects AtomSep.IPM
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open ProofLib.Arm64.Testing.V4.Pilots.Ct

namespace ProofLib.Arm64.Testing.V5.CtTests

public section

/-! ## 1. Concrete Machine Words, Decode Checks, & Shared Lowering Helpers -/

/-- Compiled AArch64 machine words for the closed lowering inhabitants in this suite. -/
@[expose] def wRet         : BitVec 32 := 0xd65f03c0#32 -- RET
@[expose] def wAddX0X0X1   : BitVec 32 := 0x8b010000#32 -- ADD X0, X0, X1
@[expose] def wFmovD0X0    : BitVec 32 := 0x9e670000#32 -- FMOV D0, X0
@[expose] def wFmovX0D0    : BitVec 32 := 0x9e660000#32 -- FMOV X0, D0
@[expose] def wStpX19X30   : BitVec 32 := 0xa9007853#32 -- STP X19, X30, [X2]
@[expose] def wStrX0X2_16  : BitVec 32 := 0xf9000840#32 -- STR X0, [X2, #16]
@[expose] def wMovX19X2    : BitVec 32 := 0xaa0203f3#32 -- MOV X19, X2 (ORR X19, XZR, X2)
@[expose] def wBl24        : BitVec 32 := 0x94000006#32 -- BL +24
@[expose] def wLdrX2X19_16 : BitVec 32 := 0xf9400a62#32 -- LDR X2, [X19, #16]
@[expose] def wLdpX0X1X2   : BitVec 32 := 0xa9400440#32 -- LDP X0, X1, [X2]
/-- `BL +36` machine word (`0x94000009`). -/
@[expose] def wBl36        : BitVec 32 := 0x94000009#32
/-- `LDP X19, X30, [X19]` machine word (`0xa9407a73`). -/
@[expose] def wLdpX19X30   : BitVec 32 := 0xa9407a73#32
/-- `MSR DIT, #1` machine word (`0xd503415f`). -/
@[expose] def wMsrDit1     : BitVec 32 := 0xd503415f#32
/-- `MOVZ X8, #93` (`SYS_exit`) machine word (`0xd2800ba8`). -/
@[expose] def wMovzX8_93   : BitVec 32 := 0xd2800ba8#32
/-- `SVC #0` machine word (`0xd4000001`). -/
@[expose] def wSvc0        : BitVec 32 := 0xd4000001#32
/-- `BL +12` machine word (`0x94000003`). -/
@[expose] def wBl12        : BitVec 32 := 0x94000003#32

private theorem align4_add {pc : BitVec 64} (h : pc.toNat % 4 = 0) (k : Nat) :
    (pc + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h4 : 4 ∣ 2 ^ 64 := by decide
  have hMod : (pc.toNat + (4 * k) % 2 ^ 64) % 2 ^ 64 % 4 = (pc.toNat + (4 * k) % 2 ^ 64) % 4 :=
    Nat.mod_mod_of_dvd _ h4
  rw [hMod]
  have hk : ((4 * k) % 2 ^ 64) % 4 = 0 := by
    rw [Nat.mod_mod_of_dvd _ h4]
    omega
  omega

private theorem codeAt_word_of_slice {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hslice : (bs.drop off).take 4 = leBytes32 w) :
    codeAt base bs ⊢ codeAt (base + BitVec.ofNat 64 off) (leBytes32 w) := by
  have hSplit1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have hSplit2 : bs.drop off = (bs.drop off).take 4 ++ (bs.drop off).drop 4 :=
    (List.take_append_drop 4 (bs.drop off)).symm
  have hLen1 : (bs.take off).length = off := by simp; omega
  have hLen2 : (bs.drop off).length = bs.length - off := by simp
  have hB1 : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by omega
  have hB2 : ((bs.drop off).take 4).length + ((bs.drop off).drop 4).length ≤ 2 ^ 64 := by
    simp [List.length_take, List.length_drop]; omega
  have h1 : codeAt base bs =
      (codeAt base (bs.take off) ∗ codeAt (base + BitVec.ofNat 64 off) (bs.drop off)) :=
    calc
      codeAt base bs = codeAt base (bs.take off ++ bs.drop off) := by rw [← hSplit1]
      _ = (codeAt base (bs.take off) ∗ codeAt (base + BitVec.ofNat 64 (bs.take off).length) (bs.drop off)) :=
        codeAt_append hB1
      _ = (codeAt base (bs.take off) ∗ codeAt (base + BitVec.ofNat 64 off) (bs.drop off)) := by rw [hLen1]
  have h2 : codeAt (base + BitVec.ofNat 64 off) (bs.drop off) =
      (codeAt (base + BitVec.ofNat 64 off) (leBytes32 w) ∗
        codeAt ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 4) ((bs.drop off).drop 4)) :=
    calc
      codeAt (base + BitVec.ofNat 64 off) (bs.drop off)
          = codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take 4 ++ (bs.drop off).drop 4) := by rw [← hSplit2]
      _ = (codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take 4) ∗
            codeAt ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 ((bs.drop off).take 4).length)
              ((bs.drop off).drop 4)) := codeAt_append hB2
      _ = (codeAt (base + BitVec.ofNat 64 off) (leBytes32 w) ∗
            codeAt ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 4) ((bs.drop off).drop 4)) := by
        rw [hslice]; simp [leBytes32]
  rw [h1]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  rw [h2]
  exact sepConj_elim_left _ _

/-- Bitwise `FMOV D0, X0` (`0x9e670000`) single-step CT rule emitting `[.pc pc, .nonDit [rb.x0]]`. -/
private theorem step_fmovD0X0_ct
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {ct0 : List _root_.Arm64.Effect}
    (halign : pc.toNat % 4 = 0) :
    let rb' := rb.writeVReg64 0#5 rb.x0
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 wFmovD0X0) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit [rb.x0]]) ∗ ditOwn dq true) ∗
        regsOwn rb') := by
  intro rb'
  refine ReachesEff.step_pure_instr_eff_inv halign
    (by decide : Arm64.decode wFmovD0X0 = some (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5))
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .nonDit [rb.x0]])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    ?_ (by intro h; cases h)
  intro s hrun hpc hrb hdit _hva hfpcr
  have hx0 : s.readReg64 .x0 = rb.x0 := by
    rw [← hrb]; rfl
  have heval : evalPureInstr? pc (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) rb =
      some (pc + 4#64, rb.writeVReg64 0#5 rb.x0) := rfl
  have hst := evalPureInstr?_sound (s := s) hpc hfpcr (hrb ▸ heval)
  have hdit_eq : (execInstPure (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) s).dit = s.dit := rfl
  rw [hdit_eq] at hst
  have hie : instEffects s (execInstPure (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) s)
      (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) = [.nonDit [rb.x0]] := by
    simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, hdit, hx0,
      fmovGprVecIsBitwise, Reg.fromZRBits]
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; simp [hrb, rb'],
    by rw [hie],
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- Bitwise `FMOV X0, D0` (`0x9e660000`) single-step CT rule emitting `[.pc pc, .nonDit [rb.readVReg64 0#5]]`. -/
private theorem step_fmovX0D0_ct
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {ct0 : List _root_.Arm64.Effect}
    (halign : pc.toNat % 4 = 0) :
    let lo64 := rb.readVReg64 0#5
    let rb' := { rb with x0 := lo64 }
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 wFmovX0D0) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit [lo64]]) ∗ ditOwn dq true) ∗
        regsOwn rb') := by
  intro lo64 rb'
  refine ReachesEff.step_pure_instr_eff_inv halign
    (by decide : Arm64.decode wFmovX0D0 = some (.fmovGprVec true 1#2 0#2 6#3 0#5 0#5))
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .nonDit [rb.readVReg64 0#5]])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    ?_ (by intro h; cases h)
  intro s hrun hpc hrb hdit _hva hfpcr
  have hv0 : s.readVReg64 0#5 = rb.readVReg64 0#5 := by
    have h128 := MachineRegs.readVReg128_ofState s 0#5
    rw [hrb] at h128
    simp [CpuState.readVReg64, MachineRegs.readVReg64, h128]
  have heval : evalPureInstr? pc (.fmovGprVec true 1#2 0#2 6#3 0#5 0#5) rb =
      some (pc + 4#64, { rb with x0 := rb.readVReg64 0#5 }) := rfl
  have hst := evalPureInstr?_sound (s := s) hpc hfpcr (hrb ▸ heval)
  have hdit_eq : (execInstPure (.fmovGprVec true 1#2 0#2 6#3 0#5 0#5) s).dit = s.dit := rfl
  rw [hdit_eq] at hst
  have hie : instEffects s (execInstPure (.fmovGprVec true 1#2 0#2 6#3 0#5 0#5) s)
      (.fmovGprVec true 1#2 0#2 6#3 0#5 0#5) = [.nonDit [rb.readVReg64 0#5]] := by
    simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, hdit, hv0,
      fmovGprVecIsBitwise]
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; simp [hrb, rb', lo64],
    by rw [hie],
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-! ## 2. Closed Zero-Hypothesis Leaf Inhabitants (`retAtom`, `addAtom`, `fmovRoundTripAtom`) -/

/-! ### 2.1 `retAtom` (`RET` = `0xd65f03c0#32`) -/

/-- 1-block IR for `retAtom`: returns immediately with 0 args and 0 results. -/
@[expose] def retAtom_fn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{ params := [], ops := [], term := .ret [] }]

/-- Hardware trace compiler for `retAtom` at `entry`. -/
@[expose] def retAtom_hwTrace (entry : BitVec 64) : List _root_.Arm64.Effect → List _root_.Arm64.Effect :=
  fun _ => [.pc entry]

/-- Persistent code + effects context for `retAtom` at `entry`. -/
abbrev retAtom_ctx (entry : BitVec 64) : SepProp :=
  codeAt entry (leBytes32 wRet) ∗ effectsIgnored

/-- **CLOSED ZERO-HYPOTHESIS INHABITANT**: `Arm64FnLowerSoundTraced` for compiled `RET` (`0xd65f03c0`)
    at any 4-byte-aligned `entry`. -/
theorem retAtom_lowerSoundTraced
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec) :
    Arm64FnLowerSoundTraced onExit (retAtom_ctx entry) envCtx cfg callRec callInd
      entry (CallSig.c 0 0 0 .sysv) (fun _ => True) (retAtom_hwTrace entry) retAtom_fn := by
  intro rb cap ct0 P post tailPost _hsp _hcap hWp
  have hBody : (retAtom_ctx entry ∗ ditOwn .discarded true ∗ P) ⊢ |==> post [] [.pc 0#64] := by
    have h1 := hWp (fun _ => 0#64) trivial
    simp only [retAtom_fn, midAllocaRes_arm64_eq, allocaRes, allocaResAux] at h1
    have h2 := Entails.trans h1 (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 _ [])
    dsimp only [wpTracedBlockStep, effStep, retAtom_fn, arm64TracedArch, arm64V4Arch,
      arm64LeakToEffects?, wpTracedOps, wpTracedTerm, List.getElem?_cons_zero, List.nil_append,
      envGetList, List.map, AtomSep.IPM.instIpmLogicAtomSep] at h2
    refine Entails.trans (Entails.trans (by sep_perm) h2) ?_
    refine Entails.trans (sepConj_elim_right _ _) (AtomSep.bupd_mono ?_)
    exact Entails.of_eq (emp_sepConj _)
  have hStep := step_ret_ct (onExit := onExit) (pc := entry) (word := wRet) (rn := .x30)
    (rb := rb) (dq := .discarded) (ct0 := ct0) halign (by decide)
  have hCtxDup : retAtom_ctx entry ⊢ (retAtom_ctx entry ∗ retAtom_ctx entry) :=
    Entails.of_eq (pers_dup _)
  have hDitDup : ditOwn .discarded true ⊢ (ditOwn .discarded true ∗ ditOwn .discarded true) :=
    Entails.of_eq (pers_dup _)
  have hPreBupd :
      (retAtom_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ P) ⊢
      |==> ((codeAt entry (leBytes32 wRet) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗ regsOwn rb) ∗
        (StackBelow rb.sp cap ∗ post [] [.pc 0#64])) := by
    have h1 :
        (retAtom_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ P) ⊢
        ((retAtom_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗
          (retAtom_ctx entry ∗ ditOwn .discarded true ∗ P)) := by
      refine Entails.trans
        (sepConj_mono hCtxDup (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono hDitDup Entails.rfl))))) ?_
      sep_perm
    refine Entails.trans h1 (Entails.trans (sepConj_mono_right _ hBody) ?_)
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    dsimp only [retAtom_ctx]
    sep_perm
  refine ReachesEff.bupd_left hPreBupd ?_
  have hFramed := ReachesEff.frame (StackBelow rb.sp cap ∗ post [] [.pc 0#64]) hStep
  refine ReachesEff.conseq Entails.rfl hFramed fun pc' => ?_
  dsimp only [MachineRegs.readReg64, MachineRegs.readGpr]
  rw [sepConj_assoc]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine pure_sepConj_intro_left (by constructor <;> rfl) ?_
  have hPost :
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc entry]) ∗ ditOwn .discarded true) ∗ regsOwn rb ∗
        StackBelow rb.sp cap ∗ post [] [.pc 0#64]) ⊢
      (regsOwn rb ∗ StackBelow rb.sp cap ∗
        ∃ₛ delta : List _root_.Arm64.Effect,
          ctTraceOwn (ct0 ++ retAtom_hwTrace entry delta) ∗ ditOwn .discarded true ∗
          (post [] delta ∨ₛ tailPost [] delta)) := by
    refine Entails.trans (by sep_perm :
        _ ⊢ effectsIgnored ∗ (regsOwn rb ∗ StackBelow rb.sp cap ∗
          (ctTraceOwn (ct0 ++ retAtom_hwTrace entry [.pc 0#64]) ∗ ditOwn .discarded true ∗ post [] [.pc 0#64]))) ?_
    refine Entails.trans (sepConj_elim_right effectsIgnored _) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ [.pc 0#64])
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _))
  exact Entails.trans (by sep_perm) hPost

/-- Closed `FnSpecEffAt` for `retAtom` (`ctDelta = [.pc entry]`, zero uninstantiated hypotheses). -/
theorem retAtom_fnSpecEffAt
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0)
    (ct0 : List _root_.Arm64.Effect) :
    retAtom_ctx entry ⊢
      FnSpecEffAt onExit entry
        (CallSpec.withCt { sig := CallSig.c 0 0 0 .sysv, pre := fun _ => emp, post := fun _ _ => emp }
          ct0 [.pc entry]) := by
  let emptyEnv : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False,
      callsInd := fun _ _ _ => False, callConvs := { lookup := fun _ => none } }
  let emptyCall := extTracedCallHandler arm64TracedArch TracedCallEnv.empty
  have hMono := extTracedCallHandler_mono arm64TracedArch TracedCallEnv.empty
  refine fnSpecEffAt_of_wpTracedFn (entry := entry)
    (envCtx := emptyEnv) (cfg := { tlsBase := 0#64 })
    (callRec := emptyCall) (callInd := TracedCallIndEnv.empty)
    (abPred := fun _ => True) (hwTrace := retAtom_hwTrace entry) (fn := retAtom_fn)
    (irDelta := [.pc 0#64]) (retAtom_lowerSoundTraced halign hMono) fun args ab _ _ => ?_
  simp only [retAtom_fn, midAllocaRes_arm64_eq, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm :
      (retAtom_ctx entry ∗ ditOwn .discarded true ∗ emp ∗ emp) ⊢
      (retAtom_ctx entry ∗ ditOwn .discarded true)) ?_
  refine arm64WpTracedBlock_enter_dit hMono rfl ?_
  refine wpTracedOps_nil (T := arm64TracedArch) (arm64WpTracedTerm_ret ?_)
  refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (affine_elim _) ?_)
  refine AtomSep.bupd_intro _ |> Entails.trans ?_
  rw [emp_sepConj]; exact pure_sepConj_intro_left rfl Entails.rfl

/-- Closed `CtFnSpecAt` for `retAtom` (`ctDelta = [.pc entry]`, zero uninstantiated hypotheses). -/
theorem retAtom_ctFnSpecAt
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0) :
    retAtom_ctx entry ⊢
      CtFnSpecAt onExit entry
        (fun (_pub : Unit) (_sec : Unit) ct0 ctDelta =>
          CallSpec.withCt { sig := CallSig.c 0 0 0 .sysv, pre := fun _ => emp, post := fun _ _ => emp } ct0 ctDelta) := by
  apply ctFnSpecAt_intro
  intro _
  exact ⟨[.pc entry], fun _ ct0 => retAtom_fnSpecEffAt halign ct0⟩

/-! ### 2.2 `addAtom` (`ADD X0, X0, X1; RET`) -/

/-- 2-instruction compiled bytes for `addAtom` (`ADD X0, X0, X1; RET`). -/
@[expose] def addAtom_bytes : List (BitVec 8) :=
  leBytes32 wAddX0X0X1 ++ leBytes32 wRet

/-- 1-block IR for `addAtom`: computes `x0 + x1` and returns it in `x0`. -/
@[expose] def addAtom_fn : V4Fn where
  cc := 1
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64, .int .w64]
    ops := [.pure (.bin .add .w64) [1, 0]]
    term := .ret [0]
  }]

/-- Hardware trace compiler for `addAtom` at `entry`. -/
@[expose] def addAtom_hwTrace (entry : BitVec 64) : List _root_.Arm64.Effect → List _root_.Arm64.Effect :=
  fun _ => [.pc entry, .pc (entry + 4#64)]

/-- Persistent code + effects context for `addAtom` at `entry`. -/
abbrev addAtom_ctx (entry : BitVec 64) : SepProp :=
  codeAt entry addAtom_bytes ∗ effectsIgnored

/-- **CLOSED ZERO-HYPOTHESIS INHABITANT**: `Arm64FnLowerSoundTraced` for compiled
    `ADD X0, X0, X1; RET` at any 4-byte-aligned `entry`. -/
theorem addAtom_lowerSoundTraced
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec) :
    Arm64FnLowerSoundTraced onExit (addAtom_ctx entry) envCtx cfg callRec callInd
      entry (CallSig.c 2 1 0 .sysv) (fun _ => True) (addAtom_hwTrace entry) addAtom_fn := by
  intro rb cap ct0 P post tailPost _hsp _hcap hWp
  have hBody : (addAtom_ctx entry ∗ ditOwn .discarded true ∗ P) ⊢
      |==> post [.int .w64 (rb.x0 + rb.x1)] [.pc 0#64] := by
    have h1 := hWp (fun _ => 0#64) trivial
    have hArgsEq : ((CallSig.c 2 1 0 .sysv).readArgs rb).map ctAbiValToV4Val =
        [Val.int .w64 rb.x0, Val.int .w64 rb.x1] := rfl
    rw [hArgsEq] at h1
    simp only [addAtom_fn, midAllocaRes_arm64_eq, allocaRes, allocaResAux] at h1
    have h2 := Entails.trans h1 (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 _ [])
    dsimp only [wpTracedBlockStep, effStep, addAtom_fn, arm64TracedArch, arm64V4Arch,
      arm64V5LeakToEffects?, wpTracedOps, wpTracedOp, wpTracedTerm, List.getElem?_cons_zero,
      List.nil_append, List.map, List.reverse_cons, List.reverse_nil,
      envGetList, envGet, argAt, evalCorePureOp, evalBinOp, BinOp.isDiv, Val.asInt,
      List.getD, Option.getD, AtomSep.IPM.instIpmLogicAtomSep] at h2
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceDIte] at h2
    refine Entails.trans (Entails.trans (by sep_perm) h2) ?_
    refine Entails.trans (sepConj_elim_right _ _) (AtomSep.bupd_mono ?_)
    exact Entails.of_eq (emp_sepConj _)
  let rb1 : MachineRegs := { rb with x0 := rb.x0 + rb.x1 }
  have hAddEval : evalPureInstr? entry (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) rb =
      some (entry + 4#64, rb1) := by
    eff_eval
    rfl
  have hStep1 := step_pure_ct (onExit := onExit) (pc := entry) (nextPc := entry + 4#64)
    (word := wAddX0X0X1) (inst := .addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0)
    (rb := rb) (rb' := rb1) (dq := .discarded) (ct0 := ct0)
    halign (by decide) hAddEval
  have hStep2 := step_ret_ct (onExit := onExit) (pc := entry + 4#64) (word := wRet) (rn := .x30)
    (rb := rb1) (dq := .discarded) (ct0 := ct0 ++ [.pc entry])
    (align4_add halign 1) (by decide)
  have hCode0 : codeAt entry addAtom_bytes ⊢ codeAt entry (leBytes32 wAddX0X0X1) := by
    simpa [BitVec.add_zero] using codeAt_word_of_slice (base := entry) (bs := addAtom_bytes)
      (off := 0) (w := wAddX0X0X1) (by decide) (by decide) (by decide)
  have hCode4 : codeAt entry addAtom_bytes ⊢ codeAt (entry + 4#64) (leBytes32 wRet) :=
    codeAt_word_of_slice (base := entry) (bs := addAtom_bytes) (off := 4) (w := wRet)
      (by decide) (by decide) (by decide)
  have hCtxDup : addAtom_ctx entry ⊢ (addAtom_ctx entry ∗ addAtom_ctx entry) :=
    Entails.of_eq (pers_dup _)
  have hCodeDup : codeAt entry addAtom_bytes ⊢ (codeAt entry addAtom_bytes ∗ codeAt entry addAtom_bytes) :=
    Entails.of_eq (pers_dup _)
  have hDitDup : ditOwn .discarded true ⊢ (ditOwn .discarded true ∗ ditOwn .discarded true) :=
    Entails.of_eq (pers_dup _)
  have hPreBupd :
      (addAtom_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ P) ⊢
      |==> ((codeAt entry (leBytes32 wAddX0X0X1) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗ regsOwn rb) ∗
        (codeAt (entry + 4#64) (leBytes32 wRet) ∗ StackBelow rb.sp cap ∗ post [.int .w64 (rb.x0 + rb.x1)] [.pc 0#64])) := by
    have h1 :
        (addAtom_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ P) ⊢
        ((addAtom_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗
          (addAtom_ctx entry ∗ ditOwn .discarded true ∗ P)) := by
      refine Entails.trans
        (sepConj_mono hCtxDup (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono hDitDup Entails.rfl))))) ?_
      sep_perm
    refine Entails.trans h1 (Entails.trans (sepConj_mono_right _ hBody) ?_)
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    dsimp only [addAtom_ctx]
    refine Entails.trans (by sep_perm :
        _ ⊢ codeAt entry addAtom_bytes ∗
          (effectsIgnored ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
            post [.int .w64 (rb.x0 + rb.x1)] [.pc 0#64])) ?_
    refine Entails.trans (sepConj_mono (Entails.trans hCodeDup (sepConj_mono hCode0 hCode4)) Entails.rfl) ?_
    sep_perm
  refine ReachesEff.bupd_left hPreBupd ?_
  have hRun1 := ReachesEff.frame
    (codeAt (entry + 4#64) (leBytes32 wRet) ∗ StackBelow rb.sp cap ∗ post [.int .w64 (rb.x0 + rb.x1)] [.pc 0#64])
    hStep1
  have hRun2 := ReachesEff.frame (StackBelow rb.sp cap ∗ post [.int .w64 (rb.x0 + rb.x1)] [.pc 0#64]) hStep2
  refine ReachesEff.bind_at (ReachesEff.conseq Entails.rfl hRun1 fun pc' => by
      rw [sepConj_assoc]; exact Entails.refl _) ?_
  refine ReachesEff.conseq (by sep_perm) hRun2 fun pc' => ?_
  have hRetPc : rb1.readReg64 .x30 = rb.x30 := rfl
  rw [hRetPc, sepConj_assoc]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  have hPres : CalleeSavedPreservedFor .sysv rb rb1 := by
    change CalleeSavedPreserved rb rb1
    constructor <;> rfl
  refine pure_sepConj_intro_left hPres ?_
  have hTrEq : (ct0 ++ [.pc entry]) ++ [.pc (entry + 4#64)] = ct0 ++ addAtom_hwTrace entry [.pc 0#64] := by
    simp [addAtom_hwTrace, List.append_assoc]
  rw [hTrEq]
  have hRetsEq : ((CallSig.c 2 1 0 .sysv).readRets rb1).map ctAbiValToV4Val =
      [.int .w64 (rb.x0 + rb.x1)] := rfl
  rw [hRetsEq]
  refine Entails.trans (by sep_perm :
      _ ⊢ effectsIgnored ∗ (regsOwn rb1 ∗ StackBelow rb.sp cap ∗
        (ctTraceOwn (ct0 ++ addAtom_hwTrace entry [.pc 0#64]) ∗ ditOwn .discarded true ∗
          post [.int .w64 (rb.x0 + rb.x1)] [.pc 0#64]))) ?_
  refine Entails.trans (sepConj_elim_right effectsIgnored _) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ [.pc 0#64])
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _))

/-- Closed `CtFnSpecAt` for `addAtom` (`x0 + x1`, secret-independent `ctDelta = [.pc entry, .pc (entry+4)]`). -/
theorem addAtom_ctFnSpecAt
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0) :
    addAtom_ctx entry ⊢
      CtFnSpecAt onExit entry
        (fun (_pub : Unit) (sec : BitVec 64 × BitVec 64) ct0 ctDelta =>
          CallSpec.withCt
            { sig := CallSig.c 2 1 0 .sysv
              pre := fun args => ⌜args = [.gpr sec.1, .gpr sec.2]⌝
              post := fun _ rets => ⌜rets = [.gpr (sec.1 + sec.2)]⌝ } ct0 ctDelta) := by
  let emptyEnv : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False,
      callsInd := fun _ _ _ => False, callConvs := { lookup := fun _ => none } }
  let emptyCall := extTracedCallHandler arm64TracedArch TracedCallEnv.empty
  have hMono := extTracedCallHandler_mono arm64TracedArch TracedCallEnv.empty
  refine ctFnSpecAt_of_wpTracedFn (entry := entry) (sig := CallSig.c 2 1 0 .sysv)
    (envCtx := emptyEnv) (cfg := { tlsBase := 0#64 })
    (callRec := emptyCall) (callInd := TracedCallIndEnv.empty)
    (abPred := fun _ => True) (hwTrace := addAtom_hwTrace entry) (fn := addAtom_fn)
    (fun _ _ => rfl)
    (addAtom_lowerSoundTraced halign hMono) fun _ =>
    ⟨[.pc 0#64], fun sec args ab _ _ => ?_⟩
  simp only [addAtom_fn, midAllocaRes_arm64_eq, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm :
      (addAtom_ctx entry ∗ ditOwn .discarded true ∗ emp ∗ ⌜args = [.gpr sec.1, .gpr sec.2]⌝) ⊢
      (⌜args = [.gpr sec.1, .gpr sec.2]⌝ ∗ (addAtom_ctx entry ∗ ditOwn .discarded true))) ?_
  refine pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  refine arm64WpTracedBlock_enter_dit hMono rfl ?_
  refine arm64WpTracedOps_pure_nonDiv rfl ?_
  refine wpTracedOps_nil (T := arm64TracedArch) (arm64WpTracedTerm_ret ?_)
  refine Entails.trans (affine_elim _) (AtomSep.bupd_intro _ |> Entails.trans ?_)
  rw [emp_sepConj]
  exact pure_sepConj_intro_left rfl (pure_intro (by
    simp [evalCorePureOp, evalBinOp, envGetList, envGet, argAt, Val.asInt, ctAbiValToV4Val, ctV4ValToAbiVal]))

/-! ### 2.3 Bitwise `FMOV (general)` Positive Tests (`fmovRoundTripAtom` + All 8 IDs) -/

/-- All 8 reclassified bitwise `FMOV (general)` raw IDs (`0x110..0x115`, `0x127..0x128`) have
    timing `.leakInputs`, pass `checkArm64IslandOp .traced`, and project to `.nonDit` via
    `arm64LeakToEffects?`. -/
theorem bitwise_fmov_all8_reclassified_ok :
    arm64RawTable SimdRawKey.fmovWFromS.toRawId = some (.pureDet, .leakInputs, [.int .w64]) ∧
    arm64RawTable SimdRawKey.fmovXFromD.toRawId = some (.pureDet, .leakInputs, [.int .w64]) ∧
    arm64RawTable SimdRawKey.fmovXFromVD1.toRawId = some (.pureDet, .leakInputs, [.int .w64]) ∧
    arm64RawTable SimdRawKey.fmovSFromW.toRawId = some (.pureDet, .leakInputs, [.v128]) ∧
    arm64RawTable SimdRawKey.fmovDFromX.toRawId = some (.pureDet, .leakInputs, [.v128]) ∧
    arm64RawTable SimdRawKey.fmovVD1FromX.toRawId = some (.pureDet, .leakInputs, [.v128]) ∧
    arm64RawTable SimdRawKey.fmovZero.toRawId = some (.pureDet, .leakInputs, [.v128]) ∧
    arm64RawTable SimdRawKey.fmovVD1Zero.toRawId = some (.pureDet, .leakInputs, [.v128]) ∧
    (checkArm64IslandOp .traced (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) [(.x0, 0)]
      (.isaRaw SimdRawKey.fmovDFromX.toRawId [0])).isSome = true ∧
    (checkArm64IslandOp .traced (.fmovGprVec true 1#2 0#2 6#3 0#5 0#5) [(.v0, 0)]
      (.isaRaw SimdRawKey.fmovXFromD.toRawId [0])).isSome = true ∧
    arm64V5LeakToEffects? (.rawInputs SimdRawKey.fmovDFromX.toRawId [.int .w64 0x1234#64]) =
      some [.nonDit [0x1234#64]] ∧
    arm64V5LeakToEffects? (.rawInputs SimdRawKey.fmovXFromD.toRawId [.v128 ((0x1234#64).zeroExtend 128)]) =
      some [.nonDit [0x1234#64]] :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, rfl, rfl⟩

/-- 3-instruction compiled bytes for `fmovRoundTripAtom` (`FMOV D0, X0; FMOV X0, D0; RET`). -/
@[expose] def fmovRoundTrip_bytes : List (BitVec 8) :=
  leBytes32 wFmovD0X0 ++ leBytes32 wFmovX0D0 ++ leBytes32 wRet

/-- 1-block IR for `fmovRoundTripAtom` using the reclassified bitwise `FMOV` raw islands. -/
@[expose] def fmovRoundTrip_fn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64]
    ops := [
      .isaRaw SimdRawKey.fmovDFromX.toRawId [0],
      .isaRaw SimdRawKey.fmovXFromD.toRawId [0]
    ]
    term := .ret [0]
  }]

/-- Pure hardware trace compiler for `fmovRoundTripAtom`: faithfully copies the `.nonDit` input
    payloads from the IR trace delta into the compiled 3-instruction machine trace. -/
@[expose] def fmovRoundTrip_hwTrace (entry : BitVec 64) :
    List _root_.Arm64.Effect → List _root_.Arm64.Effect
  | [.pc _, .nonDit ws1, .nonDit ws2] =>
      [.pc entry, .nonDit ws1, .pc (entry + 4#64), .nonDit ws2, .pc (entry + 8#64)]
  | other => other

/-- Persistent context for `fmovRoundTripAtom` at `entry`. -/
abbrev fmovRoundTrip_ctx (entry : BitVec 64) : SepProp :=
  codeAt entry fmovRoundTrip_bytes ∗ effectsIgnored

private theorem trunc64_zext128 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  bv_omega

private theorem extract64_zext128 (x : BitVec 64) : (x.zeroExtend 128).extractLsb' 0 64 = x := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  simp [BitVec.extractLsb', Nat.mod_eq_of_lt hlt]

/-- **CLOSED ZERO-HYPOTHESIS INHABITANT**: `Arm64FnLowerSoundTraced` for compiled
    `FMOV D0, X0; FMOV X0, D0; RET`, proving that bitwise `FMOV (general)` executes cleanly in
    traced mode and advances `ctTraceOwn` by exact `[.pc entry, .nonDit [x], .pc (entry+4),
    .nonDit [x], .pc (entry+8)]`. -/
theorem fmovRoundTrip_lowerSoundTraced
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec) :
    Arm64FnLowerSoundTraced onExit (fmovRoundTrip_ctx entry) envCtx cfg callRec callInd
      entry (CallSig.c 1 1 0 .sysv) (fun _ => True) (fmovRoundTrip_hwTrace entry) fmovRoundTrip_fn := by
  intro rb cap ct0 P post tailPost _hsp _hcap hWp
  let v128x : BitVec 128 := rb.x0.zeroExtend 128
  have hExt : v128x.extractLsb' 0 64 = rb.x0 := extract64_zext128 rb.x0
  have hTrunc : v128x.truncate 64 = rb.x0 := trunc64_zext128 rb.x0
  have hRel1 : arm64RawRel cfg SimdRawKey.fmovDFromX.toRawId [.int .w64 rb.x0] [.v128 v128x] := by
    change arm64RawRel cfg 0x114 [.int .w64 rb.x0] [.v128 v128x]
    rw [arm64RawRel_fmovDFromX]
    exact ⟨rb.x0, rfl, rfl⟩
  have hRel2 : arm64RawRel cfg SimdRawKey.fmovXFromD.toRawId [.v128 v128x] [.int .w64 rb.x0] := by
    change arm64RawRel cfg 0x111 [.v128 v128x] [.int .w64 rb.x0]
    rw [arm64RawRel_fmovXFromD]
    exact ⟨v128x, rfl, by simp [hTrunc]⟩
  have hIrDelta :
      ((([_root_.Arm64.Effect.pc 0#64] : List _root_.Arm64.Effect) ++
        [.nonDit (arm64RawSimdLeakWords SimdRawKey.fmovDFromX.toRawId [.int .w64 rb.x0])]) ++
        [.nonDit (arm64RawSimdLeakWords SimdRawKey.fmovXFromD.toRawId [.v128 v128x])]) =
      [.pc 0#64, .nonDit [rb.x0], .nonDit [rb.x0]] := by
    simp [arm64RawSimdLeakWords, SimdRawKey.ofRawId?, SimdRawKey.toRawId, hTrunc]
  have hBody : (fmovRoundTrip_ctx entry ∗ ditOwn .discarded true ∗ P) ⊢
      |==> post [.int .w64 rb.x0] [.pc 0#64, .nonDit [rb.x0], .nonDit [rb.x0]] := by
    have h1 := hWp (fun _ => 0#64) trivial
    have hArgsEq : ((CallSig.c 1 1 0 .sysv).readArgs rb).map ctAbiValToV4Val = [.int .w64 rb.x0] := rfl
    rw [hArgsEq] at h1
    simp only [fmovRoundTrip_fn, midAllocaRes_arm64_eq, allocaRes, allocaResAux] at h1
    have h2 := Entails.trans h1 (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 _ [])
    dsimp only [wpTracedBlockStep, effStep, fmovRoundTrip_fn, arm64TracedArch,
      List.getElem?_cons_zero, List.nil_append, List.map, List.reverse_cons, List.reverse_nil,
      wpTracedOps, wpTracedOp, wpTracedTerm, envGetList, envGet, List.getD, Option.getD] at h2
    rw [arm64V4Arch_rawTable, arm64V4Arch_rawRel] at h2
    simp only [show arm64RawTable SimdRawKey.fmovDFromX.toRawId = some (.pureDet, .leakInputs, [.v128]) by decide,
      show arm64RawTable SimdRawKey.fmovXFromD.toRawId = some (.pureDet, .leakInputs, [.int .w64]) by decide,
      arm64V5LeakToEffects?, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.getElem?_cons_zero] at h2
    refine Entails.trans (Entails.trans (by sep_perm) h2) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepForall_elim _ [.v128 v128x]) ?_
    refine Entails.trans (pure_sepConj_intro_left ⟨hRel1, rfl⟩ Entails.rfl) (Entails.trans (sepImp_mp_symm _ _) ?_)
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepForall_elim _ [.int .w64 rb.x0]) ?_
    refine Entails.trans (pure_sepConj_intro_left ⟨hRel2, rfl⟩ Entails.rfl) (Entails.trans (sepImp_mp_symm _ _) ?_)
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem?_cons_zero]
    refine AtomSep.bupd_mono ?_
    rw [emp_sepConj]
    exact Entails.of_eq (congrArg (post [.int .w64 rb.x0])
      (by simp [arm64RawSimdLeakWords, SimdRawKey.ofRawId?, SimdRawKey.toRawId, hTrunc]; rfl))
  let rb1 : MachineRegs := rb.writeVReg64 0#5 rb.x0
  have hReadV0 : rb1.readVReg64 0#5 = rb.x0 := by
    simp [rb1, MachineRegs.readVReg64, MachineRegs.writeVReg64, MachineRegs.readVReg128,
      MachineRegs.writeVReg128, SimdRegs.read, SimdRegs.write]
  let rb2 : MachineRegs := { rb1 with x0 := rb.x0 }
  have hStep1 := step_fmovD0X0_ct (onExit := onExit) (pc := entry) (rb := rb) (dq := .discarded) (ct0 := ct0) halign
  have hStep2 := step_fmovX0D0_ct (onExit := onExit) (pc := entry + 4#64) (rb := rb1) (dq := .discarded)
    (ct0 := ct0 ++ [.pc entry, .nonDit [rb.x0]]) (align4_add halign 1)
  have hStep3 := step_ret_ct (onExit := onExit) (pc := entry + 8#64) (word := wRet) (rn := .x30)
    (rb := rb2) (dq := .discarded) (ct0 := (ct0 ++ [.pc entry, .nonDit [rb.x0]]) ++ [.pc (entry + 4#64), .nonDit [rb.x0]])
    (align4_add halign 2) (by decide)
  have hCode0 : codeAt entry fmovRoundTrip_bytes ⊢ codeAt entry (leBytes32 wFmovD0X0) := by
    simpa [BitVec.add_zero] using codeAt_word_of_slice (base := entry) (bs := fmovRoundTrip_bytes)
      (off := 0) (w := wFmovD0X0) (by decide) (by decide) (by decide)
  have hCode4 : codeAt entry fmovRoundTrip_bytes ⊢ codeAt (entry + 4#64) (leBytes32 wFmovX0D0) :=
    codeAt_word_of_slice (base := entry) (bs := fmovRoundTrip_bytes) (off := 4) (w := wFmovX0D0)
      (by decide) (by decide) (by decide)
  have hCode8 : codeAt entry fmovRoundTrip_bytes ⊢ codeAt (entry + 8#64) (leBytes32 wRet) :=
    codeAt_word_of_slice (base := entry) (bs := fmovRoundTrip_bytes) (off := 8) (w := wRet)
      (by decide) (by decide) (by decide)
  have hCode3 : codeAt entry fmovRoundTrip_bytes ⊢
      (codeAt entry (leBytes32 wFmovD0X0) ∗ codeAt (entry + 4#64) (leBytes32 wFmovX0D0) ∗
        codeAt (entry + 8#64) (leBytes32 wRet)) := by
    have hD := Entails.of_eq (pers_dup (codeAt entry fmovRoundTrip_bytes))
    exact Entails.trans hD (sepConj_mono hCode0 (Entails.trans hD (sepConj_mono hCode4 hCode8)))
  have hCtxDup : fmovRoundTrip_ctx entry ⊢ (fmovRoundTrip_ctx entry ∗ fmovRoundTrip_ctx entry) :=
    Entails.of_eq (pers_dup _)
  have hDitDup : ditOwn .discarded true ⊢ (ditOwn .discarded true ∗ ditOwn .discarded true) :=
    Entails.of_eq (pers_dup _)
  let irD : List _root_.Arm64.Effect := [.pc 0#64, .nonDit [rb.x0], .nonDit [rb.x0]]
  have hPreBupd :
      (fmovRoundTrip_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ P) ⊢
      |==> ((codeAt entry (leBytes32 wFmovD0X0) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗ regsOwn rb) ∗
        (codeAt (entry + 4#64) (leBytes32 wFmovX0D0) ∗ codeAt (entry + 8#64) (leBytes32 wRet) ∗
          StackBelow rb.sp cap ∗ post [.int .w64 rb.x0] irD)) := by
    have h1 :
        (fmovRoundTrip_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ P) ⊢
        ((fmovRoundTrip_ctx entry ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗
          (fmovRoundTrip_ctx entry ∗ ditOwn .discarded true ∗ P)) := by
      refine Entails.trans
        (sepConj_mono hCtxDup (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono hDitDup Entails.rfl))))) ?_
      sep_perm
    refine Entails.trans h1 (Entails.trans (sepConj_mono_right _ hBody) ?_)
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    dsimp only [fmovRoundTrip_ctx]
    refine Entails.trans (by sep_perm :
        _ ⊢ codeAt entry fmovRoundTrip_bytes ∗
          (effectsIgnored ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
            post [.int .w64 rb.x0] irD)) ?_
    refine Entails.trans (sepConj_mono hCode3 Entails.rfl) ?_
    sep_perm
  refine ReachesEff.bupd_left hPreBupd ?_
  have hRun1 := ReachesEff.frame
    (codeAt (entry + 4#64) (leBytes32 wFmovX0D0) ∗ codeAt (entry + 8#64) (leBytes32 wRet) ∗
      StackBelow rb.sp cap ∗ post [.int .w64 rb.x0] irD) hStep1
  have hStep2' : ReachesEffAt onExit (entry + 4#64)
      (codeAt (entry + 4#64) (leBytes32 wFmovX0D0) ∗
        (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc entry, .nonDit [rb.x0]]) ∗ ditOwn .discarded true) ∗ regsOwn rb1)
      (entry + 8#64)
      ((effectsIgnored ∗ ctTraceOwn ((ct0 ++ [.pc entry, .nonDit [rb.x0]]) ++ [.pc (entry + 4#64), .nonDit [rb.x0]]) ∗
        ditOwn .discarded true) ∗ regsOwn rb2) := by
    have hPc8 : (entry + 4#64) + 4#64 = entry + 8#64 := by bv_omega
    simpa [hPc8, hReadV0, rb2] using hStep2
  have hRun2 := ReachesEff.frame
    (codeAt (entry + 8#64) (leBytes32 wRet) ∗ StackBelow rb.sp cap ∗ post [.int .w64 rb.x0] irD) hStep2'
  have hRun3 := ReachesEff.frame (StackBelow rb.sp cap ∗ post [.int .w64 rb.x0] irD) hStep3
  refine ReachesEff.bind_at (ReachesEff.conseq Entails.rfl hRun1 fun _ => by rw [sepConj_assoc]; exact Entails.rfl) ?_
  refine ReachesEff.bind_at (ReachesEff.conseq (by sep_perm) hRun2 fun _ => by rw [sepConj_assoc]; exact Entails.rfl) ?_
  refine ReachesEff.conseq (by sep_perm) hRun3 fun pc' => ?_
  have hRetPc : rb2.readReg64 .x30 = rb.x30 := rfl
  rw [hRetPc, sepConj_assoc]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ rb2)
  have hPres : CalleeSavedPreservedFor .sysv rb rb2 := by
    change CalleeSavedPreserved rb rb2
    constructor <;> rfl
  refine pure_sepConj_intro_left hPres ?_
  have hTrEq :
      ((ct0 ++ [.pc entry, .nonDit [rb.x0]]) ++ [.pc (entry + 4#64), .nonDit [rb.x0]]) ++ [.pc (entry + 8#64)] =
      ct0 ++ fmovRoundTrip_hwTrace entry irD := by
    simp [fmovRoundTrip_hwTrace, irD, List.append_assoc]
  rw [hTrEq]
  have hRetsEq : ((CallSig.c 1 1 0 .sysv).readRets rb2).map ctAbiValToV4Val = [.int .w64 rb.x0] := rfl
  rw [hRetsEq]
  refine Entails.trans (by sep_perm :
      _ ⊢ effectsIgnored ∗ (regsOwn rb2 ∗ StackBelow rb.sp cap ∗
        (ctTraceOwn (ct0 ++ fmovRoundTrip_hwTrace entry irD) ∗ ditOwn .discarded true ∗
          post [.int .w64 rb.x0] irD))) ?_
  refine Entails.trans (sepConj_elim_right effectsIgnored _) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ irD)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _))

/-- Closed `CtFnSpecAt` for `fmovRoundTripAtom` on public input `pub : BitVec 64` (zero hypotheses!). -/
theorem fmovRoundTrip_ctFnSpecAt
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0) :
    fmovRoundTrip_ctx entry ⊢
      CtFnSpecAt onExit entry
        (fun (pub : BitVec 64) (_sec : Unit) ct0 ctDelta =>
          CallSpec.withCt
            { sig := CallSig.c 1 1 0 .sysv
              pre := fun args => ⌜args = [.gpr pub]⌝
              post := fun _ rets => ⌜rets = [.gpr pub]⌝ } ct0 ctDelta) := by
  let emptyEnv : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False,
      callsInd := fun _ _ _ => False, callConvs := { lookup := fun _ => none } }
  let emptyCall := extTracedCallHandler arm64TracedArch TracedCallEnv.empty
  have hMono := extTracedCallHandler_mono arm64TracedArch TracedCallEnv.empty
  refine ctFnSpecAt_of_wpTracedFn (entry := entry) (sig := CallSig.c 1 1 0 .sysv)
    (envCtx := emptyEnv) (cfg := { tlsBase := 0#64 })
    (callRec := emptyCall) (callInd := TracedCallIndEnv.empty)
    (abPred := fun _ => True) (hwTrace := fmovRoundTrip_hwTrace entry) (fn := fmovRoundTrip_fn)
    (fun _ _ => rfl)
    (fmovRoundTrip_lowerSoundTraced halign hMono) fun pub =>
    ⟨[.pc 0#64, .nonDit [pub], .nonDit [pub]], fun _ args ab _ _ => ?_⟩
  simp only [fmovRoundTrip_fn, midAllocaRes_arm64_eq, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm :
      (fmovRoundTrip_ctx entry ∗ ditOwn .discarded true ∗ emp ∗ ⌜args = [.gpr pub]⌝) ⊢
      (⌜args = [.gpr pub]⌝ ∗ (fmovRoundTrip_ctx entry ∗ ditOwn .discarded true))) ?_
  refine pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  refine arm64WpTracedBlock_enter_dit hMono rfl ?_
  refine arm64WpTracedOps_isaRaw_leakInputs_dit (eff := .pureDet) (retTys := [.v128]) (by decide) fun outs1 hRel1 _ => ?_
  have hOut1 : outs1 = [.v128 (pub.zeroExtend 128)] := by
    change arm64RawRel _ 0x114 _ _ at hRel1
    rw [arm64RawRel_fmovDFromX] at hRel1
    rcases hRel1 with ⟨w, hIn, hOut⟩
    injection hIn with hW
    have hW' : Val.int W.w64 pub = Val.int W.w64 w := hW
    have hEq : pub = w := by cases hW'; rfl
    subst hEq; exact hOut
  subst hOut1
  refine arm64WpTracedOps_isaRaw_leakInputs_dit (eff := .pureDet) (retTys := [.int .w64]) (by decide) fun outs2 hRel2 _ => ?_
  have hTrunc : (pub.zeroExtend 128).truncate 64 = pub := trunc64_zext128 pub
  have hOut2 : outs2 = [.int .w64 pub] := by
    change arm64RawRel _ 0x111 _ _ at hRel2
    rw [arm64RawRel_fmovXFromD] at hRel2
    rcases hRel2 with ⟨v, hIn, hOut⟩
    injection hIn with hV
    have hV' : Val.v128 (pub.zeroExtend 128) = Val.v128 v := hV
    have hEq : pub.zeroExtend 128 = v := by cases hV'; rfl
    subst hEq
    simpa [hTrunc] using hOut
  subst hOut2
  refine wpTracedOps_nil (T := arm64TracedArch) (arm64WpTracedTerm_ret ?_)
  refine Entails.trans (affine_elim _) (AtomSep.bupd_intro _ |> Entails.trans ?_)
  rw [emp_sepConj]
  have hTr :
      ((([_root_.Arm64.Effect.pc 0#64] : List _root_.Arm64.Effect) ++
        [.nonDit (arm64RawSimdLeakWords SimdRawKey.fmovDFromX.toRawId [.int .w64 pub])]) ++
        [.nonDit (arm64RawSimdLeakWords SimdRawKey.fmovXFromD.toRawId [.v128 (pub.zeroExtend 128)])]) =
      [.pc 0#64, .nonDit [pub], .nonDit [pub]] := by
    simp [arm64RawSimdLeakWords, SimdRawKey.ofRawId?, SimdRawKey.toRawId, hTrunc]
  exact pure_sepConj_intro_left hTr (pure_intro rfl)

/-! ## 3. Reusable Memory-Op Extractors & Closed Zero-Hypothesis `fieldFromBytesCt` (6 Compiled Insns) -/

private theorem disjoint_ea_add8 (ea : BitVec 64) :
    ∀ a : BitVec 64, (a - ea).toNat < 8 → ¬ (a - (ea + 8#64)).toNat < 8 := by
  intro a h1 h2
  bv_omega

private theorem wpWritable_to_uninit_bupd (ea : BitVec 64) (n : Nat) :
    wpWritable arm64V4Arch.logic ea n ⊢ |==> ptsToUninit ea n := by
  dsimp only [wpWritable, arm64V4Arch]
  refine sepOr_elim (AtomSep.bupd_intro _) ?_
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
  rw [← hlen]
  exact AtomSep.ptsTo_uninit_of_full ea bs

private theorem bupd_elim_wpAtEff
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {Q : BitVec 64 → SepProp}
    (h : P ⊢ WpAtEff onExit pc Q) :
    (|==> P) ⊢ WpAtEff onExit pc Q :=
  wpAtEff_of_reachesEff (ReachesEff.bupd_left Entails.rfl (reachesEff_of_wpAtEff h))

private theorem wpAtEff_bind_at
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc nextPc : BitVec 64} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h1 : P ⊢ WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (h2 : Q ⊢ WpAtEff onExit nextPc post) :
    P ⊢ WpAtEff onExit pc post :=
  wpAtEff_of_reachesEff (ReachesEff.bind_at (reachesEff_of_wpAtEff h1) (reachesEff_of_wpAtEff h2))

private theorem sepOr_mono_local {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ P2) (h2 : Q1 ⊢ Q2) : (P1 ∨ₛ Q1) ⊢ (P2 ∨ₛ Q2) :=
  sepOr_elim (Entails.trans h1 (sepOr_intro_left _ _)) (Entails.trans h2 (sepOr_intro_right _ _))

private theorem ptsToWritable_to_uninit_bupd (ea : BitVec 64) (n : Nat) :
    ptsToWritable ea n ⊢ |==> ptsToUninit ea n := by
  dsimp only [ptsToWritable]
  refine sepOr_elim (AtomSep.bupd_intro _) ?_
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
  rw [← hlen]
  exact AtomSep.ptsTo_uninit_of_full ea bs

private theorem wpWritable_pair8_to_uninit16 (ea : BitVec 64) :
    (ptsToWritable ea 8 ∗ ptsToWritable (ea + 8#64) 8) ⊢
      |==> ptsToUninit ea 16 := by
  refine Entails.trans (sepConj_mono (ptsToWritable_to_uninit_bupd ea 8) (ptsToWritable_to_uninit_bupd _ 8)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)) ?_
  rw [AtomSep.bupd_trans]
  refine AtomSep.bupd_mono ?_
  rw [← AtomSep.ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]
  exact Entails.rfl

/-- Reusable single-load extractor for `WpAtEff`: unpacks either branch of `wpTracedOp (.load w _)`
    (materializing `ptsToUninit` on demand), executes the hardware load step, and re-applies the
    continuation wand. -/
private theorem wpAtEff_step_load_ir
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb : MachineRegs} {rb' : List (BitVec 8) → MachineRegs}
    {w : MemW} {ct0 effs : List _root_.Arm64.Effect}
    {K : List (BitVec 8) → SepProp} {Frame : SepProp} {Qpost : BitVec 64 → SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, w.bytes))
    (hfin : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      evalMemReadFinish? pc inst rb bs = some (nextPc, rb' bs))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true)
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗
        regsOwn (rb' bs) ∗ K bs ∗ Frame) ⊢ WpAtEff onExit nextPc Qpost) :
    (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
      regsOwn rb ∗ Frame ∗
      (memCredits w.bytes ∗ ditOwn .discarded true) ∗
      ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ K bs))
       ∨ₛ
       (ptsToUninit ea w.bytes ∗
          ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗ ptsTo ea .full bs -∗ K bs))) ⊢
    WpAtEff onExit pc Qpost := by
  have hStep : ∀ (dq : Dfrac) (bs : List (BitVec 8)), bs.length = w.bytes →
      (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        regsOwn rb ∗ memCredits w.bytes ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ K bs) ∗ Frame) ⊢
      WpAtEff onExit pc Qpost := by
    intro dq bs hlen
    have hR := wpAtEff_of_reachesEff (step_mem_read_ct_spend (onExit := onExit)
      (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := inst)
      (rb := rb) (rb' := rb' bs) (dq := dq) (dqDit := .discarded) (width := w.bytes)
      (bs := bs) (ct0 := ct0) (effs := effs)
      halign hdec hsp had hlen (hfin bs hlen) heff hditCov)
    have hFramed :
        (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ memCredits w.bytes ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ K bs) ∗ Frame) ⊢
        WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗
          (((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗ memSpent w.bytes) ∗
            (regsOwn (rb' bs) ∗ ptsTo ea dq bs)) ∗ ((ptsTo ea dq bs -∗ K bs) ∗ Frame))) :=
      Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hR)
          (Entails.trans (wpAtEff_frame ((ptsTo ea dq bs -∗ K bs) ∗ Frame))
            (wpAtEff_mono fun _ => Entails.of_eq (sepConj_assoc _ _ _))))
    refine wpAtEff_bind_at hFramed ?_
    have hDrop :
        (((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗ memSpent w.bytes) ∗
          (regsOwn (rb' bs) ∗ ptsTo ea dq bs)) ∗ ((ptsTo ea dq bs -∗ K bs) ∗ Frame)) ⊢
        (effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗
          regsOwn (rb' bs) ∗ K bs ∗ Frame) := by
      refine Entails.trans (by sep_perm :
          _ ⊢ memSpent w.bytes ∗ (effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
            ditOwn .discarded true ∗ regsOwn (rb' bs) ∗ (ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ K bs)) ∗ Frame)) ?_
      refine Entails.trans (sepConj_elim_right (memSpent w.bytes) _) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_symm _ _)))))
    exact Entails.trans hDrop (hCont bs hlen)
  have hDropDit :
      (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        regsOwn rb ∗ Frame ∗ (memCredits w.bytes ∗ ditOwn .discarded true) ∗
        ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
            ⌜bs.length = w.bytes⌝ ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ K bs))
         ∨ₛ
         (ptsToUninit ea w.bytes ∗
            ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗ ptsTo ea .full bs -∗ K bs))) ⊢
      (((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
            ⌜bs.length = w.bytes⌝ ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ K bs))
         ∨ₛ
         (ptsToUninit ea w.bytes ∗
            ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗ ptsTo ea .full bs -∗ K bs)) ∗
        (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ memCredits w.bytes ∗ Frame)) := by
    refine Entails.trans (by sep_perm :
        _ ⊢ ditOwn .discarded true ∗
          (((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
              ⌜bs.length = w.bytes⌝ ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ K bs))
           ∨ₛ
           (ptsToUninit ea w.bytes ∗
              ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗ ptsTo ea .full bs -∗ K bs)) ∗
          (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
            regsOwn rb ∗ memCredits w.bytes ∗ Frame))) ?_
    exact sepConj_elim_right (ditOwn .discarded true) _
  refine Entails.trans hDropDit ?_
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun dq => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun bs => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hlen => ?_
    exact Entails.trans (by sep_perm) (hStep dq bs hlen)
  · refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit ea w.bytes ∗ _) ?_
    refine WpAtEff.materialize_uninit ea w.bytes fun bs hlen => ?_
    have hSpec :
        (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = w.bytes⌝ -∗ ptsTo ea .full bs' -∗ K bs') ⊢
        (ptsTo ea .full bs -∗ K bs) :=
      Entails.trans (sepForall_elim _ bs)
        (Entails.trans (pure_sepConj_intro_left hlen Entails.rfl) (sepImp_mp_symm _ _))
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hSpec)))))))) (hStep .full bs hlen))

/-- Reusable pair-load (`LDP` 64-bit) extractor for `WpAtEff`: unpacks two consecutive `.load .w64`
    ops at `ea` and `ea + 8` (handling both initialized `ptsTo` and `ptsToUninit` on either half
    with independent `dq1, dq2 : Dfrac`), executes `step_mem_read_pair_ct_spend`, and applies both wands. -/
private theorem wpAtEff_step_ldp64_ir
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {rt1 rt2 : Reg} {addr : AddrMode}
    {rb : MachineRegs} {rb' : List (BitVec 8) → List (BitVec 8) → MachineRegs}
    {ct0 : List _root_.Arm64.Effect}
    {K : List (BitVec 8) → List (BitVec 8) → SepProp} {Frame : SepProp} {Qpost : BitVec 64 → SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 addr))
    (hsp : checkMemSPAligned (.ldp .W64 false rt1 rt2 addr) rb = true)
    (had : evalMemReadAddr? pc (.ldp .W64 false rt1 rt2 addr) rb = some (ea, 16))
    (hfin : ∀ bs1 bs2 : List (BitVec 8), bs1.length = 8 → bs2.length = 8 →
      evalMemReadFinish? pc (.ldp .W64 false rt1 rt2 addr) rb (bs1 ++ bs2) = some (nextPc, rb' bs1 bs2))
    (heff : evalMemReadEff? pc (.ldp .W64 false rt1 rt2 addr) rb =
      some [.memRead ea 8, .memRead (ea + 8#64) 8])
    (hCont : ∀ bs1 bs2 : List (BitVec 8), bs1.length = 8 → bs2.length = 8 →
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
        ditOwn .discarded true ∗ regsOwn (rb' bs1 bs2) ∗ K bs1 bs2 ∗ Frame) ⊢
      WpAtEff onExit nextPc Qpost) :
    (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
      regsOwn rb ∗ Frame ∗
      (memCredits 8 ∗ ditOwn .discarded true) ∗
      ((∃ₛ dq1 : Dfrac, ∃ₛ bs1 : List (BitVec 8),
          ⌜bs1.length = 8⌝ ∗ ptsTo ea dq1 bs1 ∗
          (ptsTo ea dq1 bs1 -∗
            ((memCredits 8 ∗ ditOwn .discarded true) ∗
              ((∃ₛ dq2 : Dfrac, ∃ₛ bs2 : List (BitVec 8),
                  ⌜bs2.length = 8⌝ ∗ ptsTo (ea + 8#64) dq2 bs2 ∗
                  (ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2))
               ∨ₛ
               (ptsToUninit (ea + 8#64) 8 ∗
                  ∀ₛ bs2 : List (BitVec 8),
                    ⌜bs2.length = 8⌝ -∗ ptsTo (ea + 8#64) .full bs2 -∗ K bs1 bs2)))))
       ∨ₛ
       (ptsToUninit ea 8 ∗
          ∀ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 8⌝ -∗ ptsTo ea .full bs1 -∗
              ((memCredits 8 ∗ ditOwn .discarded true) ∗
                ((∃ₛ dq2 : Dfrac, ∃ₛ bs2 : List (BitVec 8),
                    ⌜bs2.length = 8⌝ ∗ ptsTo (ea + 8#64) dq2 bs2 ∗
                    (ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2))
                 ∨ₛ
                 (ptsToUninit (ea + 8#64) 8 ∗
                    ∀ₛ bs2 : List (BitVec 8),
                      ⌜bs2.length = 8⌝ -∗ ptsTo (ea + 8#64) .full bs2 -∗ K bs1 bs2)))))) ⊢
    WpAtEff onExit pc Qpost := by
  let Load2 (bs1 : List (BitVec 8)) : SepProp :=
    (∃ₛ dq2 : Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = 8⌝ ∗ ptsTo (ea + 8#64) dq2 bs2 ∗
        (ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2))
     ∨ₛ
     (ptsToUninit (ea + 8#64) 8 ∗
        ∀ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = 8⌝ -∗ ptsTo (ea + 8#64) .full bs2 -∗ K bs1 bs2)
  have hStepPair : ∀ (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      bs1.length = 8 → bs2.length = 8 →
      (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        regsOwn rb ∗ memCredits 8 ∗ memCredits 8 ∗
        ptsTo ea dq1 bs1 ∗ ptsTo (ea + 8#64) dq2 bs2 ∗
        (ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2) ∗ Frame) ⊢
      WpAtEff onExit pc Qpost := by
    intro dq1 dq2 bs1 bs2 hlen1 hlen2
    have hR := wpAtEff_of_reachesEff (step_mem_read_pair_ct_spend (onExit := onExit)
      (pc := pc) (nextPc := nextPc) (ea := ea) (word := word)
      (inst := .ldp .W64 false rt1 rt2 addr)
      (rb := rb) (rb' := rb' bs1 bs2) (dq1 := dq1) (dq2 := dq2) (dqDit := .discarded)
      (width := 16) (bs1 := bs1) (bs2 := bs2) (ct0 := ct0)
      (effs := [.memRead ea 8, .memRead (ea + 8#64) 8])
      halign hdec hsp had (by simp [hlen1, hlen2]) (hfin bs1 bs2 hlen1 hlen2) heff rfl)
    have hCred : (memCredits 8 ∗ memCredits 8) = memCredits 16 := (memCredits_add 8 8).symm
    have hOff : BitVec.ofNat 64 bs1.length = 8#64 := by rw [hlen1]
    rw [hOff] at hR
    have hFramed :
        (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ memCredits 8 ∗ memCredits 8 ∗
          ptsTo ea dq1 bs1 ∗ ptsTo (ea + 8#64) dq2 bs2 ∗
          (ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2) ∗ Frame) ⊢
        WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗
          (((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
              ditOwn .discarded true ∗ memSpent 16) ∗
            (regsOwn (rb' bs1 bs2) ∗ ptsTo ea dq1 bs1 ∗ ptsTo (ea + 8#64) dq2 bs2)) ∗
            ((ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2) ∗ Frame))) :=
      Entails.trans (by rw [← hCred]; sep_perm)
        (Entails.trans (sepConj_mono_left _ hR)
          (Entails.trans (wpAtEff_frame ((ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2) ∗ Frame))
            (wpAtEff_mono fun _ => Entails.of_eq (sepConj_assoc _ _ _))))
    refine wpAtEff_bind_at hFramed ?_
    have hDrop :
        (((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
            ditOwn .discarded true ∗ memSpent 16) ∗
          (regsOwn (rb' bs1 bs2) ∗ ptsTo ea dq1 bs1 ∗ ptsTo (ea + 8#64) dq2 bs2)) ∗
          ((ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2) ∗ Frame)) ⊢
        (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
          ditOwn .discarded true ∗ regsOwn (rb' bs1 bs2) ∗ K bs1 bs2 ∗ Frame) := by
      have hMp :
          (ptsTo ea dq1 bs1 ∗ ptsTo (ea + 8#64) dq2 bs2 ∗
            (ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2)) ⊢ K bs1 bs2 := by
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsTo (ea + 8#64) dq2 bs2 ∗ (ptsTo ea dq1 bs1 ∗ (ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepImp_mp_symm _ _)) (sepImp_mp_symm _ _)
      refine Entails.trans (by sep_perm :
          _ ⊢ memSpent 16 ∗ (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
            ditOwn .discarded true ∗ regsOwn (rb' bs1 bs2) ∗
            (ptsTo ea dq1 bs1 ∗ ptsTo (ea + 8#64) dq2 bs2 ∗
              (ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2)) ∗ Frame)) ?_
      refine Entails.trans (sepConj_elim_right (memSpent 16) _) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ hMp))))
    exact Entails.trans hDrop (hCont bs1 bs2 hlen1 hlen2)
  have hFromFirst : ∀ (dq1 : Dfrac) (bs1 : List (BitVec 8)), bs1.length = 8 →
      (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        regsOwn rb ∗ memCredits 8 ∗ Frame ∗
        ptsTo ea dq1 bs1 ∗
        (ptsTo ea dq1 bs1 -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1))) ⊢
      WpAtEff onExit pc Qpost := by
    intro dq1 bs1 hlen1
    have hDropDit2 :
        (ptsTo ea dq1 bs1 -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1)) ⊢
        (ptsTo ea dq1 bs1 -∗ (memCredits 8 ∗ Load2 bs1)) := by
      refine sepImp_mono Entails.rfl ?_
      refine Entails.trans (by sep_perm : _ ⊢ ditOwn .discarded true ∗ (memCredits 8 ∗ Load2 bs1)) ?_
      exact sepConj_elim_right _ _
    have hle1 : bs1.length ≤ 2 ^ 64 := by omega
    have hle2 : (8 : Nat) ≤ 2 ^ 64 := by decide
    have hdisj : ∀ a : BitVec 64, (a - ea).toNat < bs1.length → ¬ (a - (ea + 8#64)).toNat < 8 := by
      simpa [hlen1] using disjoint_ea_add8 ea
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ hDropDit2)))))))) ?_
    have hOrDist :
        (ptsTo ea dq1 bs1 ∗ (ptsTo ea dq1 bs1 -∗ (memCredits 8 ∗ Load2 bs1))) ⊢
        ((ptsTo ea dq1 bs1 ∗ (ptsTo ea dq1 bs1 -∗
            (memCredits 8 ∗ ∃ₛ dq2 : Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = 8⌝ ∗ ptsTo (ea + 8#64) dq2 bs2 ∗ (ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2))))
         ∨ₛ
         (ptsTo ea dq1 bs1 ∗ (ptsTo ea dq1 bs1 -∗
            (memCredits 8 ∗ ptsToUninit (ea + 8#64) 8 ∗
              ∀ₛ bs2 : List (BitVec 8), ⌜bs2.length = 8⌝ -∗ ptsTo (ea + 8#64) .full bs2 -∗ K bs1 bs2)))) := by
      dsimp only [Load2]
      rw [sepOr_sepConj_right]
      exact Entails.trans ptsTo_wand_sepOr (sepOr_mono_local Entails.rfl Entails.rfl)
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo ea dq1 bs1 ∗ (ptsTo ea dq1 bs1 -∗ (memCredits 8 ∗ Load2 bs1))) ∗
          (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
            regsOwn rb ∗ memCredits 8 ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono_left _ hOrDist) ?_
    rw [sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · refine Entails.trans (sepConj_mono_left _
        (ptsTo_disjoint_wand_extract_exists (R2 := memCredits 8)
          (Q := fun dq2 bs2 => ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2) hle1 hle2 hdisj)) ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ (∃ₛ dq2 : Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = 8⌝ ∗ ptsTo (ea + 8#64) dq2 bs2 ∗
              (ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) dq2 bs2 -∗ K bs1 bs2)) ∗
            (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
              regsOwn rb ∗ memCredits 8 ∗ memCredits 8 ∗ ptsTo ea dq1 bs1 ∗ Frame)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun dq2 => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun bs2 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hlen2 => ?_
      exact Entails.trans (by sep_perm) (hStepPair dq1 dq2 bs1 bs2 hlen1 hlen2)
    · refine Entails.trans (sepConj_mono_left _
        (ptsTo_disjoint_wand_extract_uninit (R2 := memCredits 8) hle1 hle2 hdisj)) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ea + 8#64) 8 ∗ _) ?_
      refine WpAtEff.materialize_uninit (ea + 8#64) 8 fun bs2 hlen2 => ?_
      have hSpec2 :
          (ptsTo ea dq1 bs1 -∗
            ∀ₛ bs2' : List (BitVec 8), ⌜bs2'.length = 8⌝ -∗ ptsTo (ea + 8#64) .full bs2' -∗ K bs1 bs2') ⊢
          (ptsTo ea dq1 bs1 -∗ ptsTo (ea + 8#64) .full bs2 -∗ K bs1 bs2) :=
        sepImp_mono Entails.rfl (Entails.trans (sepForall_elim _ bs2)
          (Entails.trans (pure_sepConj_intro_left hlen2 Entails.rfl) (sepImp_mp_symm _ _)))
      refine Entails.trans (by sep_perm :
          _ ⊢ (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
            regsOwn rb ∗ memCredits 8 ∗ memCredits 8 ∗ ptsTo ea dq1 bs1 ∗ ptsTo (ea + 8#64) .full bs2 ∗
            (ptsTo ea dq1 bs1 -∗
              ∀ₛ bs2' : List (BitVec 8), ⌜bs2'.length = 8⌝ -∗ ptsTo (ea + 8#64) .full bs2' -∗ K bs1 bs2') ∗ Frame)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hSpec2))))))))))
        (hStepPair dq1 .full bs1 bs2 hlen1 hlen2)
  have hDropDit1 :
      (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        regsOwn rb ∗ Frame ∗ (memCredits 8 ∗ ditOwn .discarded true) ∗
        ((∃ₛ dq1 : Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 8⌝ ∗ ptsTo ea dq1 bs1 ∗
            (ptsTo ea dq1 bs1 -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1)))
         ∨ₛ
         (ptsToUninit ea 8 ∗
            ∀ₛ bs1 : List (BitVec 8),
              ⌜bs1.length = 8⌝ -∗ ptsTo ea .full bs1 -∗
                ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1)))) ⊢
      (((∃ₛ dq1 : Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 8⌝ ∗ ptsTo ea dq1 bs1 ∗
            (ptsTo ea dq1 bs1 -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1)))
         ∨ₛ
         (ptsToUninit ea 8 ∗
            ∀ₛ bs1 : List (BitVec 8),
              ⌜bs1.length = 8⌝ -∗ ptsTo ea .full bs1 -∗
                ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1))) ∗
        (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ memCredits 8 ∗ Frame)) := by
    refine Entails.trans (by sep_perm :
        _ ⊢ ditOwn .discarded true ∗
          (((∃ₛ dq1 : Dfrac, ∃ₛ bs1 : List (BitVec 8),
              ⌜bs1.length = 8⌝ ∗ ptsTo ea dq1 bs1 ∗
              (ptsTo ea dq1 bs1 -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1)))
           ∨ₛ
           (ptsToUninit ea 8 ∗
              ∀ₛ bs1 : List (BitVec 8),
                ⌜bs1.length = 8⌝ -∗ ptsTo ea .full bs1 -∗
                  ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1))) ∗
          (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
            regsOwn rb ∗ memCredits 8 ∗ Frame))) ?_
    exact sepConj_elim_right (ditOwn .discarded true) _
  refine Entails.trans hDropDit1 ?_
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun dq1 => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun bs1 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hlen1 => ?_
    exact Entails.trans (by sep_perm) (hFromFirst dq1 bs1 hlen1)
  · refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit ea 8 ∗ _) ?_
    refine WpAtEff.materialize_uninit ea 8 fun bs1 hlen1 => ?_
    have hSpec1 :
        (∀ₛ bs1' : List (BitVec 8),
          ⌜bs1'.length = 8⌝ -∗ ptsTo ea .full bs1' -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1')) ⊢
        (ptsTo ea .full bs1 -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1)) :=
      Entails.trans (sepForall_elim _ bs1)
        (Entails.trans (pure_sepConj_intro_left hlen1 Entails.rfl) (sepImp_mp_symm _ _))
    refine Entails.trans (by sep_perm :
        _ ⊢ codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ memCredits 8 ∗ Frame ∗ ptsTo ea .full bs1 ∗
          (∀ₛ bs1' : List (BitVec 8),
            ⌜bs1'.length = 8⌝ -∗ ptsTo ea .full bs1' -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗ Load2 bs1'))) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ hSpec1))))))))
      (hFromFirst .full bs1 hlen1)

/-- Reusable single-store extractor for `WpAtEff`: converts `wpWritable` to `ptsToUninit` via
    `bupd`, executes `step_mem_write_uninit_ct_spend`, and applies the continuation wand. -/
private theorem wpAtEff_step_store_ir
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {w : MemW} {newBs : List (BitVec 8)}
    {ct0 effs : List _root_.Arm64.Effect}
    {K Frame : SepProp} {Qpost : BitVec 64 → SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (hlen : newBs.length = w.bytes)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs)
    (hCont : (effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗
        regsOwn rb' ∗ K ∗ Frame) ⊢ WpAtEff onExit nextPc Qpost) :
    (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
      regsOwn rb ∗ Frame ∗
      (memCredits w.bytes ∗ ditOwn .discarded true) ∗
      |==> (wpWritable arm64V4Arch.logic ea w.bytes ∗ (ptsTo ea .full newBs -∗ K))) ⊢
    WpAtEff onExit pc Qpost := by
  have hBupd1 :
      (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        regsOwn rb ∗ Frame ∗ (memCredits w.bytes ∗ ditOwn .discarded true) ∗
        |==> (wpWritable arm64V4Arch.logic ea w.bytes ∗ (ptsTo ea .full newBs -∗ K))) ⊢
      |==> (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCredits w.bytes) ∗
        (regsOwn rb ∗ ptsToUninit ea w.bytes) ∗ ((ptsTo ea .full newBs -∗ K) ∗ Frame)) := by
    have hStep1 :
        (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ Frame ∗ (memCredits w.bytes ∗ ditOwn .discarded true) ∗
          |==> (wpWritable arm64V4Arch.logic ea w.bytes ∗ (ptsTo ea .full newBs -∗ K))) ⊢
        |==> ((codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ memCredits w.bytes ∗ Frame) ∗
          (wpWritable arm64V4Arch.logic ea w.bytes ∗ (ptsTo ea .full newBs -∗ K))) := by
      refine Entails.trans (by sep_perm :
          _ ⊢ ditOwn .discarded true ∗ ((codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗
            ditOwn .discarded true ∗ regsOwn rb ∗ memCredits w.bytes ∗ Frame) ∗
            |==> (wpWritable arm64V4Arch.logic ea w.bytes ∗ (ptsTo ea .full newBs -∗ K)))) ?_
      exact Entails.trans (sepConj_elim_right (ditOwn .discarded true) _) (AtomSep.bupd_frame_l _ _)
    refine Entails.trans hStep1 ?_
    refine Entails.trans (AtomSep.bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (wpWritable_to_uninit_bupd ea w.bytes))) ?_
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    sep_perm
  refine Entails.trans hBupd1 (bupd_elim_wpAtEff ?_)
  have hR := wpAtEff_of_reachesEff (step_mem_write_uninit_ct_spend (onExit := onExit)
    (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := inst)
    (rb := rb) (rb' := rb') (dqDit := .discarded) (newBs := newBs) (ct0 := ct0) (effs := effs)
    halign hdec hsp heval heff)
  rw [hlen] at hR
  have hFramed :
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCredits w.bytes) ∗
        (regsOwn rb ∗ ptsToUninit ea w.bytes) ∗ ((ptsTo ea .full newBs -∗ K) ∗ Frame)) ⊢
      WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗
        (((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗ memSpent w.bytes) ∗
          (regsOwn rb' ∗ ptsTo ea .full newBs)) ∗ ((ptsTo ea .full newBs -∗ K) ∗ Frame))) :=
    Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hR)
        (Entails.trans (wpAtEff_frame ((ptsTo ea .full newBs -∗ K) ∗ Frame))
          (wpAtEff_mono fun _ => Entails.of_eq (sepConj_assoc _ _ _))))
  refine wpAtEff_bind_at hFramed ?_
  have hDrop :
      (((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗ memSpent w.bytes) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) ∗ ((ptsTo ea .full newBs -∗ K) ∗ Frame)) ⊢
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗
        regsOwn rb' ∗ K ∗ Frame) := by
    refine Entails.trans (by sep_perm :
        _ ⊢ memSpent w.bytes ∗ (effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
          ditOwn .discarded true ∗ regsOwn rb' ∗ (ptsTo ea .full newBs ∗ (ptsTo ea .full newBs -∗ K)) ∗ Frame)) ?_
    refine Entails.trans (sepConj_elim_right (memSpent w.bytes) _) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_symm _ _)))))
  exact Entails.trans hDrop hCont

/-- Reusable pair-store (`STP` 64-bit) extractor for `WpAtEff`: lifts the second 8B `wpWritable`
    across the first wand via `wpAtEff_ptsToWritable_disjoint_wand_extract_bupd`, merges both to
    `ptsToUninit ea 16`, executes `step_mem_write_uninit_ct_spend`, and splits back via `ptsTo_append`. -/
private theorem wpAtEff_step_stp64_ir
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {rt1 rt2 : Reg} {addr : AddrMode}
    {rb rb' : MachineRegs} {bs1 bs2 : List (BitVec 8)}
    {ct0 : List _root_.Arm64.Effect}
    {K Frame : SepProp} {Qpost : BitVec 64 → SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 addr))
    (hsp : checkMemSPAligned (.stp .W64 rt1 rt2 addr) rb = true)
    (hlen1 : bs1.length = 8) (hlen2 : bs2.length = 8)
    (heval : evalMemWrite? pc (.stp .W64 rt1 rt2 addr) rb = some (ea, bs1 ++ bs2, nextPc, rb'))
    (heff : evalMemWriteEff? (.stp .W64 rt1 rt2 addr) rb =
      some [.memWrite ea 8, .memWrite (ea + 8#64) 8])
    (hCont : (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
        ditOwn .discarded true ∗ regsOwn rb' ∗ K ∗ Frame) ⊢ WpAtEff onExit nextPc Qpost) :
    (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
      regsOwn rb ∗ Frame ∗
      (memCredits 8 ∗ ditOwn .discarded true) ∗
      |==> (wpWritable arm64V4Arch.logic ea 8 ∗
        (ptsTo ea .full bs1 -∗
          ((memCredits 8 ∗ ditOwn .discarded true) ∗
            |==> (wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗
              (ptsTo (ea + 8#64) .full bs2 -∗ K)))))) ⊢
    WpAtEff onExit pc Qpost := by
  have hBupdPre :
      (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        regsOwn rb ∗ Frame ∗ (memCredits 8 ∗ ditOwn .discarded true) ∗
        |==> (wpWritable arm64V4Arch.logic ea 8 ∗
          (ptsTo ea .full bs1 -∗
            ((memCredits 8 ∗ ditOwn .discarded true) ∗
              |==> (wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗
                (ptsTo (ea + 8#64) .full bs2 -∗ K)))))) ⊢
      |==> (ptsToWritable ea 8 ∗
        (ptsTo ea .full bs1 -∗ (memCredits 8 ∗
          |==> (ptsToWritable (ea + 8#64) 8 ∗ (ptsTo (ea + 8#64) .full bs2 -∗ K)))) ∗
        (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ memCredits 8 ∗ Frame)) := by
    refine Entails.trans (by sep_perm :
        _ ⊢ ditOwn .discarded true ∗ ((codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗
          ditOwn .discarded true ∗ regsOwn rb ∗ memCredits 8 ∗ Frame) ∗
          |==> (wpWritable arm64V4Arch.logic ea 8 ∗
            (ptsTo ea .full bs1 -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗
              |==> (wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗ (ptsTo (ea + 8#64) .full bs2 -∗ K))))))) ?_
    refine Entails.trans (sepConj_elim_right (ditOwn .discarded true) _) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    have hDropDit2 :
        (ptsTo ea .full bs1 -∗ ((memCredits 8 ∗ ditOwn .discarded true) ∗
          |==> (wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗ (ptsTo (ea + 8#64) .full bs2 -∗ K)))) ⊢
        (ptsTo ea .full bs1 -∗ (memCredits 8 ∗
          |==> (ptsToWritable (ea + 8#64) 8 ∗ (ptsTo (ea + 8#64) .full bs2 -∗ K)))) := by
      refine sepImp_mono Entails.rfl ?_
      change ((memCredits 8 ∗ ditOwn .discarded true) ∗
        |==> (ptsToWritable (ea + 8#64) 8 ∗ (ptsTo (ea + 8#64) .full bs2 -∗ K))) ⊢ _
      refine Entails.trans (by sep_perm : _ ⊢ ditOwn .discarded true ∗
        (memCredits 8 ∗ |==> (ptsToWritable (ea + 8#64) 8 ∗ (ptsTo (ea + 8#64) .full bs2 -∗ K)))) ?_
      exact sepConj_elim_right _ _
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hDropDit2)) ?_
    change ((codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        regsOwn rb ∗ memCredits 8 ∗ Frame) ∗
      (ptsToWritable ea 8 ∗ (ptsTo ea .full bs1 -∗ (memCredits 8 ∗
        |==> (ptsToWritable (ea + 8#64) 8 ∗ (ptsTo (ea + 8#64) .full bs2 -∗ K)))))) ⊢ _
    sep_perm
  refine Entails.trans hBupdPre (bupd_elim_wpAtEff ?_)
  let RestPre : SepProp :=
    codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
      regsOwn rb ∗ memCredits 8 ∗ Frame
  have hBody :
      (RestPre ∗ (ptsToWritable ea 8 ∗ memCredits 8 ∗ ptsToWritable (ea + 8#64) 8 ∗
        (ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K)))) ⊢
      WpAtEff onExit pc Qpost := by
    have hMerge :
        (RestPre ∗ (ptsToWritable ea 8 ∗ memCredits 8 ∗ ptsToWritable (ea + 8#64) 8 ∗
          (ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K)))) ⊢
        |==> ((codeAt pc (leBytes32 word) ∗
            (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCredits 16) ∗
            (regsOwn rb ∗ ptsToUninit ea 16)) ∗
          ((ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K)) ∗ Frame)) := by
      have hCred : (memCredits 8 ∗ memCredits 8) = memCredits 16 := (memCredits_add 8 8).symm
      refine Entails.trans (by dsimp only [RestPre]; sep_perm :
          _ ⊢ (ptsToWritable ea 8 ∗ ptsToWritable (ea + 8#64) 8) ∗
            (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
              regsOwn rb ∗ (memCredits 8 ∗ memCredits 8) ∗
              (ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K)) ∗ Frame)) ?_
      refine Entails.trans (sepConj_mono_left _ (wpWritable_pair8_to_uninit16 ea)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      rw [hCred]; sep_perm
    refine Entails.trans hMerge (bupd_elim_wpAtEff ?_)
    have hR := wpAtEff_of_reachesEff (step_mem_write_uninit_ct_spend (onExit := onExit)
      (pc := pc) (nextPc := nextPc) (ea := ea) (word := word)
      (inst := .stp .W64 rt1 rt2 addr) (rb := rb) (rb' := rb') (dqDit := .discarded)
      (newBs := bs1 ++ bs2) (ct0 := ct0) (effs := [.memWrite ea 8, .memWrite (ea + 8#64) 8])
      halign hdec hsp heval heff)
    have hLen16 : (bs1 ++ bs2).length = 16 := by simp [hlen1, hlen2]
    rw [hLen16] at hR
    have hFramed :
        ((codeAt pc (leBytes32 word) ∗
            (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCredits 16) ∗
            (regsOwn rb ∗ ptsToUninit ea 16)) ∗
          ((ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K)) ∗ Frame)) ⊢
        WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗
          (((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
              ditOwn .discarded true ∗ memSpent 16) ∗
            (regsOwn rb' ∗ ptsTo ea .full (bs1 ++ bs2))) ∗
            ((ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K)) ∗ Frame))) :=
      Entails.trans (sepConj_mono_left _ hR)
        (Entails.trans (wpAtEff_frame ((ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K)) ∗ Frame))
          (wpAtEff_mono fun _ => Entails.of_eq (sepConj_assoc _ _ _)))
    refine wpAtEff_bind_at hFramed ?_
    have hSplitPts : ptsTo ea .full (bs1 ++ bs2) = (ptsTo ea .full bs1 ∗ ptsTo (ea + 8#64) .full bs2) := by
      simpa [hlen1] using AtomSep.ptsTo_append (addr := ea) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)
    rw [hSplitPts]
    have hApplyWands :
        (((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
            ditOwn .discarded true ∗ memSpent 16) ∗
          (regsOwn rb' ∗ (ptsTo ea .full bs1 ∗ ptsTo (ea + 8#64) .full bs2))) ∗
          ((ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K)) ∗ Frame)) ⊢
        |==> (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
          ditOwn .discarded true ∗ regsOwn rb' ∗ K ∗ Frame) := by
      refine Entails.trans (by sep_perm :
          _ ⊢ memSpent 16 ∗ ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
            ditOwn .discarded true ∗ regsOwn rb' ∗ ptsTo (ea + 8#64) .full bs2 ∗ Frame) ∗
            (ptsTo ea .full bs1 ∗ (ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K))))) ?_
      refine Entails.trans (sepConj_elim_right (memSpent 16) _) ?_
      refine Entails.trans (sepConj_mono_right _ (sepImp_mp_symm _ _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      refine Entails.trans (by sep_perm :
          _ ⊢ effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
            ditOwn .discarded true ∗ regsOwn rb' ∗
            (ptsTo (ea + 8#64) .full bs2 ∗ (ptsTo (ea + 8#64) .full bs2 -∗ K)) ∗ Frame) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_symm _ _)))))
    exact Entails.trans hApplyWands (bupd_elim_wpAtEff hCont)
  have hContWand :
      RestPre ⊢ ((ptsToWritable ea 8 ∗ memCredits 8 ∗ ptsToWritable (ea + 8#64) 8 ∗
        (ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + 8#64) .full bs2 -∗ K))) -∗ WpAtEff onExit pc Qpost) :=
    sepImp_intro hBody
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hContWand)) ?_
  exact wpAtEff_ptsToWritable_disjoint_wand_extract_bupd
    (R2 := memCredits 8) (Q := ptsTo (ea + 8#64) .full bs2 -∗ K)
    hlen1 (by decide) (by decide) (disjoint_ea_add8 ea)

/-- Compiled 24-byte AArch64 machine code for `fieldFromBytesCt` (from `CtCert1.fieldFromBytesCt_l0`). -/
@[expose] def fieldFromBytesCt_bytes : List (BitVec 8) :=
  leBytes32 0xa9412428#32 ++
  leBytes32 0x3dc00020#32 ++
  leBytes32 0x3d800000#32 ++
  leBytes32 0x9240f929#32 ++
  leBytes32 0xa9012408#32 ++
  leBytes32 0xd65f03c0#32

/-- Pure hardware trace compiler for `fieldFromBytesCt`: maps the 7-effect IR trace delta into the
    exact 12-effect compiled AArch64 hardware trace (64B exact memory traffic). -/
@[expose] def fieldFromBytesCt_hwTrace (entry : BitVec 64) :
    List _root_.Arm64.Effect → List _root_.Arm64.Effect
  | [.pc _, .memRead a1 8, .memRead a2 8, .memRead a3 16,
     .memWrite a4 16, .memWrite a5 8, .memWrite a6 8] =>
      [.pc entry, .memRead a1 8, .memRead a2 8,
       .pc (entry + 4#64), .memRead a3 16,
       .pc (entry + 8#64), .memWrite a4 16,
       .pc (entry + 12#64),
       .pc (entry + 16#64), .memWrite a5 8, .memWrite a6 8,
       .pc (entry + 20#64)]
  | _ => List.replicate 12 (.pc entry)

/-- Every hardware trace produced by `fieldFromBytesCt_hwTrace` has exact length `12`. -/
theorem fieldFromBytesCt_hwTrace_length (entry : BitVec 64) (d : List _root_.Arm64.Effect) :
    (fieldFromBytesCt_hwTrace entry d).length = 12 := by
  unfold fieldFromBytesCt_hwTrace
  split <;> rfl

/-- Persistent context for `fieldFromBytesCt` at `entry`. -/
abbrev fieldFromBytesCt_ctx (entry : BitVec 64) : SepProp :=
  codeAt entry fieldFromBytesCt_bytes ∗ effectsIgnored

/-- Masked 32-byte specification output of `fieldFromBytesCt`: copies bytes `0..30` and clears
    bit 255 (`byte 31 &&& 0x7f`). -/
@[expose] def fieldFromBytesSpec (srcBs : List (BitVec 8)) : List (BitVec 8) :=
  leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++
  leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0) ++
  leBytes64 (word64OfBytesLE ((srcBs.drop 24).take 8) 0 &&& 0x7fffffffffffffff#64)

/-- `fieldFromBytesSpec` always produces exactly `32` bytes. -/
theorem fieldFromBytesSpec_length (srcBs : List (BitVec 8)) :
    (fieldFromBytesSpec srcBs).length = 32 := by
  simp [fieldFromBytesSpec, leBytes128, leBytes64]

private theorem ldp64_read_words (bs1 bs2 : List (BitVec 8)) (h1 : bs1.length = 8) :
    word64OfBytesLE (bs1 ++ bs2) 0 = word64OfBytesLE bs1 0 ∧
    word64OfBytesLE (bs1 ++ bs2) 8 = word64OfBytesLE bs2 0 := by
  rcases bs1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [word64OfBytesLE, word32OfBytesLE]

private theorem ldp64_eval_finish_x8x9 (pc : BitVec 64) (rb : MachineRegs)
    (bs1 bs2 : List (BitVec 8)) (h1 : bs1.length = 8) :
    evalMemReadFinish? pc (.ldp .W64 false .x8 .x9 (.Offset .x1 16#64)) rb (bs1 ++ bs2) =
      some (pc + 4#64, { rb with x8 := word64OfBytesLE bs1 0, x9 := word64OfBytesLE bs2 0 }) := by
  have ⟨hW1, hW2⟩ := ldp64_read_words bs1 bs2 h1
  unfold evalMemReadFinish?
  dsimp only [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure, MemWidth.bytes]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hW1, hW2]
  generalize word64OfBytesLE bs1 0 = a
  generalize word64OfBytesLE bs2 0 = b
  rfl

private theorem ldrSimd_q0_eval_finish (pc nextPc : BitVec 64) (rb : MachineRegs) (bs0 : List (BitVec 8))
    (hNext : pc + 4#64 = nextPc) :
    evalMemReadFinish? pc (.ldrSimd .Q128 0#5 (.Offset .x1 0#64)) rb bs0 =
      some (nextPc, rb.writeVReg128 0#5 (word128OfBytesLE bs0 0)) := by
  subst hNext; rfl

private theorem wpWritable_arm64_eq (ea : BitVec 64) (n : Nat) :
    wpWritable arm64V4Arch.logic ea n = ptsToWritable ea n := rfl

private theorem ipm_sepConj_eq (P Q : SepProp) :
    @IpmLogic.sepConj SepProp arm64V4Arch.logic P Q = (P ∗ Q) := rfl
private theorem ipm_sepOr_eq (P Q : SepProp) :
    @IpmLogic.sepOr SepProp arm64V4Arch.logic P Q = (P ∨ₛ Q) := rfl
private theorem ipm_sepImp_eq (P Q : SepProp) :
    @IpmLogic.sepImp SepProp arm64V4Arch.logic P Q = (P -∗ Q) := rfl
private theorem ipm_pure_eq (P : Prop) :
    @IpmLogic.pure SepProp arm64V4Arch.logic P = ⌜P⌝ := rfl
private theorem ipm_sepExistsT_eq {α : Type} (Φ : α → SepProp) :
    @IpmLogic.sepExistsT SepProp arm64V4Arch.logic α Φ = (∃ₛ x, Φ x) := rfl
private theorem ipm_sepForallT_eq {α : Type} (Φ : α → SepProp) :
    @IpmLogic.sepForallT SepProp arm64V4Arch.logic α Φ = (∀ₛ x, Φ x) := rfl
private theorem ipm_ptsTo_eq (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    @IpmLogic.ptsTo SepProp arm64V4Arch.logic a dq bs = ptsTo a dq bs := rfl
private theorem ipm_ptsToUninit_eq (a : BitVec 64) (n : Nat) :
    @IpmLogic.ptsToUninit SepProp arm64V4Arch.logic a n = ptsToUninit a n := rfl
private theorem ipm_bupd_eq (P : SepProp) :
    @IpmLogic.bupd SepProp arm64V4Arch.logic P = |==> P := rfl

private theorem perm_step0_ctx (C0 C1 C2 C3 C4 C5 E R S T D K : SepProp) :
    (((C0 ∗ C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5) ∗ E ∗ R ∗ S ∗ T ∗ D) ∗ K) ⊢
      (C0 ∗ E ∗ T ∗ D ∗ R ∗ (C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ S) ∗ K) := by
  sep_perm

private theorem perm_step_ctx (E T D R K C F : SepProp) :
    (E ∗ T ∗ D ∗ R ∗ K ∗ (C ∗ F)) ⊢
      (C ∗ E ∗ T ∗ D ∗ R ∗ F ∗ K) := by
  sep_perm

private theorem wpAtEff_step_pure_frame
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {ct0 : List _root_.Arm64.Effect}
    {K Frame : SepProp} {Qpost : BitVec 64 → SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true)
    (hdit_pres : ∀ s : _root_.Arm64.State, (execInstPure inst s).dit = s.dit)
    (hCont : (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn .discarded true ∗
      regsOwn rb' ∗ K ∗ Frame) ⊢ WpAtEff onExit nextPc Qpost)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ regsOwn rb ∗ K ∗
      (codeAt pc (leBytes32 word) ∗ Frame)) ⊢ WpAtEff onExit pc Qpost := by
  have hStep := wpAtEff_of_reachesEff (step_pure_ct (onExit := onExit)
    (pc := pc) (nextPc := nextPc) (word := word) (inst := inst)
    (rb := rb) (rb' := rb') (dq := .discarded) (ct0 := ct0) halign hdec heval hpure hdit_pres hcpu)
  have hFramed :
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ regsOwn rb ∗ K ∗
        (codeAt pc (leBytes32 word) ∗ Frame)) ⊢
      WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗
        (((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn .discarded true) ∗ regsOwn rb') ∗ (K ∗ Frame))) :=
    Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hStep)
        (Entails.trans (wpAtEff_frame (K ∗ Frame)) (wpAtEff_mono fun _ => Entails.of_eq (sepConj_assoc _ _ _))))
  exact wpAtEff_bind_at hFramed (Entails.trans (by sep_perm) hCont)

/-- **CLOSED ZERO-HYPOTHESIS INHABITANT**: `Arm64FnLowerSoundTraced` for all 6 compiled AArch64
    instructions of `fieldFromBytesCt` (`LDP`, `LDR Q0`, `STR Q0`, `AND`, `STP`, `RET`) against
    `CtCert1.fieldFromBytesCt_l1`! -/
theorem fieldFromBytesCt_lowerSoundTraced
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec) :
    Arm64FnLowerSoundTraced onExit (fieldFromBytesCt_ctx entry) envCtx cfg callRec callInd
      entry (CallSig.c 2 0 0 .sysv) (fun _ => True)
      (fieldFromBytesCt_hwTrace entry) fieldFromBytesCt_l1 := by
  intro rb cap ct0 P post tailPost _hsp _hcap hWp
  refine reachesEff_of_wpAtEff ?_
  have h1 := hWp (fun _ => 0#64) trivial
  have hArgsEq : ((CallSig.c 2 0 0 .sysv).readArgs rb).map ctAbiValToV4Val =
      [Val.int .w64 rb.x0, Val.int .w64 rb.x1] := rfl
  rw [hArgsEq] at h1
  have hAll : fieldFromBytesCt_l1.allocas = [] := rfl
  rw [hAll, midAllocaRes_arm64_eq] at h1
  dsimp only [allocaRes, allocaResAux] at h1
  have hUnfold := Entails.trans
    (Entails.trans (by sep_perm :
        (fieldFromBytesCt_ctx entry ∗ ditOwn .discarded true ∗ P) ⊢
        (fieldFromBytesCt_ctx entry ∗ ditOwn .discarded true ∗ emp ∗ P)) h1)
    (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 _ [])
  dsimp only [wpTracedBlockStep, effStep, fieldFromBytesCt_l1, arm64TracedArch,
    List.getElem?_cons_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
    wpTracedOps, wpTracedOp, wpTracedTerm, envGetList, envGet, argAt, evalCorePureOp, evalBinOp,
    BinOp.isDiv, Val.as64, Val.as128, Val.asInt, Val.decodeLE, Val.encodeLE, MemW.bytes,
    List.map, List.getD, Option.getD, arm64V5LeakToEffects?] at hUnfold
  simp only [wpWritable_arm64_eq, ipm_sepConj_eq, ipm_sepOr_eq, ipm_sepImp_eq, ipm_pure_eq,
    ipm_sepExistsT_eq, ipm_sepForallT_eq, ipm_ptsTo_eq, ipm_ptsToUninit_eq, ipm_bupd_eq,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte] at hUnfold
  dsimp only [arm64V4Arch, arm64EmitLeak, MemW.bytes] at hUnfold
  have hCode0 : codeAt entry fieldFromBytesCt_bytes ⊢ codeAt entry (leBytes32 0xa9412428#32) := by
    simpa [BitVec.add_zero] using codeAt_word_of_slice (base := entry) (bs := fieldFromBytesCt_bytes)
      (off := 0) (w := 0xa9412428#32) (by decide) (by decide) (by decide)
  have hCode4 : codeAt entry fieldFromBytesCt_bytes ⊢ codeAt (entry + 4#64) (leBytes32 0x3dc00020#32) :=
    codeAt_word_of_slice (base := entry) (bs := fieldFromBytesCt_bytes) (off := 4) (w := 0x3dc00020#32)
      (by decide) (by decide) (by decide)
  have hCode8 : codeAt entry fieldFromBytesCt_bytes ⊢ codeAt (entry + 8#64) (leBytes32 0x3d800000#32) :=
    codeAt_word_of_slice (base := entry) (bs := fieldFromBytesCt_bytes) (off := 8) (w := 0x3d800000#32)
      (by decide) (by decide) (by decide)
  have hCode12 : codeAt entry fieldFromBytesCt_bytes ⊢ codeAt (entry + 12#64) (leBytes32 0x9240f929#32) :=
    codeAt_word_of_slice (base := entry) (bs := fieldFromBytesCt_bytes) (off := 12) (w := 0x9240f929#32)
      (by decide) (by decide) (by decide)
  have hCode16 : codeAt entry fieldFromBytesCt_bytes ⊢ codeAt (entry + 16#64) (leBytes32 0xa9012408#32) :=
    codeAt_word_of_slice (base := entry) (bs := fieldFromBytesCt_bytes) (off := 16) (w := 0xa9012408#32)
      (by decide) (by decide) (by decide)
  have hCode20 : codeAt entry fieldFromBytesCt_bytes ⊢ codeAt (entry + 20#64) (leBytes32 0xd65f03c0#32) :=
    codeAt_word_of_slice (base := entry) (bs := fieldFromBytesCt_bytes) (off := 20) (w := 0xd65f03c0#32)
      (by decide) (by decide) (by decide)
  have hCodeAll : codeAt entry fieldFromBytesCt_bytes ⊢
      (codeAt entry (leBytes32 0xa9412428#32) ∗
       codeAt (entry + 4#64) (leBytes32 0x3dc00020#32) ∗
       codeAt (entry + 8#64) (leBytes32 0x3d800000#32) ∗
       codeAt (entry + 12#64) (leBytes32 0x9240f929#32) ∗
       codeAt (entry + 16#64) (leBytes32 0xa9012408#32) ∗
       codeAt (entry + 20#64) (leBytes32 0xd65f03c0#32)) := by
    have hD := Entails.of_eq (pers_dup (codeAt entry fieldFromBytesCt_bytes))
    exact Entails.trans hD (sepConj_mono hCode0
      (Entails.trans hD (sepConj_mono hCode4
        (Entails.trans hD (sepConj_mono hCode8
          (Entails.trans hD (sepConj_mono hCode12
            (Entails.trans hD (sepConj_mono hCode16 hCode20)))))))))
  have hCtxDup : fieldFromBytesCt_ctx entry ⊢ (fieldFromBytesCt_ctx entry ∗ fieldFromBytesCt_ctx entry) :=
    Entails.of_eq (pers_dup _)
  have hDitDup : ditOwn .discarded true ⊢ (ditOwn .discarded true ∗ ditOwn .discarded true) :=
    Entails.of_eq (pers_dup _)
  -- Peel `hUnfold` and drop the initial `blockEntry 0` `ditOwn` copy
  have hCtxExpand : fieldFromBytesCt_ctx entry ⊢
      ((codeAt entry (leBytes32 0xa9412428#32) ∗
        codeAt (entry + 4#64) (leBytes32 0x3dc00020#32) ∗
        codeAt (entry + 8#64) (leBytes32 0x3d800000#32) ∗
        codeAt (entry + 12#64) (leBytes32 0x9240f929#32) ∗
        codeAt (entry + 16#64) (leBytes32 0xa9012408#32) ∗
        codeAt (entry + 20#64) (leBytes32 0xd65f03c0#32)) ∗ effectsIgnored) :=
    sepConj_mono_left effectsIgnored hCodeAll
  refine Entails.trans
    (sepConj_mono (Entails.trans hCtxDup (sepConj_mono_left _ hCtxExpand))
      (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono hDitDup Entails.rfl))))) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ((codeAt entry (leBytes32 0xa9412428#32) ∗
        codeAt (entry + 4#64) (leBytes32 0x3dc00020#32) ∗
        codeAt (entry + 8#64) (leBytes32 0x3d800000#32) ∗
        codeAt (entry + 12#64) (leBytes32 0x9240f929#32) ∗
        codeAt (entry + 16#64) (leBytes32 0xa9012408#32) ∗
        codeAt (entry + 20#64) (leBytes32 0xd65f03c0#32)) ∗
        effectsIgnored ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗
        (fieldFromBytesCt_ctx entry ∗ ditOwn .discarded true ∗ P)) ?_
  refine Entails.trans (sepConj_mono_right _ (Entails.trans hUnfold (sepConj_elim_right _ _))) ?_
  clear hUnfold h1 hArgsEq hAll
  -- Step 1: `LDP x8, x9, [x1, #16]` at `entry + 0`
  refine Entails.trans (perm_step0_ctx _ _ _ _ _ _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_ldp64_ir (pc := entry) (nextPc := entry + 4#64) (ea := rb.x1 + 16#64)
    (word := 0xa9412428#32) (rt1 := .x8) (rt2 := .x9) (addr := .Offset .x1 16#64)
    (rb := rb) (rb' := fun bs1 bs2 => { rb with x8 := word64OfBytesLE bs1 0, x9 := word64OfBytesLE bs2 0 })
    (ct0 := ct0)
    halign (by decide) rfl
    (by simp [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr])
    (fun bs1 bs2 hlen1 _ => ldp64_eval_finish_x8x9 entry rb bs1 bs2 hlen1)
    (by simp [evalMemReadEff?, evalAddrModePure, pairMemWidth, MachineRegs.readReg64, MachineRegs.readGpr])
    fun bs1 bs2 hlen1 hlen2 => ?_
  -- Step 2: `LDR q0, [x1]` at `entry + 4`
  let rb1 : MachineRegs := { rb with x8 := word64OfBytesLE bs1 0, x9 := word64OfBytesLE bs2 0 }
  let ct1 : List _root_.Arm64.Effect := ct0 ++ [.pc entry, .memRead (rb.x1 + 16#64) 8, .memRead ((rb.x1 + 16#64) + 8#64) 8]
  refine Entails.trans (perm_step_ctx _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_load_ir (pc := entry + 4#64) (nextPc := entry + 8#64) (ea := rb.x1)
    (word := 0x3dc00020#32) (inst := .ldrSimd .Q128 0#5 (.Offset .x1 0#64))
    (rb := rb1) (rb' := fun bs0 => rb1.writeVReg128 0#5 (word128OfBytesLE bs0 0))
    (w := .w128) (ct0 := ct1) (effs := [.memRead rb.x1 16])
    (align4_add halign 1) (by decide) rfl
    (by simp [evalMemReadAddr?, evalAddrModePure, rb1, MachineRegs.readReg64, MachineRegs.readGpr, SimdMemSize.bytes])
    (fun bs0 _ => ldrSimd_q0_eval_finish (entry + 4#64) (entry + 8#64) rb1 bs0 (by bv_omega))
    (by simp [evalMemReadEff?, evalAddrModePure, rb1, MachineRegs.readReg64, MachineRegs.readGpr, SimdMemSize.bytes])
    rfl fun bs0 hlen0 => ?_
  -- Step 3: `STR q0, [x0]` at `entry + 8`
  let rb2 : MachineRegs := rb1.writeVReg128 0#5 (word128OfBytesLE bs0 0)
  let ct2 : List _root_.Arm64.Effect := ct1 ++ [.pc (entry + 4#64), .memRead rb.x1 16]
  have hReadQ0 : rb2.readVReg128 0#5 = word128OfBytesLE bs0 0 := by
    simp [rb2, MachineRegs.readVReg128, MachineRegs.writeVReg128, SimdRegs.read, SimdRegs.write]
  refine Entails.trans (perm_step_ctx _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_store_ir (pc := entry + 8#64) (nextPc := entry + 12#64) (ea := rb.x0)
    (word := 0x3d800000#32) (inst := .strSimd .Q128 0#5 (.Offset .x0 0#64))
    (rb := rb2) (rb' := rb2) (w := .w128) (newBs := leBytes128 (word128OfBytesLE bs0 0))
    (ct0 := ct2) (effs := [.memWrite rb.x0 16])
    (align4_add halign 2) (by decide) rfl
    (by simp [leBytes128, MemW.bytes])
    (by
      have hPc12 : (entry + 8#64) + 4#64 = entry + 12#64 := by bv_omega
      simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeSimdSizedPure, rb2, rb1,
        MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeVReg128,
        MachineRegs.readVReg128, SimdRegs.read, SimdRegs.write, hPc12])
    (by simp [evalMemWriteEff?, evalAddrModePure, rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeVReg128, SimdMemSize.bytes])
    ?_
  -- Step 4: `AND x9, x9, #0x7fffffffffffffff` at `entry + 12`
  let v8 : BitVec 64 := word64OfBytesLE bs1 0
  let v9m : BitVec 64 := word64OfBytesLE bs2 0 &&& 0x7fffffffffffffff#64
  let rb3 : MachineRegs := { rb2 with x9 := v9m }
  let ct3 : List _root_.Arm64.Effect := ct2 ++ [.pc (entry + 8#64), .memWrite rb.x0 16]
  have hAndEval : evalPureInstr? (entry + 12#64)
      (.logicalImm .W64 .AND .x9 .x9 0x7fffffffffffffff#64) rb2 =
      some (entry + 16#64, rb3) := by
    have hPc16 : (entry + 12#64) + 4#64 = entry + 16#64 := by bv_omega
    eff_eval
    simp [rb3, rb2, rb1, v9m, hPc16, MachineRegs.writeVReg128, MachineRegs.writeGpr, MachineRegs.readGpr]
  refine wpAtEff_step_pure_frame (pc := entry + 12#64) (nextPc := entry + 16#64)
    (word := 0x9240f929#32) (inst := .logicalImm .W64 .AND .x9 .x9 0x7fffffffffffffff#64)
    (rb := rb2) (rb' := rb3) (ct0 := ct3) (align4_add halign 3) (by decide) hAndEval (by decide) (fun _ => rfl) ?_
  -- Step 5: `STP x8, x9, [x0, #16]` at `entry + 16`
  let ct4 : List _root_.Arm64.Effect := ct3 ++ [.pc (entry + 12#64)]
  refine Entails.trans (perm_step_ctx _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_stp64_ir (pc := entry + 16#64) (nextPc := entry + 20#64) (ea := rb.x0 + 16#64)
    (word := 0xa9012408#32) (rt1 := .x8) (rt2 := .x9) (addr := .Offset .x0 16#64)
    (rb := rb3) (rb' := rb3) (bs1 := leBytes64 v8) (bs2 := leBytes64 v9m) (ct0 := ct4)
    (align4_add halign 4) (by decide) rfl
    (by simp [leBytes64]) (by simp [leBytes64])
    (by
      have hPc20 : (entry + 16#64) + 4#64 = entry + 20#64 := by bv_omega
      simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
        rb3, rb2, rb1, v8, v9m, hPc20, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeVReg128])
    (by simp [evalMemWriteEff?, evalAddrModePure, pairMemWidth, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeVReg128])
    ?_
  -- Step 6: `RET` at `entry + 20`
  let ct5 : List _root_.Arm64.Effect := ct4 ++ [.pc (entry + 16#64), .memWrite (rb.x0 + 16#64) 8, .memWrite ((rb.x0 + 16#64) + 8#64) 8]
  let irDelta : List _root_.Arm64.Effect :=
    [.pc 0#64, .memRead (rb.x1 + 16#64) 8, .memRead ((rb.x1 + 16#64) + 8#64) 8, .memRead rb.x1 16,
     .memWrite rb.x0 16, .memWrite (rb.x0 + 16#64) 8, .memWrite ((rb.x0 + 16#64) + 8#64) 8]
  have hStep6 := wpAtEff_of_reachesEff (step_ret_ct (onExit := onExit)
    (pc := entry + 20#64) (word := 0xd65f03c0#32) (rn := .x30) (rb := rb3)
    (dq := .discarded) (ct0 := ct5) (align4_add halign 5) (by decide))
  have hStripBupd :
      (effectsIgnored ∗ ctTraceOwn ct5 ∗ ditOwn .discarded true ∗ regsOwn rb3 ∗
        |==> (emp ∗ post [] irDelta) ∗ (codeAt (entry + 20#64) (leBytes32 0xd65f03c0#32) ∗ StackBelow rb.sp cap)) ⊢
      |==> ((codeAt (entry + 20#64) (leBytes32 0xd65f03c0#32) ∗
          (effectsIgnored ∗ ctTraceOwn ct5 ∗ ditOwn .discarded true) ∗ regsOwn rb3) ∗
        (StackBelow rb.sp cap ∗ post [] irDelta)) := by
    refine Entails.trans (by sep_perm :
        _ ⊢ (codeAt (entry + 20#64) (leBytes32 0xd65f03c0#32) ∗
          effectsIgnored ∗ ctTraceOwn ct5 ∗ ditOwn .discarded true ∗ regsOwn rb3 ∗ StackBelow rb.sp cap) ∗
          |==> (emp ∗ post [] irDelta)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    rw [emp_sepConj]; sep_perm
  refine Entails.trans hStripBupd (bupd_elim_wpAtEff ?_)
  refine Entails.trans (sepConj_mono_left _ hStep6) (Entails.trans (wpAtEff_frame _) (wpAtEff_mono fun pc' => ?_))
  have hRetPc : rb3.readReg64 .x30 = rb.x30 := rfl
  rw [hRetPc, sepConj_assoc]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ rb3)
  have hPres : CalleeSavedPreservedFor .sysv rb rb3 := by
    change CalleeSavedPreserved rb rb3
    constructor <;> rfl
  refine pure_sepConj_intro_left hPres ?_
  have hTrEq : ct5 ++ [.pc (entry + 20#64)] = ct0 ++ fieldFromBytesCt_hwTrace entry irDelta := by
    simp [ct5, ct4, ct3, ct2, ct1, irDelta, fieldFromBytesCt_hwTrace, List.append_assoc]
  rw [hTrEq]
  refine Entails.trans (by sep_perm :
      _ ⊢ effectsIgnored ∗ (regsOwn rb3 ∗ StackBelow rb.sp cap ∗
        (ctTraceOwn (ct0 ++ fieldFromBytesCt_hwTrace entry irDelta) ∗ ditOwn .discarded true ∗
          post [] irDelta))) ?_
  refine Entails.trans (sepConj_elim_right effectsIgnored _) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ irDelta)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _))

/-- Exact 7-effect IR trace delta of `fieldFromBytesCt_l1` (depends strictly on public `(dst, src)`). -/
@[expose] def fieldFromBytesCt_irDelta (dst src : BitVec 64) : List _root_.Arm64.Effect :=
  [.pc 0#64, .memRead (src + 16#64) 8, .memRead ((src + 16#64) + 8#64) 8, .memRead src 16,
   .memWrite dst 16, .memWrite (dst + 16#64) 8, .memWrite ((dst + 16#64) + 8#64) 8]

/-- Exact 12-effect compiled AArch64 CT trace delta of `fieldFromBytesCt` at `entry` (`64`B mem). -/
@[expose] def fieldFromBytesCt_hwDelta (entry dst src : BitVec 64) : List _root_.Arm64.Effect :=
  fieldFromBytesCt_hwTrace entry (fieldFromBytesCt_irDelta dst src)

/-- Exact memory-access byte count of `fieldFromBytesCt_hwDelta` (`64` bytes). -/
theorem fieldFromBytesCt_hwDelta_memBytes (entry dst src : BitVec 64) :
    AsmCore.memAccessBytes (fieldFromBytesCt_hwDelta entry dst src) = 64 := by
  simp [fieldFromBytesCt_hwDelta, fieldFromBytesCt_hwTrace, fieldFromBytesCt_irDelta,
    AsmCore.memAccessBytes]

/-- `fieldFromBytesCt_hwDelta` is clean under `AsmCore.ctTrace?`. -/
theorem fieldFromBytesCt_hwDelta_clean (entry dst src : BitVec 64) :
    AsmCore.ctTrace? (fieldFromBytesCt_hwDelta entry dst src) =
      some (fieldFromBytesCt_hwDelta entry dst src) := by
  simp [fieldFromBytesCt_hwDelta, fieldFromBytesCt_hwTrace, fieldFromBytesCt_irDelta,
    AsmCore.ctTrace?, AsmCore.ctEffect?]

/-- Pure V5 trace-threaded `wpTracedFn` proof for `fieldFromBytesCt_l1` with exact `memCredits 64`
    (ZERO Shallow V4 `Origins`/`MemState`). -/
theorem fieldFromBytesCt_wpTracedFn_exact
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (dst src : BitVec 64) (dq : Dfrac) (dst0 srcBs : List (BitVec 8))
    (hDstLen : dst0.length = 32) (hSrcLen : srcBs.length = 32) :
    (ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ memCredits 64 ∗ ditOwn .discarded true) ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd fieldFromBytesCt_l1 ab
        (fun rets delta =>
          |==> (emp ∗ ⌜delta = fieldFromBytesCt_irDelta dst src⌝ ∗
            ⌜rets = []⌝ ∗ ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))
        (fun rets delta =>
          |==> (emp ∗ ⌜delta = fieldFromBytesCt_irDelta dst src⌝ ∗
            ⌜rets = []⌝ ∗ ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))
        onExit [.int .w64 dst, .int .w64 src] [] := by
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ memCredits 64) ∗ ditOwn .discarded true) ?_
  refine arm64WpTracedBlock_enter_dit hCallMono rfl ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)
  -- Load 1: `src + 16`, 8B (`64 = 8 + 56`)
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo src dq srcBs ∗ memCredits (8 + 56) ∗ ditOwn .discarded true ∗ ptsTo dst .full dst0) ?_
  refine arm64WpTracedOps_load_slice_credits (w := .w64) (base := src) (off := 16) (restCred := 56)
    rfl (by simp [MemW.bytes]; omega) ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)
  -- Load 2: `(src + 16) + 8 = src + 24`, 8B (`56 = 8 + 48`)
  have hSrc24 : (src + 16#64) + 8#64 = src + BitVec.ofNat 64 24 := by bv_omega
  refine arm64WpTracedOps_load_slice_credits (w := .w64) (base := src) (off := 24) (restCred := 48)
    (by simpa [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt] using hSrc24)
    (by simp [MemW.bytes]; omega) ?_
  -- Load 3: `src + 0`, 16B (`48 = 16 + 32`)
  refine arm64WpTracedOps_load_slice_credits (w := .w128) (base := src) (off := 0) (restCred := 32)
    (by simp [envGet, Val.as64]) (by simp [MemW.bytes]; omega) ?_
  -- Store 1: `dst + 0`, 16B (`32 = 16 + 16`)
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo dst .full dst0 ∗ memCredits (16 + 16) ∗ ditOwn .discarded true ∗ ptsTo src dq srcBs) ?_
  refine arm64WpTracedOps_store_slice_credits (w := .w128) (base := dst) (off := 0) (restCred := 16)
    (by simp [envGet, Val.as64]) rfl (by simp [MemW.bytes]; omega) ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl
    (arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)))
  -- Store 2: `dst + 16`, 8B (`16 = 8 + 8`)
  refine arm64WpTracedOps_store_slice_credits (w := .w64) (base := dst) (off := 16) (restCred := 8)
    (by simp [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt])
    rfl (by simp [Val.encodeLE, leBytes128, MemW.bytes, hDstLen]) ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)
  -- Store 3: `(dst + 16) + 8 = dst + 24`, 8B (`8 = 8 + 0`)
  have hDst24 : (dst + 16#64) + 8#64 = dst + BitVec.ofNat 64 24 := by bv_omega
  refine arm64WpTracedOps_store_slice_credits (w := .w64) (base := dst) (off := 24) (restCred := 0)
    (by simpa [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt] using hDst24)
    rfl (by simp [Val.encodeLE, leBytes128, leBytes64, MemW.bytes, hDstLen]) ?_
  refine wpTracedOps_nil (T := arm64TracedArch) (arm64WpTracedTerm_ret ?_)
  have hBytesEq :
      let b1 := dst0.take 0 ++ Val.encodeLE .w128 (Val.decodeLE .w128 ((srcBs.drop 0).take 16)) ++ dst0.drop 16
      let b2 := b1.take 16 ++ Val.encodeLE .w64 (Val.decodeLE .w64 ((srcBs.drop 16).take 8)) ++ b1.drop 24
      b2.take 24 ++
        Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((srcBs.drop 24).take 8) 0 &&& 0x7fffffffffffffff#64)) ++
        b2.drop 32 = fieldFromBytesSpec srcBs := by
    dsimp only [Val.encodeLE, Val.decodeLE, Val.as64, Val.as128, Val.asInt]
    simp only [List.take_zero, List.nil_append, List.drop_zero]
    have hL128 : (leBytes128 (word128OfBytesLE (srcBs.take 16) 0)).length = 16 := by simp [leBytes128]
    have hL64 : (leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0)).length = 8 := by simp [leBytes64]
    have hT16 : (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++ dst0.drop 16).take 16 =
        leBytes128 (word128OfBytesLE (srcBs.take 16) 0) := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hT16]
    have hT24 : (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++
        leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0) ++
        (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++ dst0.drop 16).drop 24).take 24 =
        leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++
        leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0) := by
      rw [List.take_append_of_le_length (by simp [hL128, hL64]),
        List.take_of_length_le (by simp [hL128, hL64])]
    have hDrop32 : (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++
        leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0) ++
        (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++ dst0.drop 16).drop 24).drop 32 = [] := by
      rw [List.drop_eq_nil_iff]
      simp [hL128, hL64, hDstLen]
    rw [hT24, hDrop32, List.append_nil]
    rfl
  simp only [envGetList, envGet, evalCorePureOp, evalBinOp, argAt, List.map,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MemW.bytes, Val.asInt, Val.decodeLE, ↓reduceDIte, Nat.zero_add,
    show (16 + 8 : Nat) = 24 from rfl, show (24 + 8 : Nat) = 32 from rfl]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  rw [emp_sepConj]
  refine pure_sepConj_intro_left (by simp [fieldFromBytesCt_irDelta, fieldFromBytesCt_l1, ← hSrc24, ← hDst24]; rfl)
    (pure_sepConj_intro_left trivial ?_)
  have hFinal :
      (ptsTo dst .full
        (((dst0.take 0 ++ Val.encodeLE .w128 (.v128 (word128OfBytesLE ((srcBs.drop 0).take 16) 0)) ++ dst0.drop 16).take 16 ++
          Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0)) ++
          (dst0.take 0 ++ Val.encodeLE .w128 (.v128 (word128OfBytesLE ((srcBs.drop 0).take 16) 0)) ++ dst0.drop 16).drop 24).take 24 ++
          Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((srcBs.drop 24).take 8) 0 &&& 0x7fffffffffffffff#64)) ++
          ((dst0.take 0 ++ Val.encodeLE .w128 (.v128 (word128OfBytesLE ((srcBs.drop 0).take 16) 0)) ++ dst0.drop 16).take 16 ++
            Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0)) ++
            (dst0.take 0 ++ Val.encodeLE .w128 (.v128 (word128OfBytesLE ((srcBs.drop 0).take 16) 0)) ++ dst0.drop 16).drop 24).drop 32)) =
      ptsTo dst .full (fieldFromBytesSpec srcBs) := congrArg (ptsTo dst .full) hBytesEq
  rw [hFinal]
  refine Entails.trans (by sep_perm :
      _ ⊢ (memCredits 0 ∗ ditOwn .discarded true) ∗ (ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs)) ?_
  exact sepConj_elim_right _ _

/-- Public parameters `(dst, src, dq)` for `fieldFromBytesCt`. -/
abbrev FieldPub := BitVec 64 × BitVec 64 × Dfrac
/-- Secret byte buffers `(dst0, srcBs)` for `fieldFromBytesCt`. -/
abbrev FieldSec := List (BitVec 8) × List (BitVec 8)

/-- **CLOSED ZERO-HYPOTHESIS `CtFnSpecAt`** for `fieldFromBytesCt` with exact `64`-byte
    `memCredits` accounting (`AsmCore.memAccessBytes ctDelta = 64`). -/
theorem fieldFromBytesCt_ctFnSpecAt_exact
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0) :
    fieldFromBytesCt_ctx entry ⊢
      CtFnSpecAt onExit entry
        (fun (pub : FieldPub) (sec : FieldSec) ct0 ctDelta =>
          CallSpec.withCt
            { sig := CallSig.c 2 0 0 .sysv
              pre := fun args =>
                ⌜args = [.gpr pub.1, .gpr pub.2.1] ∧ sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗
                ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2 sec.2 ∗ memCredits 64
              post := fun _ _ =>
                ptsTo pub.1 .full (fieldFromBytesSpec sec.2) ∗ ptsTo pub.2.1 pub.2.2 sec.2 }
            ct0 ctDelta) := by
  let emptyEnv : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False,
      callsInd := fun _ _ _ => False, callConvs := { lookup := fun _ => none } }
  let emptyCall := extTracedCallHandler arm64TracedArch TracedCallEnv.empty
  have hMono := extTracedCallHandler_mono arm64TracedArch TracedCallEnv.empty
  refine ctFnSpecAt_of_wpTracedFn (Pub := FieldPub) (Sec := FieldSec)
    (entry := entry) (sig := CallSig.c 2 0 0 .sysv)
    (envCtx := emptyEnv) (cfg := { tlsBase := 0#64 })
    (callRec := emptyCall) (callInd := TracedCallIndEnv.empty)
    (abPred := fun _ => True) (hwTrace := fieldFromBytesCt_hwTrace entry) (fn := fieldFromBytesCt_l1)
    (spec := fun pub sec =>
      { sig := CallSig.c 2 0 0 .sysv
        pre := fun args =>
          ⌜args = [.gpr pub.1, .gpr pub.2.1] ∧ sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗
          ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2 sec.2 ∗ memCredits 64
        post := fun _ _ =>
          ptsTo pub.1 .full (fieldFromBytesSpec sec.2) ∗ ptsTo pub.2.1 pub.2.2 sec.2 })
    (fun _ _ => rfl)
    (fieldFromBytesCt_lowerSoundTraced halign hMono) fun pub =>
    ⟨fieldFromBytesCt_irDelta pub.1 pub.2.1, fun sec args ab _ _ => ?_⟩
  have hAll : fieldFromBytesCt_l1.allocas = [] := rfl
  rw [hAll, midAllocaRes_arm64_eq]
  dsimp only [allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜args = [.gpr pub.1, .gpr pub.2.1] ∧ sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗
        (fieldFromBytesCt_ctx entry ∗
          (ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2 sec.2 ∗ memCredits 64 ∗ ditOwn .discarded true))) ?_
  refine pure_sepConj_elim_left fun ⟨hArgs, hDstLen, hSrcLen⟩ => ?_
  subst hArgs
  dsimp only [List.map, ctAbiValToV4Val]
  refine Entails.trans (sepConj_elim_right (fieldFromBytesCt_ctx entry) _) ?_
  refine Entails.trans
    (fieldFromBytesCt_wpTracedFn_exact (envCtx := emptyEnv) (cfg := { tlsBase := 0#64 })
      (callRec := emptyCall) (callInd := TracedCallIndEnv.empty) (ab := ab) (onExit := onExit)
      hMono pub.1 pub.2.1 pub.2.2 sec.1 sec.2 hDstLen hSrcLen) ?_
  refine wpTracedFn_mono (T := arm64TracedArch)
    (fun s c a t f1 f2 hf => hMono s c a t f1 f2 hf) hMono (fun _ _ h => h) ?_ ?_ _ []
  · intro rets delta
    refine AtomSep.bupd_mono (sepConj_mono_right emp (sepConj_mono_right _ ?_))
    exact pure_sepConj_elim_left fun _ => Entails.rfl
  · intro rets delta
    refine AtomSep.bupd_mono (sepConj_mono_right emp (sepConj_mono_right _ ?_))
    exact pure_sepConj_elim_left fun _ => Entails.rfl

/-- `Arm64CtWitness` for `fieldFromBytesCt` built directly from V5's pure `fieldFromBytesCt_hwDelta`
    (`memCost = 64`, ZERO Shallow V4 `Origins`/`MemState`). -/
@[expose] def fieldFromBytesCt_witness (entry : BitVec 64) : Arm64CtWitness FieldPub FieldSec :=
  Arm64CtWitness.ofV5Trace
    (fun pub => fieldFromBytesCt_hwDelta entry pub.1 pub.2.1)
    (fun pub => ⟨_, fieldFromBytesCt_hwDelta_clean entry pub.1 pub.2.1⟩)

/-- Exact memory cost of `fieldFromBytesCt_witness` is `64` bytes. -/
theorem fieldFromBytesCt_witness_memCost (entry : BitVec 64) (pub : FieldPub) :
    (fieldFromBytesCt_witness entry).memCost pub = 64 :=
  fieldFromBytesCt_hwDelta_memBytes entry pub.1 pub.2.1

/-- Unbounded-mode V5 traced proof for `fieldFromBytesCt_l1` under `ctUnboundedCtx`:
    mints memory credits on demand via `arm64WpTracedOps_load_slice_unbounded` and
    `arm64WpTracedOps_store_slice_unbounded` while still tracking the exact 7-effect IR trace delta! -/
theorem fieldFromBytesCt_wpTracedFn_unbounded
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (dst src : BitVec 64) (dq : Dfrac) (dst0 srcBs : List (BitVec 8))
    (hDstLen : dst0.length = 32) (hSrcLen : srcBs.length = 32) :
    (ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ ctUnboundedCtx ∗ ditOwn .discarded true) ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd fieldFromBytesCt_l1 ab
        (fun rets delta =>
          |==> (emp ∗ ⌜delta = fieldFromBytesCt_irDelta dst src⌝ ∗
            ⌜rets = []⌝ ∗ ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))
        (fun rets delta =>
          |==> (emp ∗ ⌜delta = fieldFromBytesCt_irDelta dst src⌝ ∗
            ⌜rets = []⌝ ∗ ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))
        onExit [.int .w64 dst, .int .w64 src] [] := by
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ ctUnboundedCtx) ∗ ditOwn .discarded true) ?_
  refine arm64WpTracedBlock_enter_dit hCallMono rfl ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo src dq srcBs ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ ptsTo dst .full dst0) ?_
  refine arm64WpTracedOps_load_slice_unbounded (w := .w64) (base := src) (off := 16)
    rfl (by simp [MemW.bytes]; omega) ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)
  have hSrc24 : (src + 16#64) + 8#64 = src + BitVec.ofNat 64 24 := by bv_omega
  refine arm64WpTracedOps_load_slice_unbounded (w := .w64) (base := src) (off := 24)
    (by simpa [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt] using hSrc24)
    (by simp [MemW.bytes]; omega) ?_
  refine arm64WpTracedOps_load_slice_unbounded (w := .w128) (base := src) (off := 0)
    (by simp [envGet, Val.as64]) (by simp [MemW.bytes]; omega) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo dst .full dst0 ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ ptsTo src dq srcBs) ?_
  refine arm64WpTracedOps_store_slice_unbounded (w := .w128) (base := dst) (off := 0)
    (by simp [envGet, Val.as64]) rfl (by simp [MemW.bytes]; omega) ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl
    (arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)))
  refine arm64WpTracedOps_store_slice_unbounded (w := .w64) (base := dst) (off := 16)
    (by simp [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt])
    rfl (by simp [Val.encodeLE, leBytes128, MemW.bytes, hDstLen]) ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)
  have hDst24 : (dst + 16#64) + 8#64 = dst + BitVec.ofNat 64 24 := by bv_omega
  refine arm64WpTracedOps_store_slice_unbounded (w := .w64) (base := dst) (off := 24)
    (by simpa [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt] using hDst24)
    rfl (by simp [Val.encodeLE, leBytes128, leBytes64, MemW.bytes, hDstLen]) ?_
  refine wpTracedOps_nil (T := arm64TracedArch) (arm64WpTracedTerm_ret ?_)
  have hBytesEq :
      let b1 := dst0.take 0 ++ Val.encodeLE .w128 (Val.decodeLE .w128 ((srcBs.drop 0).take 16)) ++ dst0.drop 16
      let b2 := b1.take 16 ++ Val.encodeLE .w64 (Val.decodeLE .w64 ((srcBs.drop 16).take 8)) ++ b1.drop 24
      b2.take 24 ++
        Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((srcBs.drop 24).take 8) 0 &&& 0x7fffffffffffffff#64)) ++
        b2.drop 32 = fieldFromBytesSpec srcBs := by
    dsimp only [Val.encodeLE, Val.decodeLE, Val.as64, Val.as128, Val.asInt]
    simp only [List.take_zero, List.nil_append, List.drop_zero]
    have hL128 : (leBytes128 (word128OfBytesLE (srcBs.take 16) 0)).length = 16 := by simp [leBytes128]
    have hL64 : (leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0)).length = 8 := by simp [leBytes64]
    have hT16 : (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++ dst0.drop 16).take 16 =
        leBytes128 (word128OfBytesLE (srcBs.take 16) 0) := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hT16]
    have hT24 : (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++
        leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0) ++
        (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++ dst0.drop 16).drop 24).take 24 =
        leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++
        leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0) := by
      rw [List.take_append_of_le_length (by simp [hL128, hL64]),
        List.take_of_length_le (by simp [hL128, hL64])]
    have hDrop32 : (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++
        leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0) ++
        (leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++ dst0.drop 16).drop 24).drop 32 = [] := by
      rw [List.drop_eq_nil_iff]
      simp [hL128, hL64, hDstLen]
    rw [hT24, hDrop32, List.append_nil]
    rfl
  simp only [envGetList, envGet, evalCorePureOp, evalBinOp, argAt, List.map,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MemW.bytes, Val.asInt, Val.decodeLE, ↓reduceDIte, Nat.zero_add,
    show (16 + 8 : Nat) = 24 from rfl, show (24 + 8 : Nat) = 32 from rfl]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  rw [emp_sepConj]
  refine pure_sepConj_intro_left (by simp [fieldFromBytesCt_irDelta, fieldFromBytesCt_l1, ← hSrc24, ← hDst24]; rfl)
    (pure_sepConj_intro_left trivial ?_)
  have hFinal :
      (ptsTo dst .full
        (((dst0.take 0 ++ Val.encodeLE .w128 (.v128 (word128OfBytesLE ((srcBs.drop 0).take 16) 0)) ++ dst0.drop 16).take 16 ++
          Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0)) ++
          (dst0.take 0 ++ Val.encodeLE .w128 (.v128 (word128OfBytesLE ((srcBs.drop 0).take 16) 0)) ++ dst0.drop 16).drop 24).take 24 ++
          Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((srcBs.drop 24).take 8) 0 &&& 0x7fffffffffffffff#64)) ++
          ((dst0.take 0 ++ Val.encodeLE .w128 (.v128 (word128OfBytesLE ((srcBs.drop 0).take 16) 0)) ++ dst0.drop 16).take 16 ++
            Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0)) ++
            (dst0.take 0 ++ Val.encodeLE .w128 (.v128 (word128OfBytesLE ((srcBs.drop 0).take 16) 0)) ++ dst0.drop 16).drop 24).drop 32)) =
      ptsTo dst .full (fieldFromBytesSpec srcBs) := congrArg (ptsTo dst .full) hBytesEq
  rw [hFinal]
  refine Entails.trans (by sep_perm :
      _ ⊢ (ctUnboundedCtx ∗ ditOwn .discarded true) ∗ (ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs)) ?_
  exact sepConj_elim_right _ _

/-- **CLOSED ZERO-HYPOTHESIS `CtFnSpecAt`** for `fieldFromBytesCt` in `ctUnboundedCtx` mode
    (no explicit `memCredits 64` threading required in the caller's precondition). -/
theorem fieldFromBytesCt_ctFnSpecAt_unbounded
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0) :
    (codeAt entry fieldFromBytesCt_bytes ∗ ctUnboundedCtx) ⊢
      CtFnSpecAt onExit entry
        (fun (pub : FieldPub) (sec : FieldSec) ct0 ctDelta =>
          CallSpec.withCt
            { sig := CallSig.c 2 0 0 .sysv
              pre := fun args =>
                ⌜args = [.gpr pub.1, .gpr pub.2.1] ∧ sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗
                ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2 sec.2
              post := fun _ _ =>
                ptsTo pub.1 .full (fieldFromBytesSpec sec.2) ∗ ptsTo pub.2.1 pub.2.2 sec.2 }
            ct0 ctDelta) := by
  let emptyEnv : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False,
      callsInd := fun _ _ _ => False, callConvs := { lookup := fun _ => none } }
  let emptyCall := extTracedCallHandler arm64TracedArch TracedCallEnv.empty
  have hMono := extTracedCallHandler_mono arm64TracedArch TracedCallEnv.empty
  have hCtxWeaken : (codeAt entry fieldFromBytesCt_bytes ∗ ctUnboundedCtx) ⊢ fieldFromBytesCt_ctx entry := by
    dsimp only [fieldFromBytesCt_ctx, ctUnboundedCtx]
    exact sepConj_mono Entails.rfl (sepConj_elim_left _ _)
  refine ctFnSpecAt_of_wpTracedFn (Pub := FieldPub) (Sec := FieldSec)
    (entry := entry) (sig := CallSig.c 2 0 0 .sysv)
    (envCtx := emptyEnv) (cfg := { tlsBase := 0#64 })
    (callRec := emptyCall) (callInd := TracedCallIndEnv.empty)
    (abPred := fun _ => True) (hwTrace := fieldFromBytesCt_hwTrace entry) (fn := fieldFromBytesCt_l1)
    (spec := fun pub sec =>
      { sig := CallSig.c 2 0 0 .sysv
        pre := fun args =>
          ⌜args = [.gpr pub.1, .gpr pub.2.1] ∧ sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗
          ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2 sec.2
        post := fun _ _ =>
          ptsTo pub.1 .full (fieldFromBytesSpec sec.2) ∗ ptsTo pub.2.1 pub.2.2 sec.2 })
    (fun _ _ => rfl)
    ((fieldFromBytesCt_lowerSoundTraced halign hMono).weaken_ctx hCtxWeaken) fun pub =>
    ⟨fieldFromBytesCt_irDelta pub.1 pub.2.1, fun sec args ab _ _ => ?_⟩
  have hAll : fieldFromBytesCt_l1.allocas = [] := rfl
  rw [hAll, midAllocaRes_arm64_eq]
  dsimp only [allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜args = [.gpr pub.1, .gpr pub.2.1] ∧ sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗
        (codeAt entry fieldFromBytesCt_bytes ∗
          (ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2 sec.2 ∗ ctUnboundedCtx ∗ ditOwn .discarded true))) ?_
  refine pure_sepConj_elim_left fun ⟨hArgs, hDstLen, hSrcLen⟩ => ?_
  subst hArgs
  dsimp only [List.map, ctAbiValToV4Val]
  refine Entails.trans (sepConj_elim_right (codeAt entry fieldFromBytesCt_bytes) _) ?_
  refine Entails.trans
    (fieldFromBytesCt_wpTracedFn_unbounded (envCtx := emptyEnv) (cfg := { tlsBase := 0#64 })
      (callRec := emptyCall) (callInd := TracedCallIndEnv.empty) (ab := ab) (onExit := onExit)
      hMono pub.1 pub.2.1 pub.2.2 sec.1 sec.2 hDstLen hSrcLen) ?_
  refine wpTracedFn_mono (T := arm64TracedArch)
    (fun s c a t f1 f2 hf => hMono s c a t f1 f2 hf) hMono (fun _ _ h => h) ?_ ?_ _ []
  · intro rets delta
    refine AtomSep.bupd_mono (sepConj_mono_right emp (sepConj_mono_right _ ?_))
    exact pure_sepConj_elim_left fun _ => Entails.rfl
  · intro rets delta
    refine AtomSep.bupd_mono (sepConj_mono_right emp (sepConj_mono_right _ ?_))
    exact pure_sepConj_elim_left fun _ => Entails.rfl

/-! ## 4. Closed Zero-Hypothesis 3-Function 2-Call Composition (`Arm64ProgLinkedTraced`) -/

private theorem codeAt_slice_of_bytes {base : BitVec 64} {bs sub : List (BitVec 8)} {off : Nat}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + sub.length ≤ bs.length)
    (hslice : (bs.drop off).take sub.length = sub) :
    codeAt base bs ⊢ codeAt (base + BitVec.ofNat 64 off) sub := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have hlen1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have hsplit1 : codeAt base bs =
      (codeAt base (bs.take off) ∗ codeAt (base + BitVec.ofNat 64 off) (bs.drop off)) := by
    have h := AtomSep.codeAt_append (addr := base) (bs1 := bs.take off) (bs2 := bs.drop off)
      (by rw [List.length_take, List.length_drop]; omega)
    rw [← h1, hlen1] at h
    exact h
  have h2 : bs.drop off = (bs.drop off).take sub.length ++ (bs.drop off).drop sub.length :=
    (List.take_append_drop sub.length (bs.drop off)).symm
  have hlen2 : ((bs.drop off).take sub.length).length = sub.length := by
    rw [List.length_take, List.length_drop]; omega
  have hsplit2 : codeAt (base + BitVec.ofNat 64 off) (bs.drop off) =
      (codeAt (base + BitVec.ofNat 64 off) sub ∗
        codeAt ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 sub.length) ((bs.drop off).drop sub.length)) := by
    have h := AtomSep.codeAt_append (addr := base + BitVec.ofNat 64 off)
      (bs1 := (bs.drop off).take sub.length) (bs2 := (bs.drop off).drop sub.length)
      (by simp only [List.length_take, List.length_drop]; omega)
    rw [← h2, hlen2, hslice] at h
    exact h
  rw [hsplit1, hsplit2]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

/-- Reusable helper for stepping a compiled `BL` instruction followed by an unpacked
    `machCallWpTraced` call inside `WpAtEff`. -/
private theorem wpAtEff_step_bl_machCall
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {traceInv : SymId → List _root_.Arm64.Effect → Prop}
    {pc retPc : BitVec 64} {word : BitVec 32} {offImm : BitVec 64}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {rb : MachineRegs} {cap : Nat} {ct0 tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    {Frame : SepProp} {Qpost : BitVec 64 → SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.bl offImm))
    (hTarget : pc + offImm = ext.symAddr sym)
    (hRetPc : pc + 4#64 = retPc)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) .sysv = some sig)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap)
    (hCont : ∀ (rb' : MachineRegs) (deltaHw : List _root_.Arm64.Effect),
      CalleeSavedPreservedFor .sysv { rb with x30 := retPc } rb' →
      traceInv sym deltaHw →
      (effectsIgnored ∗ ctTraceOwn ((ct0 ++ [.pc pc]) ++ deltaHw) ∗ ditOwn .discarded true ∗
        regsOwn rb' ∗ k ((sig.readRets rb').map ctAbiValToV4Val) (tr ++ deltaHw) ∗
        (Frame ∗ StackBelow rb.sp cap)) ⊢ WpAtEff onExit retPc Qpost) :
    (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ regsOwn rb ∗
      machCallWpTraced onExit ctx ext stackOf .sysv traceInv sym ccId
        ((sig.readArgs { rb with x30 := retPc }).map ctAbiValToV4Val) tr k ∗
      (codeAt pc (leBytes32 word) ∗ (ctx ∗ Frame ∗ StackBelow rb.sp cap))) ⊢
    WpAtEff onExit pc Qpost := by
  let rbCall : MachineRegs := { rb with x30 := retPc }
  have hBlEval : evalPureInstr? pc (.bl offImm) rb = some (ext.symAddr sym, rbCall) := by
    eff_eval
    simp [rbCall, hTarget, hRetPc, MachineRegs.writeGpr]
  refine wpAtEff_step_pure_frame (pc := pc) (nextPc := ext.symAddr sym)
    (word := word) (inst := .bl offImm) (rb := rb) (rb' := rbCall) (ct0 := ct0)
    halign hdec hBlEval rfl (fun _ => rfl) ?_
  have hspCall : rbCall.sp.toNat % 16 = 0 := hsp
  have hCall := wpAtEff_of_reachesEff (reachesEff_of_machCallWpTraced (onExit := onExit)
    (ctx := ctx) (ext := ext) (stackOf := stackOf) (flavor := .sysv) (traceInv := traceInv)
    (sym := sym) (ccId := ccId) (cc := cc) (sig := sig) (tr := tr) (k := k)
    (rb := rbCall) (cap := cap) (ctCur := ct0 ++ [.pc pc]) hLookup hSig hspCall hcap)
  have hFramed :
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn .discarded true ∗ regsOwn rbCall ∗
        machCallWpTraced onExit ctx ext stackOf .sysv traceInv sym ccId
          ((sig.readArgs rbCall).map ctAbiValToV4Val) tr k ∗ (ctx ∗ Frame ∗ StackBelow rb.sp cap)) ⊢
      WpAtEff onExit (ext.symAddr sym) (fun pc' => ⌜pc' = retPc⌝ ∗
        ((∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreservedFor .sysv rbCall rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rbCall.sp cap ∗
            ∃ₛ deltaHw : List _root_.Arm64.Effect,
              ⌜traceInv sym deltaHw⌝ ∗
              ctTraceOwn ((ct0 ++ [.pc pc]) ++ deltaHw) ∗
              ditOwn .discarded true ∗
              k ((sig.readRets rb').map ctAbiValToV4Val) (tr ++ deltaHw)) ∗
          (effectsIgnored ∗ Frame))) :=
    Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hCall)
        (Entails.trans (wpAtEff_frame (effectsIgnored ∗ Frame))
          (wpAtEff_mono fun _ => by
            have hX30 : rbCall.x30 = retPc := rfl
            rw [hX30, sepConj_assoc]
            exact Entails.rfl)))
  refine wpAtEff_bind_at hFramed ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hPres => ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ deltaHw : List _root_.Arm64.Effect,
        ⌜traceInv sym deltaHw⌝ ∗ ctTraceOwn ((ct0 ++ [.pc pc]) ++ deltaHw) ∗
          ditOwn .discarded true ∗ k ((sig.readRets rb').map ctAbiValToV4Val) (tr ++ deltaHw)) ∗
        (effectsIgnored ∗ regsOwn rb' ∗ Frame ∗ StackBelow rb.sp cap)) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun deltaHw => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hInv => ?_
  exact Entails.trans (by sep_perm) (hCont rb' deltaHw hPres hInv)

/-- Complete 68-byte position-independent AArch64 binary containing 3 linked functions:
    - `entry + 0`:  `twoCallWrapper` (9 insns = 36 bytes)
    - `entry + 36`: `fieldFromBytesCt` (6 insns = 24 bytes)
    - `entry + 60`: `addAtom` (2 insns = 8 bytes) -/
@[expose] def twoCallProg_bytes : List (BitVec 8) :=
  leBytes32 wStpX19X30 ++
  leBytes32 wStrX0X2_16 ++
  leBytes32 wMovX19X2 ++
  leBytes32 wBl24 ++
  leBytes32 wLdrX2X19_16 ++
  leBytes32 wLdpX0X1X2 ++
  leBytes32 wBl36 ++
  leBytes32 wLdpX19X30 ++
  leBytes32 wRet ++
  fieldFromBytesCt_bytes ++
  addAtom_bytes

/-- Persistent context for the 3-function 68-byte binary at `entry`. -/
abbrev twoCallProg_ctx (entry : BitVec 64) : SepProp :=
  codeAt entry twoCallProg_bytes ∗ effectsIgnored

/-- V5 IR for `twoCallWrapper(dst, src, save24) -> limb0 + limb1`:
    saves `(x19, x30, dst)` to `save24[0..23]`, calls `sym 1` (`fieldFromBytesCt`), loads the first
    two masked 64-bit limbs from `dst[0..15]`, calls `sym 2` (`addAtom`), restores `(x19, x30)`,
    and returns `limb0 + limb1`. -/
@[expose] def twoCallWrapper_fn : V4Fn where
  cc := 2
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64, .int .w64, .int .w64]
    ops := [
      .undef (.int .w64),                    -- push v19
      .undef (.int .w64),                    -- push v30
      .store .w64 2 1,                       -- [save24] := v19
      .pure (.const .w64 8#64) [],           -- push 8
      .pure (.bin .add .w64) [3, 0],         -- push save24 + 8
      .store .w64 0 2,                       -- [save24 + 8] := v30
      .pure (.const .w64 16#64) [],          -- push 16
      .pure (.bin .add .w64) [5, 0],         -- push save24 + 16
      .store .w64 0 8,                       -- [save24 + 16] := dst
      .call 1 0 [8, 7],                      -- call fieldFromBytesCt(dst, src)
      .load .w64 0,                          -- dst' := [save24 + 16]
      .load .w64 0,                          -- limb0 := [dst']
      .pure (.bin .add .w64) [1, 5],         -- push dst' + 8
      .load .w64 0,                          -- limb1 := [dst' + 8]
      .call 2 1 [2, 0],                      -- sum := call addAtom(limb0, limb1)
      .load .w64 11,                         -- r19 := [save24]
      .load .w64 8,                          -- r30 := [save24 + 8]
      .pure (.cmp .eq .w64) [1, 12],         -- eq19 := (r19 == v19)
      .assert 0,                             -- assert eq19
      .pure (.cmp .eq .w64) [1, 12],         -- eq30 := (r30 == v30)
      .assert 0                              -- assert eq30
    ]
    term := .ret [4]                         -- return sum
  }]

/-- Pure hardware trace compiler for `twoCallWrapper`: compiles the 23-effect IR trace
    (4 prefix + 12 callee1 + 3 middle + 2 callee2 + 2 suffix) into the exact 31-effect compiled
    AArch64 hardware trace (`128`B memory). -/
@[expose] def twoCallWrapper_hwTrace (entry : BitVec 64) (irDelta : List _root_.Arm64.Effect) :
    List _root_.Arm64.Effect :=
  match irDelta.take 4, (irDelta.drop 16).take 3, irDelta.drop 21 with
  | [.pc _, .memWrite a0 8, .memWrite a1 8, .memWrite a2 8],
    [.memRead a3 8, .memRead a4 8, .memRead a5 8],
    [.memRead a6 8, .memRead a7 8] =>
      let d1 := (irDelta.drop 4).take 12
      let d2 := (irDelta.drop 19).take 2
      [.pc entry, .memWrite a0 8, .memWrite a1 8,
       .pc (entry + 4#64), .memWrite a2 8,
       .pc (entry + 8#64),
       .pc (entry + 12#64)] ++ d1 ++
      [.pc (entry + 16#64), .memRead a3 8,
       .pc (entry + 20#64), .memRead a4 8, .memRead a5 8,
       .pc (entry + 24#64)] ++ d2 ++
      [.pc (entry + 28#64), .memRead a6 8, .memRead a7 8,
       .pc (entry + 32#64)]
  | _, _, _ => irDelta

/-- Closed-form expansion of `twoCallWrapper_hwTrace` for length-12 / length-2 callee deltas. -/
theorem twoCallWrapper_hwTrace_eq (entry a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64)
    (d1 d2 : List _root_.Arm64.Effect) (hd1 : d1.length = 12) (hd2 : d2.length = 2) :
    twoCallWrapper_hwTrace entry
      ([.pc 0#64, .memWrite a0 8, .memWrite a1 8, .memWrite a2 8] ++ d1 ++
       [.memRead a3 8, .memRead a4 8, .memRead a5 8] ++ d2 ++
       [.memRead a6 8, .memRead a7 8]) =
    [.pc entry, .memWrite a0 8, .memWrite a1 8,
     .pc (entry + 4#64), .memWrite a2 8,
     .pc (entry + 8#64),
     .pc (entry + 12#64)] ++ d1 ++
    [.pc (entry + 16#64), .memRead a3 8,
     .pc (entry + 20#64), .memRead a4 8, .memRead a5 8,
     .pc (entry + 24#64)] ++ d2 ++
    [.pc (entry + 28#64), .memRead a6 8, .memRead a7 8,
     .pc (entry + 32#64)] := by
  let p0 : List _root_.Arm64.Effect := [.pc 0#64, .memWrite a0 8, .memWrite a1 8, .memWrite a2 8]
  let m1 : List _root_.Arm64.Effect := [.memRead a3 8, .memRead a4 8, .memRead a5 8]
  let s2 : List _root_.Arm64.Effect := [.memRead a6 8, .memRead a7 8]
  let full := p0 ++ d1 ++ m1 ++ d2 ++ s2
  have hTake4 : full.take 4 = p0 := by
    simp [full, p0]
  have hDrop4 : full.drop 4 = d1 ++ m1 ++ d2 ++ s2 := by
    simp [full, p0, List.append_assoc]
  have hDrop4Take12 : (full.drop 4).take 12 = d1 := by
    rw [hDrop4]
    have hEq : d1 ++ m1 ++ d2 ++ s2 = d1 ++ (m1 ++ d2 ++ s2) := by simp [List.append_assoc]
    rw [hEq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hDrop16 : full.drop 16 = m1 ++ d2 ++ s2 := by
    have hEq : full = (p0 ++ d1) ++ (m1 ++ d2 ++ s2) := by simp [full, List.append_assoc]
    rw [hEq, List.drop_append_of_le_length (by simp [p0, hd1])]
    simp [p0, hd1]
  have hDrop16Take3 : (full.drop 16).take 3 = m1 := by
    rw [hDrop16]; simp [m1]
  have hDrop19 : full.drop 19 = d2 ++ s2 := by
    have hEq : full = (p0 ++ d1 ++ m1) ++ (d2 ++ s2) := by simp [full, List.append_assoc]
    rw [hEq, List.drop_append_of_le_length (by simp [p0, m1, hd1])]
    simp [p0, m1, hd1]
  have hDrop19Take2 : (full.drop 19).take 2 = d2 := by
    rw [hDrop19, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hDrop21 : full.drop 21 = s2 := by
    have hEq : full = (p0 ++ d1 ++ m1 ++ d2) ++ s2 := by simp [full, List.append_assoc]
    rw [hEq, List.drop_append_of_le_length (by simp [p0, m1, hd1, hd2])]
    simp [p0, m1, hd1, hd2]
  change twoCallWrapper_hwTrace entry full = _
  unfold twoCallWrapper_hwTrace
  rw [hTake4, hDrop16Take3, hDrop21, hDrop4Take12, hDrop19Take2]
  rfl

/-- Per-symbol trace length invariant for `twoCallProg`:
    - `sym 1` (`fieldFromBytesCt`): always 12 hardware effects
    - `sym 2` (`addAtom`): always 2 hardware effects
    - `sym 0` (`twoCallWrapper`): unconstrained (`True`). -/
@[expose] def twoCallTraceInv : SymId → List _root_.Arm64.Effect → Prop
  | 1, d => d.length = 12
  | 2, d => d.length = 2
  | _, _ => True

/-- 3-function `MidProg`:
    - `sym 0`: `twoCallWrapper_fn` (`cc 2`)
    - `sym 1`: `fieldFromBytesCt_l1` (`cc 0`)
    - `sym 2`: `addAtom_fn` (`cc 1`) -/
@[expose] def twoCallProg : MidProg :=
  ((MidProg.empty.add 0 { fn := twoCallWrapper_fn, cc := 2 })
    |>.add 1 { fn := fieldFromBytesCt_l1, cc := 0 })
    |>.add 2 { fn := addAtom_fn, cc := 1 }

/-- Hardware trace compilers for the 3 symbols in `twoCallProg` at base `entry`. -/
@[expose] def twoCallHwCompileOf (entry : BitVec 64) :
    SymId → List _root_.Arm64.Effect → List _root_.Arm64.Effect
  | 0, d => twoCallWrapper_hwTrace entry d
  | 1, d => fieldFromBytesCt_hwTrace (entry + 36#64) d
  | 2, d => addAtom_hwTrace (entry + 60#64) d
  | _, d => d

/-- Environment context mapping `sym 0 ↦ entry`, `sym 1 ↦ entry + 36`, `sym 2 ↦ entry + 60`
    and calling conventions `cc 0 ↦ c 2 0`, `cc 1 ↦ c 2 1`, `cc 2 ↦ c 3 1`. -/
@[expose] def twoCallEnvCtx (entry : BitVec 64) : Arm64EnvCtx where
  symAddr
    | 0 => entry
    | 1 => entry + 36#64
    | 2 => entry + 60#64
    | _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs :=
    { lookup
        | 0 => some (aapcs64CallConv 2 0 0 0)
        | 1 => some (aapcs64CallConv 2 1 0 0)
        | 2 => some (aapcs64CallConv 3 1 0 0)
        | _ => none }

private theorem ldp64_eval_finish_x0x1 (pc nextPc : BitVec 64) (rb : MachineRegs)
    (bs1 bs2 : List (BitVec 8)) (h1 : bs1.length = 8) (hNext : pc + 4#64 = nextPc) :
    evalMemReadFinish? pc (.ldp .W64 false .x0 .x1 (.Offset .x2 0#64)) rb (bs1 ++ bs2) =
      some (nextPc, { rb with x0 := word64OfBytesLE bs1 0, x1 := word64OfBytesLE bs2 0 }) := by
  subst hNext
  have ⟨hW1, hW2⟩ := ldp64_read_words bs1 bs2 h1
  unfold evalMemReadFinish?
  dsimp only [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure, MemWidth.bytes]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hW1, hW2]
  generalize word64OfBytesLE bs1 0 = a
  generalize word64OfBytesLE bs2 0 = b
  rfl

private theorem ldp64_eval_finish_x19x30 (pc nextPc : BitVec 64) (rb : MachineRegs)
    (bs1 bs2 : List (BitVec 8)) (h1 : bs1.length = 8) (hNext : pc + 4#64 = nextPc) :
    evalMemReadFinish? pc (.ldp .W64 false .x19 .x30 (.Offset .x19 0#64)) rb (bs1 ++ bs2) =
      some (nextPc, { rb with x19 := word64OfBytesLE bs1 0, x30 := word64OfBytesLE bs2 0 }) := by
  subst hNext
  have ⟨hW1, hW2⟩ := ldp64_read_words bs1 bs2 h1
  unfold evalMemReadFinish?
  dsimp only [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure, MemWidth.bytes]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hW1, hW2]
  generalize word64OfBytesLE bs1 0 = a
  generalize word64OfBytesLE bs2 0 = b
  rfl

private theorem ldr64_eval_finish_x2 (pc nextPc : BitVec 64) (rb : MachineRegs)
    (bs : List (BitVec 8)) (hNext : pc + 4#64 = nextPc) :
    evalMemReadFinish? pc (.ldr .W64 .X64 false .x2 (.Offset .x19 16#64)) rb bs =
      some (nextPc, { rb with x2 := word64OfBytesLE bs 0 }) := by
  subst hNext
  unfold evalMemReadFinish?
  dsimp only [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure]
  generalize word64OfBytesLE bs 0 = a
  rfl

private theorem perm_twoCall0_ctx
    (C0 C1 C2 C3 C4 C5 C6 C7 C8 Ctx1 Ctx2 E R S T D K : SepProp) :
    ((((C0 ∗ C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ C7 ∗ C8) ∗ Ctx1 ∗ Ctx2) ∗ E ∗ R ∗ S ∗ T ∗ D) ∗ K) ⊢
      (C0 ∗ E ∗ T ∗ D ∗ R ∗ (C1 ∗ C2 ∗ C3 ∗ Ctx1 ∗ C4 ∗ C5 ∗ C6 ∗ Ctx2 ∗ C7 ∗ C8 ∗ S) ∗ K) := by
  sep_perm

private theorem perm_bl1_ctx (E T D R K C Ctx F1 F2 F3 Ctx2 F4 F5 S : SepProp) :
    (E ∗ T ∗ D ∗ R ∗ K ∗ (C ∗ Ctx ∗ F1 ∗ F2 ∗ F3 ∗ Ctx2 ∗ F4 ∗ F5 ∗ S)) ⊢
      (E ∗ T ∗ D ∗ R ∗ K ∗ (C ∗ (Ctx ∗ (F1 ∗ F2 ∗ F3 ∗ Ctx2 ∗ F4 ∗ F5) ∗ S))) := by
  sep_perm

private theorem perm_step5_ctx (E T D R K F1 F2 F3 Ctx2 F4 F5 S : SepProp) :
    (E ∗ T ∗ D ∗ R ∗ K ∗ ((F1 ∗ F2 ∗ F3 ∗ Ctx2 ∗ F4 ∗ F5) ∗ S)) ⊢
      (F1 ∗ E ∗ T ∗ D ∗ R ∗ (F2 ∗ F3 ∗ Ctx2 ∗ F4 ∗ F5 ∗ S) ∗ K) := by
  sep_perm

private theorem perm_bl2_ctx (E T D R K C Ctx F1 F2 S : SepProp) :
    (E ∗ T ∗ D ∗ R ∗ K ∗ (C ∗ Ctx ∗ F1 ∗ F2 ∗ S)) ⊢
      (E ∗ T ∗ D ∗ R ∗ K ∗ (C ∗ (Ctx ∗ (F1 ∗ F2) ∗ S))) := by
  sep_perm

private theorem perm_step8_ctx (E T D R K F1 F2 S : SepProp) :
    (E ∗ T ∗ D ∗ R ∗ K ∗ ((F1 ∗ F2) ∗ S)) ⊢
      (F1 ∗ E ∗ T ∗ D ∗ R ∗ (F2 ∗ S) ∗ K) := by
  sep_perm

private theorem perm_step9_ctx (E T D R P1 P2 B C S : SepProp) :
    (E ∗ T ∗ D ∗ R ∗ (P1 ∗ P2 ∗ B) ∗ (C ∗ S)) ⊢
      (P1 ∗ P2 ∗ (E ∗ T ∗ D ∗ R ∗ B ∗ C ∗ S)) := by
  sep_perm

/-- **CLOSED ZERO-HYPOTHESIS INHABITANT**: `Arm64FnLowerSoundTraced` for all 9 compiled AArch64
    instructions of `twoCallWrapper` (`STP`, `STR`, `MOV`, `BL +24`, `LDR`, `LDP`, `BL +36`,
    `LDP`, `RET`), linked against `machCallWpTraced` with `twoCallTraceInv`! -/
theorem twoCallWrapper_lowerSoundTraced
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {cfg : Arm64CallCfg}
    {extInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0) :
    Arm64FnLowerSoundTraced onExit (twoCallProg_ctx entry) (twoCallEnvCtx entry) cfg
      (machCallWpTraced onExit (twoCallProg_ctx entry) (twoCallEnvCtx entry) (fun _ => 0) .sysv twoCallTraceInv)
      extInd entry (CallSig.c 3 1 0 .sysv) (fun _ => True)
      (twoCallWrapper_hwTrace entry) twoCallWrapper_fn := by
  intro rb cap ct0 P post tailPost hsp _hcap hWp
  refine reachesEff_of_wpAtEff ?_
  have hCallMono := machCallWpTraced_mono (onExit := onExit) (ctx := twoCallProg_ctx entry)
    (ext := twoCallEnvCtx entry) (stackOf := fun _ => 0) (flavor := .sysv) (traceInv := twoCallTraceInv)
  have h1 := hWp (fun _ => 0#64) trivial
  have hArgsEq : ((CallSig.c 3 1 0 .sysv).readArgs rb).map ctAbiValToV4Val =
      [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] := rfl
  rw [hArgsEq] at h1
  have hAll : twoCallWrapper_fn.allocas = [] := rfl
  rw [hAll, midAllocaRes_arm64_eq] at h1
  dsimp only [allocaRes, allocaResAux] at h1
  have hUnfold := Entails.trans
    (Entails.trans (by sep_perm :
        (twoCallProg_ctx entry ∗ ditOwn .discarded true ∗ P) ⊢
        (twoCallProg_ctx entry ∗ ditOwn .discarded true ∗ emp ∗ P)) h1)
    (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 _ [])
  dsimp only [wpTracedBlockStep, effStep, twoCallWrapper_fn, arm64TracedArch,
    List.getElem?_cons_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
    wpTracedOps, wpTracedOp, wpTracedTerm, envGetList, envGet, argAt, evalCorePureOp, evalBinOp,
    evalCmpPred, BinOp.isDiv, Val.as64, Val.asInt, Val.asBool, Val.decodeLE, Val.encodeLE,
    MemW.bytes, List.map, List.getD, Option.getD, arm64V5LeakToEffects?] at hUnfold
  simp only [wpWritable_arm64_eq, ipm_sepConj_eq, ipm_sepOr_eq, ipm_sepImp_eq, ipm_pure_eq,
    ipm_sepExistsT_eq, ipm_sepForallT_eq, ipm_ptsTo_eq, ipm_ptsToUninit_eq, ipm_bupd_eq,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte] at hUnfold
  dsimp only [arm64V4Arch, arm64EmitLeak, MemW.bytes] at hUnfold
  -- Instantiate both `Op.undef (.int .w64)` slots with actual `rb.x19` and `rb.x30`
  have hInst := Entails.trans (Entails.trans hUnfold (sepConj_elim_right _ _))
    (Entails.trans (sepForall_elim _ (Val.int .w64 rb.x19))
      (Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
        (Entails.trans (sepImp_mp_symm _ _)
          (Entails.trans (sepForall_elim _ (Val.int .w64 rb.x30))
            (Entails.trans (pure_sepConj_intro_left rfl Entails.rfl) (sepImp_mp_symm _ _))))))
  -- Slice all 9 compiled instruction words from `codeAt entry twoCallProg_bytes`
  have hC0 : codeAt entry twoCallProg_bytes ⊢ codeAt entry (leBytes32 wStpX19X30) := by
    simpa [BitVec.add_zero] using codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes)
      (off := 0) (w := wStpX19X30) (by decide) (by decide) (by decide)
  have hC4 : codeAt entry twoCallProg_bytes ⊢ codeAt (entry + 4#64) (leBytes32 wStrX0X2_16) :=
    codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes) (off := 4) (w := wStrX0X2_16)
      (by decide) (by decide) (by decide)
  have hC8 : codeAt entry twoCallProg_bytes ⊢ codeAt (entry + 8#64) (leBytes32 wMovX19X2) :=
    codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes) (off := 8) (w := wMovX19X2)
      (by decide) (by decide) (by decide)
  have hC12 : codeAt entry twoCallProg_bytes ⊢ codeAt (entry + 12#64) (leBytes32 wBl24) :=
    codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes) (off := 12) (w := wBl24)
      (by decide) (by decide) (by decide)
  have hC16 : codeAt entry twoCallProg_bytes ⊢ codeAt (entry + 16#64) (leBytes32 wLdrX2X19_16) :=
    codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes) (off := 16) (w := wLdrX2X19_16)
      (by decide) (by decide) (by decide)
  have hC20 : codeAt entry twoCallProg_bytes ⊢ codeAt (entry + 20#64) (leBytes32 wLdpX0X1X2) :=
    codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes) (off := 20) (w := wLdpX0X1X2)
      (by decide) (by decide) (by decide)
  have hC24 : codeAt entry twoCallProg_bytes ⊢ codeAt (entry + 24#64) (leBytes32 wBl36) :=
    codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes) (off := 24) (w := wBl36)
      (by decide) (by decide) (by decide)
  have hC28 : codeAt entry twoCallProg_bytes ⊢ codeAt (entry + 28#64) (leBytes32 wLdpX19X30) :=
    codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes) (off := 28) (w := wLdpX19X30)
      (by decide) (by decide) (by decide)
  have hC32 : codeAt entry twoCallProg_bytes ⊢ codeAt (entry + 32#64) (leBytes32 wRet) :=
    codeAt_word_of_slice (base := entry) (bs := twoCallProg_bytes) (off := 32) (w := wRet)
      (by decide) (by decide) (by decide)
  have hCodeAll : codeAt entry twoCallProg_bytes ⊢
      (codeAt entry (leBytes32 wStpX19X30) ∗
       codeAt (entry + 4#64) (leBytes32 wStrX0X2_16) ∗
       codeAt (entry + 8#64) (leBytes32 wMovX19X2) ∗
       codeAt (entry + 12#64) (leBytes32 wBl24) ∗
       codeAt (entry + 16#64) (leBytes32 wLdrX2X19_16) ∗
       codeAt (entry + 20#64) (leBytes32 wLdpX0X1X2) ∗
       codeAt (entry + 24#64) (leBytes32 wBl36) ∗
       codeAt (entry + 28#64) (leBytes32 wLdpX19X30) ∗
       codeAt (entry + 32#64) (leBytes32 wRet)) := by
    have hD := Entails.of_eq (pers_dup (codeAt entry twoCallProg_bytes))
    exact Entails.trans hD (sepConj_mono hC0
      (Entails.trans hD (sepConj_mono hC4
        (Entails.trans hD (sepConj_mono hC8
          (Entails.trans hD (sepConj_mono hC12
            (Entails.trans hD (sepConj_mono hC16
              (Entails.trans hD (sepConj_mono hC20
                (Entails.trans hD (sepConj_mono hC24
                  (Entails.trans hD (sepConj_mono hC28 hC32)))))))))))))))
  have hCtxDup : twoCallProg_ctx entry ⊢ (twoCallProg_ctx entry ∗ twoCallProg_ctx entry) :=
    Entails.of_eq (pers_dup _)
  have hDitDup : ditOwn .discarded true ⊢ (ditOwn .discarded true ∗ ditOwn .discarded true) :=
    Entails.of_eq (pers_dup _)
  have hCtxExpand : twoCallProg_ctx entry ⊢
      (((codeAt entry (leBytes32 wStpX19X30) ∗
         codeAt (entry + 4#64) (leBytes32 wStrX0X2_16) ∗
         codeAt (entry + 8#64) (leBytes32 wMovX19X2) ∗
         codeAt (entry + 12#64) (leBytes32 wBl24) ∗
         codeAt (entry + 16#64) (leBytes32 wLdrX2X19_16) ∗
         codeAt (entry + 20#64) (leBytes32 wLdpX0X1X2) ∗
         codeAt (entry + 24#64) (leBytes32 wBl36) ∗
         codeAt (entry + 28#64) (leBytes32 wLdpX19X30) ∗
         codeAt (entry + 32#64) (leBytes32 wRet)) ∗
        twoCallProg_ctx entry ∗ twoCallProg_ctx entry) ∗ effectsIgnored) :=
    Entails.trans
      (Entails.trans hCtxDup (sepConj_mono (sepConj_mono_left effectsIgnored hCodeAll) hCtxDup))
      (by sep_perm)
  refine Entails.trans
    (sepConj_mono (Entails.trans hCtxDup (sepConj_mono_left _ hCtxExpand))
      (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono hDitDup Entails.rfl))))) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (((codeAt entry (leBytes32 wStpX19X30) ∗
             codeAt (entry + 4#64) (leBytes32 wStrX0X2_16) ∗
             codeAt (entry + 8#64) (leBytes32 wMovX19X2) ∗
             codeAt (entry + 12#64) (leBytes32 wBl24) ∗
             codeAt (entry + 16#64) (leBytes32 wLdrX2X19_16) ∗
             codeAt (entry + 20#64) (leBytes32 wLdpX0X1X2) ∗
             codeAt (entry + 24#64) (leBytes32 wBl36) ∗
             codeAt (entry + 28#64) (leBytes32 wLdpX19X30) ∗
             codeAt (entry + 32#64) (leBytes32 wRet)) ∗
            twoCallProg_ctx entry ∗ twoCallProg_ctx entry) ∗
            effectsIgnored ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗
          (twoCallProg_ctx entry ∗ ditOwn .discarded true ∗ P)) ?_
  refine Entails.trans (sepConj_mono_right _ hInst) ?_
  clear hInst hUnfold h1 hArgsEq hAll
  -- Step 1: `STP X19, X30, [X2]` at `entry + 0`
  refine Entails.trans (perm_twoCall0_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_stp64_ir (pc := entry) (nextPc := entry + 4#64) (ea := rb.x2)
    (word := wStpX19X30) (rt1 := .x19) (rt2 := .x30) (addr := .Offset .x2 0#64)
    (rb := rb) (rb' := rb) (bs1 := leBytes64 rb.x19) (bs2 := leBytes64 rb.x30) (ct0 := ct0)
    halign (by decide) rfl (by simp [leBytes64]) (by simp [leBytes64])
    (by simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
      MachineRegs.readReg64, MachineRegs.readGpr])
    (by simp [evalMemWriteEff?, evalAddrModePure, pairMemWidth, MachineRegs.readReg64, MachineRegs.readGpr])
    ?_
  -- Step 2: `STR X0, [X2, #16]` at `entry + 4`
  let ct1 : List _root_.Arm64.Effect := ct0 ++ [.pc entry, .memWrite rb.x2 8, .memWrite (rb.x2 + 8#64) 8]
  refine Entails.trans (perm_step_ctx _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_store_ir (pc := entry + 4#64) (nextPc := entry + 8#64) (ea := rb.x2 + 16#64)
    (word := wStrX0X2_16) (inst := .str .X64 .x0 (.Offset .x2 16#64))
    (rb := rb) (rb' := rb) (w := .w64) (newBs := leBytes64 rb.x0) (ct0 := ct1)
    (effs := [.memWrite (rb.x2 + 16#64) 8])
    (align4_add halign 1) (by decide) rfl (by simp [leBytes64, MemW.bytes])
    (by
      have hPc8 : (entry + 4#64) + 4#64 = entry + 8#64 := by bv_omega
      simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
        MachineRegs.readReg64, MachineRegs.readGpr, hPc8])
    (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, MemWidth.bytes])
    ?_
  -- Step 3: `MOV X19, X2` at `entry + 8`
  let rb1 : MachineRegs := { rb with x19 := rb.x2 }
  let ct2 : List _root_.Arm64.Effect := ct1 ++ [.pc (entry + 4#64), .memWrite (rb.x2 + 16#64) 8]
  have hMovEval : evalPureInstr? (entry + 8#64)
      (.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0) rb = some (entry + 12#64, rb1) := by
    have hPc12 : (entry + 8#64) + 4#64 = entry + 12#64 := by bv_omega
    eff_eval
    simp [rb1, hPc12, MachineRegs.writeGpr, MachineRegs.readGpr]
  refine wpAtEff_step_pure_frame (pc := entry + 8#64) (nextPc := entry + 12#64)
    (word := wMovX19X2) (inst := .logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0)
    (rb := rb) (rb' := rb1) (ct0 := ct2)
    (align4_add halign 2) (by decide) hMovEval (by decide) (fun _ => rfl) ?_
  -- Step 4: `BL +24` (`sym 1 = fieldFromBytesCt` at `entry + 36`) at `entry + 12`
  let ct3 : List _root_.Arm64.Effect := ct2 ++ [.pc (entry + 8#64)]
  refine Entails.trans (perm_bl1_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_bl_machCall (ctx := twoCallProg_ctx entry) (ext := twoCallEnvCtx entry)
    (stackOf := fun _ => 0) (traceInv := twoCallTraceInv)
    (pc := entry + 12#64) (retPc := entry + 16#64) (word := wBl24) (offImm := 24#64)
    (sym := 1) (ccId := 0) (cc := aapcs64CallConv 2 0 0 0) (sig := CallSig.c 2 0 0 .sysv)
    (rb := rb1) (cap := cap) (ct0 := ct3)
    (align4_add halign 3) (by decide) (by dsimp only [twoCallEnvCtx]; bv_omega) (by bv_omega)
    rfl rfl hsp (Nat.zero_le cap)
    fun rb2 delta1 hPres1 hInv1 => ?_
  have hRb2_x19 : rb2.x19 = rb.x2 := hPres1.x19_eq
  have hRb2_sp : rb2.sp = rb.sp := hPres1.sp_eq
  have hLen1 : delta1.length = 12 := hInv1
  -- Step 5: `LDR X2, [X19, #16]` at `entry + 16`
  let ct4 : List _root_.Arm64.Effect := (ct3 ++ [.pc (entry + 12#64)]) ++ delta1
  have hR1 : ((CallSig.c 2 0 0 .sysv).readRets rb2).map ctAbiValToV4Val = [] := rfl
  rw [hR1]
  simp only [List.reverse_nil, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceDIte]
  refine Entails.trans (perm_step5_ctx _ _ _ _ _ _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_load_ir (pc := entry + 16#64) (nextPc := entry + 20#64) (ea := rb.x2 + 16#64)
    (word := wLdrX2X19_16) (inst := .ldr .W64 .X64 false .x2 (.Offset .x19 16#64))
    (rb := rb2) (rb' := fun bsDst => { rb2 with x2 := word64OfBytesLE bsDst 0 })
    (w := .w64) (ct0 := ct4) (effs := [.memRead (rb.x2 + 16#64) 8])
    (align4_add halign 4) (by decide) rfl
    (by simp [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hRb2_x19, MemWidth.bytes])
    (fun bsDst _ => ldr64_eval_finish_x2 (entry + 16#64) (entry + 20#64) rb2 bsDst (by bv_omega))
    (by simp [evalMemReadEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hRb2_x19, MemWidth.bytes])
    rfl fun bsDst hlenDst => ?_
  -- Step 6: `LDP X0, X1, [X2]` at `entry + 20`
  let dst' : BitVec 64 := word64OfBytesLE bsDst 0
  let rb3 : MachineRegs := { rb2 with x2 := dst' }
  let ct5 : List _root_.Arm64.Effect := ct4 ++ [.pc (entry + 16#64), .memRead (rb.x2 + 16#64) 8]
  refine Entails.trans (perm_step_ctx _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_ldp64_ir (pc := entry + 20#64) (nextPc := entry + 24#64) (ea := dst')
    (word := wLdpX0X1X2) (rt1 := .x0) (rt2 := .x1) (addr := .Offset .x2 0#64)
    (rb := rb3) (rb' := fun bsL0 bsL1 => { rb3 with x0 := word64OfBytesLE bsL0 0, x1 := word64OfBytesLE bsL1 0 })
    (ct0 := ct5)
    (align4_add halign 5) (by decide) rfl
    (by simp [evalMemReadAddr?, evalAddrModePure, rb3, MachineRegs.readReg64, MachineRegs.readGpr])
    (fun bsL0 bsL1 h1 _ => ldp64_eval_finish_x0x1 (entry + 20#64) (entry + 24#64) rb3 bsL0 bsL1 h1 (by bv_omega))
    (by simp [evalMemReadEff?, evalAddrModePure, pairMemWidth, rb3, MachineRegs.readReg64, MachineRegs.readGpr])
    fun bsL0 bsL1 hlenL0 hlenL1 => ?_
  -- Step 7: `BL +36` (`sym 2 = addAtom` at `entry + 60`) at `entry + 24`
  let rb4 : MachineRegs := { rb3 with x0 := word64OfBytesLE bsL0 0, x1 := word64OfBytesLE bsL1 0 }
  let ct6 : List _root_.Arm64.Effect := ct5 ++ [.pc (entry + 20#64), .memRead dst' 8, .memRead (dst' + 8#64) 8]
  have hsp4 : rb4.sp.toNat % 16 = 0 := by simpa [rb4, rb3, hRb2_sp] using hsp
  have hSp4Eq : rb4.sp = rb.sp := by simpa [rb4, rb3] using hRb2_sp
  rw [← hSp4Eq]
  refine Entails.trans (perm_bl2_ctx _ _ _ _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_bl_machCall (ctx := twoCallProg_ctx entry) (ext := twoCallEnvCtx entry)
    (stackOf := fun _ => 0) (traceInv := twoCallTraceInv)
    (pc := entry + 24#64) (retPc := entry + 28#64) (word := wBl36) (offImm := 36#64)
    (sym := 2) (ccId := 1) (cc := aapcs64CallConv 2 1 0 0) (sig := CallSig.c 2 1 0 .sysv)
    (rb := rb4) (cap := cap) (ct0 := ct6)
    (align4_add halign 6) (by decide) (by dsimp only [twoCallEnvCtx]; bv_omega) (by bv_omega)
    rfl rfl hsp4 (Nat.zero_le cap)
    fun rb5 delta2 hPres2 hInv2 => ?_
  have hRb5_x19 : rb5.x19 = rb.x2 := by
    have h := hPres2.x19_eq
    simpa [rb4, rb3, hRb2_x19] using h
  have hLen2 : delta2.length = 2 := hInv2
  -- Step 8: `LDP X19, X30, [X19]` at `entry + 28`
  let ct7 : List _root_.Arm64.Effect := (ct6 ++ [.pc (entry + 24#64)]) ++ delta2
  have hR2 : ((CallSig.c 2 1 0 .sysv).readRets rb5).map ctAbiValToV4Val = [.int .w64 rb5.x0] := rfl
  rw [hR2]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceDIte]
  rw [hSp4Eq]
  refine Entails.trans (perm_step8_ctx _ _ _ _ _ _ _ _) ?_
  refine wpAtEff_step_ldp64_ir (pc := entry + 28#64) (nextPc := entry + 32#64) (ea := rb.x2)
    (word := wLdpX19X30) (rt1 := .x19) (rt2 := .x30) (addr := .Offset .x19 0#64)
    (rb := rb5) (rb' := fun bs19 bs30 => { rb5 with x19 := word64OfBytesLE bs19 0, x30 := word64OfBytesLE bs30 0 })
    (ct0 := ct7)
    (align4_add halign 7) (by decide) rfl
    (by simp [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hRb5_x19])
    (fun bs19 bs30 h1 _ => ldp64_eval_finish_x19x30 (entry + 28#64) (entry + 32#64) rb5 bs19 bs30 h1 (by bv_omega))
    (by simp [evalMemReadEff?, evalAddrModePure, pairMemWidth, MachineRegs.readReg64, MachineRegs.readGpr, hRb5_x19])
    fun bs19 bs30 hlen19 hlen30 => ?_
  -- Step 9: Peel both `Op.assert`s (certifying reloaded `x19 = rb.x19` and `x30 = rb.x30`) and `RET`!
  let rb6 : MachineRegs := { rb5 with x19 := word64OfBytesLE bs19 0, x30 := word64OfBytesLE bs30 0 }
  let ct8 : List _root_.Arm64.Effect := ct7 ++ [.pc (entry + 28#64), .memRead rb.x2 8, .memRead (rb.x2 + 8#64) 8]
  refine Entails.trans (perm_step9_ctx _ _ _ _ _ _ _ _ _) ?_
  refine pure_sepConj_elim_left fun hEq19 => pure_sepConj_elim_left fun hEq30 => ?_
  have h19 : word64OfBytesLE bs19 0 = rb.x19 := beq_iff_eq.mp hEq19
  have h30 : word64OfBytesLE bs30 0 = rb.x30 := beq_iff_eq.mp hEq30
  let irDelta : List _root_.Arm64.Effect :=
    [.pc 0#64, .memWrite rb.x2 8, .memWrite (rb.x2 + 8#64) 8, .memWrite (rb.x2 + 16#64) 8] ++
    delta1 ++ [.memRead (rb.x2 + 16#64) 8, .memRead dst' 8, .memRead (dst' + 8#64) 8] ++
    delta2 ++ [.memRead rb.x2 8, .memRead (rb.x2 + 8#64) 8]
  let rawDelta : List _root_.Arm64.Effect :=
    ((((((((([_root_.Arm64.Effect.pc 0#64] ++ [.memWrite rb.x2 8]) ++ [.memWrite (rb.x2 + 8#64) 8]) ++
      [.memWrite (rb.x2 + 16#64) 8]) ++ delta1) ++ [.memRead (rb.x2 + 16#64) 8]) ++
      [.memRead dst' 8]) ++ [.memRead (dst' + 8#64) 8]) ++ delta2) ++
      [.memRead rb.x2 8]) ++ [.memRead (rb.x2 + 8#64) 8]
  have hIrEq : rawDelta = irDelta := by
    simp [rawDelta, irDelta, List.append_assoc]
  have hPostEq : post [.int .w64 rb5.x0] rawDelta = post [.int .w64 rb5.x0] irDelta :=
    congrArg _ hIrEq
  have hStripBupd :
      (effectsIgnored ∗ ctTraceOwn ct8 ∗ ditOwn .discarded true ∗ regsOwn rb6 ∗
        |==> (emp ∗ post [.int .w64 rb5.x0] irDelta) ∗
        codeAt (entry + 32#64) (leBytes32 wRet) ∗ StackBelow rb.sp cap) ⊢
      |==> ((codeAt (entry + 32#64) (leBytes32 wRet) ∗
          (effectsIgnored ∗ ctTraceOwn ct8 ∗ ditOwn .discarded true) ∗ regsOwn rb6) ∗
        (StackBelow rb.sp cap ∗ post [.int .w64 rb5.x0] irDelta)) := by
    refine Entails.trans (by sep_perm :
        _ ⊢ (codeAt (entry + 32#64) (leBytes32 wRet) ∗ effectsIgnored ∗ ctTraceOwn ct8 ∗
          ditOwn .discarded true ∗ regsOwn rb6 ∗ StackBelow rb.sp cap) ∗
          |==> (emp ∗ post [.int .w64 rb5.x0] irDelta)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    rw [emp_sepConj]; sep_perm
  have hGoalEq :
      (effectsIgnored ∗ ctTraceOwn ct8 ∗ ditOwn .discarded true ∗ regsOwn rb6 ∗
        |==> (emp ∗ post [.int .w64 rb5.x0] rawDelta) ∗
        codeAt (entry + 32#64) (leBytes32 wRet) ∗ StackBelow rb.sp cap) ⊢
      |==> ((codeAt (entry + 32#64) (leBytes32 wRet) ∗
          (effectsIgnored ∗ ctTraceOwn ct8 ∗ ditOwn .discarded true) ∗ regsOwn rb6) ∗
        (StackBelow rb.sp cap ∗ post [.int .w64 rb5.x0] irDelta)) := by
    simpa [hPostEq] using hStripBupd
  refine Entails.trans hGoalEq (bupd_elim_wpAtEff ?_)
  have hStep9 := wpAtEff_of_reachesEff (step_ret_ct (onExit := onExit)
    (pc := entry + 32#64) (word := wRet) (rn := .x30) (rb := rb6)
    (dq := .discarded) (ct0 := ct8) (align4_add halign 8) (by decide))
  refine Entails.trans (sepConj_mono_left _ hStep9) (Entails.trans (wpAtEff_frame _) (wpAtEff_mono fun pc' => ?_))
  have hRetPc : rb6.readReg64 .x30 = rb.x30 := by simpa [rb6, MachineRegs.readReg64, MachineRegs.readGpr] using h30
  rw [hRetPc, sepConj_assoc]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ rb6)
  have hPres : CalleeSavedPreservedFor .sysv rb rb6 := by
    change CalleeSavedPreserved rb rb6
    exact {
      x19_eq := h19
      x20_eq := hPres2.x20_eq.trans hPres1.x20_eq
      x21_eq := hPres2.x21_eq.trans hPres1.x21_eq
      x22_eq := hPres2.x22_eq.trans hPres1.x22_eq
      x23_eq := hPres2.x23_eq.trans hPres1.x23_eq
      x24_eq := hPres2.x24_eq.trans hPres1.x24_eq
      x25_eq := hPres2.x25_eq.trans hPres1.x25_eq
      x26_eq := hPres2.x26_eq.trans hPres1.x26_eq
      x27_eq := hPres2.x27_eq.trans hPres1.x27_eq
      x28_eq := hPres2.x28_eq.trans hPres1.x28_eq
      x29_eq := hPres2.x29_eq.trans hPres1.x29_eq
      sp_eq  := hPres2.sp_eq.trans hPres1.sp_eq
      d8_eq  := hPres2.d8_eq.trans hPres1.d8_eq
      d9_eq  := hPres2.d9_eq.trans hPres1.d9_eq
      d10_eq := hPres2.d10_eq.trans hPres1.d10_eq
      d11_eq := hPres2.d11_eq.trans hPres1.d11_eq
      d12_eq := hPres2.d12_eq.trans hPres1.d12_eq
      d13_eq := hPres2.d13_eq.trans hPres1.d13_eq
      d14_eq := hPres2.d14_eq.trans hPres1.d14_eq
      d15_eq := hPres2.d15_eq.trans hPres1.d15_eq
    }
  refine pure_sepConj_intro_left hPres ?_
  have hTrEq : ct8 ++ [.pc (entry + 32#64)] = ct0 ++ twoCallWrapper_hwTrace entry irDelta := by
    rw [twoCallWrapper_hwTrace_eq entry rb.x2 (rb.x2 + 8#64) (rb.x2 + 16#64) (rb.x2 + 16#64) dst' (dst' + 8#64) rb.x2 (rb.x2 + 8#64) delta1 delta2 hLen1 hLen2]
    simp [ct8, ct7, ct6, ct5, ct4, ct3, ct2, ct1, List.append_assoc]
  rw [hTrEq]
  have hRetsEq : ((CallSig.c 3 1 0 .sysv).readRets rb6).map ctAbiValToV4Val = [.int .w64 rb5.x0] := rfl
  rw [hRetsEq]
  refine Entails.trans (by sep_perm :
      _ ⊢ effectsIgnored ∗ (regsOwn rb6 ∗ StackBelow rb.sp cap ∗
        (ctTraceOwn (ct0 ++ twoCallWrapper_hwTrace entry irDelta) ∗ ditOwn .discarded true ∗
          post [.int .w64 rb5.x0] irDelta))) ?_
  refine Entails.trans (sepConj_elim_right effectsIgnored _) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ irDelta)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _))

/-- **CLOSED ZERO-HYPOTHESIS 3-FUNCTION `Arm64ProgLinkedTraced`**: links all 3 compiled AArch64
    functions (`twoCallWrapper` + `fieldFromBytesCt` + `addAtom`) inside one 68-byte binary! -/
theorem twoCallProg_linked
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {cfg : Arm64CallCfg} {extInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0) :
    Arm64ProgLinkedTraced onExit (twoCallProg_ctx entry) twoCallProg (twoCallHwCompileOf entry)
      (twoCallEnvCtx entry) TracedCallEnv.empty extInd cfg (fun _ => 0) .sysv twoCallTraceInv where
  extSound := fun _ _ _ _ _ _ _ hExt => False.elim hExt
  extTraceInv := fun _ _ _ _ _ _ _ hExt => False.elim hExt
  fnTraceInv := fun sym mf delta hF => by
    simp only [twoCallProg, MidProg.add, MidProg.empty] at hF
    split at hF
    · subst_vars; rfl
    · split at hF
      · subst_vars; exact fieldFromBytesCt_hwTrace_length (entry + 36#64) delta
      · split at hF
        · subst_vars; trivial
        · cases hF
  fnLower := fun sym mf cc sig hF hL hS => by
    have hMono := machCallWpTraced_mono (onExit := onExit) (ctx := twoCallProg_ctx entry)
      (ext := twoCallEnvCtx entry) (stackOf := fun _ => 0) (flavor := .sysv) (traceInv := twoCallTraceInv)
    simp only [twoCallProg, MidProg.add, MidProg.empty] at hF
    split at hF
    · rename_i hEq; subst hEq; injection hF with hMf; subst hMf
      have hCc : cc = aapcs64CallConv 2 1 0 0 := by simpa [twoCallEnvCtx] using hL.symm
      subst hCc
      rw [show callConvToCallSig? (aapcs64CallConv 2 1 0 0) 0 .sysv = some (CallSig.c 2 1 0 .sysv) from rfl] at hS
      injection hS with hSig; subst hSig
      have hWeaken : twoCallProg_ctx entry ⊢ addAtom_ctx (entry + 60#64) :=
        sepConj_mono_left effectsIgnored
          (codeAt_slice_of_bytes (base := entry) (bs := twoCallProg_bytes) (sub := addAtom_bytes)
            (off := 60) (by decide) (by decide) (by decide))
      exact (addAtom_lowerSoundTraced (align4_add halign 15) hMono).weaken_ctx hWeaken
    · split at hF
      · rename_i hEq; subst hEq; injection hF with hMf; subst hMf
        have hCc : cc = aapcs64CallConv 2 0 0 0 := by simpa [twoCallEnvCtx] using hL.symm
        subst hCc
        rw [show callConvToCallSig? (aapcs64CallConv 2 0 0 0) 0 .sysv = some (CallSig.c 2 0 0 .sysv) from rfl] at hS
        injection hS with hSig; subst hSig
        have hWeaken : twoCallProg_ctx entry ⊢ fieldFromBytesCt_ctx (entry + 36#64) :=
          sepConj_mono_left effectsIgnored
            (codeAt_slice_of_bytes (base := entry) (bs := twoCallProg_bytes) (sub := fieldFromBytesCt_bytes)
              (off := 36) (by decide) (by decide) (by decide))
        exact (fieldFromBytesCt_lowerSoundTraced (align4_add halign 9) hMono).weaken_ctx hWeaken
      · split at hF
        · rename_i hEq; subst hEq; injection hF with hMf; subst hMf
          have hCc : cc = aapcs64CallConv 3 1 0 0 := by simpa [twoCallEnvCtx] using hL.symm
          subst hCc
          rw [show callConvToCallSig? (aapcs64CallConv 3 1 0 0) 0 .sysv = some (CallSig.c 3 1 0 .sysv) from rfl] at hS
          injection hS with hSig; subst hSig
          exact twoCallWrapper_lowerSoundTraced halign
        · cases hF

/-- Exact 31-effect hardware CT trace delta of `twoCallWrapper` calling `fieldFromBytesCt` and
    `addAtom` (`128`B exact memory traffic, depending strictly on public `(dst, src, save24)`). -/
@[expose] def twoCallWrapper_hwDelta (entry dst src save24 : BitVec 64) : List _root_.Arm64.Effect :=
  twoCallWrapper_hwTrace entry
    ([.pc 0#64, .memWrite save24 8, .memWrite (save24 + 8#64) 8, .memWrite (save24 + 16#64) 8] ++
     fieldFromBytesCt_hwDelta (entry + 36#64) dst src ++
     [.memRead (save24 + 16#64) 8, .memRead dst 8, .memRead (dst + 8#64) 8] ++
     addAtom_hwTrace (entry + 60#64) [.pc 0#64] ++
     [.memRead save24 8, .memRead (save24 + 8#64) 8])

/-- `twoCallWrapper_hwDelta` is clean under `AsmCore.ctTrace?`. -/
theorem twoCallWrapper_hwDelta_clean (entry dst src save24 : BitVec 64) :
    AsmCore.ctTrace? (twoCallWrapper_hwDelta entry dst src save24) =
      some (twoCallWrapper_hwDelta entry dst src save24) := by
  have hEq : twoCallWrapper_hwDelta entry dst src save24 =
      [.pc entry, .memWrite save24 8, .memWrite (save24 + 8#64) 8,
       .pc (entry + 4#64), .memWrite (save24 + 16#64) 8,
       .pc (entry + 8#64), .pc (entry + 12#64)] ++
      fieldFromBytesCt_hwDelta (entry + 36#64) dst src ++
      [.pc (entry + 16#64), .memRead (save24 + 16#64) 8,
       .pc (entry + 20#64), .memRead dst 8, .memRead (dst + 8#64) 8,
       .pc (entry + 24#64), .pc (entry + 60#64), .pc ((entry + 60#64) + 4#64),
       .pc (entry + 28#64), .memRead save24 8, .memRead (save24 + 8#64) 8,
       .pc (entry + 32#64)] := by
    unfold twoCallWrapper_hwDelta
    rw [twoCallWrapper_hwTrace_eq entry save24 (save24 + 8#64) (save24 + 16#64)
      (save24 + 16#64) dst (dst + 8#64) save24 (save24 + 8#64)
      (fieldFromBytesCt_hwDelta (entry + 36#64) dst src)
      (addAtom_hwTrace (entry + 60#64) [.pc 0#64])
      (fieldFromBytesCt_hwTrace_length _ _) rfl]
    simp [addAtom_hwTrace, List.append_assoc]
  rw [hEq]
  simp [fieldFromBytesCt_hwDelta, fieldFromBytesCt_hwTrace, fieldFromBytesCt_irDelta,
    AsmCore.ctTrace?, AsmCore.ctEffect?]

/-- Exact memory-access byte count of `twoCallWrapper_hwDelta` (`128` bytes). -/
theorem twoCallWrapper_hwDelta_memBytes (entry dst src save24 : BitVec 64) :
    AsmCore.memAccessBytes (twoCallWrapper_hwDelta entry dst src save24) = 128 := by
  have hEq : twoCallWrapper_hwDelta entry dst src save24 =
      [.pc entry, .memWrite save24 8, .memWrite (save24 + 8#64) 8,
       .pc (entry + 4#64), .memWrite (save24 + 16#64) 8,
       .pc (entry + 8#64), .pc (entry + 12#64)] ++
      fieldFromBytesCt_hwDelta (entry + 36#64) dst src ++
      [.pc (entry + 16#64), .memRead (save24 + 16#64) 8,
       .pc (entry + 20#64), .memRead dst 8, .memRead (dst + 8#64) 8,
       .pc (entry + 24#64), .pc (entry + 60#64), .pc ((entry + 60#64) + 4#64),
       .pc (entry + 28#64), .memRead save24 8, .memRead (save24 + 8#64) 8,
       .pc (entry + 32#64)] := by
    unfold twoCallWrapper_hwDelta
    rw [twoCallWrapper_hwTrace_eq entry save24 (save24 + 8#64) (save24 + 16#64)
      (save24 + 16#64) dst (dst + 8#64) save24 (save24 + 8#64)
      (fieldFromBytesCt_hwDelta (entry + 36#64) dst src)
      (addAtom_hwTrace (entry + 60#64) [.pc 0#64])
      (fieldFromBytesCt_hwTrace_length _ _) rfl]
    simp [addAtom_hwTrace, List.append_assoc]
  rw [hEq]
  dsimp only [fieldFromBytesCt_hwDelta, fieldFromBytesCt_hwTrace, fieldFromBytesCt_irDelta]
  rfl

/-- Sum of the first two little-endian 64-bit limbs of a 32-byte field element. -/
@[expose] def twoCallSpecVal (srcBs : List (BitVec 8)) : BitVec 64 :=
  word64OfBytesLE (fieldFromBytesSpec srcBs |>.take 8) 0 +
  word64OfBytesLE ((fieldFromBytesSpec srcBs |>.drop 8).take 8) 0

/-- Multi-function V5 traced proof of `twoCallWrapper` via `wpTracedProgCall` (exact `128`B
    `memCredits`, secret limb sum flowing across BOTH internal calls `sym 1` and `sym 2`). -/
theorem twoCallWrapper_wpTracedProgCall
    {cfg : Arm64CallCfg} {extInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    (entry dst src save24 : BitVec 64) (dq : Dfrac) (dst0 srcBs save0 : List (BitVec 8))
    (hDstLen : dst0.length = 32) (hSrcLen : srcBs.length = 32) (hSaveLen : save0.length = 24) :
    (ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ ptsTo save24 .full save0 ∗
      memCredits 128 ∗ ditOwn .discarded true) ⊢
      wpTracedProgCall arm64TracedArch twoCallProg (twoCallHwCompileOf entry)
        (twoCallEnvCtx entry) TracedCallEnv.empty extInd cfg onExit 0 2
        [.int .w64 dst, .int .w64 src, .int .w64 save24] []
        (fun rets delta =>
          ⌜delta = twoCallWrapper_hwDelta entry dst src save24⌝ ∗
          ⌜rets = [.int .w64 (twoCallSpecVal srcBs)]⌝ ∗
          ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs ∗
          ptsToUninit save24 24) := by
  have hProgMono := wpTracedProgCall_mono (T := arm64TracedArch) (P := twoCallProg)
    (hwCompileOf := twoCallHwCompileOf entry) (envCtx := twoCallEnvCtx entry)
    (extCalls := TracedCallEnv.empty) (extInd := extInd) (cfg := cfg) (onExit := onExit)
  refine wpTracedProgCall_enter (T := arm64TracedArch)
    (P := twoCallProg) (hwCompileOf := twoCallHwCompileOf entry) (sym := 0)
    (mf := { fn := twoCallWrapper_fn, cc := 2 }) rfl rfl fun ab _ => ?_
  dsimp only [twoCallWrapper_fn, midAllocaRes_nil]
  refine Entails.trans (by
      change ((ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ ptsTo save24 .full save0 ∗
        memCredits 128 ∗ ditOwn .discarded true) ∗ emp) ⊢ _
      sep_perm :
      _ ⊢ (ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ ptsTo save24 .full save0 ∗ memCredits 128) ∗
        ditOwn .discarded true) ?_
  refine arm64WpTracedBlock_enter_dit hProgMono rfl ?_
  refine arm64WpTracedOps_undef fun v19 hv19 => arm64WpTracedOps_undef fun v30 hv30 => ?_
  have ⟨w19, hW19⟩ : ∃ w : BitVec 64, v19 = .int .w64 w := by cases v19 <;> cases hv19; exact ⟨_, rfl⟩
  have ⟨w30, hW30⟩ : ∃ w : BitVec 64, v30 = .int .w64 w := by cases v30 <;> cases hv30; exact ⟨_, rfl⟩
  subst hW19; subst hW30
  -- Store 1: `[save24 + 0] := w19` (`128 = 8 + 120`)
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo save24 .full save0 ∗ memCredits (8 + 120) ∗ ditOwn .discarded true ∗
        (ptsTo dst .full dst0 ∗ ptsTo src dq srcBs)) ?_
  refine arm64WpTracedOps_store_slice_credits (w := .w64) (base := save24) (off := 0) (restCred := 120)
    (by simp [envGet, Val.as64]) rfl (by simp [MemW.bytes, hSaveLen]) ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)
  -- Store 2: `[save24 + 8] := w30` (`120 = 8 + 112`)
  refine arm64WpTracedOps_store_slice_credits (w := .w64) (base := save24) (off := 8) (restCred := 112)
    (by simp [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt])
    rfl (by simp [Val.encodeLE, leBytes64, MemW.bytes, hSaveLen]) ?_
  refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_pure_nonDiv rfl ?_)
  -- Store 3: `[save24 + 16] := dst` (`112 = 8 + 104`)
  refine arm64WpTracedOps_store_slice_credits (w := .w64) (base := save24) (off := 16) (restCred := 104)
    (by simp [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt])
    rfl (by simp [Val.encodeLE, leBytes64, MemW.bytes, hSaveLen]) ?_
  have hSaveEq :
      let s1 := save0.take 0 ++ Val.encodeLE .w64 (.int .w64 w19) ++ save0.drop 8
      let s2 := s1.take 8 ++ Val.encodeLE .w64 (.int .w64 w30) ++ s1.drop 16
      s2.take 16 ++ Val.encodeLE .w64 (.int .w64 dst) ++ s2.drop 24 =
      leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst := by
    dsimp only [Val.encodeLE]
    simp only [List.take_zero, List.nil_append]
    have hL1 : (leBytes64 w19).length = 8 := by simp [leBytes64]
    have hL2 : (leBytes64 w30).length = 8 := by simp [leBytes64]
    have hT8 : (leBytes64 w19 ++ save0.drop 8).take 8 = leBytes64 w19 := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hT8]
    have hT16 : (leBytes64 w19 ++ leBytes64 w30 ++ (leBytes64 w19 ++ save0.drop 8).drop 16).take 16 =
        leBytes64 w19 ++ leBytes64 w30 := by
      rw [List.take_append_of_le_length (by simp [hL1, hL2]),
        List.take_of_length_le (by simp [hL1, hL2])]
    have hD24 : (leBytes64 w19 ++ leBytes64 w30 ++ (leBytes64 w19 ++ save0.drop 8).drop 16).drop 24 = [] := by
      rw [List.drop_eq_nil_iff]; simp [hL1, hL2, hSaveLen]
    rw [hT16, hD24, List.append_nil]
  simp only [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, MemW.bytes, Val.asInt,
    Nat.zero_add, show (8 + 8 : Nat) = 16 from rfl, show (16 + 8 : Nat) = 24 from rfl]
  rw [hSaveEq]
  -- Call 1: `sym 1 = fieldFromBytesCt(dst, src)` consuming `64` of `104` credits (`104 = 64 + 40`)
  have hDitDup : ditOwn .discarded true ⊢ (ditOwn .discarded true ∗ ditOwn .discarded true) :=
    Entails.of_eq (pers_dup _)
  have hCredSplit : memCredits 104 = (memCredits 64 ∗ memCredits 40) := memCredits_add 64 40
  rw [hCredSplit]
  let trBefore1 : List _root_.Arm64.Effect :=
    ((([] ++ [.pc (BitVec.ofNat 64 ({ fn := twoCallWrapper_fn, cc := 2 } : MidFn).fn.entry)]) ++
      [.memWrite (save24 + 0#64) 8]) ++ [.memWrite (save24 + 8#64) 8]) ++ [.memWrite (save24 + 16#64) 8]
  refine wpTracedProgOps_call (T := arm64TracedArch)
    (P_callee := ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ memCredits 64 ∗ ditOwn .discarded true)
    (F := ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗
      memCredits 40 ∗ ditOwn .discarded true)
    (Q_callee := fun rets delta =>
      ⌜delta = trBefore1 ++ fieldFromBytesCt_hwDelta (entry + 36#64) dst src⌝ ∗
      ⌜rets = []⌝ ∗
      ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs)
    ?_ ?_ fun rets1 tr1 => ?_
  · refine wpTracedProgCall_enter (T := arm64TracedArch)
      (P := twoCallProg) (hwCompileOf := twoCallHwCompileOf entry) (sym := 1)
      (mf := { fn := fieldFromBytesCt_l1, cc := 0 }) rfl rfl fun ab1 _ => ?_
    have hAll1 : fieldFromBytesCt_l1.allocas = [] := rfl
    rw [hAll1, midAllocaRes_nil]
    refine Entails.trans (by
        change ((ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ memCredits 64 ∗ ditOwn .discarded true) ∗ emp) ⊢ _
        sep_perm :
        _ ⊢ ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ memCredits 64 ∗ ditOwn .discarded true) ?_
    refine Entails.trans
      (fieldFromBytesCt_wpTracedFn_exact (envCtx := twoCallEnvCtx entry) (cfg := cfg)
        (callRec := wpTracedProgCall arm64TracedArch twoCallProg (twoCallHwCompileOf entry)
          (twoCallEnvCtx entry) TracedCallEnv.empty extInd cfg onExit)
        (callInd := extInd) (ab := ab1) (onExit := onExit)
        hProgMono dst src dq dst0 srcBs hDstLen hSrcLen) ?_
    refine wpTracedFn_mono (T := arm64TracedArch)
      (fun s c a t f1 f2 hf => hProgMono s c a t f1 f2 hf) hProgMono (fun _ _ h => h) ?_ ?_ _ []
    · intro rets delta
      refine AtomSep.bupd_mono (sepConj_mono_right emp ?_)
      refine pure_sepConj_elim_left fun hD => ?_
      subst hD
      exact pure_sepConj_intro_left rfl Entails.rfl
    · intro rets delta
      refine AtomSep.bupd_mono (sepConj_mono_right emp ?_)
      refine pure_sepConj_elim_left fun hD => ?_
      subst hD
      exact pure_sepConj_intro_left rfl Entails.rfl
  · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hDitDup Entails.rfl))) ?_
    change _ ⊢ ((ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ memCredits 64 ∗ ditOwn .discarded true) ∗
      (ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗
        memCredits 40 ∗ ditOwn .discarded true))
    sep_perm
  · refine Entails.trans (by
        change ((⌜tr1 = trBefore1 ++ fieldFromBytesCt_hwDelta (entry + 36#64) dst src⌝ ∗
            ⌜rets1 = []⌝ ∗ ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs) ∗
          (ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗
            memCredits 40 ∗ ditOwn .discarded true)) ⊢ _
        sep_perm :
        _ ⊢ ⌜tr1 = trBefore1 ++ fieldFromBytesCt_hwDelta (entry + 36#64) dst src⌝ ∗ ⌜rets1 = []⌝ ∗
          (ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗
            memCredits (8 + 32) ∗ ditOwn .discarded true ∗
            (ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))) ?_
    refine pure_sepConj_elim_left fun hTr1 => pure_sepConj_elim_left fun hRets1 => ?_
    subst hTr1; subst hRets1
    dsimp only [List.reverse_nil, List.nil_append]
    -- Load 1: `dst' := [save24 + 16]` (`40 = 8 + 32`)
    refine arm64WpTracedOps_load_slice_credits (w := .w64) (base := save24) (off := 16) (restCred := 32)
      (by simp [envGet, Val.as64])
      (by simp [leBytes64, MemW.bytes]) ?_
    have hReadDst : Val.decodeLE .w64 (((leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst).drop 16).take 8) =
        .int .w64 dst := by
      have hDrop : ((leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst).drop 16).take 8 = leBytes64 dst := by
        have hL : (leBytes64 w19 ++ leBytes64 w30).length = 16 := by simp [leBytes64]
        rw [List.drop_append, hL, Nat.sub_self, List.drop_zero,
          List.drop_of_length_le (by omega), List.nil_append,
          List.take_of_length_le (by simp [leBytes64])]
      rw [hDrop]; simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]
    rw [show MemW.w64.bytes = 8 from rfl, hReadDst]
    -- Load 2: `limb0 := [dst + 0]` (`32 = 8 + 24`)
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ memCredits (8 + 24) ∗ ditOwn .discarded true ∗
          (ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗ ptsTo src dq srcBs)) ?_
    refine arm64WpTracedOps_load_slice_credits (w := .w64) (base := dst) (off := 0) (restCred := 24)
      (by simp [envGet, Val.as64]) (by simp [fieldFromBytesSpec_length, MemW.bytes]) ?_
    refine arm64WpTracedOps_pure_nonDiv rfl ?_
    -- Load 3: `limb1 := [dst + 8]` (`24 = 8 + 16`)
    refine arm64WpTracedOps_load_slice_credits (w := .w64) (base := dst) (off := 8) (restCred := 16)
      (by simp [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt])
      (by simp [fieldFromBytesSpec_length, MemW.bytes]) ?_
    -- Call 2: `sum := addAtom(limb0, limb1)` (0 memory credits!)
    let limb0 : BitVec 64 := word64OfBytesLE (fieldFromBytesSpec srcBs |>.take 8) 0
    let limb1 : BitVec 64 := word64OfBytesLE ((fieldFromBytesSpec srcBs |>.drop 8).take 8) 0
    let trBefore2 : List _root_.Arm64.Effect :=
      ((((trBefore1 ++ fieldFromBytesCt_hwDelta (entry + 36#64) dst src) ++
        [.memRead (save24 + 16#64) 8]) ++ [.memRead (dst + 0#64) 8]) ++ [.memRead (dst + 8#64) 8])
    refine wpTracedProgOps_call (T := arm64TracedArch)
      (P_callee := ditOwn .discarded true)
      (F := ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗
        memCredits (8 + 8) ∗ ditOwn .discarded true ∗
        (ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))
      (Q_callee := fun rets delta =>
        ⌜delta = trBefore2 ++ addAtom_hwTrace (entry + 60#64) [.pc 0#64]⌝ ∗
        ⌜rets = [.int .w64 (limb0 + limb1)]⌝)
      ?_ ?_ fun rets2 tr2 => ?_
    · refine wpTracedProgCall_enter_noAllocas (T := arm64TracedArch)
        (P := twoCallProg) (hwCompileOf := twoCallHwCompileOf entry) (sym := 2)
        (mf := { fn := addAtom_fn, cc := 1 }) rfl rfl rfl fun ab2 _ => ?_
      refine Entails.trans (by sep_perm : ditOwn .discarded true ⊢ emp ∗ ditOwn .discarded true) ?_
      refine arm64WpTracedBlock_enter_dit hProgMono rfl ?_
      refine arm64WpTracedOps_pure_nonDiv rfl ?_
      refine wpTracedOps_nil (T := arm64TracedArch) (arm64WpTracedTerm_ret ?_)
      refine Entails.trans (affine_elim _) ?_
      refine pure_sepConj_intro_left rfl (pure_intro ?_)
      simp [envGetList, envGet, argAt, evalCorePureOp, evalBinOp, Val.asInt, Val.decodeLE,
        MemW.bytes, limb0, limb1]
    · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hDitDup Entails.rfl))) ?_
      change _ ⊢ (ditOwn .discarded true ∗
        (ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗
          memCredits (8 + 8) ∗ ditOwn .discarded true ∗
          (ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs)))
      sep_perm
    · refine Entails.trans (by
          change ((⌜tr2 = trBefore2 ++ addAtom_hwTrace (entry + 60#64) [.pc 0#64]⌝ ∗
              ⌜rets2 = [.int .w64 (limb0 + limb1)]⌝) ∗
            (ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗
              memCredits (8 + 8) ∗ ditOwn .discarded true ∗
              (ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))) ⊢ _
          sep_perm :
          _ ⊢ ⌜tr2 = trBefore2 ++ addAtom_hwTrace (entry + 60#64) [.pc 0#64]⌝ ∗
            ⌜rets2 = [.int .w64 (limb0 + limb1)]⌝ ∗
            (ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ∗
              memCredits (8 + 8) ∗ ditOwn .discarded true ∗
              (ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))) ?_
      refine pure_sepConj_elim_left fun hTr2 => pure_sepConj_elim_left fun hRets2 => ?_
      subst hTr2; subst hRets2
      -- Load 4: `r19 := [save24 + 0]` (`16 = 8 + 8`)
      refine arm64WpTracedOps_load_slice_credits (w := .w64) (base := save24) (off := 0) (restCred := 8)
        (by simp [envGet, Val.as64]) (by simp [leBytes64, MemW.bytes]) ?_
      -- Load 5: `r30 := [save24 + 8]` (`8 = 8 + 0`)
      refine arm64WpTracedOps_load_slice_credits (w := .w64) (base := save24) (off := 8) (restCred := 0)
        (by simp [envGet, evalCorePureOp, evalBinOp, envGetList, argAt, Val.as64, Val.asInt])
        (by simp [leBytes64, MemW.bytes]) ?_
      have hRead19 : Val.decodeLE .w64 (((leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst).drop 0).take 8) =
          .int .w64 w19 := by
        have hT : ((leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst).drop 0).take 8 = leBytes64 w19 := by
          rw [List.drop_zero, List.append_assoc, List.take_append_of_le_length (by simp [leBytes64]),
            List.take_of_length_le (by simp [leBytes64])]
        rw [hT]; simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]
      have hRead30 : Val.decodeLE .w64 (((leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst).drop 8).take 8) =
          .int .w64 w30 := by
        have hT : ((leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst).drop 8).take 8 = leBytes64 w30 := by
          rw [List.append_assoc, List.drop_append_of_le_length (by simp [leBytes64]),
            List.drop_of_length_le (by simp [leBytes64]), List.nil_append,
            List.take_append_of_le_length (by simp [leBytes64]),
            List.take_of_length_le (by simp [leBytes64])]
        rw [hT]; simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]
      rw [show MemW.w64.bytes = 8 from rfl, hRead19, hRead30]
      -- Both `Op.assert`s hold by reflexivity (`w19 == w19`, `w30 == w30`), then `ret [sum]`!
      refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_assert
        (by simp [envGet, evalCorePureOp, evalCmpPred, envGetList, argAt, Val.asInt, Val.asBool]) ?_)
      refine arm64WpTracedOps_pure_nonDiv rfl (arm64WpTracedOps_assert
        (by simp [envGet, evalCorePureOp, evalCmpPred, envGetList, argAt, Val.asInt, Val.asBool]) ?_)
      refine wpTracedOps_nil (T := arm64TracedArch) (arm64WpTracedTerm_ret ?_)
      have hToUninit : ptsTo save24 .full (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst) ⊢
          |==> ptsToUninit save24 24 := by
        have hLen24 : (leBytes64 w19 ++ leBytes64 w30 ++ leBytes64 dst).length = 24 := by simp [leBytes64]
        rw [← hLen24]
        exact AtomSep.ptsTo_uninit_of_full save24 _
      refine Entails.trans (sepConj_mono_left _ hToUninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
      refine Entails.trans ?_ (Entails.of_eq (emp_sepConj _).symm)
      refine pure_sepConj_intro_left ?_ (pure_sepConj_intro_left ?_ ?_)
      · change twoCallWrapper_hwTrace entry
              (trBefore2 ++ addAtom_hwTrace (entry + 60#64) [_root_.Arm64.Effect.pc 0#64] ++
                  [_root_.Arm64.Effect.memRead (save24 + 0#64) 8] ++
                [_root_.Arm64.Effect.memRead (save24 + 8#64) 8]) =
            twoCallWrapper_hwDelta entry dst src save24
        exact congrArg (twoCallWrapper_hwTrace entry)
          (by simp [twoCallWrapper_fn, trBefore2, trBefore1, BitVec.add_zero, List.append_assoc])
      · simp [envGetList, envGet, twoCallSpecVal, limb0, limb1]
      · refine Entails.trans (by sep_perm :
            _ ⊢ (memCredits 0 ∗ ditOwn .discarded true) ∗
              (ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs ∗ ptsToUninit save24 24)) ?_
        exact sepConj_elim_right _ _

/-- Public parameters `(dst, src, save24, dq)` for `twoCallWrapper`. -/
abbrev TwoCallPub := BitVec 64 × BitVec 64 × BitVec 64 × Dfrac
/-- Secret byte buffers `(dst0, srcBs, save0)` for `twoCallWrapper`. -/
abbrev TwoCallSec := List (BitVec 8) × List (BitVec 8) × List (BitVec 8)

/-- **CLOSED ZERO-HYPOTHESIS MULTI-FUNCTION `CtFnSpecAt`** for the 3-function 68-byte binary
    (`twoCallWrapper` calling `fieldFromBytesCt` + `addAtom`), proved via `Arm64ProgLinkedTraced`
    + `ctFnSpecAt_of_wpTracedProgCall_ctx` with exact `128`-byte memory accounting! -/
theorem twoCallWrapper_ctFnSpecAt
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0) :
    twoCallProg_ctx entry ⊢
      CtFnSpecAt onExit entry
        (fun (pub : TwoCallPub) (sec : TwoCallSec) ct0 ctDelta =>
          CallSpec.withCt
            { sig := CallSig.c 3 1 0 .sysv
              pre := fun args =>
                ⌜args = [.gpr pub.1, .gpr pub.2.1, .gpr pub.2.2.1] ∧
                  sec.1.length = 32 ∧ sec.2.1.length = 32 ∧ sec.2.2.length = 24⌝ ∗
                ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2.2 sec.2.1 ∗
                ptsTo pub.2.2.1 .full sec.2.2 ∗ memCredits 128
              post := fun _ rets =>
                ⌜rets = [.gpr (twoCallSpecVal sec.2.1)]⌝ ∗
                ptsTo pub.1 .full (fieldFromBytesSpec sec.2.1) ∗
                ptsTo pub.2.1 pub.2.2.2 sec.2.1 ∗ ptsToUninit pub.2.2.1 24 }
            ct0 ctDelta) := by
  refine ctFnSpecAt_of_wpTracedProgCall_ctx (Pub := TwoCallPub) (Sec := TwoCallSec)
    (P := twoCallProg) (hwCompileOf := twoCallHwCompileOf entry)
    (envCtx := twoCallEnvCtx entry) (extCalls := TracedCallEnv.empty)
    (extInd := TracedCallIndEnv.empty) (cfg := { tlsBase := 0#64 })
    (stackOf := fun _ => 0) (flavor := .sysv) (traceInv := twoCallTraceInv)
    (sym := 0) (ccId := 2) (cc := aapcs64CallConv 3 1 0 0) (sig := CallSig.c 3 1 0 .sysv)
    (spec := fun pub sec =>
      { sig := CallSig.c 3 1 0 .sysv
        pre := fun args =>
          ⌜args = [.gpr pub.1, .gpr pub.2.1, .gpr pub.2.2.1] ∧
            sec.1.length = 32 ∧ sec.2.1.length = 32 ∧ sec.2.2.length = 24⌝ ∗
          ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2.2 sec.2.1 ∗
          ptsTo pub.2.2.1 .full sec.2.2 ∗ memCredits 128
        post := fun _ rets =>
          ⌜rets = [.gpr (twoCallSpecVal sec.2.1)]⌝ ∗
          ptsTo pub.1 .full (fieldFromBytesSpec sec.2.1) ∗
          ptsTo pub.2.1 pub.2.2.2 sec.2.1 ∗ ptsToUninit pub.2.2.1 24 })
    (fun _ _ => rfl) (twoCallProg_linked halign) rfl rfl fun pub =>
    ⟨twoCallWrapper_hwDelta entry pub.1 pub.2.1 pub.2.2.1, fun sec args _ => ?_⟩
  change (twoCallProg_ctx entry ∗ ditOwn .discarded true ∗
      (⌜args = [.gpr pub.1, .gpr pub.2.1, .gpr pub.2.2.1] ∧
        sec.1.length = 32 ∧ sec.2.1.length = 32 ∧ sec.2.2.length = 24⌝ ∗
      ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2.2 sec.2.1 ∗
      ptsTo pub.2.2.1 .full sec.2.2 ∗ memCredits 128)) ⊢ _
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜args = [.gpr pub.1, .gpr pub.2.1, .gpr pub.2.2.1] ∧
          sec.1.length = 32 ∧ sec.2.1.length = 32 ∧ sec.2.2.length = 24⌝ ∗
        (twoCallProg_ctx entry ∗
          (ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2.2 sec.2.1 ∗
           ptsTo pub.2.2.1 .full sec.2.2 ∗ memCredits 128 ∗ ditOwn .discarded true))) ?_
  refine pure_sepConj_elim_left fun ⟨hArgs, hDstLen, hSrcLen, hSaveLen⟩ => ?_
  subst hArgs
  dsimp only [List.map, ctAbiValToV4Val]
  refine Entails.trans (sepConj_elim_right (twoCallProg_ctx entry) _) ?_
  refine Entails.trans
    (twoCallWrapper_wpTracedProgCall (cfg := { tlsBase := 0#64 }) (extInd := TracedCallIndEnv.empty)
      (onExit := onExit) entry pub.1 pub.2.1 pub.2.2.1 pub.2.2.2 sec.1 sec.2.1 sec.2.2
      hDstLen hSrcLen hSaveLen) ?_
  refine wpTracedProgCall_mono (T := arm64TracedArch) 0 2 _ [] _ _ fun rets delta => ?_
  refine sepConj_mono_right _ (pure_sepConj_elim_left fun hR => ?_)
  subst hR
  exact pure_sepConj_intro_left rfl Entails.rfl

/-- `Arm64CtWitness` for the 3-function 2-call binary (`memCost = 128` exact). -/
@[expose] def twoCallWrapper_witness (entry : BitVec 64) : Arm64CtWitness TwoCallPub TwoCallSec :=
  Arm64CtWitness.ofV5Trace
    (fun pub => twoCallWrapper_hwDelta entry pub.1 pub.2.1 pub.2.2.1)
    (fun pub => ⟨_, twoCallWrapper_hwDelta_clean entry pub.1 pub.2.1 pub.2.2.1⟩)

/-- Exact memory cost of `twoCallWrapper_witness` is `128` bytes. -/
theorem twoCallWrapper_witness_memCost (entry : BitVec 64) (pub : TwoCallPub) :
    (twoCallWrapper_witness entry).memCost pub = 128 :=
  twoCallWrapper_hwDelta_memBytes entry pub.1 pub.2.1 pub.2.2.1

/-- Driver-parameterized whole-ELF `ElfRunsTo (memAccessBytes = 128)` harness lifting the closed
    zero-hypothesis `twoCallWrapper_ctFnSpecAt` into whole-binary adequacy for any caller-supplied
    ELF image `img` whose loaded states carry `twoCallProg_bytes` at `entry`. (For a 0-hypothesis
    concrete-image whole-process proof, see `retTinyImg_closed_ct_and_memExact` below.) -/
theorem twoCallWrapper_wholeElf_memExact
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {img : ElfImage} {entry : BitVec 64}
    (halign : entry.toNat % 4 = 0)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ _root_.Arm64.USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hWorldCode : ∀ (inputs : ProcessInputs) (s0 : _root_.Arm64.State),
      valid inputs → img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ (fullStateWorld s0 ∗ codeAt entry twoCallProg_bytes))
    (hExec : ∀ (inputs : ProcessInputs) (s0 : _root_.Arm64.State),
      valid inputs → img.loadState inputs = .ok s0 →
      let onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop := fun out tr =>
        post inputs out ∧ AsmCore.memAccessBytes tr = 128
      (fullStateWorld s0 ∗ ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗
        memBoundCap 128 ∗ memCredits 128 ∗
        CtFnSpecAt onExit entry
          (fun (pub : TwoCallPub) (sec : TwoCallSec) ct0 ctDelta =>
            CallSpec.withCt
              { sig := CallSig.c 3 1 0 .sysv
                pre := fun args =>
                  ⌜args = [.gpr pub.1, .gpr pub.2.1, .gpr pub.2.2.1] ∧
                    sec.1.length = 32 ∧ sec.2.1.length = 32 ∧ sec.2.2.length = 24⌝ ∗
                  ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2.2 sec.2.1 ∗
                  ptsTo pub.2.2.1 .full sec.2.2 ∗ memCredits 128
                post := fun _ rets =>
                  ⌜rets = [.gpr (twoCallSpecVal sec.2.1)]⌝ ∗
                  ptsTo pub.1 .full (fieldFromBytesSpec sec.2.1) ∗
                  ptsTo pub.2.1 pub.2.2.2 sec.2.1 ∗ ptsToUninit pub.2.2.1 24 }
              ct0 ctDelta)) ⊢
        ExecAtEff onExit img.entry) :
    _root_.Arm64.Process.ElfRunsTo elfBytes valid post (fun _ _ => False) _root_.Arm64.Program.pureMem
      (fun _ _ tr => AsmCore.memAccessBytes tr = 128) := by
  refine elfRunsTo_memExact_of_v5_traced (B := fun _ => 128)
    hparse htop hrlim hload_ex fun inputs s0 hval hload => ?_
  let onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop := fun out tr =>
    post inputs out ∧ AsmCore.memAccessBytes tr = 128
  have hEffOfMode : ctModeCtx ⊢ (ctModeCtx ∗ effectsIgnored) := by
    refine Entails.trans (Entails.of_eq (pers_dup ctModeCtx)) (sepConj_mono Entails.rfl ?_)
    unfold ctModeCtx
    exact sepConj_elim_left _ _
  have hSpec := twoCallWrapper_ctFnSpecAt (onExit := onExit) halign
  refine Entails.trans (sepConj_mono (hWorldCode inputs s0 hval hload) (sepConj_mono hEffOfMode Entails.rfl)) ?_
  refine Entails.trans (by dsimp only [twoCallProg_ctx]; sep_perm :
      _ ⊢ twoCallProg_ctx entry ∗
        (fullStateWorld s0 ∗ ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗
          memBoundCap 128 ∗ memCredits 128)) ?_
  refine Entails.trans (sepConj_mono_left _ hSpec) ?_
  exact Entails.trans (by sep_perm) (hExec inputs s0 hval hload)

/-! ## 5. Fuel-Free Loop Verification (`fieldSqrDitLoop` via `wpTracedBlock_loop_gen`)

Proves the 71-instruction, 3-block `FEAT_DIT` squaring loop `fieldSqrDitLoop_l1` (14 `UMULH`
`.ditSafe` raw islands per iteration, `0` bytes of memory traffic) using V5 trace-threaded
strong `Nat` loop induction `wpTracedBlock_loop_gen` (ZERO fuel induction, ZERO Shallow V4
`Origins`/`MemState`). Unlike non-trace-threaded WP, `wpTracedFn` directly proves
that the exact accumulated IR trace delta equals `fieldSqrDitLoop_irDelta n` (depending strictly
on the public iteration count `n ≥ 1`, never on the four secret limbs `(x0, x1, x2, x3)`). -/

/-- Exact per-iteration IR trace emitted by block 1 (plus final exit block 2) of
    `fieldSqrDitLoop_l1` for `n` remaining squaring iterations. -/
def fieldSqrDitLoop_loopTrace : Nat → List _root_.Arm64.Effect
  | 0 => []
  | 1 => [_root_.Arm64.Effect.pc 1#64, .pc 1#64, .pc 0#64, .pc 2#64]
  | n + 2 => [_root_.Arm64.Effect.pc 1#64, .pc 1#64, .pc 1#64] ++ fieldSqrDitLoop_loopTrace (n + 1)

/-- Exact whole-function IR trace delta for `fieldSqrDitLoop_l1` parameterized strictly by
    public iteration count `n ≥ 1`. -/
def fieldSqrDitLoop_irDelta (n : Nat) : List _root_.Arm64.Effect :=
  _root_.Arm64.Effect.pc 0#64 :: fieldSqrDitLoop_loopTrace n

/-- Every per-iteration loop trace `fieldSqrDitLoop_loopTrace n` is clean under `AsmCore.ctTrace?`. -/
theorem fieldSqrDitLoop_loopTrace_clean (n : Nat) :
    AsmCore.ctTrace? (fieldSqrDitLoop_loopTrace n) = some (fieldSqrDitLoop_loopTrace n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => rfl
      | succ m =>
          rw [fieldSqrDitLoop_loopTrace, ctTrace?_append, ih]
          rfl

/-- `fieldSqrDitLoop_irDelta n` is clean under `AsmCore.ctTrace?`. -/
theorem fieldSqrDitLoop_irDelta_clean (n : Nat) :
    AsmCore.ctTrace? (fieldSqrDitLoop_irDelta n) = some (fieldSqrDitLoop_irDelta n) := by
  rw [fieldSqrDitLoop_irDelta, ← List.singleton_append, ctTrace?_append,
    fieldSqrDitLoop_loopTrace_clean]
  rfl

/-- `fieldSqrDitLoop_loopTrace n` performs `0` bytes of memory traffic. -/
theorem fieldSqrDitLoop_loopTrace_memBytes (n : Nat) :
    AsmCore.memAccessBytes (fieldSqrDitLoop_loopTrace n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => rfl
      | succ m =>
          rw [fieldSqrDitLoop_loopTrace, memAccessBytes_append, ih]
          rfl

/-- `fieldSqrDitLoop_irDelta n` performs `0` bytes of memory traffic. -/
theorem fieldSqrDitLoop_irDelta_memBytes (n : Nat) :
    AsmCore.memAccessBytes (fieldSqrDitLoop_irDelta n) = 0 := by
  rw [fieldSqrDitLoop_irDelta, ← List.singleton_append, memAccessBytes_append,
    fieldSqrDitLoop_loopTrace_memBytes]
  rfl

private theorem fieldSqrDitLoop_loopTrace_eq_ditSafe (m : Nat) :
    PureLoopInfo.ditSafeLoopTrace 1 true m ++ [_root_.Arm64.Effect.pc 2#64] =
      fieldSqrDitLoop_loopTrace (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [PureLoopInfo.ditSafeLoopTrace, List.replicate_succ, List.flatten_cons,
        List.append_assoc, fieldSqrDitLoop_loopTrace] at ih ⊢
      exact congrArg ([_root_.Arm64.Effect.pc 1#64, .pc 1#64, .pc 1#64] ++ ·) ih

private abbrev fieldSqrDitLoop_blk1 : V4Block := fieldSqrDitLoop_l1.blocks[1]!
private abbrev fieldSqrDitLoop_blk1_pref : List Op := fieldSqrDitLoop_blk1.ops.take 246
private abbrev fieldSqrDitLoop_blk1_suf : List Op := fieldSqrDitLoop_blk1.ops.drop 246

private theorem fieldSqrDitLoop_blk1_pref_chk :
    ∃ tenvP, checkPureTypedOps fieldSqrDitLoop_blk1.params.reverse fieldSqrDitLoop_blk1_pref = some tenvP ∧
      tenvP.length - fieldSqrDitLoop_blk1.params.reverse.length = 246 :=
  ⟨(checkPureTypedOps fieldSqrDitLoop_blk1.params.reverse fieldSqrDitLoop_blk1_pref).get (by decide),
    by simp, by decide⟩

private theorem fieldSqrDitLoop_blk1_info :
    ∃ info, checkPureCountedLoop fieldSqrDitLoop_l1 1 = some info ∧
      info.blk = fieldSqrDitLoop_blk1 ∧ info.condVar = 0 ∧ info.backOnTrue = true ∧
      info.backArgs = [27, 21, 15, 8, 6, 255, 254] ∧ info.exitBlk = 2 ∧ info.exitArgs = [27, 21] :=
  ⟨(checkPureCountedLoop fieldSqrDitLoop_l1 1).get (by decide), by simp, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Trace-threaded V5 `wpTracedFn` theorem for the 71-instruction, 3-block `FEAT_DIT` loop
    `fieldSqrDitLoop_l1`: proved via the one-time `ProofLib.Arm64.V5.FunctionalizeLoop`
    metatheorem (`wpTracedBlock_of_ditSafePureCountedLoop` + O(1) prefix-slice lookup
    `evalPureTypedOps_envGet_old`), with zero ad-hoc loop tactics or manual op stepping. -/
theorem fieldSqrDitLoop_wpTracedFn
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp RegWidth}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    {callInd : TracedCallIndEnv SepProp RegWidth}
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (n : Nat) (hn1 : 1 ≤ n) (hnLt : n < 2 ^ 64)
    (x0 x1 x2 x3 : BitVec 64) (tr : List _root_.Arm64.Effect) :
    ditOwn .discarded true ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd fieldSqrDitLoop_l1 ab
        (fun rets delta =>
          ⌜rets.length = 2 ∧ delta = tr ++ fieldSqrDitLoop_irDelta n⌝ ∗ ditOwn .discarded true)
        (fun rets delta =>
          ⌜rets.length = 2 ∧ delta = tr ++ fieldSqrDitLoop_irDelta n⌝ ∗ ditOwn .discarded true)
        onExit
        [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 (BitVec.ofNat 64 n)]
        tr := by
  obtain ⟨info, hLoop, hBlk1Eq, hCondVar, hBackDir, hBackArgs, hExitBlk, hExitArgs⟩ :=
    fieldSqrDitLoop_blk1_info
  obtain ⟨tenvP, hPrefChk, hPrefLen⟩ := fieldSqrDitLoop_blk1_pref_chk
  have hSplitOps : fieldSqrDitLoop_blk1.ops = fieldSqrDitLoop_blk1_pref ++ fieldSqrDitLoop_blk1_suf :=
    (List.take_append_drop 246 fieldSqrDitLoop_blk1.ops).symm
  have hStepOld : ∀ (args : List Val) (cnt : BitVec 64),
      args.length = 7 → args[4]? = some (.int .w64 cnt) →
      let env' := info.stepEnv (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) args
      info.shouldContinue env' = (!(cnt - 1#64 == 0#64)) ∧
      (info.nextArgs env').length = 7 ∧
      (info.nextArgs env')[4]? = some (.int .w64 (cnt - 1#64)) := by
    intro args cnt hLen hAt4
    have hOld2 : envGet (evalPureTypedOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
        fieldSqrDitLoop_blk1_pref args.reverse) 248 = .int .w64 cnt := by
      have hG := evalPureTypedOps_envGet_old (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
        hPrefChk (env := args.reverse) 2
      rw [hPrefLen] at hG
      rw [hG, envGet, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
      simp only [show args.length - 1 - 2 = 4 by omega, hAt4, Option.getD_some]
    have hStepEq : info.stepEnv (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) args =
        evalPureTypedOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          fieldSqrDitLoop_blk1_suf
          (evalPureTypedOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            fieldSqrDitLoop_blk1_pref args.reverse) := by
      rw [PureLoopInfo.stepEnv, hBlk1Eq, hSplitOps]
      exact evalPureTypedOps_append _ _ _ _ _ _ (by decide)
    simp only [PureLoopInfo.shouldContinue, PureLoopInfo.nextArgs, hBackDir, hCondVar, hBackArgs,
      hStepEq, ↓reduceIte]
    have hSufEq : fieldSqrDitLoop_blk1_suf =
        [.pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [249, 0], .pure (.const .w64 0#64) [],
         .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [253, 4],
         .pure (.ovf .subS .w64) [254, 5], .pure .boolNot [2]] := rfl
    rw [hSufEq]
    simp only [evalPureTypedOps, evalCorePureOpCtor_eq, evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
      argAt, envGetList, List.map, List.length_cons, List.length_nil,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    have h249 : ∀ v : Val, envGet (v :: evalPureTypedOps (arm64V4Arch.symAddr envCtx) ab
        (arm64V4Arch.tlsBase cfg) fieldSqrDitLoop_blk1_pref args.reverse) 249 = .int .w64 cnt :=
      fun _ => by simpa [envGet] using hOld2
    simp only [h249, envGet, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.asBool,
      ↓reduceDIte]
    exact ⟨trivial, trivial, trivial⟩
  unfold wpTracedFn
  refine Entails.trans (by sep_perm : ditOwn .discarded true ⊢ ditOwn .discarded true ∗ emp) ?_
  refine wpTracedBlock_of_ditSafePureTypedBlock (blk := fieldSqrDitLoop_l1.blocks[0]!)
    (tenv' := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64])
    hCallMono rfl (by decide) (by decide) (by simp [valsHaveTys, fieldSqrDitLoop_l1, Val.ty]) ?_
  refine wpTracedTerm_of_evalCtFuncTerm_dit (hNoSwitch := trivial)
    (out := .jump 1 [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
      .int .w64 (BitVec.ofNat 64 n), .int .w64 38#64, .int .w64 19#64])
    (tr' := tr ++ [_root_.Arm64.Effect.pc 0#64]) (by rfl) ?_
  let Inv : Nat → List Val → Prop := fun rem args =>
    args.length = 7 ∧ rem + 1 < 2 ^ 64 ∧ args[4]? = some (.int .w64 (BitVec.ofNat 64 (rem + 1)))
  have hDit1 : checkDitSafePureOps info.blk.ops = true := by rw [hBlk1Eq]; decide
  refine wpTracedBlock_of_ditSafePureCountedLoop (F := emp) hCallMono hLoop hDit1 Inv
    (hStep := fun k args ⟨hLen, hLt, hAt4⟩ => by
      obtain ⟨hC, hLen', hAt4'⟩ := hStepOld args (BitVec.ofNat 64 (k + 2)) hLen hAt4
      have hSubNat : (BitVec.ofNat 64 (k + 2)).toNat = k + 2 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
      obtain ⟨hSub, hNe⟩ := affineCountdown64_step hSubNat
      refine ⟨by rw [hC, hNe], hLen', by omega, ?_⟩
      have hBv : BitVec.ofNat 64 (k + 2) - 1#64 = BitVec.ofNat 64 (k + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      rwa [hBv] at hAt4')
    (hDone := fun args ⟨hLen, _, hAt4⟩ => by
      dsimp only []
      obtain ⟨hC, _, _⟩ := hStepOld args (BitVec.ofNat 64 1) hLen hAt4
      rw [hC]; exact affineCountdown64_done (by decide))
    (n - 1) _ (tr ++ [_root_.Arm64.Effect.pc 0#64])
    (by rw [hBlk1Eq]; simp [valsHaveTys, fieldSqrDitLoop_l1, Val.ty])
    ⟨rfl, by omega, by simp [show n - 1 + 1 = n by omega]⟩
    (hExit := fun finalArgs _ => by
      dsimp only []
      rw [hBackDir, hExitBlk]
      refine Entails.trans (by sep_perm)
        (arm64WpTracedBlock_enter_dit (P := emp) hCallMono (by rfl : fieldSqrDitLoop_l1.blocks[2]? = some _) ?_)
      refine wpTracedOps_nil (T := arm64TracedArch) (arm64WpTracedTerm_ret ?_)
      have hTrEq : (tr ++ [_root_.Arm64.Effect.pc 0#64]) ++ PureLoopInfo.ditSafeLoopTrace 1 true (n - 1) ++
          [_root_.Arm64.Effect.pc 2#64] = tr ++ fieldSqrDitLoop_irDelta n := by
        rw [List.append_assoc, List.append_assoc, fieldSqrDitLoop_loopTrace_eq_ditSafe,
          show n - 1 + 1 = n by omega]
        simp [fieldSqrDitLoop_irDelta]
      exact Entails.trans (by sep_perm)
        (pure_sepConj_intro_left ⟨by simp [PureLoopInfo.exitVals, hExitArgs, envGetList], hTrEq⟩ (Entails.refl _)))

/-- Public iteration count parameter for `fieldSqrDitLoop_l1`. -/
abbrev SqrPub := Nat
/-- Four secret 64-bit limbs `(x0, x1, x2, x3)` for `fieldSqrDitLoop_l1`. -/
abbrev SqrSec := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- V5 `Arm64CtWitness` for `fieldSqrDitLoop_l1` built directly from the proved exact trace
    schedule `fieldSqrDitLoop_irDelta` (`0`-byte exact memory cost). -/
def fieldSqrDitLoop_witness : Arm64CtWitness SqrPub SqrSec :=
  Arm64CtWitness.ofV5Trace fieldSqrDitLoop_irDelta
    (fun n => ⟨fieldSqrDitLoop_irDelta n, fieldSqrDitLoop_irDelta_clean n⟩)

/-- Exact memory cost of `fieldSqrDitLoop_witness` is `0` bytes. -/
theorem fieldSqrDitLoop_witness_memCost (n : SqrPub) :
    fieldSqrDitLoop_witness.memCost n = 0 :=
  fieldSqrDitLoop_irDelta_memBytes n

/-- IR-level lift of `fieldSqrDitLoop_wpTracedFn` to `CtFnSpecAt`, parameterized by an
    uninstantiated lowering certificate `hLower : Arm64FnLowerSoundTraced` for the 71-instruction
    loop (unlike Sections 2–4, which prove closed machine-code inhabitants directly from bytes). -/
theorem fieldSqrDitLoop_ctFnSpecAt
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp RegWidth}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    {callInd : TracedCallIndEnv SepProp RegWidth}
    {entry : BitVec 64} {abPred : (AllocaId → BitVec 64) → Prop}
    {hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    (hLower : Arm64FnLowerSoundTraced onExit ctx envCtx cfg callRec callInd entry
      (CallSig.c 5 2 0 .sysv) abPred hwTrace fieldSqrDitLoop_l1) :
    ctx ⊢ CtFnSpecAt onExit entry
      (fun (n : SqrPub) (sec : SqrSec) ct0 ctDelta =>
        CallSpec.withCt
          { sig := CallSig.c 5 2 0 .sysv
            pre := fun args =>
              ⌜1 ≤ n ∧ n < 2 ^ 64 ∧
                args = [.gpr sec.1, .gpr sec.2.1, .gpr sec.2.2.1, .gpr sec.2.2.2,
                  .gpr (BitVec.ofNat 64 n)]⌝
            post := fun _ rets => ⌜rets.length = 2⌝ }
          ct0 ctDelta) := by
  refine ctFnSpecAt_of_wpTracedFn (fun _ _ => rfl) hLower fun n =>
    ⟨fieldSqrDitLoop_irDelta n, fun sec args ab _ _ => ?_⟩
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans (by
      change (ditOwn .discarded true ∗ midAllocaRes arm64V4Arch.logic [] ab ∗
        ⌜1 ≤ n ∧ n < 2 ^ 64 ∧
          args = [.gpr sec.1, .gpr sec.2.1, .gpr sec.2.2.1, .gpr sec.2.2.2,
            .gpr (BitVec.ofNat 64 n)]⌝) ⊢
        (⌜1 ≤ n ∧ n < 2 ^ 64 ∧
          args = [.gpr sec.1, .gpr sec.2.1, .gpr sec.2.2.1, .gpr sec.2.2.2,
            .gpr (BitVec.ofNat 64 n)]⌝ ∗ ditOwn .discarded true)
      dsimp only [midAllocaRes, midAllocaResAux]
      sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hn1, hnLt, hArgs⟩ => ?_
  subst hArgs
  refine Entails.trans (fieldSqrDitLoop_wpTracedFn (envCtx := envCtx) (cfg := cfg)
    (callInd := callInd) hCallMono ab onExit n hn1 hnLt
    sec.1 sec.2.1 sec.2.2.1 sec.2.2.2 []) ?_
  refine wpTracedFn_mono (T := arm64TracedArch)
    (fun sym cc a t f1 f2 hf => hCallMono sym cc a t f1 f2 hf) hCallMono (fun _ _ h => h) ?_ ?_ _ _
  · intro rets delta
    refine pure_sepConj_elim_left fun ⟨hLen, hDelta⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    change (emp ∗ ditOwn .discarded true) ⊢
      (emp ∗ ⌜delta = fieldSqrDitLoop_irDelta n⌝ ∗ ⌜(rets.map ctV4ValToAbiVal).length = 2⌝)
    refine sepConj_mono (Entails.refl _) ?_
    refine pure_sepConj_intro_left (by simpa using hDelta) ?_
    exact Entails.trans (affine_elim _) (pure_intro (by simp [hLen]))
  · intro rets delta
    refine pure_sepConj_elim_left fun ⟨hLen, hDelta⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    change (emp ∗ ditOwn .discarded true) ⊢
      (emp ∗ ⌜delta = fieldSqrDitLoop_irDelta n⌝ ∗ ⌜(rets.map ctV4ValToAbiVal).length = 2⌝)
    refine sepConj_mono (Entails.refl _) ?_
    refine pure_sepConj_intro_left (by simpa using hDelta) ?_
    exact Entails.trans (affine_elim _) (pure_intro (by simp [hLen]))

/-! ### 5.1 V5 Traced Tactic Regression Suite (`traced_pure`, `traced_pure_n`, `traced_nil`, `traced_br`, `traced_ret`) -/

/-- Two-block pure V4/V5 fixture exercising all five `traced_*` tactics:
    computes `((x + 10) * 3) ^^^ 1` across `br 1` and `ret`. -/
@[expose] def tacticDemoFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := [
        .pure (.const .w64 10#64) [],
        .pure (.bin .add .w64) [1, 0],
        .pure (.const .w64 3#64) [],
        .pure (.bin .mul .w64) [1, 0]
      ]
      term := .br 1 [0] },
    { params := [.int .w64]
      ops := [
        .pure (.const .w64 1#64) [],
        .pure (.bin .xor .w64) [1, 0]
      ]
      term := .ret [0] }
  ]

/-- Regression test directly exercising `traced_pure_n`, `traced_pure`, `traced_nil`, `traced_br`,
    and `traced_ret` on `tacticDemoFn`. -/
theorem tacticDemoFn_wpTracedFn_via_tactics
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp RegWidth}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    {callInd : TracedCallIndEnv SepProp RegWidth}
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (x : BitVec 64) :
    ditOwn .discarded true ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd tacticDemoFn ab
        (fun rets delta =>
          ⌜rets = [.int .w64 (((x + 10#64) * 3#64) ^^^ 1#64)] ∧
            delta = [_root_.Arm64.Effect.pc 0#64, _root_.Arm64.Effect.pc 1#64]⌝ ∗
          ditOwn .discarded true)
        (fun _ _ => ⌜False⌝)
        onExit [.int .w64 x] [] := by
  unfold wpTracedFn
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
    (arm64WpTracedBlock_enter_dit (P := emp) hCallMono
      (by rfl : tacticDemoFn.blocks[0]? = some tacticDemoFn.blocks[0]) ?_)
  dsimp only [tacticDemoFn, List.getElem_cons_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  traced_pure_n 2
  traced_pure
  traced_nil
  traced_br
  refine arm64WpTracedBlock_enter_dit (P := emp) hCallMono
    (by rfl : tacticDemoFn.blocks[1]? = some tacticDemoFn.blocks[1]) ?_
  dsimp only [tacticDemoFn, List.getElem_cons_succ, List.getElem_cons_zero,
    List.reverse_cons, List.reverse_nil, List.nil_append]
  traced_pure
  traced_nil
  traced_ret
  refine Entails.trans (Entails.of_eq (emp_sepConj _)) ?_
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-! ## 6. Closed Concrete-Image Whole-Process CT & Kernel-Checked Negative Impossibility Theorems (`→ False`)

1. `retTinyImg_closed_ct_and_memExact`: **0-hypothesis** concrete-image whole-process CT + exact
   0-byte memory proof on the 5-instruction binary `negTinyImg` invoking V5-verified `retAtom`.
2. `ditOwn_not_entails_false`: `¬ (ditOwn .discarded true ⊢ ⌜False⌝)` (anchored via concrete
   5-instruction ELF execution and `elf_adequacy_ct_unbounded`).
3. `neg_leakyBranchDivFn_no_secret_indep_ctDelta` (and `neg_leakyBranchDivFn_ditOwn_false`): for
   **any consistent precondition `P`** (`¬ (P ⊢ ⌜False⌝)`), a function with a secret-dependent
   branch and secret-operand `UDIV` CANNOT satisfy a secret-independent `wpTracedFn` trace delta.
4. `neg_secretUdivFn_no_secret_indep_ctDelta` (and `neg_secretUdivFn_ditOwn_false`): for **any
   consistent precondition `P`**, a branchless function executing secret-operand `UDIV(sec, 7)`
   CANNOT satisfy a secret-independent `wpTracedFn` trace delta.
5. `neg_fdivF64_failClosed_traced` (and `neg_fdivF64_ditOwn_false`): `.rawVarTime` scalar FP64
   division (`FDIV Dd, Dn, Dm`, `SimdRawKey.fp2Op true 1#4`, raw ID `0x171`) fails closed to
   `⌜False⌝` and cannot be discharged from **any consistent precondition `P`**.
6. `neg_retAtom_wrong_ctDelta_false`: claiming `ctDelta = []` on the compiled `RET` instruction
   inside `negTinyImg` is provably `False` (actual trace length is `7`, not `6`). -/

/-- Base virtual address of the 5-instruction concrete `ElfImage` (`negTinyImg`). -/
def negProgBase : BitVec 64 := 0x10000#64
/-- Entry virtual address of the compiled `RET` subroutine inside `negTinyImg`. -/
def negRetEntry : BitVec 64 := 0x10010#64

/-- Compiled 20-byte program (`MSR DIT, #1; BL +12; MOVZ X8, #93; SVC #0; RET`). -/
def negProgBytes : List (BitVec 8) :=
  leBytes32 wMsrDit1 ++ leBytes32 wBl12 ++ leBytes32 wMovzX8_93 ++
  leBytes32 wSvc0 ++ leBytes32 wRet

/-- Minimal valid 1-segment `ElfImage` holding the 5-instruction concrete binary at `0x10000`. -/
def negTinyImg : ElfImage where
  entry := negProgBase
  segments := [{ start := negProgBase, bytes := negProgBytes ++ List.replicate 4076 0#8, perm := Perm.rx }]
  brkStart := 0x20000#64
  phdrVaddr := 0#64
  phent := 56
  phnum := 0

/-- Default valid `ProcessInputs` for `negTinyImg`. -/
def negTinyInputs : ProcessInputs := {}

/-- CPU profile with `FEAT_DIT` enabled for `negTinyImg` (`MSR DIT, #1`). -/
def negTinyCpu : _root_.Arm64.CpuProfile := { _root_.Arm64.CpuProfile.baseline with dit := true }

/-- Concrete initial machine state loaded from `negTinyImg` under `negTinyInputs` and `negTinyCpu`. -/
def negTinyS0 : _root_.Arm64.State :=
  match negTinyImg.loadState negTinyInputs negTinyCpu with
  | .ok s => s
  | .error _ => default

private theorem negTinyImg_load_ok : negTinyImg.loadState negTinyInputs negTinyCpu = .ok negTinyS0 := by
  have h : (negTinyImg.loadState negTinyInputs negTinyCpu).isOk = true := by decide +kernel
  unfold negTinyS0
  cases hl : negTinyImg.loadState negTinyInputs negTinyCpu with
  | error _ => rw [hl] at h; cases h
  | ok _ => rfl

private theorem negTiny_adequacy_ct_unbounded
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    (hexec : (fullStateWorld negTinyS0 ∗ cpuDit ∗
        (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) negTinyImg.entry) :
    _root_.Arm64.Process.ProcessRunsTo _root_.Arm64.Program.pureMem (MtState.ofSingle negTinyS0)
      onExit oom tracePost := by
  refine elf_loadState_adequacy_eff_unbounded_at_cpu .gib64 (by decide) rfl negTinyImg_load_ok ?_
  rw [fullStateWorldAt_gib64]
  have hdit : negTinyS0.cpu.dit = true := by decide +kernel
  refine ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono (sepConj_mono Entails.rfl (cpuDit_of_profile hdit)) enter_ctUnboundedCtx)
      (AtomSep.bupd_frame_l _ _)) ?_
  exact Entails.trans (by sep_perm) hexec

private theorem negTinyS0_code_rx :
    ∀ i (hi : i < negProgBytes.length),
      negTinyS0.mem.perm (negProgBase + BitVec.ofNat 64 i) = some Perm.rx ∧
      negTinyS0.mem.isLazyFree (negProgBase + BitVec.ofNat 64 i) = false ∧
      negTinyS0.mem.read8 (negProgBase + BitVec.ofNat 64 i) = negProgBytes[i]'hi := by
  have hall : ∀ i : Fin 20,
      negTinyS0.mem.perm (negProgBase + BitVec.ofNat 64 i.val) = some Perm.rx ∧
      negTinyS0.mem.isLazyFree (negProgBase + BitVec.ofNat 64 i.val) = false ∧
      negTinyS0.mem.read8 (negProgBase + BitVec.ofNat 64 i.val) = negProgBytes[i.val]'(by exact i.isLt) := by
    decide +kernel
  intro i hi
  exact hall ⟨i, hi⟩

private theorem negTinyS0_sp_aligned : (MachineRegs.ofState negTinyS0).sp.toNat % 16 = 0 := by
  decide +kernel

private theorem neg_stackBelow_zero (sp : BitVec 64) : (emp : SepProp) ⊢ StackBelow sp 0 := by
  unfold StackBelow
  simp only [ptsToUninit_zero]
  exact pure_sepConj_intro_left (Nat.zero_le _) (Entails.refl _)

private theorem neg_step_of_not_term {ms : MtState}
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    (hrun : ms.procStatus = .Running)
    (hR : _root_.Arm64.Process.ProcessRunsTo _root_.Arm64.Program.pureMem ms (fun _ => True) (fun _ => False)
      (fun _ tr' => onExit default tr'))
    {tid : Tid} {ms' : MtState} (hs : MtStep _root_.Arm64.Program.pureMem ms tid ms') :
    MtStepReachesTrace _root_.Arm64.Program.pureMem
      (fun sf tr' =>
        (∃ out, _root_.Arm64.Process.ProcessTerminatedOutcome sf out ∧ True ∧ onExit default tr') ∨
        sf.procStatus = .OutOfMemory ∧ False)
      ms' ([] ++ mtStepEffects _root_.Arm64.Program.pureMem ms tid ms') := by
  cases hR with
  | here hdone =>
      rcases hdone with ⟨out, hterm, _, _⟩ | ⟨_, hfalse⟩
      · rcases hterm with ⟨_, hex, _⟩ | ⟨_, hsig, _⟩
        · change ms.procStatus = _ at hex; rw [hrun] at hex; cases hex
        · change ms.procStatus = _ at hsig; rw [hrun] at hsig; cases hsig
      · exact False.elim hfalse
  | step _ _ hnext => exact hnext tid ms' hs

private theorem neg_step_reaches_advance {ms ms' : MtState} {tid : Tid}
    {tr : List _root_.Arm64.Effect}
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop}
    (hrun : ms.procStatus = .Running)
    (hR : MtStepReachesTrace _root_.Arm64.Program.pureMem
      (fun sf tr' =>
        (∃ out, _root_.Arm64.Process.ProcessTerminatedOutcome sf out ∧ True ∧ onExit default tr') ∨
        sf.procStatus = .OutOfMemory ∧ False)
      ms tr)
    (hs : MtStep _root_.Arm64.Program.pureMem ms tid ms') :
    MtStepReachesTrace _root_.Arm64.Program.pureMem
      (fun sf tr' =>
        (∃ out, _root_.Arm64.Process.ProcessTerminatedOutcome sf out ∧ True ∧ onExit default tr') ∨
        sf.procStatus = .OutOfMemory ∧ False)
      ms' (tr ++ mtStepEffects _root_.Arm64.Program.pureMem ms tid ms') := by
  cases hR with
  | here hdone =>
      rcases hdone with ⟨out, hterm, _, _⟩ | ⟨_, hfalse⟩
      · rcases hterm with ⟨_, hex, _⟩ | ⟨_, hsig, _⟩
        · change ms.procStatus = _ at hex; rw [hrun] at hex; cases hex
        · change ms.procStatus = _ at hsig; rw [hrun] at hsig; cases hsig
      · exact False.elim hfalse
  | step _ _ hnext => exact hnext tid ms' hs

private theorem neg_standardTable_find_93 :
    List.find? (fun x => x.1 == 93#64) _root_.Arm64.Syscall.standardTable =
      some (93#64, SvcRel.ofFn _root_.Arm64.execExit) := rfl

private theorem neg_svc_exit_standard (s : _root_.Arm64.State) (hx8 : s.readReg64 .x8 = 93#64) :
    _root_.Arm64.Syscall.standard s (_root_.Arm64.applySyscallResult s
      { mem := s.mem, os := s.os, status := .Exited (s.readReg64 .x0 &&& 0xff#64),
        ret := 0#64, writeRet := false, advancePc := false }) := by
  show _root_.Arm64.Syscall.dispatch _root_.Arm64.Syscall.standardTable s _
  unfold _root_.Arm64.Syscall.dispatch
  rw [hx8, neg_standardTable_find_93]
  simp [SvcRel.ofFn, _root_.Arm64.execExit, AsmCore.execExit, AsmCore.SyscallResult.halt]

private theorem neg_step_svc_exit (s : _root_.Arm64.State)
    (hr : s.status = .Running)
    (hf : _root_.Arm64.Program.pureMem.fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none)
    (hx8 : s.readReg64 .x8 = 93#64) :
    _root_.Arm64.Step _root_.Arm64.Program.pureMem s
      (_root_.Arm64.wrapSvcState s (_root_.Arm64.applySyscallResult s
        { mem := s.mem, os := s.os, status := .Exited (s.readReg64 .x0 &&& 0xff#64),
          ret := 0#64, writeRet := false, advancePc := false })) :=
  _root_.Arm64.Step.exec_svc hr hf hmov ⟨_, s.sve, neg_svc_exit_standard s hx8, rfl, hmov, rfl⟩

private theorem neg_no_trap_pure {s : _root_.Arm64.State} {inst : Instr}
    (hfetch : _root_.Arm64.Program.pureMem.fetchState s = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hmov : s.sve.pendingMovprfx = none)
    (hdet : execInstCore inst s = .det (execInstPure inst s))
    (hrun' : (execInstPure inst s).status = .Running) :
    ∀ s' msg, s'.status = .Exception msg → ¬ _root_.Arm64.Step _root_.Arm64.Program.pureMem s s' := by
  intro s' msg hst' hst
  cases hst with
  | exec _ hf _ hrel =>
      rw [hfetch] at hf; injection hf with hinst; subst hinst
      simp only [execInst, hmov, hdet, ExecResult.Rel] at hrel
      subst hrel
      rw [hrun'] at hst'; cases hst'
  | exec_svc _ hf _ _ =>
      rw [hfetch] at hf; injection hf with hinst; exact hnot_svc hinst
  | exec_svc_movprfx _ hf _ =>
      rw [hfetch] at hf; injection hf with hinst; exact hnot_svc hinst
  | halt_unmapped _ hf =>
      rw [hfetch] at hf; cases hf

private theorem neg_no_trap_svc_exit {s : _root_.Arm64.State}
    (hfetch : _root_.Arm64.Program.pureMem.fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none)
    (hx8 : s.readReg64 .x8 = 93#64) :
    ∀ s' msg, s'.status = .Exception msg → ¬ _root_.Arm64.Step _root_.Arm64.Program.pureMem s s' := by
  intro s' msg hst' hst
  cases hst with
  | exec _ hf hnot _ =>
      rw [hfetch] at hf; injection hf with hinst; exact hnot hinst.symm
  | halt_unmapped _ hf =>
      rw [hfetch] at hf; cases hf
  | exec_svc_movprfx _ _ hmp =>
      rw [hmov] at hmp; cases hmp
  | exec_svc _ _ _ hsvc =>
      rcases hsvc with ⟨sRaw, sve', hdisp, _, _, hwrap⟩
      change _root_.Arm64.Syscall.dispatch _root_.Arm64.Syscall.standardTable s sRaw at hdisp
      unfold _root_.Arm64.Syscall.dispatch at hdisp
      rw [hx8, neg_standardTable_find_93] at hdisp
      change sRaw = _root_.Arm64.execExit s at hdisp
      subst hdisp
      rw [hwrap] at hst'
      simp [_root_.Arm64.wrapSvcState, _root_.Arm64.execExit, AsmCore.execExit,
        AsmCore.SyscallResult.halt, _root_.Arm64.applySyscallResult] at hst'

private theorem negTinyS0_concrete_run_len_7 :
    ∃ ms1 ms2 ms3 ms4 ms5,
      (MtState.ofSingle negTinyS0).procStatus = .Running ∧
      ms1.procStatus = .Running ∧
      ms2.procStatus = .Running ∧
      ms3.procStatus = .Running ∧
      ms4.procStatus = .Running ∧
      ms5.procStatus ≠ .Running ∧
      MtStep _root_.Arm64.Program.pureMem (MtState.ofSingle negTinyS0) mainTid ms1 ∧
      MtStep _root_.Arm64.Program.pureMem ms1 mainTid ms2 ∧
      MtStep _root_.Arm64.Program.pureMem ms2 mainTid ms3 ∧
      MtStep _root_.Arm64.Program.pureMem ms3 mainTid ms4 ∧
      MtStep _root_.Arm64.Program.pureMem ms4 mainTid ms5 ∧
      (AsmCore.ctTrace?
        ((((([] ++ mtStepEffects _root_.Arm64.Program.pureMem (MtState.ofSingle negTinyS0) mainTid ms1) ++
          mtStepEffects _root_.Arm64.Program.pureMem ms1 mainTid ms2) ++
          mtStepEffects _root_.Arm64.Program.pureMem ms2 mainTid ms3) ++
          mtStepEffects _root_.Arm64.Program.pureMem ms3 mainTid ms4) ++
          mtStepEffects _root_.Arm64.Program.pureMem ms4 mainTid ms5)).map List.length = some 7 := by
  let s1 := execInstPure (.msrDitImm 1#4) negTinyS0
  let s2 := execInstPure (.bl 12#64) s1
  let s3 := execInstPure (.ret .x30) s2
  let s4 := execInstPure (.moveWide .W64 .MOVZ .x8 93#16 0) s3
  let s5 := _root_.Arm64.wrapSvcState s4 (_root_.Arm64.applySyscallResult s4
    { mem := s4.mem, os := s4.os, status := .Exited (s4.readReg64 .x0 &&& 0xff#64),
      ret := 0#64, writeRet := false, advancePc := false })
  have hr0 : negTinyS0.status = .Running := by decide +kernel
  have hr1 : s1.status = .Running := by decide +kernel
  have hr2 : s2.status = .Running := by decide +kernel
  have hr3 : s3.status = .Running := by decide +kernel
  have hr4 : s4.status = .Running := by decide +kernel
  have hr5 : s5.status ≠ .Running := by decide +kernel
  have hf0 : _root_.Arm64.Program.pureMem.fetchState negTinyS0 =
      some (.msrDitImm 1#4) := by decide +kernel
  have hf1 : _root_.Arm64.Program.pureMem.fetchState s1 =
      some (.bl 12#64) := by decide +kernel
  have hf2 : _root_.Arm64.Program.pureMem.fetchState s2 =
      some (.ret .x30) := by decide +kernel
  have hf3 : _root_.Arm64.Program.pureMem.fetchState s3 =
      some (.moveWide .W64 .MOVZ .x8 93#16 0) := by decide +kernel
  have hf4 : _root_.Arm64.Program.pureMem.fetchState s4 =
      some (.system false 0#16) := by decide +kernel
  have hx8_4 : s4.readReg64 .x8 = 93#64 := by decide +kernel
  have hm0 : negTinyS0.sve.pendingMovprfx = none := by decide +kernel
  have hm1 : s1.sve.pendingMovprfx = none := by decide +kernel
  have hm2 : s2.sve.pendingMovprfx = none := by decide +kernel
  have hm3 : s3.sve.pendingMovprfx = none := by decide +kernel
  have hm4 : s4.sve.pendingMovprfx = none := by decide +kernel
  have hs1 : _root_.Arm64.Step _root_.Arm64.Program.pureMem negTinyS0 s1 :=
    _root_.Arm64.Step.exec hr0 hf0 (by decide) (by rw [show execInst (.msrDitImm 1#4) negTinyS0 = .det s1 by simp only [execInst, hm0]; rfl]; rfl)
  have hs2 : _root_.Arm64.Step _root_.Arm64.Program.pureMem s1 s2 :=
    _root_.Arm64.Step.exec hr1 hf1 (by decide) (by rw [show execInst (.bl 12#64) s1 = .det s2 by simp only [execInst, hm1]; rfl]; rfl)
  have hs3 : _root_.Arm64.Step _root_.Arm64.Program.pureMem s2 s3 :=
    _root_.Arm64.Step.exec hr2 hf2 (by decide) (by rw [show execInst (.ret .x30) s2 = .det s3 by simp only [execInst, hm2]; rfl]; rfl)
  have hs4 : _root_.Arm64.Step _root_.Arm64.Program.pureMem s3 s4 :=
    _root_.Arm64.Step.exec hr3 hf3 (by decide) (by rw [show execInst (.moveWide .W64 .MOVZ .x8 93#16 0) s3 = .det s4 by simp only [execInst, hm3]; rfl]; rfl)
  have hs5 : _root_.Arm64.Step _root_.Arm64.Program.pureMem s4 s5 :=
    neg_step_svc_exit s4 hr4 hf4 hm4 hx8_4
  have his0 : IsSingleThreadMonOf (MtState.ofSingle negTinyS0) negTinyS0 false :=
    isSingleThreadMonOf_ofSingle negTinyS0
  have hsig0 : SingleSigInv negTinyS0 := loadState_singleSigInv negTinyImg_load_ok
  have hsig1 : SingleSigInv s1 := step_pureMem_singleSigInv hs1 hsig0
  have hsig2 : SingleSigInv s2 := step_pureMem_singleSigInv hs2 hsig1
  have hsig3 : SingleSigInv s3 := step_pureMem_singleSigInv hs3 hsig2
  have hsig4 : SingleSigInv s4 := step_pureMem_singleSigInv hs4 hsig3
  obtain ⟨ms1, hmt1, his1⟩ := single_to_mt_step_mon_pureMem his0
    (by unfold arm64ExclMonReady; rw [hf0]; trivial)
    (neg_no_trap_pure hf0 (by decide) hm0 rfl hr1) hs1 hsig0
  obtain ⟨ms2, hmt2, his2⟩ := single_to_mt_step_mon_pureMem his1
    (by unfold arm64ExclMonReady; rw [hf1]; trivial)
    (neg_no_trap_pure hf1 (by decide) hm1 rfl hr2) hs2 hsig1
  obtain ⟨ms3, hmt3, his3⟩ := single_to_mt_step_mon_pureMem his2
    (by unfold arm64ExclMonReady; rw [hf2]; trivial)
    (neg_no_trap_pure hf2 (by decide) hm2 rfl hr3) hs3 hsig2
  obtain ⟨ms4, hmt4, his4⟩ := single_to_mt_step_mon_pureMem his3
    (by unfold arm64ExclMonReady; rw [hf3]; trivial)
    (neg_no_trap_pure hf3 (by decide) hm3 rfl hr4) hs4 hsig3
  obtain ⟨ms5, hmt5, his5⟩ := single_to_mt_step_mon_pureMem his4
    (by unfold arm64ExclMonReady; rw [hf4]; trivial)
    (neg_no_trap_svc_exit hf4 hm4 hx8_4) hs5 hsig4
  have h7 : (AsmCore.ctTrace?
      ((((([] ++ stepEffects _root_.Arm64.Program.pureMem negTinyS0 s1) ++
        stepEffects _root_.Arm64.Program.pureMem s1 s2) ++
        stepEffects _root_.Arm64.Program.pureMem s2 s3) ++
        stepEffects _root_.Arm64.Program.pureMem s3 s4) ++
        stepEffects _root_.Arm64.Program.pureMem s4 s5)).map List.length = some 7 := by
    decide +kernel
  have h7mt : (AsmCore.ctTrace?
      ((((([] ++ mtStepEffects _root_.Arm64.Program.pureMem (MtState.ofSingle negTinyS0) mainTid ms1) ++
        mtStepEffects _root_.Arm64.Program.pureMem ms1 mainTid ms2) ++
        mtStepEffects _root_.Arm64.Program.pureMem ms2 mainTid ms3) ++
        mtStepEffects _root_.Arm64.Program.pureMem ms3 mainTid ms4) ++
        mtStepEffects _root_.Arm64.Program.pureMem ms4 mainTid ms5)).map List.length = some 7 := by
    rw [single_to_mt_stepEffects_mon his0 his1.1 (by unfold arm64ExclMonReady; rw [hf0]; trivial) (fun _ => hsig0),
      single_to_mt_stepEffects_mon his1 his2.1 (by unfold arm64ExclMonReady; rw [hf1]; trivial) (fun _ => hsig1),
      single_to_mt_stepEffects_mon his2 his3.1 (by unfold arm64ExclMonReady; rw [hf2]; trivial) (fun _ => hsig2),
      single_to_mt_stepEffects_mon his3 his4.1 (by unfold arm64ExclMonReady; rw [hf3]; trivial) (fun _ => hsig3),
      single_to_mt_stepEffects_mon his4 his5.1 (by unfold arm64ExclMonReady; rw [hf4]; trivial) (fun _ => hsig4)]
    exact h7
  exact ⟨ms1, ms2, ms3, ms4, ms5,
    (procStatus_of_isSingle his0.1).trans hr0,
    (procStatus_of_isSingle his1.1).trans hr1,
    (procStatus_of_isSingle his2.1).trans hr2,
    (procStatus_of_isSingle his3.1).trans hr3,
    (procStatus_of_isSingle his4.1).trans hr4,
    by rw [procStatus_of_isSingle his5.1]; exact hr5,
    hmt1, hmt2, hmt3, hmt4, hmt5, h7mt⟩

/-- **Negative Theorem 1 (Soundness Anchor)**: `ditOwn .discarded true ⊢ ⌜False⌝` is provably
    impossible, anchored via `elf_adequacy_ct_unbounded` and concrete 5-step execution of
    `negTinyImg`. -/
theorem ditOwn_not_entails_false (hFalse : ditOwn .discarded true ⊢ ⌜False⌝) : False := by
  have hRuns : _root_.Arm64.Process.ProcessRunsTo _root_.Arm64.Program.pureMem
      (MtState.ofSingle negTinyS0)
      (fun _ => True) (fun _ => False) (fun _ _ => False) := by
    refine negTiny_adequacy_ct_unbounded ?_
    have hcodeRx := negTinyS0_code_rx
    generalize hs0 : negTinyS0 = s0 at hcodeRx ⊢
    rw [fullStateWorld_eq, stateBaseWorld_eq]
    have hcarve := memPool_carve s0.mem (dom := fun _ => true)
      (sub := addrRangeDom negProgBase negProgBytes.length) (fun _ _ => rfl)
    have hrx := memPool_range_rx s0.mem negProgBase negProgBytes (by decide) hcodeRx
    rw [hcarve, hrx]
    have hStep1 := step_msr_dit_ct_ctx (onExit := fun _ _ => True ∧ False)
      (base := negProgBase) (pc := negProgBase) (bs := negProgBytes) (off := 0)
      (w := wMsrDit1) (imm4 := 1#4) (oldDit := false) (ct0 := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hEffOfUnb : ctUnboundedCtx ⊢ (effectsIgnored ∗ ctUnboundedCtx) := by
      refine Entails.trans (Entails.of_eq (pers_dup ctUnboundedCtx)) (sepConj_mono ?_ Entails.rfl)
      unfold ctUnboundedCtx; exact sepConj_elim_left _ _
    have hStep1' :
        (codeAt negProgBase negProgBytes ∗ cpuDit ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false) ⊢
          ExecAtEff (fun _ _ => True ∧ False) negProgBase := by
      refine ReachesEffAt.to_exec
        (ReachesEffAt.conseq
          (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono hEffOfUnb Entails.rfl)))
            (by sep_perm))
          (ReachesEffAt.frame ctUnboundedCtx hStep1) Entails.rfl) ?_
      refine ExecAtEff.bupd_left
        (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono (ditOwn_persist .full true) Entails.rfl)
            (bupd_frame_r _ _))) ?_
      refine Entails.trans (sepConj_mono hFalse Entails.rfl) ?_
      exact pure_sepConj_elim_left False.elim
    refine Entails.trans (by sep_perm : _ ⊢
      (codeAt negProgBase negProgBytes ∗ cpuDit ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false) ∗ _) ?_
    exact ExecAtEff.frame_drop _ hStep1'
  obtain ⟨s1, s2, s3, s4, s5, hr0, hr1, hr2, hr3, hr4, hr5, hs1, hs2, hs3, hs4, hs5, _⟩ :=
    negTinyS0_concrete_run_len_7
  have hR1 := neg_step_of_not_term (onExit := fun _ _ => False) hr0 hRuns hs1
  have hR2 := neg_step_reaches_advance (onExit := fun _ _ => False) hr1 hR1 hs2
  have hR3 := neg_step_reaches_advance (onExit := fun _ _ => False) hr2 hR2 hs3
  have hR4 := neg_step_reaches_advance (onExit := fun _ _ => False) hr3 hR3 hs4
  have hR5 := neg_step_reaches_advance (onExit := fun _ _ => False) hr4 hR4 hs5
  cases hR5 with
  | step hrun _ _ => exact hr5 hrun
  | here hdone =>
      rcases hdone with ⟨_, _, _, hF⟩ | ⟨_, hF⟩ <;> exact False.elim hF

private theorem consistent_entails_false_of_two_eq {α : Type} {P : SepProp}
    (hCons : ¬ (P ⊢ ⌜False⌝)) {a b x : α}
    (hNe : a ≠ b) (ha : P ⊢ ⌜a = x⌝) (hb : P ⊢ ⌜b = x⌝) : False := by
  apply hCons
  refine Entails.trans (sepAnd_intro ha hb) ?_
  refine Entails.trans (Entails.of_eq (pers_and_eq_sepConj ⌜a = x⌝ ⌜b = x⌝)) ?_
  refine pure_sepConj_elim_left fun hax => ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact pure_sepConj_elim_left fun hbx => False.elim (hNe (hax.trans hbx.symm))

private theorem arm64EffStep_elim {ev : LeakEvent} {effs : List _root_.Arm64.Effect}
    {tr : List _root_.Arm64.Effect} {k : List _root_.Arm64.Effect → SepProp}
    (hEff : arm64V5LeakToEffects? ev = some effs) :
    effStep arm64TracedArch ev tr k ⊢ k (tr ++ effs) := by
  unfold effStep
  dsimp only [arm64TracedArch, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
  rw [hEff]
  exact sepConj_elim_right _ _

/-- Secret-branching + secret-`UDIV` negative fixture: branches on `sec == 0`, executes
    variable-time `UDIV(sec, 7)` in block 1, or returns `1` in block 2. -/
def leakyBranchDivFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := [
        .pure (.const .w64 0#64) [],
        .pure (.cmp .eq .w64) [1, 0]
      ]
      term := .condBr 0 1 [2] 2 [2] },
    { params := [.int .w64]
      ops := [
        .pure (.const .w64 7#64) [],
        .pure (.bin .udiv .w64) [1, 0]
      ]
      term := .ret [0] },
    { params := [.int .w64]
      ops := [.pure (.const .w64 1#64) []]
      term := .ret [0] }
  ]

/-- **Negative Theorem 2 (Secret Branch + Secret `UDIV`)**: for ANY consistent precondition
    `P : SepProp` (`¬ (P ⊢ ⌜False⌝)`), `leakyBranchDivFn` CANNOT satisfy a secret-independent V5
    trace-threaded `wpTracedFn` postcondition (`→ False`). -/
theorem neg_leakyBranchDivFn_no_secret_indep_ctDelta
    {P : SepProp} (hCons : ¬ (P ⊢ ⌜False⌝))
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp RegWidth)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (callInd : TracedCallIndEnv SepProp RegWidth)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp)
    (hSecIndep : ∃ ctDelta : List _root_.Arm64.Effect,
      ∀ sec : BitVec 64,
        P ⊢
          wpTracedFn arm64TracedArch envCtx cfg callRec callInd leakyBranchDivFn ab
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ post sec rets)
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ tailPost sec rets)
            onExit [.int .w64 sec] []) :
    False := by
  obtain ⟨ctDelta, hAll⟩ := hSecIndep
  -- Branch 1: `sec = 0#64` takes block 0 -> condBr true -> block 1 -> UDIV(0, 7) -> ret.
  have h0 : P ⊢
      ⌜([_root_.Arm64.Effect.pc 0#64, .pc 0#64, .pc 1#64, .pc 1#64,
          .divOp .W64 false 0#64 7#64] : List _root_.Arm64.Effect) = ctDelta⌝ := by
    refine Entails.trans (hAll 0#64) ?_
    unfold wpTracedFn
    refine Entails.trans (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 [.int .w64 0#64] []) ?_
    dsimp only [wpTracedBlockStep, leakyBranchDivFn, List.getElem?_cons_zero]
    refine Entails.trans (arm64EffStep_elim (ev := .blockEntry 0) rfl) ?_
    simp only [wpTracedOps, wpTracedOp, wpTracedTerm, evalCorePureOp, evalCmpPred,
      envGetList, envGet, argAt, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.asInt, Val.asBool, ↓reduceDIte, beq_self_eq_true]
    refine Entails.trans (arm64EffStep_elim (ev := .branch 0 true) rfl) ?_
    simp only [↓reduceIte]
    refine Entails.trans (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 1 [.int .w64 0#64] _) ?_
    dsimp only [wpTracedBlockStep, List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine Entails.trans (arm64EffStep_elim (ev := .blockEntry 1) rfl) ?_
    simp only [wpTracedOps, wpTracedOp, wpTracedTerm, evalCorePureOp, evalBinOp,
      BinOp.isDiv, BinOp.isSignedDiv, envGetList, envGet, argAt,
      List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.asInt, ↓reduceDIte, ↓reduceIte, BitVec.zeroExtend, BitVec.setWidth_eq]
    refine Entails.trans (arm64EffStep_elim (ev := .divOp .w64 false 0#64 7#64) rfl) ?_
    exact sepConj_elim_left _ _
  -- Branch 2: `sec = 1#64` takes block 0 -> condBr false -> block 2 -> ret.
  have h1 : P ⊢
      ⌜([_root_.Arm64.Effect.pc 0#64, .pc 0#64, .pc 0#64, .pc 2#64] :
          List _root_.Arm64.Effect) = ctDelta⌝ := by
    refine Entails.trans (hAll 1#64) ?_
    unfold wpTracedFn
    refine Entails.trans (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 [.int .w64 1#64] []) ?_
    dsimp only [wpTracedBlockStep, leakyBranchDivFn, List.getElem?_cons_zero]
    refine Entails.trans (arm64EffStep_elim (ev := .blockEntry 0) rfl) ?_
    simp only [wpTracedOps, wpTracedOp, wpTracedTerm, evalCorePureOp, evalCmpPred,
      envGetList, envGet, argAt, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.asInt, Val.asBool, ↓reduceDIte,
      show ((1#64 : BitVec 64) == 0#64) = false from rfl]
    refine Entails.trans (arm64EffStep_elim (ev := .branch 0 false) rfl) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 2 [.int .w64 1#64] _) ?_
    dsimp only [wpTracedBlockStep, List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine Entails.trans (arm64EffStep_elim (ev := .blockEntry 2) rfl) ?_
    simp only [wpTracedOps, wpTracedOp, wpTracedTerm, evalCorePureOp,
      envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    exact sepConj_elim_left _ _
  exact consistent_entails_false_of_two_eq hCons (by decide) h0 h1

/-- Concrete zero-hypothesis specialization of `neg_leakyBranchDivFn_no_secret_indep_ctDelta`
    at `P := ditOwn .discarded true`. -/
theorem neg_leakyBranchDivFn_ditOwn_false
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp RegWidth)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (callInd : TracedCallIndEnv SepProp RegWidth)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp)
    (hSecIndep : ∃ ctDelta : List _root_.Arm64.Effect,
      ∀ sec : BitVec 64,
        ditOwn .discarded true ⊢
          wpTracedFn arm64TracedArch envCtx cfg callRec callInd leakyBranchDivFn ab
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ post sec rets)
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ tailPost sec rets)
            onExit [.int .w64 sec] []) :
    False :=
  neg_leakyBranchDivFn_no_secret_indep_ctDelta ditOwn_not_entails_false
    envCtx cfg callRec hCallMono callInd ab onExit post tailPost hSecIndep

/-- Branchless 1-block function executing secret-operand `UDIV(sec, 7)`. -/
def secretUdivFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := [
        .pure (.const .w64 7#64) [],
        .pure (.bin .udiv .w64) [1, 0]
      ]
      term := .ret [0] }
  ]

/-- **Negative Theorem 3 (Branchless Secret `UDIV`)**: for ANY consistent precondition
    `P : SepProp` (`¬ (P ⊢ ⌜False⌝)`), even without any conditional branch, `secretUdivFn`
    CANNOT satisfy a secret-independent V5 trace-threaded `wpTracedFn` trace delta (`→ False`). -/
theorem neg_secretUdivFn_no_secret_indep_ctDelta
    {P : SepProp} (hCons : ¬ (P ⊢ ⌜False⌝))
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp RegWidth)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (callInd : TracedCallIndEnv SepProp RegWidth)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp)
    (hSecIndep : ∃ ctDelta : List _root_.Arm64.Effect,
      ∀ sec : BitVec 64,
        P ⊢
          wpTracedFn arm64TracedArch envCtx cfg callRec callInd secretUdivFn ab
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ post sec rets)
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ tailPost sec rets)
            onExit [.int .w64 sec] []) :
    False := by
  obtain ⟨ctDelta, hAll⟩ := hSecIndep
  have hStep : ∀ sec : BitVec 64,
      P ⊢
        ⌜([_root_.Arm64.Effect.pc 0#64, .divOp .W64 false sec 7#64] :
            List _root_.Arm64.Effect) = ctDelta⌝ := by
    intro sec
    refine Entails.trans (hAll sec) ?_
    unfold wpTracedFn
    refine Entails.trans (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 [.int .w64 sec] []) ?_
    dsimp only [wpTracedBlockStep, secretUdivFn, List.getElem?_cons_zero]
    refine Entails.trans (arm64EffStep_elim (ev := .blockEntry 0) rfl) ?_
    simp only [wpTracedOps, wpTracedOp, wpTracedTerm, evalCorePureOp, evalBinOp,
      BinOp.isDiv, BinOp.isSignedDiv, envGetList, envGet, argAt,
      List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.asInt, ↓reduceDIte, ↓reduceIte, BitVec.zeroExtend, BitVec.setWidth_eq]
    refine Entails.trans (arm64EffStep_elim (ev := .divOp .w64 false sec 7#64) rfl) ?_
    exact sepConj_elim_left _ _
  exact consistent_entails_false_of_two_eq hCons (by decide) (hStep 0#64) (hStep 1#64)

/-- Concrete zero-hypothesis specialization of `neg_secretUdivFn_no_secret_indep_ctDelta`
    at `P := ditOwn .discarded true`. -/
theorem neg_secretUdivFn_ditOwn_false
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp RegWidth)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (callInd : TracedCallIndEnv SepProp RegWidth)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp)
    (hSecIndep : ∃ ctDelta : List _root_.Arm64.Effect,
      ∀ sec : BitVec 64,
        ditOwn .discarded true ⊢
          wpTracedFn arm64TracedArch envCtx cfg callRec callInd secretUdivFn ab
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ post sec rets)
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ tailPost sec rets)
            onExit [.int .w64 sec] []) :
    False :=
  neg_secretUdivFn_no_secret_indep_ctDelta ditOwn_not_entails_false
    envCtx cfg callRec hCallMono callInd ab onExit post tailPost hSecIndep

/-- Raw ID for scalar FP64 division `FDIV Dd, Dn, Dm` (`SimdRawKey.fp2Op true 1#4 = 0x171`). -/
def fdivF64RawId : RawId := (SimdRawKey.fp2Op true 1#4).toRawId

/-- Single-block V4/V5 function invoking variable-time scalar `FDIV Dd, Dn, Dm`. -/
def fdivF64Fn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.v128, .v128]
      ops := [.isaRaw fdivF64RawId [1, 0]]
      term := .ret [0] }
  ]

/-- Metadata check confirming scalar `FDIV` (`0x171`) is tagged `.varTime` and maps to `none`
    under `arm64V5LeakToEffects?`. -/
theorem fdivF64_metadata_varTime :
    arm64RawTable fdivF64RawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64V5LeakToEffects? (.rawVarTime fdivF64RawId) = none := by
  decide

/-- **Negative Theorem 4 (Fail-Closed `.rawVarTime`)**: any `.varTime` raw island (here scalar
    `FDIV Dd, Dn, Dm`) fails closed to `⌜False⌝` in V5 traced WP and cannot be discharged from
    ANY consistent precondition `P : SepProp` (`¬ (P ⊢ ⌜False⌝)`) (`→ False`). -/
theorem neg_fdivF64_failClosed_traced
    {P : SepProp} (hCons : ¬ (P ⊢ ⌜False⌝))
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp RegWidth)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (callInd : TracedCallIndEnv SepProp RegWidth)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (post tailPost : List Val → List _root_.Arm64.Effect → SepProp)
    (v0 v1 : BitVec 128) (tr : List _root_.Arm64.Effect)
    (hDischarge :
      P ⊢
        wpTracedFn arm64TracedArch envCtx cfg callRec callInd fdivF64Fn ab
          post tailPost onExit [.v128 v0, .v128 v1] tr) :
    False := by
  apply hCons
  refine Entails.trans hDischarge ?_
  unfold wpTracedFn
  refine Entails.trans (wpTracedBlock_elim (T := arm64TracedArch) hCallMono 0 [.v128 v0, .v128 v1] tr) ?_
  dsimp only [wpTracedBlockStep, fdivF64Fn, List.getElem?_cons_zero]
  refine Entails.trans (arm64EffStep_elim (ev := .blockEntry 0) rfl) ?_
  exact arm64WpTracedOps_isaRaw_varTime_failClosed fdivF64_metadata_varTime.1

/-- Concrete zero-hypothesis specialization of `neg_fdivF64_failClosed_traced`
    at `P := ditOwn .discarded true`. -/
theorem neg_fdivF64_ditOwn_false
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp RegWidth)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (callInd : TracedCallIndEnv SepProp RegWidth)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (post tailPost : List Val → List _root_.Arm64.Effect → SepProp)
    (v0 v1 : BitVec 128) (tr : List _root_.Arm64.Effect)
    (hDischarge :
      ditOwn .discarded true ⊢
        wpTracedFn arm64TracedArch envCtx cfg callRec callInd fdivF64Fn ab
          post tailPost onExit [.v128 v0, .v128 v1] tr) :
    False :=
  neg_fdivF64_failClosed_traced ditOwn_not_entails_false
    envCtx cfg callRec hCallMono callInd ab onExit post tailPost v0 v1 tr hDischarge

/-- Shared concrete-image driver for `negTinyImg` (`MSR DIT, #1; BL +12; MOVZ X8, #93; SVC #0;
    RET`): steps the concrete loaded state `negTinyS0` through any `FnSpecEffAt` contract for the
    `RET` subroutine at `negRetEntry` and derives `ProcessRunsTo`. -/
private theorem negTinyImg_run_of_retSpec
    {ctDelta : List _root_.Arm64.Effect}
    {Pexit : List _root_.Arm64.Effect → Prop}
    (hSpec :
      (codeAt negProgBase negProgBytes ∗ ctUnboundedCtx) ⊢
        FnSpecEffAt (fun _ tr => True ∧ Pexit tr) negRetEntry
          (CallSpec.withCt
            { sig := CallSig.c 0 0 0 .sysv
              pre := fun _ => emp
              post := fun _ _ => emp }
            [_root_.Arm64.Effect.pc negProgBase, _root_.Arm64.Effect.pc 0x10004#64] ctDelta))
    (hExitCheck : ∀ (eff : List _root_.Arm64.Effect) (x0Val : BitVec 64),
      AsmCore.ctTrace? eff =
        some ([_root_.Arm64.Effect.pc negProgBase, _root_.Arm64.Effect.pc 0x10004#64] ++ ctDelta ++
          [_root_.Arm64.Effect.pc 0x10008#64]) →
      Pexit (eff ++ [_root_.Arm64.Effect.pc 0x1000c#64, .svcObs 93#64 [x0Val],
        .syscall (.exit (x0Val &&& 0xff#64))])) :
    _root_.Arm64.Process.ProcessRunsTo _root_.Arm64.Program.pureMem (MtState.ofSingle negTinyS0)
      (fun _ => True) (fun _ => False) (fun _ tr => Pexit tr) := by
  refine negTiny_adequacy_ct_unbounded ?_
  generalize hsp0 : (MachineRegs.ofState negTinyS0).sp.toNat % 16 = spMod
  have hspMod : spMod = 0 := hsp0 ▸ negTinyS0_sp_aligned
  have hcodeRx := negTinyS0_code_rx
  generalize hs0 : negTinyS0 = s0 at hsp0 hcodeRx ⊢
  rw [fullStateWorld_eq, stateBaseWorld_eq]
  have hcarve := memPool_carve s0.mem (dom := fun _ => true)
    (sub := addrRangeDom negProgBase negProgBytes.length) (fun _ _ => rfl)
  have hrx := memPool_range_rx s0.mem negProgBase negProgBytes (by decide) hcodeRx
  rw [hcarve, hrx]
  let rb0 := MachineRegs.ofState s0
  have hsp0' : rb0.sp.toNat % 16 = 0 := by simpa [rb0, hspMod] using hsp0
  have hStep1 := step_msr_dit_ct_ctx (onExit := fun _ tr => True ∧ Pexit tr)
    (base := negProgBase) (pc := negProgBase) (bs := negProgBytes) (off := 0)
    (w := wMsrDit1) (imm4 := 1#4) (oldDit := false) (ct0 := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hStep23 := step_bl_fnSpecEffAt_ct
    (onExit := fun _ tr => True ∧ Pexit tr)
    (pc := 0x10004#64) (offset := 12#64) (word := wBl12)
    (rb := rb0) (cap := 0) (dq := .discarded)
    (ct0 := [_root_.Arm64.Effect.pc negProgBase]) (ctDelta := ctDelta)
    (spec := { sig := CallSig.c 0 0 0 .sysv, pre := fun _ => emp, post := fun _ _ => emp })
    (by decide) (by decide) hsp0' (Nat.le_refl 0)
  have hBlCode : codeAt negProgBase negProgBytes ⊢ codeAt 0x10004#64 (leBytes32 wBl12) := by
    have hSl := codeAt_slice_of_bytes (base := negProgBase) (off := 4)
      (bs := negProgBytes) (sub := leBytes32 wBl12) (by decide) (by decide) (by decide)
    simpa [negProgBase] using hSl
  have hCodeDup : codeAt negProgBase negProgBytes ⊢
      (codeAt negProgBase negProgBytes ∗ codeAt negProgBase negProgBytes) :=
    Entails.of_eq (pers_dup _)
  have hUnbDup : ctUnboundedCtx ⊢ (ctUnboundedCtx ∗ ctUnboundedCtx) :=
    Entails.of_eq (pers_dup _)
  have hEffOfUnb : ctUnboundedCtx ⊢ (effectsIgnored ∗ ctUnboundedCtx) := by
    refine Entails.trans hUnbDup (sepConj_mono ?_ Entails.rfl)
    unfold ctUnboundedCtx; exact sepConj_elim_left _ _
  have hExec0 :
      (codeAt negProgBase negProgBytes ∗ cpuDit ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗
        regsOwn rb0 ∗ stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
        stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
        fsEntries .full s0.fs.entries) ⊢
      ExecAtEff (fun _ tr => True ∧ Pexit tr) negProgBase := by
    refine ReachesEffAt.to_exec
      (ReachesEffAt.conseq
        (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono hEffOfUnb Entails.rfl)))
          (by sep_perm))
        (ReachesEffAt.frame (ctUnboundedCtx ∗ regsOwn rb0 ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries) hStep1) Entails.rfl) ?_
    refine ExecAtEff.bupd_left
      (Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ditOwn_persist .full true) Entails.rfl)
          (bupd_frame_r _ _))) ?_
    have hPre23 :
        (ditOwn .discarded true ∗ codeAt negProgBase negProgBytes ∗ effectsIgnored ∗
          ctTraceOwn [_root_.Arm64.Effect.pc negProgBase] ∗ ctUnboundedCtx ∗ regsOwn rb0 ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries) ⊢
        ((codeAt 0x10004#64 (leBytes32 wBl12) ∗
            FnSpecEffAt (fun _ tr => True ∧ Pexit tr) (0x10004#64 + 12#64)
              (CallSpec.withCt
                { sig := CallSig.c 0 0 0 .sysv, pre := fun _ => emp, post := fun _ _ => emp }
                ([_root_.Arm64.Effect.pc negProgBase] ++ [_root_.Arm64.Effect.pc 0x10004#64])
                ctDelta .discarded true) ∗
            (effectsIgnored ∗ ctTraceOwn [_root_.Arm64.Effect.pc negProgBase] ∗
              ditOwn .discarded true) ∗
            regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ emp) ∗
          (codeAt negProgBase negProgBytes ∗
            stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
            stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
            fsEntries .full s0.fs.entries)) := by
      have hCode3 : codeAt negProgBase negProgBytes ⊢
          (codeAt 0x10004#64 (leBytes32 wBl12) ∗ codeAt negProgBase negProgBytes ∗
            codeAt negProgBase negProgBytes) :=
        Entails.trans hCodeDup (sepConj_mono hBlCode hCodeDup)
      refine Entails.trans (by sep_perm : _ ⊢
          codeAt negProgBase negProgBytes ∗ ctUnboundedCtx ∗
          (ditOwn .discarded true ∗ effectsIgnored ∗
            ctTraceOwn [_root_.Arm64.Effect.pc negProgBase] ∗ regsOwn rb0 ∗
            stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
            stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
            fsEntries .full s0.fs.entries)) ?_
      refine Entails.trans (sepConj_mono hCode3 Entails.rfl) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          (codeAt negProgBase negProgBytes ∗ ctUnboundedCtx) ∗
          (codeAt 0x10004#64 (leBytes32 wBl12) ∗ codeAt negProgBase negProgBytes ∗
            ditOwn .discarded true ∗ effectsIgnored ∗
            ctTraceOwn [_root_.Arm64.Effect.pc negProgBase] ∗ regsOwn rb0 ∗
            stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
            stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
            fsEntries .full s0.fs.entries)) ?_
      refine Entails.trans (sepConj_mono hSpec Entails.rfl) ?_
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
      refine Entails.trans (sepConj_mono (neg_stackBelow_zero rb0.sp) Entails.rfl) ?_
      have hTargetEq : (0x10004#64 : BitVec 64) + 12#64 = negRetEntry := rfl
      have hCtEq : [_root_.Arm64.Effect.pc negProgBase] ++ [_root_.Arm64.Effect.pc 0x10004#64] =
          [_root_.Arm64.Effect.pc negProgBase, _root_.Arm64.Effect.pc 0x10004#64] := rfl
      rw [hTargetEq, hCtEq]
      sep_perm
    refine ReachesEffAt.to_exec
      (ReachesEffAt.conseq hPre23
        (ReachesEffAt.frame (codeAt negProgBase negProgBytes ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries) hStep23) Entails.rfl) ?_
    let ctAfterCall : List _root_.Arm64.Effect :=
      [_root_.Arm64.Effect.pc negProgBase, _root_.Arm64.Effect.pc 0x10004#64] ++ ctDelta
    change (((effectsIgnored ∗ ctTraceOwn ctAfterCall ∗ ditOwn .discarded true) ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv (rb0.writeReg64 Reg.lr (0x10004#64 + 4#64)) rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗ emp) ∗
        (codeAt negProgBase negProgBytes ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries)) ⊢
      ExecAtEff (fun _ tr => True ∧ Pexit tr) 0x10008#64
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv (rb0.writeReg64 Reg.lr (0x10004#64 + 4#64)) rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗ emp) ∗
        (effectsIgnored ∗ ctTraceOwn ctAfterCall ∗
          ditOwn .discarded true ∗ codeAt negProgBase negProgBytes ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    let rb2 := { rb' with x8 := 93#64 }
    have hStep4 := step_pure_ct_ctx (onExit := fun _ tr => True ∧ Pexit tr)
      (base := negProgBase) (pc := 0x10008#64) (nextPc := 0x1000c#64) (bs := negProgBytes)
      (off := 8) (w := wMovzX8_93) (inst := .moveWide .W64 .MOVZ .x8 93#16 0)
      (rb := rb') (rb' := rb2) (dq := .discarded) (ct0 := ctAfterCall)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by eff_eval; simp [rb2, MachineRegs.writeGpr])
    have hExit := step_sys_exit_obs_ctx (onExit := fun _ tr => True ∧ Pexit tr)
      (base := negProgBase) (pc := 0x1000c#64) (codeBs := negProgBytes) (off := 12)
      (rb := rb2)
      (Robs := ctTraceOwn (ctAfterCall ++ [_root_.Arm64.Effect.pc 0x10008#64]))
      (Pobs := fun eff => AsmCore.ctTrace? eff =
        some (ctAfterCall ++ [_root_.Arm64.Effect.pc 0x10008#64]))
      (outBytes := ProcessOutcome.traceStreamBytes .stdout s0.trace)
      (errBytes := ProcessOutcome.traceStreamBytes .stderr s0.trace)
      (dq := .full) (entries := s0.fs.entries)
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (EffExitObs.ct _)
      (fun eff _ hct _ => ⟨trivial, hExitCheck eff rb2.x0 hct⟩)
    refine ReachesEffAt.to_exec (ReachesEffAt.conseq ?_
      (ReachesEffAt.frame
        (stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
         stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
         fsEntries .full s0.fs.entries) hStep4) Entails.rfl) ?_
    · refine Entails.trans (by sep_perm : _ ⊢
          ((codeAt negProgBase negProgBytes ∗ effectsIgnored ∗
            ctTraceOwn ctAfterCall ∗ ditOwn .discarded true ∗ regsOwn rb') ∗
            (stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
             stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
             fsEntries .full s0.fs.entries)) ∗
          StackBelow rb0.sp 0) ?_
      exact sepConj_elim_left _ _
    · refine Entails.trans (by sep_perm)
        (ExecAtEff.intro_singleThread_of_ctTraceOwn
          (ct := ctAfterCall ++ [_root_.Arm64.Effect.pc 0x10008#64])
          (P := codeAt negProgBase negProgBytes ∗ effectsIgnored ∗ ditOwn .discarded true ∗ regsOwn rb2 ∗
            stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
            stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
            fsEntries .full s0.fs.entries)
          (Entails.trans (by sep_perm)
            (ExecAtEff.frame_drop (effectsIgnored ∗ ditOwn .discarded true) hExit)))
  refine Entails.trans (by sep_perm : _ ⊢
    (codeAt negProgBase negProgBytes ∗ cpuDit ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗
      regsOwn rb0 ∗ stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
      stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
      fsEntries .full s0.fs.entries) ∗ _) ?_
  exact ExecAtEff.frame_drop _ hExec0

private theorem memAccessBytes_eq_of_ctTrace?_eq {tr ct : List _root_.Arm64.Effect}
    (h : AsmCore.ctTrace? tr = some ct) :
    AsmCore.memAccessBytes tr = AsmCore.memAccessBytes ct := by
  induction tr generalizing ct with
  | nil => simp [AsmCore.ctTrace?] at h; subst h; rfl
  | cons e rest ih =>
      simp only [AsmCore.ctTrace?, List.mapM_cons] at h
      cases he : AsmCore.ctEffect? e with
      | none => simp [he] at h
      | some e' =>
          cases hrest : rest.mapM AsmCore.ctEffect? with
          | none => simp [he, hrest] at h
          | some ctRest =>
              simp [he, hrest] at h
              subst h
              have hHead : AsmCore.memAccessBytes [e] = AsmCore.memAccessBytes [e'] := by
                cases e with
                | varTime => simp [AsmCore.ctEffect?] at he
                | syscall ev =>
                    cases ev with
                    | write _ obs _ => cases obs <;> simp [AsmCore.ctEffect?] at he <;> subst he <;> rfl
                    | pwrite64 _ obs _ _ => cases obs <;> simp [AsmCore.ctEffect?] at he <;> subst he <;> rfl
                    | sendto _ obs _ _ _ => cases obs <;> simp [AsmCore.ctEffect?] at he <;> subst he <;> rfl
                    | recvfrom _ obs _ _ => cases obs <;> simp [AsmCore.ctEffect?] at he <;> subst he <;> rfl
                    | _ => simp [AsmCore.ctEffect?] at he; subst he; rfl
                | _ => simp [AsmCore.ctEffect?] at he; subst he; rfl
              rw [memAccessBytes_cons e rest, memAccessBytes_cons e' ctRest, hHead,
                ih (by simpa [AsmCore.ctTrace?] using hrest)]

/-- **CLOSED 0-HYPOTHESIS CONCRETE-IMAGE WHOLE-PROCESS CT + 0-BYTE MEMORY PROOF**:
    executes the concrete 20-byte `ElfImage` (`negTinyImg`: `MSR DIT, #1; BL +12; MOVZ X8, #93;
    SVC #0; RET`) from its loaded initial state `negTinyS0` through V5-verified `retAtom_fnSpecEffAt`
    at `0x10010#64`, proving exact 7-effect CT trace and `0`-byte memory accounting with ZERO
    abstract image/state hypotheses. -/
theorem retTinyImg_closed_ct_and_memExact :
    _root_.Arm64.Process.ProcessRunsTo _root_.Arm64.Program.pureMem (MtState.ofSingle negTinyS0)
      (fun _ => True) (fun _ => False)
      (fun _ tr =>
        (∃ x0Val : BitVec 64,
          AsmCore.ctTrace? tr = some
            [_root_.Arm64.Effect.pc 0x10000#64, .pc 0x10004#64, .pc 0x10010#64,
             .pc 0x10008#64, .pc 0x1000c#64, .svcObs 93#64 [x0Val],
             .syscall (.exit (x0Val &&& 0xff#64))]) ∧
        AsmCore.memAccessBytes tr = 0) := by
  refine negTinyImg_run_of_retSpec (ctDelta := [_root_.Arm64.Effect.pc negRetEntry]) ?_ ?_
  · have hRetCode : codeAt negProgBase negProgBytes ⊢ codeAt negRetEntry (leBytes32 wRet) := by
      have hSl := codeAt_slice_of_bytes (base := negProgBase) (off := 16)
        (bs := negProgBytes) (sub := leBytes32 wRet) (by decide) (by decide) (by decide)
      simpa [negProgBase, negRetEntry] using hSl
    have hEff : ctUnboundedCtx ⊢ effectsIgnored := by
      unfold ctUnboundedCtx; exact sepConj_elim_left _ _
    refine Entails.trans (sepConj_mono hRetCode hEff) ?_
    exact retAtom_fnSpecEffAt (by decide)
      [_root_.Arm64.Effect.pc negProgBase, _root_.Arm64.Effect.pc 0x10004#64]
  · intro eff x0Val hct
    have hCtFull :
        AsmCore.ctTrace? (eff ++ [_root_.Arm64.Effect.pc 0x1000c#64, .svcObs 93#64 [x0Val],
          .syscall (.exit (x0Val &&& 0xff#64))]) =
          some [_root_.Arm64.Effect.pc 0x10000#64, .pc 0x10004#64, .pc 0x10010#64,
                .pc 0x10008#64, .pc 0x1000c#64, .svcObs 93#64 [x0Val],
                .syscall (.exit (x0Val &&& 0xff#64))] := by
      rw [ctTrace?_append, hct]
      rfl
    refine ⟨⟨x0Val, hCtFull⟩, ?_⟩
    rw [memAccessBytes_eq_of_ctTrace?_eq hCtFull]
    rfl

/-- **Negative Theorem 5 (Anti-Vacuity on Compiled `RET`)**: claiming `ctDelta = []` on the
    compiled `RET` instruction at `negRetEntry` in `negTinyImg` is provably `False`, because
    actual concrete execution emits a 7-effect CT trace while `ctDelta = []` predicts 6. -/
theorem neg_retAtom_wrong_ctDelta_false
    (hWrong :
      (codeAt negProgBase negProgBytes ∗ ctUnboundedCtx) ⊢
        FnSpecEffAt
          (fun _ tr => True ∧ (AsmCore.ctTrace? tr).map List.length = some 6)
          negRetEntry
          (CallSpec.withCt
            { sig := CallSig.c 0 0 0 .sysv
              pre := fun _ => emp
              post := fun _ _ => emp }
            [_root_.Arm64.Effect.pc negProgBase, _root_.Arm64.Effect.pc 0x10004#64] [])) :
    False := by
  have hRuns : _root_.Arm64.Process.ProcessRunsTo _root_.Arm64.Program.pureMem
      (MtState.ofSingle negTinyS0)
      (fun _ => True) (fun _ => False)
      (fun _ tr => (AsmCore.ctTrace? tr).map List.length = some 6) :=
    negTinyImg_run_of_retSpec hWrong fun eff x0Val hct => by
      rw [ctTrace?_append, hct]
      rfl
  obtain ⟨s1, s2, s3, s4, s5, hr0, hr1, hr2, hr3, hr4, hr5, hs1, hs2, hs3, hs4, hs5, h7⟩ :=
    negTinyS0_concrete_run_len_7
  have hR1 := neg_step_of_not_term (onExit := fun _ tr => (AsmCore.ctTrace? tr).map List.length = some 6) hr0 hRuns hs1
  have hR2 := neg_step_reaches_advance (onExit := fun _ tr => (AsmCore.ctTrace? tr).map List.length = some 6) hr1 hR1 hs2
  have hR3 := neg_step_reaches_advance (onExit := fun _ tr => (AsmCore.ctTrace? tr).map List.length = some 6) hr2 hR2 hs3
  have hR4 := neg_step_reaches_advance (onExit := fun _ tr => (AsmCore.ctTrace? tr).map List.length = some 6) hr3 hR3 hs4
  have hR5 := neg_step_reaches_advance (onExit := fun _ tr => (AsmCore.ctTrace? tr).map List.length = some 6) hr4 hR4 hs5
  cases hR5 with
  | step hrun _ _ => exact hr5 hrun
  | here hdone =>
      rcases hdone with ⟨_, _, _, h6⟩ | ⟨_, hfalse⟩
      · change (AsmCore.ctTrace? _).map List.length = some 6 at h6
        rw [h7] at h6
        cases h6
      · exact False.elim hfalse

end

end ProofLib.Arm64.Testing.V5.CtTests
