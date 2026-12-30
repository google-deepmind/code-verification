/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.Defs
public import ProofLib.Arm64.Effects.Tactics
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.Core.Lo12Reloc

import ProofLib.Arm64.BV.Decode
import ProofLib.Arm64.Effects.SubroutineCt
import ProofLib.Arm64.Sep.Tactics

/-!
# Placement-Generic Mode-Polymorphic CT Steppers (`VerifiedLibraries.Mallocng.Proofs.Ct.Step`)

Reusable `ReachesEffAt` CPS steppers parameterized over `AllocEffMode` (`.ct` strict-`FEAT_DIT`
vs. `.erased` Track-2 `effErased`) and abstract `CodeAtomLoaded atom pl` / `RODataAtomLoaded`:
- Straight-line non-relocated pure runs (`decodeAtomPureRun`, `cps_atom_pure`, `cps_atom_pureSeq`);
- Relocation- and relaxation-native address computation (`cps_atom_adrpAdd` handling both unrelaxed
  `ADRP + ADD` and `ld.lld`-relaxed `NOP + ADR`, `cps_atom_single_adrp`, `cps_atom_single_addLo12`,
  `cps_atom_ldst64Lo12_read`);
- Direct control flow (`cps_atom_jump26`, `cps_atom_call26`, `cps_atom_condBr`, `cps_atom_ret`);
- Memory & `.rodata` loads/stores (`cps_atom_read`, `cps_atom_readSlice`, `cps_atom_roRead`,
  `cps_atom_write`, `cps_atom_writeAny`);
- Track-2 erased-to-`Reaches` bridge (`reaches_of_reachesEffAt_erased`), PSTATE/BitVec helpers,
  and CT trace soundness combinators (`noSvcEffects`, `ctTrace?_eq_some`, `pcRangeEffects`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects AtomSep.ABI.V2

/-! ## 1. Core `CodeAtomLoaded` & Mode Unpacking Helpers -/

/-- True when `inst` is an `MSR DIT, #imm` or `MSR DIT, Xt` instruction. -/
@[expose] public def isMsrDitInstr : Instr → Bool
  | .msrDitImm _ => true
  | .sysReg false 0x5a15#15 _ => true
  | _ => false

private theorem execInstPure_dit_eq_local {inst : Instr} (h : isMsrDitInstr inst = false) :
    ∀ s : State, (execInstPure inst s).dit = s.dit := by
  apply AtomSep.Effects.execInstPure_dit_eq
  cases inst with
  | msrDitImm _ => cases h
  | sysReg isRead sysreg _ =>
    cases isRead
    · by_cases hs : sysreg = 0x5a15#15
      · subst hs; cases h
      · simp [AtomSep.Effects.isMsrDitInstr, hs]
    · rfl
  | _ => rfl

private theorem effErased_dup_channels :
    effErased ⊢ effErased ∗ effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded := by
  have hdup : effErased ⊢ (effErased ∗ effErased) := Entails.of_eq (pers_dup effErased)
  refine Entails.trans hdup (sepConj_mono_right _ ?_)
  refine Entails.trans effErased_to_channels ?_
  have hdrop :
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ⊢
      (syscallTraceIgnored ∗ (effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded)) := by
    sep_perm
  exact Entails.trans hdrop (sepConj_elim_right _ _)

private theorem codeAt_word_of_slice_local {base : BitVec 64} {slice : List (BitVec 8)} {off : Nat}
    (hlen : slice.length ≤ 2 ^ 64) (hbnd : off + 4 ≤ slice.length) :
    codeAt base slice ⊢ codeAt (base + BitVec.ofNat 64 off) (leBytes32 (word32OfBytesLE slice off)) := by
  have hsub := codeAt_subslice (base := base) (bs := slice) (off := off) (len := 4) hbnd hlen
  have hbytes : (slice.drop off).take 4 = leBytes32 (word32OfBytesLE slice off) :=
    (AtomSep.Pure.leBytes32_word32OfBytesLE hbnd).symm
  rw [hbytes] at hsub
  exact hsub

/-- Unpack `CodeAtomLoaded atom pl` inside `ReachesEffAt` while keeping persistent `ctx`. -/
public theorem reachesEffAt_with_codeAtomLoaded
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx P Q : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {pc pcEnd : BitVec 64}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hk : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
      ReachesEffAt onExit pc ((codeAt (pl.atomAddr atom.id) slice ∗ ctx) ∗ P) pcEnd (ctx ∗ Q)) :
    ReachesEffAt onExit pc (ctx ∗ P) pcEnd (ctx ∗ Q) := by
  have hdup : (ctx ∗ P) ⊢
      (((∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
          codeAt (pl.atomAddr atom.id) slice) ∗ ctx) ∗ P) := by
    refine Entails.trans (sepConj_mono_left P (Entails.of_eq (pers_dup ctx))) ?_
    exact sepConj_mono_left P (sepConj_mono_left ctx hctx)
  refine ReachesEffAt.conseq hdup ?_ Entails.rfl
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  refine ReachesEffAt.exists_left fun slice => ?_
  refine ReachesEffAt.conseq
    (P := ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
      ((codeAt (pl.atomAddr atom.id) slice ∗ ctx) ∗ P))
    (by sep_perm) ?_ Entails.rfl
  exact ReachesEffAt.pure_left fun hreal => hk slice hreal

/-- Extract a single word from `CodeAtomLoaded atom pl` at a standalone single-relocation offset. -/
public theorem reachesEffAt_with_atom_singleReloc
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx P Q : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite} {pcEnd : BitVec 64}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hnot_pair : isStandaloneRelocOffset atom off = true)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hk : ∀ wElf : BitVec 32,
      SingleRelocProp atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (word32OfBytesLE atom.bytes off) wElf r →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 wElf) ∗ ctx) ∗ P)
        pcEnd (ctx ∗ Q)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ P) pcEnd (ctx ∗ Q) := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let w0 := word32OfBytesLE atom.bytes off
  have hsingle := Entails.trans hctx (codeAtomLoaded_word_singleReloc hrel hnot_pair halign_atom)
  have hdup : (ctx ∗ P) ⊢
      (((∃ₛ wElf, ⌜SingleRelocProp atom.id pl pc off w0 wElf r ∧ pc.toNat % 4 = 0⌝ ∗
          codeAt pc (leBytes32 wElf)) ∗ ctx) ∗ P) := by
    refine Entails.trans (sepConj_mono_left P (Entails.of_eq (pers_dup ctx))) ?_
    exact sepConj_mono_left P (sepConj_mono_left ctx hsingle)
  refine ReachesEffAt.conseq hdup ?_ Entails.rfl
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  refine ReachesEffAt.exists_left fun wElf => ?_
  refine ReachesEffAt.conseq
    (P := ⌜SingleRelocProp atom.id pl pc off w0 wElf r ∧ pc.toNat % 4 = 0⌝ ∗
      ((codeAt pc (leBytes32 wElf) ∗ ctx) ∗ P))
    (by sep_perm) ?_ Entails.rfl
  exact ReachesEffAt.pure_left fun ⟨hprop, hal⟩ => hk wElf hprop hal

/-- Bridge a Track-2 erased `ReachesEffAt` proof into standard `Reaches`. -/
public theorem reaches_of_reachesEffAt_erased {onExit : ProcessOutcome → Prop}
    {pc pcEnd : BitVec 64} {P Q : SepProp}
    (h : ReachesEffAt (fun out _ => onExit out) pc (effErased ∗ P) pcEnd Q) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pcEnd⌝ ∗ Q) :=
  reaches_iff_reachesEff_erased.mpr h

/-! ## 2. Single-Word Mode-Polymorphic Steppers -/

private theorem step_word_pure_m {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {w : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true)
    (hzero : isZeroMemNoSvc inst = true)
    (hnodit : isMsrDitInstr inst = false)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct0 ∗ regsOwn rb)
      nextPc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗
        allocTrace m (ct0 ++ [.pc pc]) ∗ regsOwn rb') := by
  have hdit := execInstPure_dit_eq_local hnodit
  cases m with
  | ct =>
    have hs := step_pure_ct (onExit := onExit) (dq := .discarded) (ct0 := ct0)
      halign hdec heval hpure hdit hcpu
    have hfr := hs.frame (codeAt pc (leBytes32 w) ∗ memCreditsUnbounded)
    refine hfr.conseq ?_ ?_
    · dsimp only [allocModeCtx, allocTrace]
      have hdup : codeAt pc (leBytes32 w) ⊢ codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (sepConj_mono_left _ hdup) ?_
      sep_perm
    · dsimp only [allocModeCtx, allocTrace]; sep_perm
  | erased =>
    have hs := step_pure_mem (onExit := onExit) halign hdec heval hzero hdit hcpu
    have hfr := hs.frame (codeAt pc (leBytes32 w) ∗ effErased ∗ memCreditsUnbounded)
    refine hfr.conseq ?_ ?_
    · dsimp only [allocModeCtx, allocTrace]
      have hdup : codeAt pc (leBytes32 w) ⊢ codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (sepConj_mono hdup (sepConj_mono_left _ effErased_dup_channels)) ?_
      sep_perm
    · dsimp only [allocModeCtx, allocTrace]
      have hdrop :
          (((effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb') ∗
            (codeAt pc (leBytes32 w) ∗ effErased ∗ memCreditsUnbounded)) ⊢
          ((effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded) ∗
            (codeAt pc (leBytes32 w) ∗ effErased ∗ emp ∗ regsOwn rb')) := by sep_perm
      exact Entails.trans hdrop (sepConj_elim_right _ _)

private theorem step_word_condBr_m {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {w : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {taken : Bool} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (htaken : condBrTaken? inst rb = some taken)
    (hzero : isZeroMemNoSvc inst = true)
    (hnodit : isMsrDitInstr inst = false) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct0 ∗ regsOwn rb)
      nextPc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗
        allocTrace m (ct0 ++ [.pc pc, .branch taken]) ∗ regsOwn rb') := by
  have hdit := execInstPure_dit_eq_local hnodit
  cases m with
  | ct =>
    have hs := step_condBr_ct (onExit := onExit) (dq := .discarded) (ct0 := ct0)
      halign hdec heval htaken
    have hfr := hs.frame (codeAt pc (leBytes32 w) ∗ memCreditsUnbounded)
    refine hfr.conseq ?_ ?_
    · dsimp only [allocModeCtx, allocTrace]
      have hdup : codeAt pc (leBytes32 w) ⊢ codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (sepConj_mono_left _ hdup) ?_
      sep_perm
    · dsimp only [allocModeCtx, allocTrace]; sep_perm
  | erased =>
    have hs := step_pure_mem (onExit := onExit) halign hdec heval hzero hdit
      (by cases inst <;> first | rfl | cases htaken)
    have hfr := hs.frame (codeAt pc (leBytes32 w) ∗ effErased ∗ memCreditsUnbounded)
    refine hfr.conseq ?_ ?_
    · dsimp only [allocModeCtx, allocTrace]
      have hdup : codeAt pc (leBytes32 w) ⊢ codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (sepConj_mono hdup (sepConj_mono_left _ effErased_dup_channels)) ?_
      sep_perm
    · dsimp only [allocModeCtx, allocTrace]
      have hdrop :
          (((effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb') ∗
            (codeAt pc (leBytes32 w) ∗ effErased ∗ memCreditsUnbounded)) ⊢
          ((effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded) ∗
            (codeAt pc (leBytes32 w) ∗ effErased ∗ emp ∗ regsOwn rb')) := by sep_perm
      exact Entails.trans hdrop (sepConj_elim_right _ _)

private theorem step_word_read_m {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {w : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {dq : Dfrac} {width : Nat}
    {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsTo ea dq bs)
      nextPc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗
        allocTrace m (ct0 ++ (.pc pc :: effs)) ∗ regsOwn rb' ∗ ptsTo ea dq bs) := by
  cases m with
  | ct =>
    have hs := step_mem_read_ct_spend (onExit := onExit) (dq := dq) (dqDit := .discarded)
      (ct0 := ct0) halign hdec hsp had hlen hfin heff hditCov
    have hfr := hs.frame (codeAt pc (leBytes32 w) ∗ memCreditsUnbounded)
    refine hfr.conseq ?_ ?_
    · dsimp only [allocModeCtx, allocTrace]
      have hdup : codeAt pc (leBytes32 w) ⊢ codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (by sep_perm :
          (codeAt pc (leBytes32 w) ∗ (effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ∗
            ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo ea dq bs) ⊢
          (codeAt pc (leBytes32 w) ∗ memCreditsUnbounded ∗
            (effectsIgnored ∗ ditOwn .discarded true ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo ea dq bs))) ?_
      refine Entails.trans (sepConj_mono hdup (sepConj_mono_left _
          (Entails.of_eq (memCreditsUnbounded_split width)))) ?_
      sep_perm
    · dsimp only [allocModeCtx, allocTrace]
      refine Entails.trans (by sep_perm :
          (((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗
              memSpent width) ∗ (regsOwn rb' ∗ ptsTo ea dq bs)) ∗
            (codeAt pc (leBytes32 w) ∗ memCreditsUnbounded)) ⊢
          (memSpent width ∗
            (codeAt pc (leBytes32 w) ∗ (effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ∗
              ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ regsOwn rb' ∗ ptsTo ea dq bs)))
        (sepConj_elim_right _ _)
  | erased =>
    have hs := step_mem_read_mem_spend (onExit := onExit) (dq := dq)
      halign hdec hsp had hlen hfin heff
    have hfr := hs.frame (codeAt pc (leBytes32 w) ∗ effErased ∗ memCreditsUnbounded)
    refine hfr.conseq ?_ ?_
    · dsimp only [allocModeCtx, allocTrace]
      have hdup : codeAt pc (leBytes32 w) ⊢ codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (sepConj_mono hdup (sepConj_mono_left _ effErased_dup_channels)) ?_
      refine Entails.trans (by sep_perm :
          ((codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w)) ∗
            (effErased ∗ effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded) ∗
            emp ∗ regsOwn rb ∗ ptsTo ea dq bs) ⊢
          (memCreditsUnbounded ∗
            (codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) ∗ effErased ∗
              effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb ∗ ptsTo ea dq bs))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (memCreditsUnbounded_split width))) ?_
      sep_perm
    · dsimp only [allocModeCtx, allocTrace]
      refine Entails.trans (by sep_perm :
          (((effectsIgnored ∗ ctTraceIgnored ∗ memSpent width) ∗ (regsOwn rb' ∗ ptsTo ea dq bs)) ∗
            (codeAt pc (leBytes32 w) ∗ effErased ∗ memCreditsUnbounded)) ⊢
          ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent width ∗ memCreditsUnbounded) ∗
            (codeAt pc (leBytes32 w) ∗ effErased ∗ emp ∗ regsOwn rb' ∗ ptsTo ea dq bs)))
        (sepConj_elim_right _ _)

private theorem step_word_write_m {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {w : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsTo ea .full oldBs)
      nextPc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗
        allocTrace m (ct0 ++ (.pc pc :: effs)) ∗ regsOwn rb' ∗ ptsTo ea .full newBs) := by
  cases m with
  | ct =>
    have hs := step_mem_write_ct_spend (onExit := onExit) (dqDit := .discarded)
      (ct0 := ct0) halign hdec hsp heval hlen heff
    have hfr := hs.frame (codeAt pc (leBytes32 w) ∗ memCreditsUnbounded)
    refine hfr.conseq ?_ ?_
    · dsimp only [allocModeCtx, allocTrace]
      have hdup : codeAt pc (leBytes32 w) ⊢ codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (by sep_perm :
          (codeAt pc (leBytes32 w) ∗ (effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ∗
            ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo ea .full oldBs) ⊢
          (codeAt pc (leBytes32 w) ∗ memCreditsUnbounded ∗
            (effectsIgnored ∗ ditOwn .discarded true ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsTo ea .full oldBs))) ?_
      refine Entails.trans (sepConj_mono hdup (sepConj_mono_left _
          (Entails.of_eq (memCreditsUnbounded_split newBs.length)))) ?_
      sep_perm
    · dsimp only [allocModeCtx, allocTrace]
      refine Entails.trans (by sep_perm :
          (((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn .discarded true ∗
              memSpent newBs.length) ∗ (regsOwn rb' ∗ ptsTo ea .full newBs)) ∗
            (codeAt pc (leBytes32 w) ∗ memCreditsUnbounded)) ⊢
          (memSpent newBs.length ∗
            (codeAt pc (leBytes32 w) ∗ (effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ∗
              ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ regsOwn rb' ∗ ptsTo ea .full newBs)))
        (sepConj_elim_right _ _)
  | erased =>
    have hs := step_mem_write_mem_spend (onExit := onExit)
      halign hdec hsp heval hlen heff
    have hfr := hs.frame (codeAt pc (leBytes32 w) ∗ effErased ∗ memCreditsUnbounded)
    refine hfr.conseq ?_ ?_
    · dsimp only [allocModeCtx, allocTrace]
      have hdup : codeAt pc (leBytes32 w) ⊢ codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (sepConj_mono hdup (sepConj_mono_left _ effErased_dup_channels)) ?_
      refine Entails.trans (by sep_perm :
          ((codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w)) ∗
            (effErased ∗ effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded) ∗
            emp ∗ regsOwn rb ∗ ptsTo ea .full oldBs) ⊢
          (memCreditsUnbounded ∗
            (codeAt pc (leBytes32 w) ∗ codeAt pc (leBytes32 w) ∗ effErased ∗
              effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb ∗ ptsTo ea .full oldBs))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (memCreditsUnbounded_split newBs.length))) ?_
      sep_perm
    · dsimp only [allocModeCtx, allocTrace]
      refine Entails.trans (by sep_perm :
          (((effectsIgnored ∗ ctTraceIgnored ∗ memSpent newBs.length) ∗ (regsOwn rb' ∗ ptsTo ea .full newBs)) ∗
            (codeAt pc (leBytes32 w) ∗ effErased ∗ memCreditsUnbounded)) ⊢
          ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent newBs.length ∗ memCreditsUnbounded) ∗
            (codeAt pc (leBytes32 w) ∗ effErased ∗ emp ∗ regsOwn rb' ∗ ptsTo ea .full newBs)))
        (sepConj_elim_right _ _)

/-! ## 3. Placement-Generic `CodeAtomLoaded` CPS Steppers -/

private theorem lift_word_step_to_ctx {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F P Q R : SepProp} [SepPersistent ctx]
    {pc nextPc pcEnd : BitVec 64} {w : BitVec 32}
    {ct0 ct1 : List Effect} {rb rb' : MachineRegs}
    (hmode : ctx ⊢ allocModeCtx m)
    (hstep : ReachesEffAt onExit pc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct0 ∗ regsOwn rb ∗ P)
      nextPc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct1 ∗ regsOwn rb' ∗ Q))
    (hcont : ReachesEffAt onExit nextPc (ctx ∗ allocTrace m ct1 ∗ regsOwn rb' ∗ Q ∗ F) pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit pc ((codeAt pc (leBytes32 w) ∗ ctx) ∗ allocTrace m ct0 ∗ regsOwn rb ∗ P ∗ F)
      pcEnd (ctx ∗ R) := by
  have hdup : ctx ⊢ ctx ∗ allocModeCtx m :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hmode)
  refine (hstep.frame (ctx ∗ F)).bind (hcont.conseq ?_ Entails.rfl) |>.conseq ?_ Entails.rfl
  · refine Entails.trans (by sep_perm :
        ((codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct1 ∗ regsOwn rb' ∗ Q) ∗ (ctx ∗ F)) ⊢
        ((codeAt pc (leBytes32 w) ∗ allocModeCtx m) ∗ (ctx ∗ allocTrace m ct1 ∗ regsOwn rb' ∗ Q ∗ F)))
      (sepConj_elim_right _ _)
  · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hdup)) ?_
    sep_perm

private theorem lift_word_pure_to_ctx {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {pc nextPc pcEnd : BitVec 64} {w : BitVec 32}
    {ct0 ct1 : List Effect} {rb rb' : MachineRegs}
    (hmode : ctx ⊢ allocModeCtx m)
    (hstep : ReachesEffAt onExit pc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct0 ∗ regsOwn rb)
      nextPc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct1 ∗ regsOwn rb'))
    (hcont : ReachesEffAt onExit nextPc (ctx ∗ allocTrace m ct1 ∗ regsOwn rb' ∗ F) pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit pc ((codeAt pc (leBytes32 w) ∗ ctx) ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F)
      pcEnd (ctx ∗ R) := by
  have hstep' : ReachesEffAt onExit pc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct0 ∗ regsOwn rb ∗ emp)
      nextPc
      (codeAt pc (leBytes32 w) ∗ allocModeCtx m ∗ allocTrace m ct1 ∗ regsOwn rb' ∗ emp) :=
    hstep.conseq (by sep_perm) (by sep_perm)
  exact (lift_word_step_to_ctx (P := emp) (Q := emp) (F := F) hmode hstep'
    (hcont.conseq (by sep_perm) Entails.rfl)).conseq (by sep_perm) Entails.rfl

/-- CPS step 1 non-relocated pure/branch instruction inside `CodeAtomLoaded atom pl`. -/
public theorem cps_atom_pure {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hnodit : isMsrDitInstr inst = false := by decide)
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off)]) ∗ regsOwn rb' ∗ F)
      pcEnd (ctx ∗ R))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_codeAtomLoaded hcode fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have halign_pc := atomOffset_align4 hb.2.2.1 hoff_align halign_atom
  have hw_eq := codeAtomRealizesSlice_noReloc hreal hoff_align hoff_bound hnone
  have hword : codeAt (pl.atomAddr atom.id) slice ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 (word32OfBytesLE atom.bytes off)) := by
    rw [← hw_eq]; exact codeAt_word_of_slice_local (by omega) (by omega)
  have hstep := step_word_pure_m (m := m) (onExit := onExit) (ct0 := ct0)
    halign_pc hdec heval hpure hzero hnodit hcpu
  refine (lift_word_pure_to_ctx hmode hstep hcont).conseq ?_ Entails.rfl
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hword)) ?_
  sep_perm

/-- Decode `n` consecutive non-relocated DIT-safe pure instructions starting at byte offset `off`
    of `atom`. -/
@[expose] public def decodeAtomPureRun (atom : CodeAtom) (off : Nat) : Nat → Option (List Instr)
  | 0 => some []
  | k + 1 =>
    if off % 4 == 0 && decide (off + 4 ≤ atom.bytes.length) &&
        (relocSiteAt atom.relocs off).isNone then
      match Arm64.decode (word32OfBytesLE atom.bytes off) with
      | some inst =>
        if isCtPureNoEff inst && isZeroMemNoSvc inst && !isMsrDitInstr inst &&
            instrSupportedBy .baseline inst then
          match decodeAtomPureRun atom (off + 4) k with
          | some rest => some (inst :: rest)
          | none => none
        else none
      | none => none
    else none

/-- Sequentially fold `evalPureInstr?` over a straight-line list of pure instructions. -/
@[expose] public def evalPureInstrs (pc : BitVec 64) : List Instr → MachineRegs → Option MachineRegs
  | [], rb => some rb
  | inst :: rest, rb =>
    match evalPureInstr? pc inst rb with
    | some (nextPc, rb') =>
      if nextPc == pc + 4#64 then evalPureInstrs (pc + 4#64) rest rb'
      else none
    | none => none

/-- PC-only trace for `n` consecutive instructions starting at byte offset `off` from `base`. -/
@[expose] public def pcRangeEffects (base : BitVec 64) (off : Nat) : Nat → List Effect
  | 0 => []
  | k + 1 => .pc (base + BitVec.ofNat 64 off) :: pcRangeEffects base (off + 4) k

private theorem pc_add_off_add4 (base : BitVec 64) (off : Nat) :
    (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]

/-- CPS step `n` consecutive non-relocated pure instructions inside `CodeAtomLoaded atom pl`
    in a single call. -/
public theorem cps_atom_pureSeq {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off n : Nat}
    {pcEnd : BitVec 64} {insts : List Instr} {rb rb' : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeAtomPureRun atom off n = some insts)
    (heval : evalPureInstrs (pl.atomAddr atom.id + BitVec.ofNat 64 off) insts rb = some rb')
    (hcont : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4 * n))
      (ctx ∗ allocTrace m (ct0 ++ pcRangeEffects (pl.atomAddr atom.id) off n) ∗ regsOwn rb' ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  induction n generalizing off insts rb ct0 with
  | zero =>
    simp only [decodeAtomPureRun, Option.some.injEq] at hdec
    subst hdec
    simp only [evalPureInstrs, Option.some.injEq] at heval
    subst heval
    simpa [pcRangeEffects] using hcont
  | succ k ih =>
    unfold decodeAtomPureRun at hdec
    split at hdec
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
      obtain ⟨⟨hal, hbnd⟩, hnone⟩ := hcond
      cases hdec0 : Arm64.decode (word32OfBytesLE atom.bytes off) with
      | none => simp [hdec0] at hdec
      | some inst =>
        rw [hdec0] at hdec
        dsimp only at hdec
        split at hdec
        · rename_i hflags
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflags
          obtain ⟨⟨⟨hpure, hzero⟩, hnodit⟩, hcpu⟩ := hflags
          cases hrest : decodeAtomPureRun atom (off + 4) k with
          | none => simp [hrest] at hdec
          | some rest =>
            rw [hrest] at hdec
            injection hdec with hinsts
            subst hinsts
            dsimp only [evalPureInstrs] at heval
            cases hev0 : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb with
            | none => rw [hev0] at heval; cases heval
            | some pair =>
              rcases pair with ⟨nextPc, rb1⟩
              rw [hev0] at heval
              dsimp only at heval
              split at heval
              · rename_i hnext
                simp only [beq_iff_eq] at hnext
                subst hnext
                rw [pc_add_off_add4] at heval hev0
                refine cps_atom_pure hcode hmode hal hbnd hnone halign_atom hdec0 hev0
                  hpure hzero hnodit (hcpu := hcpu) ?_
                have hcont' : ReachesEffAt onExit
                    (pl.atomAddr atom.id + BitVec.ofNat 64 ((off + 4) + 4 * k))
                    (ctx ∗ allocTrace m
                      ((ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off)]) ++
                        pcRangeEffects (pl.atomAddr atom.id) (off + 4) k) ∗
                      regsOwn rb' ∗ F)
                    pcEnd (ctx ∗ R) := by
                  have hoffEq : (off + 4) + 4 * k = off + 4 * (k + 1) := by omega
                  have htrEq :
                      (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off)]) ++
                        pcRangeEffects (pl.atomAddr atom.id) (off + 4) k =
                      ct0 ++ pcRangeEffects (pl.atomAddr atom.id) off (k + 1) := by
                    simp [pcRangeEffects, List.append_assoc]
                  rw [hoffEq, htrEq]
                  exact hcont
                exact ih hrest heval hcont'
              · cases heval
        · cases hdec
    · cases hdec

private theorem readReg64_writeReg64_gpr_self_local (rb : MachineRegs) {idx : BitVec 5}
    (hne : idx ≠ 31#5) (v : BitVec 64) :
    (rb.writeReg64 (.gpr idx) v).readReg64 (.gpr idx) = v := by
  have hcases : idx = 0#5 ∨ idx = 1#5 ∨ idx = 2#5 ∨ idx = 3#5 ∨ idx = 4#5 ∨ idx = 5#5 ∨
      idx = 6#5 ∨ idx = 7#5 ∨ idx = 8#5 ∨ idx = 9#5 ∨ idx = 10#5 ∨ idx = 11#5 ∨ idx = 12#5 ∨
      idx = 13#5 ∨ idx = 14#5 ∨ idx = 15#5 ∨ idx = 16#5 ∨ idx = 17#5 ∨ idx = 18#5 ∨ idx = 19#5 ∨
      idx = 20#5 ∨ idx = 21#5 ∨ idx = 22#5 ∨ idx = 23#5 ∨ idx = 24#5 ∨ idx = 25#5 ∨ idx = 26#5 ∨
      idx = 27#5 ∨ idx = 28#5 ∨ idx = 29#5 ∨ idx = 30#5 := by
    revert idx hne; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem writeReg64_gpr_idem_local (rb : MachineRegs) (idx : BitVec 5) (v1 v2 : BitVec 64) :
    (rb.writeReg64 (.gpr idx) v1).writeReg64 (.gpr idx) v2 = rb.writeReg64 (.gpr idx) v2 := by
  have hcases : idx = 0#5 ∨ idx = 1#5 ∨ idx = 2#5 ∨ idx = 3#5 ∨ idx = 4#5 ∨ idx = 5#5 ∨
      idx = 6#5 ∨ idx = 7#5 ∨ idx = 8#5 ∨ idx = 9#5 ∨ idx = 10#5 ∨ idx = 11#5 ∨ idx = 12#5 ∨
      idx = 13#5 ∨ idx = 14#5 ∨ idx = 15#5 ∨ idx = 16#5 ∨ idx = 17#5 ∨ idx = 18#5 ∨ idx = 19#5 ∨
      idx = 20#5 ∨ idx = 21#5 ∨ idx = 22#5 ∨ idx = 23#5 ∨ idx = 24#5 ∨ idx = 25#5 ∨ idx = 26#5 ∨
      idx = 27#5 ∨ idx = 28#5 ∨ idx = 29#5 ∨ idx = 30#5 ∨ idx = 31#5 := by
    revert idx; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bv32_extract0_5_eq_setWidth (w : BitVec 32) :
    w.extractLsb' 0 5 = (w &&& 0x1f#32).setWidth 5 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and, Nat.zero_add]
  have h5 : (0x1f#32 : BitVec 32).getLsbD i = true := by
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [h5, Bool.and_true]

private theorem bv32_extract5_5_eq_setWidth (w : BitVec 32) :
    w.extractLsb' 5 5 = ((w >>> 5) &&& 0x1f#32).setWidth 5 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have h5 : (0x1f#32 : BitVec 32).getLsbD i = true := by
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [h5, Bool.and_true, Nat.add_comm]

private theorem bv32_low5_ne31_setWidth {w : BitVec 32} (h : w &&& 0x1f#32 ≠ 0x1f#32) :
    (w &&& 0x1f#32).setWidth 5 ≠ 31#5 := by
  intro heq; apply h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hlt : i < 5
  · have hgi := congrArg (fun b : BitVec 5 => b.getLsbD i) heq
    simp only [BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and] at hgi
    have h1 : (31#5 : BitVec 5).getLsbD i = (0x1f#32 : BitVec 32).getLsbD i := by
      match i, hlt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    rw [hgi, h1]
  · simp only [BitVec.getLsbD_and]
    have h0 : (0x1f#32 : BitVec 32).getLsbD i = false :=
      (by decide : ∀ j : Fin 32, ¬ j.val < 5 → (0x1f#32 : BitVec 32).getLsbD j.val = false) ⟨i, hi⟩ hlt
    rw [h0, Bool.and_false]

private theorem adrTemplate_hdr_local (rd : BitVec 32) :
    adrTemplate rd &&& 0x9f000000#32 = 0x10000000#32 := by
  unfold adrTemplate
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases hlt : i < 5
  · have hmask : (0x9f000000#32 : BitVec 32).getLsbD i = false := by
      match i, hlt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    have hrhs : (0x10000000#32 : BitVec 32).getLsbD i = false := by
      match i, hlt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    rw [hmask, hrhs, Bool.and_false]
  · have h1f : (0x1f#32 : BitVec 32).getLsbD i = false :=
      (by decide : ∀ j : Fin 32, ¬ j.val < 5 → (0x1f#32 : BitVec 32).getLsbD j.val = false) ⟨i, hi⟩ hlt
    rw [h1f, Bool.and_false, Bool.or_false]
    exact (by decide : ∀ j : Fin 32,
      ((0x10000000#32 : BitVec 32).getLsbD j.val && (0x9f000000#32 : BitVec 32).getLsbD j.val) =
      (0x10000000#32 : BitVec 32).getLsbD j.val) ⟨i, hi⟩

private theorem adrTemplate_rd_local (rd : BitVec 32) :
    (adrTemplate rd).extractLsb' 0 5 = rd.setWidth 5 := by
  unfold adrTemplate
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, hi, decide_true, Bool.true_and, Nat.zero_add]
  have hbase : (0x10000000#32 : BitVec 32).getLsbD i = false := by
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  have h1f : (0x1f#32 : BitVec 32).getLsbD i = true := by
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [hbase, h1f, Bool.false_or, Bool.and_true]

/-- CPS step a 2-word `ADRP Xd, sym+A; ADD Xd, Xd, :lo12:(sym+A)` pair inside `CodeAtomLoaded`,
    handling BOTH unrelaxed `ADRP + ADD` and `ld.lld`-relaxed `NOP + ADR` transparently with the
    exact same CT trace `[.pc (base + off), .pc (base + off + 4)]`. -/
public theorem cps_atom_adrpAdd {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rdBits : BitVec 32} {r1 : RelocSite} {pcEnd : BitVec 64}
    {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hpair : relaxableAdrpAddAt atom off = some (rdBits, r1))
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8))
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off),
          .pc (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))]) ∗
        regsOwn (rb.writeReg64 (Reg.fromZRBits (rdBits.setWidth 5))
          (pl.resolveTarget r1.target r1.addend)) ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_codeAtomLoaded hcode fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hextr := codeAtomRealizesSlice_adrpAdd hreal hpair
  dsimp only at hextr
  rcases hextr with ⟨hoff_align, hoff_bound8, hcases⟩
  have hprops :
      ((word32OfBytesLE atom.bytes off) &&& 0x9f000000#32 = 0x90000000#32) ∧
      ((word32OfBytesLE atom.bytes (off + 4)) &&& 0xffc00000#32 = 0x91000000#32) ∧
      ((word32OfBytesLE atom.bytes off).extractLsb' 0 5 = rdBits.setWidth 5) ∧
      ((word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5 = rdBits.setWidth 5) ∧
      ((word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5 = rdBits.setWidth 5) ∧
      rdBits.setWidth 5 ≠ 31#5 := by
    unfold relaxableAdrpAddAt at hpair
    cases hr1 : relocSiteAt atom.relocs off with
    | none => rw [hr1] at hpair; simp at hpair
    | some r1' =>
      rw [hr1] at hpair; dsimp only at hpair
      cases hk : (r1'.kind != .adrpHi21) with
      | true => rw [hk] at hpair; simp at hpair
      | false =>
        rw [hk] at hpair; simp only [Bool.false_eq_true, ↓reduceIte] at hpair
        cases hr2 : relocSiteAt atom.relocs (off + 4) with
        | none => rw [hr2] at hpair; simp at hpair
        | some r2 =>
          rw [hr2] at hpair; dsimp only at hpair
          split at hpair
          · rename_i hc
            injection hpair with hpairEq
            have hrdEq : ((word32OfBytesLE atom.bytes off) &&& 0x1f#32) = rdBits :=
              congrArg Prod.fst hpairEq
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
              isAdrpWord, isAddImm64Word] at hc
            rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hw0⟩, _⟩, hw1⟩, hrd1⟩, hrn1⟩, hne31⟩
            have hset0 : (word32OfBytesLE atom.bytes off).extractLsb' 0 5 = rdBits.setWidth 5 := by
              rw [← hrdEq]; exact bv32_extract0_5_eq_setWidth _
            have hset1 : (word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5 = rdBits.setWidth 5 := by
              rw [← hrdEq, hrd1]; exact bv32_extract0_5_eq_setWidth _
            have hsetn : (word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5 = rdBits.setWidth 5 := by
              rw [← hrdEq, hrn1]; exact bv32_extract5_5_eq_setWidth _
            have hne5 : rdBits.setWidth 5 ≠ 31#5 := by
              rw [← hrdEq]; exact bv32_low5_ne31_setWidth hne31
            exact ⟨hw0, hw1, hset0, hset1, hsetn, hne5⟩
          · simp at hpair
  rcases hprops with ⟨hw0_hdr, hw1_hdr, hw0_rd, hw1_rd, hw1_rn, hrd_ne31⟩
  let base := pl.atomAddr atom.id
  let pc := base + BitVec.ofNat 64 off
  let pc4 := base + BitVec.ofNat 64 (off + 4)
  let t := pl.resolveTarget r1.target r1.addend
  let idx := rdBits.setWidth 5
  have halign0 : pc.toNat % 4 = 0 := atomOffset_align4 hb.2.2.1 hoff_align halign_atom
  have halign4 : pc4.toNat % 4 = 0 := atomOffset_align4 hb.2.2.1 (by omega) halign_atom
  have hpc4 : pc + 4#64 = pc4 := pc_add_off_add4 base off
  have hpc8 : pc4 + 4#64 = base + BitVec.ofNat 64 (off + 8) := by
    rw [pc_add_off_add4 base (off + 4)]
  have hword0 : codeAt base slice ⊢ codeAt pc (leBytes32 (word32OfBytesLE slice off)) :=
    codeAt_word_of_slice_local (by omega) (by omega)
  have hword1 : codeAt base slice ⊢ codeAt pc4 (leBytes32 (word32OfBytesLE slice (off + 4))) :=
    codeAt_word_of_slice_local (by omega) (by omega)
  have hzr_gpr : Reg.fromZRBits idx = .gpr idx := by
    simp only [Reg.fromZRBits, idx, beq_iff_eq, hrd_ne31, ↓reduceIte]
  have hsp_gpr : Reg.fromSPBits idx = .gpr idx := by
    simp only [Reg.fromSPBits, idx, beq_iff_eq, hrd_ne31, ↓reduceIte]
  have htrEq : (ct0 ++ [.pc pc]) ++ [.pc pc4] = ct0 ++ [.pc pc, .pc pc4] := by
    simp [List.append_assoc]
  have runTwo : ∀ (w0 w1 : BitVec 32) (inst0 inst1 : Instr) (rb1 rb2 : MachineRegs),
      word32OfBytesLE slice off = w0 →
      word32OfBytesLE slice (off + 4) = w1 →
      Arm64.decode w0 = some inst0 →
      evalPureInstr? pc inst0 rb = some (pc4, rb1) →
      isCtPureNoEff inst0 = true → isZeroMemNoSvc inst0 = true → isMsrDitInstr inst0 = false →
      instrSupportedBy .baseline inst0 = true →
      Arm64.decode w1 = some inst1 →
      evalPureInstr? pc4 inst1 rb1 = some (base + BitVec.ofNat 64 (off + 8), rb2) →
      isCtPureNoEff inst1 = true → isZeroMemNoSvc inst1 = true → isMsrDitInstr inst1 = false →
      instrSupportedBy .baseline inst1 = true →
      rb2 = rb.writeReg64 (Reg.fromZRBits idx) t →
      ReachesEffAt onExit pc ((codeAt base slice ∗ ctx) ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F)
        pcEnd (ctx ∗ R) := by
    intro w0 w1 inst0 inst1 rb1 rb2 hw0 hw1 hd0 he0 hp0 hz0 hnd0 hcpu0 hd1 he1 hp1 hz1 hnd1 hcpu1 hrb2
    subst hrb2
    have hs0 := step_word_pure_m (m := m) (onExit := onExit) (ct0 := ct0)
      halign0 hd0 he0 hp0 hz0 hnd0 hcpu0
    have hs1 := step_word_pure_m (m := m) (onExit := onExit) (ct0 := ct0 ++ [.pc pc])
      halign4 hd1 he1 hp1 hz1 hnd1 hcpu1
    rw [htrEq] at hs1
    have hdupCtx : ctx ⊢ ctx ∗ allocModeCtx m :=
      Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hmode)
    have hdupSl : codeAt base slice ⊢ codeAt base slice ∗ codeAt base slice :=
      Entails.of_eq (pers_dup _)
    have hw0' : codeAt base slice ⊢ codeAt pc (leBytes32 w0) := hw0 ▸ hword0
    have hw1' : codeAt base slice ⊢ codeAt pc4 (leBytes32 w1) := hw1 ▸ hword1
    have hstep0 : ReachesEffAt onExit pc
        ((codeAt base slice ∗ ctx) ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F)
        pc4
        ((codeAt base slice ∗ ctx) ∗ allocTrace m (ct0 ++ [.pc pc]) ∗ regsOwn rb1 ∗ F) := by
      refine (hs0.frame (codeAt base slice ∗ ctx ∗ F)).conseq ?_ ?_
      · refine Entails.trans (sepConj_mono_left _ (sepConj_mono hdupSl hdupCtx)) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ hw0'))) ?_
        sep_perm
      · refine Entails.trans (by sep_perm :
            ((codeAt pc (leBytes32 w0) ∗ allocModeCtx m ∗ allocTrace m (ct0 ++ [.pc pc]) ∗ regsOwn rb1) ∗
              (codeAt base slice ∗ ctx ∗ F)) ⊢
            ((codeAt pc (leBytes32 w0) ∗ allocModeCtx m) ∗
              ((codeAt base slice ∗ ctx) ∗ allocTrace m (ct0 ++ [.pc pc]) ∗ regsOwn rb1 ∗ F)))
          (sepConj_elim_right _ _)
    have hstep1 : ReachesEffAt onExit pc4
        ((codeAt base slice ∗ ctx) ∗ allocTrace m (ct0 ++ [.pc pc]) ∗ regsOwn rb1 ∗ F)
        (base + BitVec.ofNat 64 (off + 8))
        (ctx ∗ allocTrace m (ct0 ++ [.pc pc, .pc pc4]) ∗ regsOwn (rb.writeReg64 (Reg.fromZRBits idx) t) ∗ F) := by
      refine (hs1.frame (ctx ∗ F)).conseq ?_ ?_
      · refine Entails.trans (sepConj_mono_left _ (sepConj_mono hw1' hdupCtx)) ?_
        sep_perm
      · refine Entails.trans (by sep_perm :
            ((codeAt pc4 (leBytes32 w1) ∗ allocModeCtx m ∗ allocTrace m (ct0 ++ [.pc pc, .pc pc4]) ∗
                regsOwn (rb.writeReg64 (Reg.fromZRBits idx) t)) ∗ (ctx ∗ F)) ⊢
            ((codeAt pc4 (leBytes32 w1) ∗ allocModeCtx m) ∗
              (ctx ∗ allocTrace m (ct0 ++ [.pc pc, .pc pc4]) ∗
                regsOwn (rb.writeReg64 (Reg.fromZRBits idx) t) ∗ F)))
          (sepConj_elim_right _ _)
    exact hstep0.bind (hstep1.bind hcont)
  rcases hcases with ⟨hrange, hwElf0, hwElf1⟩ | ⟨hrange, hwElf0, hwElf1⟩
  · -- Case 1: unrelaxed `ADRP + ADD`
    have hd0 := decode_adrpWord (pc := pc) (target := t) hw0_hdr hrange
    have he0 : evalPureInstr? pc (.adr true (Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
        (Arm64.Obj.pageOf t - Arm64.Obj.pageOf pc)) rb =
        some (pc4, rb.writeReg64 (.gpr idx) (Arm64.Obj.pageOf t)) := by
      rw [evalPureInstr?_adrp, hw0_rd, hzr_gpr, hpc4]
    let rb1 := rb.writeReg64 (.gpr idx) (Arm64.Obj.pageOf t)
    have hd1 := decode_addLo12Word (target := t) hw1_hdr
    have he1 : evalPureInstr? pc4 (.addSubImm .W64 .ADD
        (Reg.fromSPBits ((word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5))
        (Reg.fromSPBits ((word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5))
        (t.extractLsb' 0 12) false) rb1 =
        some (base + BitVec.ofNat 64 (off + 8), rb.writeReg64 (Reg.fromZRBits idx) t) := by
      rw [evalPureInstr?_addLo12, hw1_rd, hw1_rn, hsp_gpr, hpc8]
      have hread1 : rb1.readReg64 (.gpr idx) = Arm64.Obj.pageOf t :=
        readReg64_writeReg64_gpr_self_local rb hrd_ne31 (Arm64.Obj.pageOf t)
      have hsum : Arm64.Obj.pageOf t + (t &&& 0xfff#64) = t := AtomSep.Pure.pageOf_add_lo12Of t
      have hidem : rb1.writeReg64 (.gpr idx) t = rb.writeReg64 (Reg.fromZRBits idx) t := by
        dsimp only [rb1]; rw [hzr_gpr]
        exact writeReg64_gpr_idem_local rb idx (Arm64.Obj.pageOf t) t
      rw [hread1, hsum, hidem]
    exact runTwo _ _ _ _ rb1 _ hwElf0 hwElf1 hd0 he0 rfl rfl rfl rfl hd1 he1 rfl rfl rfl rfl rfl
  · -- Case 2: `ld.lld`-relaxed `NOP + ADR`
    rw [show pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 = pc4 from hpc4] at hrange hwElf1
    have he0 : evalPureInstr? pc .nop rb = some (pc4, rb) := by
      rw [← hpc4]; exact evalPureInstr?_nop pc rb
    have hdr_adr : adrTemplate rdBits &&& 0x9f000000#32 = 0x10000000#32 :=
      adrTemplate_hdr_local rdBits
    have hidx_adr : (adrTemplate rdBits).extractLsb' 0 5 = idx :=
      adrTemplate_rd_local rdBits
    have hd1 : Arm64.decode (Arm64.Obj.adrWord (adrTemplate rdBits) pc4 t) =
        some (.adr false (Reg.fromZRBits idx) (t - pc4)) := by
      have h := decode_adrWord (pc := pc4) (target := t) hdr_adr hrange
      rwa [hidx_adr] at h
    have he1 : evalPureInstr? pc4 (.adr false (Reg.fromZRBits idx) (t - pc4)) rb =
        some (base + BitVec.ofNat 64 (off + 8), rb.writeReg64 (Reg.fromZRBits idx) t) := by
      rcases decode_adrWord_eval (pc := pc4) (target := t) rb hdr_adr hrange with ⟨i1, hdi1, hei1⟩
      rw [hd1] at hdi1; injection hdi1 with hEq; subst hEq
      rw [hidx_adr, hpc8] at hei1
      exact hei1
    exact runTwo _ _ _ _ rb _ hwElf0 hwElf1 decode_nopWord he0 rfl rfl rfl rfl hd1 he1 rfl rfl rfl rfl rfl

/-- CPS step a standalone `.adrpHi21` instruction inside `CodeAtomLoaded atom pl`. -/
public theorem cps_atom_single_adrp {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .adrpHi21 := by decide)
    (hnot_pair : isStandaloneRelocOffset atom off = true := by decide)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0x9f000000#32 = 0x90000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off)]) ∗
        regsOwn (rb.writeReg64
          (Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
          (Arm64.Obj.pageOf (pl.resolveTarget r.target r.addend))) ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_atom_singleReloc hcode hrel hnot_pair halign_atom fun wElf hprop halign => ?_
  rw [← singleRelocRealizesWord_iff] at hprop
  unfold singleRelocRealizesWord at hprop
  rw [hkind] at hprop
  simp only [Bool.and_eq_true, adrpInRangeBV_iff, beq_iff_eq] at hprop
  rcases hprop with ⟨hrange, hwElf⟩
  subst hwElf
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let t := pl.resolveTarget r.target r.addend
  have hd := decode_adrpWord (pc := pc) (target := t) hw0 hrange
  have hei : evalPureInstr? pc (.adr true (Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
      (Arm64.Obj.pageOf t - Arm64.Obj.pageOf pc)) rb =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
        rb.writeReg64 (Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
          (Arm64.Obj.pageOf t)) := by
    rw [evalPureInstr?_adrp, pc_add_off_add4]
  have hs := step_word_pure_m (m := m) (onExit := onExit) (ct0 := ct0) halign hd hei rfl rfl rfl
  exact lift_word_pure_to_ctx hmode hs hcont

/-- CPS step a standalone `.addLo12` instruction inside `CodeAtomLoaded atom pl`. -/
public theorem cps_atom_single_addLo12 {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .addLo12 := by decide)
    (hnot_pair : isStandaloneRelocOffset atom off = true := by decide)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xffc00000#32 = 0x91000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off)]) ∗
        regsOwn (rb.writeReg64
          (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
          (rb.readReg64 (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 5 5)) +
            Arm64.Obj.lo12Of (pl.resolveTarget r.target r.addend))) ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_atom_singleReloc hcode hrel hnot_pair halign_atom fun wElf hprop halign => ?_
  rw [← singleRelocRealizesWord_iff] at hprop
  unfold singleRelocRealizesWord at hprop
  rw [hkind] at hprop
  simp only [beq_iff_eq] at hprop
  subst hprop
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let t := pl.resolveTarget r.target r.addend
  have hd := decode_addLo12Word (target := t) hw0
  have hei : evalPureInstr? pc (.addSubImm .W64 .ADD
      (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
      (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 5 5))
      (t.extractLsb' 0 12) false) rb =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
        rb.writeReg64 (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
          (rb.readReg64 (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 5 5)) +
            Arm64.Obj.lo12Of t)) := by
    rw [evalPureInstr?_addLo12, pc_add_off_add4]; rfl
  have hs := step_word_pure_m (m := m) (onExit := onExit) (ct0 := ct0) halign hd hei rfl rfl rfl
  exact lift_word_pure_to_ctx hmode hs hcont

/-- CPS step a standalone `.ldst64Lo12` 64-bit load instruction inside `CodeAtomLoaded atom pl`. -/
public theorem cps_atom_ldst64Lo12_read {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .ldst64Lo12 := by decide)
    (hnot_pair : isStandaloneRelocOffset atom off = true := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? 3 (word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (ea, 8))
    (hlen : bs.length = 8)
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb'))
    (heff : evalMemReadEff? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide)
    (hcont : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ ptsTo ea dq bs ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsTo ea dq bs ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_atom_singleReloc hcode hrel hnot_pair halign_atom fun wElf hprop halign => ?_
  rw [← singleRelocRealizesWord_iff] at hprop
  unfold singleRelocRealizesWord at hprop
  rw [hkind] at hprop
  simp only [Bool.and_eq_true, lo12AlignedBV_iff, beq_iff_eq] at hprop
  rcases hprop with ⟨hal12, hwElf⟩
  subst hwElf
  have hdec' := decode_lo12MemWord_of_decodeLo12MemWord? hdec (Or.inr hal12)
  have hs := step_word_read_m (m := m) (onExit := onExit) (dq := dq) (ct0 := ct0)
    halign hdec' hsp had hlen hfin heff hditCov
  exact (lift_word_step_to_ctx hmode hs hcont).conseq (by sep_perm) Entails.rfl

/-- CPS step a direct `.jump26` (`B target`) relocation inside `CodeAtomLoaded atom pl`
    (with zero veneer `pl.veneerAt atom.id off = none`). -/
public theorem cps_atom_jump26 {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {dest pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .jump26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false := by decide)
    (hven : pl.veneerAt atom.id off = none)
    (hdest : pl.targetBase r.target = dest)
    (hnot_pair : isStandaloneRelocOffset atom off = true := by decide)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : ReachesEffAt onExit dest
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off)]) ∗
        regsOwn rb ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_atom_singleReloc hcode hrel hnot_pair halign_atom fun wElf hprop halign => ?_
  rw [← singleRelocRealizesWord_iff] at hprop
  unfold singleRelocRealizesWord at hprop
  rw [hkind] at hprop
  simp only [hndef, Bool.false_eq_true, ↓reduceIte, hven, Option.getD_none, hadd,
    LinkPlacement.resolveTarget_zero, hdest, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hprop
  rcases hprop with ⟨hrange, hwElf⟩
  subst hwElf
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hd := decode_branchWord_b (pc := pc) (dest := dest) hw0 hrange
  rcases decode_branchWord_b_eval (pc := pc) (dest := dest) rb hw0 hrange with ⟨inst, hdi, hei⟩
  rw [hd] at hdi; injection hdi with hEq; subst hEq
  have hs := step_word_pure_m (m := m) (onExit := onExit) (ct0 := ct0) halign hd hei rfl rfl rfl
  exact lift_word_pure_to_ctx hmode hs hcont

/-- CPS step a direct `.call26` (`BL target`) relocation inside `CodeAtomLoaded atom pl`
    (with zero veneer `pl.veneerAt atom.id off = none`), setting `x30 := pc + 4`. -/
public theorem cps_atom_call26 {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {dest pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false := by decide)
    (hven : pl.veneerAt atom.id off = none)
    (hdest : pl.targetBase r.target = dest)
    (hnot_pair : isStandaloneRelocOffset atom off = true := by decide)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : ReachesEffAt onExit dest
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off)]) ∗
        regsOwn { rb with x30 := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) } ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_atom_singleReloc hcode hrel hnot_pair halign_atom fun wElf hprop halign => ?_
  rw [← singleRelocRealizesWord_iff] at hprop
  unfold singleRelocRealizesWord at hprop
  rw [hkind] at hprop
  simp only [hndef, Bool.false_eq_true, ↓reduceIte, hven, Option.getD_none, hadd,
    LinkPlacement.resolveTarget_zero, hdest, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hprop
  rcases hprop with ⟨hrange, hwElf⟩
  subst hwElf
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hd := decode_branchWord_bl (pc := pc) (dest := dest) hw0 hrange
  rcases decode_branchWord_bl_eval (pc := pc) (dest := dest) rb hw0 hrange with ⟨inst, hdi, hei⟩
  rw [hd] at hdi; injection hdi with hEq; subst hEq
  rw [pc_add_off_add4] at hei
  have hs := step_word_pure_m (m := m) (onExit := onExit) (ct0 := ct0) halign hd hei rfl rfl rfl
  exact lift_word_pure_to_ctx hmode hs hcont

/-- CPS step a non-relocated conditional branch (`B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`)
    inside `CodeAtomLoaded atom pl`. -/
public theorem cps_atom_condBr {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {taken : Bool} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (htaken : condBrTaken? inst rb = some taken)
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hnodit : isMsrDitInstr inst = false := by decide)
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off), .branch taken]) ∗
        regsOwn rb' ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_codeAtomLoaded hcode fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have halign_pc := atomOffset_align4 hb.2.2.1 hoff_align halign_atom
  have hw_eq := codeAtomRealizesSlice_noReloc hreal hoff_align hoff_bound hnone
  have hword : codeAt (pl.atomAddr atom.id) slice ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 (word32OfBytesLE atom.bytes off)) := by
    rw [← hw_eq]; exact codeAt_word_of_slice_local (by omega) (by omega)
  have hs := step_word_condBr_m (m := m) (onExit := onExit) (ct0 := ct0)
    halign_pc hdec heval htaken hzero hnodit
  refine (lift_word_pure_to_ctx hmode hs hcont).conseq ?_ Entails.rfl
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hword)) ?_
  sep_perm

/-- CPS step a non-relocated `RET` (`0xd65f03c0`) inside `CodeAtomLoaded atom pl`. -/
public theorem cps_atom_ret {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ret .x30) := by decide)
    (hcont : ReachesEffAt onExit rb.x30
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off)]) ∗
        regsOwn rb ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) :=
  cps_atom_pure hcode hmode hoff_align hoff_bound hnone halign_atom hdec
    (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr])
    (by decide) (by decide) (by decide) hcont

/-- CPS step a non-relocated DIT-covered load instruction inside `CodeAtomLoaded atom pl`. -/
public theorem cps_atom_read {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {width : Nat} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide)
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ ptsTo ea dq bs ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsTo ea dq bs ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_codeAtomLoaded hcode fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have halign_pc := atomOffset_align4 hb.2.2.1 hoff_align halign_atom
  have hw_eq := codeAtomRealizesSlice_noReloc hreal hoff_align hoff_bound hnone
  have hword : codeAt (pl.atomAddr atom.id) slice ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 (word32OfBytesLE atom.bytes off)) := by
    rw [← hw_eq]; exact codeAt_word_of_slice_local (by omega) (by omega)
  have hs := step_word_read_m (m := m) (onExit := onExit) (dq := dq) (ct0 := ct0)
    halign_pc hdec hsp had hlen hfin heff hditCov
  refine (lift_word_step_to_ctx hmode hs hcont).conseq ?_ Entails.rfl
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hword)) ?_
  sep_perm

/-- CPS step a non-relocated load reading a subslice of a persistent `RODataAtomLoaded` table
    (zero relocations in `roAtom`). -/
public theorem cps_atom_roRead {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {roAtom : ObjDataAtom} {pl : LinkPlacement} {off roOff : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {width : Nat} {subBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hro : ctx ⊢ RODataAtomLoaded roAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hroBytes : roAtom.relocs = [] := by decide)
    (hroLen : roAtom.bytes.length = roAtom.size := by decide)
    (hroBound : roOff + width ≤ roAtom.bytes.length)
    (hro64 : roAtom.bytes.length ≤ 2 ^ 64 := by decide)
    (hea : ea = pl.atomAddr roAtom.id + BitVec.ofNat 64 roOff)
    (hsub : (roAtom.bytes.drop roOff).take width = subBs)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (ea, width))
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb subBs = some (nextPc, rb'))
    (heff : evalMemReadEff? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide)
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) pcEnd (ctx ∗ R) := by
  -- Extract `ptsTo ea .discarded subBs` persistently from `RODataAtomLoaded roAtom pl`
  have _ := hro64
  have hroSub : RODataAtomLoaded roAtom pl ⊢ ptsTo ea .discarded subBs := by
    rw [hea, ← hsub]
    exact roDataAtomLoaded_extract_slice (by omega) hroBytes hroLen
  have hdupCtx : ctx ⊢ ctx ∗ ptsTo ea .discarded subBs :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (Entails.trans hro hroSub))
  have hsubLen : subBs.length = width := by
    rw [← hsub, List.length_take, List.length_drop]; omega
  refine ReachesEffAt.conseq
    (P := ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsTo ea .discarded subBs ∗ F)
    (Entails.trans (sepConj_mono_left _ hdupCtx) (by sep_perm)) ?_ Entails.rfl
  refine cps_atom_read hcode hmode hoff_align hoff_bound hnone halign_atom
    hdec hsp had hsubLen hfin heff hditCov ?_
  refine hcont.conseq ?_ Entails.rfl
  refine Entails.trans (by sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ ptsTo ea .discarded subBs ∗ F) ⊢
      (ptsTo ea .discarded subBs ∗
        (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
          regsOwn rb' ∗ F)))
    (sepConj_elim_right _ _)

/-- CPS step a non-relocated store onto `ptsTo ea .full oldBs` inside `CodeAtomLoaded atom pl`. -/
public theorem cps_atom_write {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs)
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ ptsTo ea .full newBs ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsTo ea .full oldBs ∗ F) pcEnd (ctx ∗ R) := by
  refine reachesEffAt_with_codeAtomLoaded hcode fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have halign_pc := atomOffset_align4 hb.2.2.1 hoff_align halign_atom
  have hw_eq := codeAtomRealizesSlice_noReloc hreal hoff_align hoff_bound hnone
  have hword : codeAt (pl.atomAddr atom.id) slice ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 (word32OfBytesLE atom.bytes off)) := by
    rw [← hw_eq]; exact codeAt_word_of_slice_local (by omega) (by omega)
  have hs := step_word_write_m (m := m) (onExit := onExit) (ct0 := ct0)
    halign_pc hdec hsp heval hlen heff
  refine (lift_word_step_to_ctx hmode hs hcont).conseq ?_ Entails.rfl
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hword)) ?_
  sep_perm

/-- CPS step a non-relocated store overwriting `ptsToAny ea n`. -/
public theorem cps_atom_writeAny {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off n : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (ea, newBs, nextPc, rb'))
    (hlen : n = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs)
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ ptsTo ea .full newBs ∗ F)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsToAny ea n ∗ F) pcEnd (ctx ∗ R) := by
  unfold ptsToAny
  refine ReachesEffAt.conseq
    (P := ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsTo ea .full oldBs ∗ F))
    (by
      refine Entails.trans (by sep_perm :
          (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗
            (∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗ ptsTo ea .full oldBs) ∗ F) ⊢
          ((∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗ ptsTo ea .full oldBs) ∗
            (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F))) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun oldBs => by sep_perm) ?_ Entails.rfl
  refine ReachesEffAt.exists_left fun oldBs => ReachesEffAt.pure_left fun hOldLen => ?_
  exact cps_atom_write hcode hmode hoff_align hoff_bound hnone halign_atom
    hdec hsp heval (hOldLen.trans hlen) heff hcont

/-- Close a CPS `ReachesEffAt` chain at the target PC by rewriting the accumulated trace. -/
public theorem cps_finish_trace {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F Q : SepProp} {pc : BitVec 64} {ct1 ct2 : List Effect}
    (htr : ct1 = ct2)
    (hpost : (ctx ∗ allocTrace m ct2 ∗ F) ⊢ Q) :
    ReachesEffAt onExit pc (ctx ∗ allocTrace m ct1 ∗ F) pc Q := by
  rw [htr]
  exact (ReachesEffAt.refl (onExit := onExit) (pc := pc) (P := ctx ∗ allocTrace m ct2 ∗ F)).conseq
    Entails.rfl hpost

/-! ## 4. BitVec, PSTATE, & Memory Decode/Encode Helpers -/

public theorem checkSP_aligned_sp (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) :
    ((sp &&& 15#64) == 0#64) = true := by
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h15 : (15#64 : BitVec 64).toNat = 15 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod _ 4]
  simpa using hsp

public theorem mod16_sub_aligned {sp : BitVec 64} {k : Nat}
    (hsp : sp.toNat % 16 = 0) (hk : k % 16 = 0) :
    (sp - BitVec.ofNat 64 k).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h16 : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h16]
  have hm : (k % 2 ^ 64) % 16 = 0 := by rw [Nat.mod_mod_of_dvd _ h16]; exact hk
  have hle : k % 2 ^ 64 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  omega

public theorem decodeMem_u64 (v : BitVec 64) :
    Arm64.word64OfBytesLE (leBytes64 v) 0 = v := by
  simp

public theorem decodeMem_u32 (v : BitVec 32) :
    Arm64.word32OfBytesLE (leBytes32 v) 0 = v := by
  simp

public theorem decodeMem_u16 (v : BitVec 16) :
    Arm64.word16OfBytesLE (leBytes16 v) 0 = v := by
  simp

public theorem decodeMem_u8 (v : BitVec 8) :
    ([v] : List (BitVec 8)).getD 0 0#8 = v := rfl

/-! ## 5. CT Trace Soundness & Atom PC-Bound Certificates -/

/-- True when an `Effect` is neither a syscall observation, an external syscall event, nor `.varTime`. -/
@[expose] public def isNotSvcEffect : Effect → Bool
  | .svcObs _ _ => false
  | .syscall _ => false
  | .varTime => false
  | _ => true

/-- Every effect in `tr` satisfies `isNotSvcEffect e = true` (zero syscalls, zero `.varTime`). -/
@[expose] public def noSvcEffects (tr : List Effect) : Prop :=
  ∀ e ∈ tr, isNotSvcEffect e = true

public theorem noSvcEffects_nil : noSvcEffects [] := fun _ h => nomatch h

public theorem noSvcEffects_cons {e : Effect} {rest : List Effect}
    (he : isNotSvcEffect e = true) (hr : noSvcEffects rest) : noSvcEffects (e :: rest) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | htl
  · exact he
  · exact hr x htl

public theorem noSvcEffects_append {t1 t2 : List Effect}
    (h1 : noSvcEffects t1) (h2 : noSvcEffects t2) : noSvcEffects (t1 ++ t2) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

public theorem noSvcEffects_pcRange (base : BitVec 64) (off n : Nat) :
    noSvcEffects (pcRangeEffects base off n) := by
  induction n generalizing off with
  | zero => exact noSvcEffects_nil
  | succ k ih => exact noSvcEffects_cons rfl (ih (off + 4))

public theorem ctTrace?_pcRange (base : BitVec 64) (off n : Nat) :
    ctTrace? (pcRangeEffects base off n) = some (pcRangeEffects base off n) := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [pcRangeEffects, ctTrace?, List.mapM_cons, ctEffect?, Option.bind_eq_bind,
      Option.bind_some, Pure.pure] at ih ⊢
    rw [ih]; rfl

public theorem ctTrace?_append_eq {t1 t2 : List Effect}
    (h1 : ctTrace? t1 = some t1) (h2 : ctTrace? t2 = some t2) :
    ctTrace? (t1 ++ t2) = some (t1 ++ t2) := by
  induction t1 with
  | nil => simpa using h2
  | cons e rest ih =>
    simp only [ctTrace?, List.mapM_cons, Option.bind_eq_bind] at h1 ⊢
    cases hce : ctEffect? e with
    | none => simp [hce] at h1
    | some e' =>
      rw [hce] at h1
      simp only [Option.bind_some] at h1
      cases hrest : rest.mapM ctEffect? with
      | none => simp [hrest] at h1
      | some rest' =>
        rw [hrest] at h1
        have h1' : e' = e ∧ rest' = rest := by simpa [Pure.pure] using h1
        rcases h1' with ⟨rfl, rfl⟩
        have hih := ih (by simpa [ctTrace?] using hrest)
        simp only [ctTrace?] at hih
        simp [List.cons_append, List.mapM_cons, hce, hih, Pure.pure]

/-- `pc` lies inside `atom` at a 4-byte-aligned in-bounds offset under placement `pl`. -/
@[expose] public def PcInAtom (pl : LinkPlacement) (atom : CodeAtom) (pc : BitVec 64) : Prop :=
  ∃ off : Nat, off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length ∧
    pc = pl.atomAddr atom.id + BitVec.ofNat 64 off

public theorem pcInAtom_of_pcRange {pl : LinkPlacement} {atom : CodeAtom}
    {off n : Nat} {pc : BitVec 64}
    (hal : off % 4 = 0) (hbnd : off + 4 * n ≤ atom.bytes.length)
    (hmem : Effect.pc pc ∈ pcRangeEffects (pl.atomAddr atom.id) off n) :
    PcInAtom pl atom pc := by
  induction n generalizing off with
  | zero => simp [pcRangeEffects] at hmem
  | succ k ih =>
    simp only [pcRangeEffects, List.mem_cons] at hmem
    rcases hmem with hhd | htl
    · injection hhd with hp
      exact ⟨off, hal, by omega, hp⟩
    · exact ih (by omega) (by omega) htl

/-- Every `Effect.pc p ∈ tr` belongs to one of the listed atoms at a 4-byte-aligned in-bounds offset. -/
@[expose] public def TracePcsInAtoms (pl : LinkPlacement) (atoms : List CodeAtom)
    (tr : List Effect) : Prop :=
  ∀ pc, Effect.pc pc ∈ tr → ∃ atom ∈ atoms, PcInAtom pl atom pc

public theorem tracePcsInAtoms_nil (pl : LinkPlacement) (atoms : List CodeAtom) :
    TracePcsInAtoms pl atoms [] := fun _ h => nomatch h

public theorem tracePcsInAtoms_append {pl : LinkPlacement} {atoms : List CodeAtom}
    {t1 t2 : List Effect}
    (h1 : TracePcsInAtoms pl atoms t1) (h2 : TracePcsInAtoms pl atoms t2) :
    TracePcsInAtoms pl atoms (t1 ++ t2) := by
  intro pc hmem
  rcases List.mem_append.mp hmem with h | h
  · exact h1 pc h
  · exact h2 pc h

public theorem tracePcsInAtoms_pcRange {pl : LinkPlacement} {atoms : List CodeAtom}
    {atom : CodeAtom} {off n : Nat}
    (ha : atom ∈ atoms) (hal : off % 4 = 0) (hbnd : off + 4 * n ≤ atom.bytes.length) :
    TracePcsInAtoms pl atoms (pcRangeEffects (pl.atomAddr atom.id) off n) :=
  fun _ hmem => ⟨atom, ha, pcInAtom_of_pcRange hal hbnd hmem⟩

/-- Every `Effect.pc p ∈ tr` is 4-byte aligned whenever every atom in `atoms` is 4-byte aligned. -/
public theorem tracePcs_aligned_of_inAtoms {pl : LinkPlacement} {atoms : List CodeAtom}
    {tr : List Effect}
    (halign : ∀ a ∈ atoms, (pl.atomAddr a.id).toNat % 4 = 0)
    (hin : TracePcsInAtoms pl atoms tr) :
    ∀ pc, Effect.pc pc ∈ tr → pc.toNat % 4 = 0 := by
  intro pc hmem
  rcases hin pc hmem with ⟨a, ha, off, hoff, _, rfl⟩
  exact pc_add_off_align (halign a ha) hoff

end VerifiedLibraries.Mallocng.Proofs.Ct
