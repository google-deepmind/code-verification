/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.VDec.Lift.FnSound
import ProofLib.Arm64.VDec.Lift.FnTermSound
import ProofLib.Arm64.VDec.Lift.FnAtomicSound
import ProofLib.Arm64.VDec.Lift.FnSimdMemSound
import ProofLib.Arm64.VDec.Lift.FnStackProbeSound
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Pure.Align

/-!
# Unwind-Aware Full-Function Lifter Soundness (`VDec.Lift.FnUnwindSound`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - Extends `VDec.Lift.FnSound` to dual-exit `AtomSep.ABI.V2.UnwindAbiCallOk` contracts
    (supporting `setjmp`/`longjmp`, C++ exception unwinding, and Rust panic unwinding) while
    reusing `checkFnDecompiled*`, `FnLift`, `FnCore`, `FnRun`, and non-call instruction/terminator
    soundness from `FnInstSound`/`FnTermSound` verbatim.
  - On non-tail call unwind (`call26`, `call26Sret`, `selfCall`, `blr`, `callNoRet`), remerges
    caller `allocasUninit ∗ framePrivateOwn` via `framePartition_remerge` and restores the caller's
    full `StackBelow rb0.sp (frameSize + maxCalleeStack)` via `stackBelow_free_uninit`.
  - On tail-call unwind (`jump26`, `jump26Sret`, `selfTailCall`, `tailBr`), the caller's frame has
    already been remerged and freed before the tail branch, so the callee's unwind postcondition
    lands directly in `StackBelow rb0.sp (frameSize + maxCalleeStack) ∗ onUnwind pc'`.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.IPM AtomSep.ObjLink AtomSep.ABI.V2 VDec.IR

/-! ## 1. Unwind-Aware Callee Bridges (`CalleeAbiEnvUnwindTailSpOn` & `CalleeAddrUnwindOk`) -/

/-- Live-site-gated, call-site-SP-aware unwind callee bridge:
    non-tail calls yield `UnwindAbiCallOk onExit callUnwind ...` and
    tail calls yield `UnwindAbiCallOk onExit tailUnwind ...`. -/
structure CalleeAbiEnvUnwindTailSpOn (onExit : ProcessOutcome → Prop)
    (callUnwind tailUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (maxCalleeStack tailMaxCalleeStack : Nat) (callSp tailSp : BitVec 64)
    (symSigs : List (TargetRef × Nat × Nat))
    (callees : CalleeEnv) (liveOff : Nat → Prop)
    (sretSyms : List SymId := []) (flavor : AbiFlavor := .sysv)
    (symSimdSigs : List (SymId × Nat × Nat) := []) : Prop where
  call26_ok : ∀ (off : Nat) (symId : SymId) (sigTarget target : TargetRef) (addend : Int)
      (argCount retCount : Nat) (irSpec : IRCallSpec),
      liveOff off →
      callees.hasCall symId irSpec →
      symSigs[symId]? = some (sigTarget, argCount, retCount) →
      effectiveCallTarget target addend = sigTarget →
      validCallAddend target addend = true →
      (∃ r, relocSiteAt atom.relocs off = some r ∧
        r.kind = .call26 ∧ r.addend = addend ∧ r.target = target) →
      argCount ≤ 8 → retCount ≤ 2 →
      pl.isUndefWeakTarget target = false ∧
      ∃ abiSpec : AbiSpec,
        abiSpec.FrameX30 ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧
        UnwindAbiCallOk onExit callUnwind (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor ∧
        (∀ rb argVals, rb.sp = callSp →
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount (symSimdSigOf symSimdSigs symId).1 argVals →
          irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, rb.sp = callSp →
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount (symSimdSigOf symSimdSigs symId).1 argVals →
          CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetValsAll rb' retCount (symSimdSigOf symSimdSigs symId).2))
  jump26_ok : ∀ (off : Nat) (symId : SymId) (sigTarget target : TargetRef) (addend : Int)
      (argCount retCount : Nat) (irSpec : IRCallSpec),
      liveOff off →
      callees.hasTailCall symId irSpec →
      symSigs[symId]? = some (sigTarget, argCount, retCount) →
      effectiveCallTarget target addend = sigTarget →
      validCallAddend target addend = true →
      (∃ r, relocSiteAt atom.relocs off = some r ∧
        r.kind = .jump26 ∧ r.addend = addend ∧ r.target = target) →
      argCount ≤ 8 → retCount ≤ 2 →
      pl.isUndefWeakTarget target = false ∧
      ∃ abiSpec : AbiSpec,
        abiSpec.FrameX30 ∧
        abiSpec.stackNeed ≤ tailMaxCalleeStack ∧
        UnwindAbiCallOk onExit tailUnwind (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor ∧
        (∀ rb argVals, rb.sp = tailSp →
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount (symSimdSigOf symSimdSigs symId).1 argVals →
          irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, rb.sp = tailSp →
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount (symSimdSigOf symSimdSigs symId).1 argVals →
          CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetValsAll rb' retCount (symSimdSigOf symSimdSigs symId).2))
  symAddr_ok : ∀ (symId : SymId) (target : TargetRef) (argCount retCount : Nat),
      symSigs[symId]? = some (target, argCount, retCount) →
      callees.symAddr symId = pl.targetBase target
  selfCall_ok : ∀ (off : Nat) (symId : SymId) (argCount retCount : Nat)
      (irSpec : IRCallSpec),
      callees.hasCall symId irSpec →
      symSigs[symId]? = some (.atom atom.id 0, argCount, retCount) →
      relocSiteAt atom.relocs off = none →
      off % 4 = 0 → off + 4 ≤ atom.bytes.length →
      (∃ imm, Arm64.decode (word32OfBytesLE atom.bytes off) = some (.bl imm)) →
      argCount ≤ 8 → retCount ≤ 2 →
      ∃ abiSpec : AbiSpec,
        abiSpec.FrameX30 ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧
        UnwindAbiCallOk onExit callUnwind (pl.atomAddr atom.id) ctx abiSpec flavor ∧
        (∀ rb argVals, rb.sp = callSp →
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount (symSimdSigOf symSimdSigs symId).1 argVals →
          irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, rb.sp = callSp →
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount (symSimdSigOf symSimdSigs symId).1 argVals →
          CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetValsAll rb' retCount (symSimdSigOf symSimdSigs symId).2))
  selfTailCall_ok : ∀ (off : Nat) (symId : SymId) (argCount retCount : Nat)
      (irSpec : IRCallSpec),
      callees.hasTailCall symId irSpec →
      symSigs[symId]? = some (.atom atom.id 0, argCount, retCount) →
      relocSiteAt atom.relocs off = none →
      argCount ≤ 8 → retCount ≤ 2 →
      ∃ abiSpec : AbiSpec,
        abiSpec.FrameX30 ∧
        abiSpec.stackNeed ≤ tailMaxCalleeStack ∧
        UnwindAbiCallOk onExit tailUnwind (pl.atomAddr atom.id) ctx abiSpec flavor ∧
        (∀ rb argVals, rb.sp = tailSp →
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount (symSimdSigOf symSimdSigs symId).1 argVals →
          irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, rb.sp = tailSp →
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount (symSimdSigOf symSimdSigs symId).1 argVals →
          CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetValsAll rb' retCount (symSimdSigOf symSimdSigs symId).2))

/-- Indirect-callee unwind bridge tying `CalleeEnv.hasCallAddr` to `UnwindAbiCallOk`
    for `BLR` (`Op.callIndirect`) and indirect tail `BR` (`Term.tailCallIndirect`) sites. -/
@[expose] def CalleeAddrUnwindOk (onExit : ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp) (ctx : SepProp)
    (maxCalleeStack : Nat) (hasCallAddr : BitVec 64 → IRCallSpec → Prop)
    (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (target : BitVec 64) (argCount retCount : Nat) (irSpec : IRCallSpec),
    hasCallAddr target irSpec →
    argCount ≤ 8 → retCount ≤ 2 →
    ∃ abiSpec : AbiSpec,
      abiSpec.FrameX30 ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧
      UnwindAbiCallOk onExit onUnwind target ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsAll irSpec.isSret rb argCount irSpec.vargCount argVals →
        irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsAll irSpec.isSret rb argCount irSpec.vargCount argVals →
        CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetValsAll rb' retCount irSpec.vretCount)) ∧
      (irSpec.vargCount ≠ 0 ∨ irSpec.vretCount ≠ 0 →
        (∀ rb argVals, valsMatchCallArgsBy irSpec.isSret rb argCount argVals →
          irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, valsMatchCallArgsBy irSpec.isSret rb argCount argVals →
          CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)))

theorem CalleeAddrUnwindOk.apply_zero {onExit : ProcessOutcome → Prop}
    {onUnwind : BitVec 64 → SepProp} {ctx : SepProp}
    {maxCalleeStack : Nat} {hasCallAddr : BitVec 64 → IRCallSpec → Prop} {flavor : AbiFlavor}
    (h : CalleeAddrUnwindOk onExit onUnwind ctx maxCalleeStack hasCallAddr flavor)
    {target : BitVec 64} {argCount retCount : Nat} {irSpec : IRCallSpec}
    (hhas : hasCallAddr target irSpec) (harg : argCount ≤ 8) (hret : retCount ≤ 2) :
    ∃ abiSpec : AbiSpec,
      abiSpec.FrameX30 ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧
      UnwindAbiCallOk onExit onUnwind target ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy irSpec.isSret rb argCount argVals →
        irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy irSpec.isSret rb argCount argVals →
        CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)) := by
  obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost, hfb⟩ := h target argCount retCount irSpec hhas harg hret
  by_cases h0 : irSpec.vargCount = 0 ∧ irSpec.vretCount = 0
  · obtain ⟨hva, hvr⟩ := h0
    refine ⟨abiSpec, hx30, hneed, hok, ?_, ?_⟩
    · intro rb av hvm
      exact hpre rb av (by simpa [hva, valsMatchCallArgsAll] using hvm)
    · intro rb rb' av hvm hcs
      have hp := hpost rb rb' av (by simpa [hva, valsMatchCallArgsAll] using hvm) hcs
      simpa [hvr, readCallRetValsAll] using hp
  · have hne : irSpec.vargCount ≠ 0 ∨ irSpec.vretCount ≠ 0 := by
      by_cases hva : irSpec.vargCount = 0
      · exact Or.inr (fun hvr => h0 ⟨hva, hvr⟩)
      · exact Or.inl hva
    obtain ⟨hpre0, hpost0⟩ := hfb hne
    exact ⟨abiSpec, hx30, hneed, hok, hpre0, hpost0⟩

/-! ## 2. Low-Level Unwind Call & Tail-Call Atom Step Rules -/

private theorem reaches_with_word_noReloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (h : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit pc
        ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (leBytes32 (word32OfBytesLE atom.bytes off)) ∗ ctx) ∗ P)
        post) :
    Reaches onExit pc (ctx ∗ P) post := by
  have hword := Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hdup : (ctx ∗ P) ⊢
      ((⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (leBytes32 (word32OfBytesLE atom.bytes off))) ∗ (ctx ∗ P)) :=
    extract_pers (Entails.trans (sepConj_elim_left ctx P) hword)
  refine Reaches.mono_pre hdup ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun halign_pc => ?_
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm)) (h halign_pc)

private theorem reaches_with_word_singleReloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hstand : isStandaloneRelocOffset atom off = true)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (h : ∀ wElf : BitVec 32,
      singleRelocRealizesWord atom.id pl
        (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (word32OfBytesLE atom.bytes off) wElf r = true →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit pc
        ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 wElf) ∗ ctx) ∗ P)
        post) :
    Reaches onExit pc (ctx ∗ P) post := by
  have hword := Entails.trans hctx (codeAtomLoaded_word_singleReloc hrel hstand halign_atom)
  have hdup := extract_pers (P := ctx ∗ P) (Entails.trans (sepConj_elim_left ctx P) hword)
  refine Reaches.mono_pre hdup ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun wElf => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hprop, halign_pc⟩ => ?_
  have hsr := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hprop
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm)) (h wElf hsr halign_pc)

private theorem reaches_or_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P1 P2 : SepProp} {post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc P1 post) (h2 : Reaches onExit pc P2 post) :
    Reaches onExit pc (P1 ∨ₛ P2) post :=
  reaches_of_wpAt (sepOr_elim (wpAt_of_reaches h1) (wpAt_of_reaches h2))

private theorem step_bl_unwind {onExit : ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp} {pc entry : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {flavor : AbiFlavor} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.bl (entry - pc)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : UnwindAbiCallOk onExit callUnwind entry ctx spec flavor)
    (hcont : ∀ rb', CalleeSavedPreservedFor flavor rb rb' →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post { rb with x30 := pc + 4#64 } rb' ∗ R)
        post)
    (hunw : ∀ pc', (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) ⊢ |==> post pc') :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pc + 4#64 } ∗ R)
      post := by
  refine Reaches.step_pure_in_ctx hcode halign hdec (evalPureInstr?_branch_bl pc entry rb) ?_
  let rb1 : MachineRegs := { rb with x30 := pc + 4#64 }
  have hsp1 : rb1.sp = rb.sp := rfl
  have hpre :
      (ctx ∗ regsOwn rb1 ∗ StackBelow rb.sp cap ∗ spec.pre rb1 ∗ R) =
        ((ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R)) := by
    rw [hsp1]
    conv => lhs; rw [pers_dup ctx]
    sep_perm
  rw [hpre]
  refine Reaches.bind (Reaches.frame (ctx ∗ R) (hok rb1 cap hsp hcap)) fun pc' => ?_
  rw [sepOr_sepConj_left]
  refine reaches_or_left ?_ ?_
  · rw [sepConj_assoc]
    refine Reaches.pure_left fun hpc' => ?_
    rw [hpc', sepExists_sepConj_left]
    refine Reaches.exists_left fun rb' => ?_
    have hfront :
        ((⌜CalleeSavedPreservedFor flavor rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗ spec.post rb1 rb') ∗ (ctx ∗ R)) =
          (⌜CalleeSavedPreservedFor flavor rb1 rb'⌝ ∗
            (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb1 rb' ∗ R)) := by
      rw [hsp1]; sep_perm
    rw [hfront]
    refine Reaches.pure_left fun hcs => ?_
    exact hcont rb' ((calleeSavedPreservedFor_with_x30_left flavor rb rb' (pc + 4#64)).mp hcs)
  · have hdrop : ((StackBelow rb1.sp cap ∗ callUnwind pc') ∗ (ctx ∗ R)) ⊢
        (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) := by
      rw [hsp1]
      refine Entails.trans (Entails.of_eq (show
        ((StackBelow rb.sp cap ∗ callUnwind pc') ∗ (ctx ∗ R)) =
          ctx ∗ (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) by sep_perm)) ?_
      exact sepConj_elim_right ctx _
    exact Reaches.bupd_left (Entails.trans hdrop (hunw pc')) (Reaches.refl_post onExit pc' post)

private theorem step_blr_unwind {onExit : ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp} {pc entry : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rn : Reg} {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {flavor : AbiFlavor} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.blr rn))
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : UnwindAbiCallOk onExit callUnwind entry ctx spec flavor)
    (hcont : ∀ rb', CalleeSavedPreservedFor flavor rb rb' →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post { rb with x30 := pc + 4#64 } rb' ∗ R)
        post)
    (hunw : ∀ pc', (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) ⊢ |==> post pc') :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pc + 4#64 } ∗ R)
      post := by
  have heval : evalPureInstr? pc (.blr rn) rb = some (entry, { rb with x30 := pc + 4#64 }) := by
    change some (rb.readReg64 rn, { rb with x30 := pc + 4#64 }) = _
    rw [htarget]
  refine Reaches.step_pure_in_ctx hcode halign hdec heval ?_
  let rb1 : MachineRegs := { rb with x30 := pc + 4#64 }
  have hsp1 : rb1.sp = rb.sp := rfl
  have hpre :
      (ctx ∗ regsOwn rb1 ∗ StackBelow rb.sp cap ∗ spec.pre rb1 ∗ R) =
        ((ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R)) := by
    rw [hsp1]
    conv => lhs; rw [pers_dup ctx]
    sep_perm
  rw [hpre]
  refine Reaches.bind (Reaches.frame (ctx ∗ R) (hok rb1 cap hsp hcap)) fun pc' => ?_
  rw [sepOr_sepConj_left]
  refine reaches_or_left ?_ ?_
  · rw [sepConj_assoc]
    refine Reaches.pure_left fun hpc' => ?_
    rw [hpc', sepExists_sepConj_left]
    refine Reaches.exists_left fun rb' => ?_
    have hfront :
        ((⌜CalleeSavedPreservedFor flavor rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗ spec.post rb1 rb') ∗ (ctx ∗ R)) =
          (⌜CalleeSavedPreservedFor flavor rb1 rb'⌝ ∗
            (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb1 rb' ∗ R)) := by
      rw [hsp1]; sep_perm
    rw [hfront]
    refine Reaches.pure_left fun hcs => ?_
    exact hcont rb' ((calleeSavedPreservedFor_with_x30_left flavor rb rb' (pc + 4#64)).mp hcs)
  · have hdrop : ((StackBelow rb1.sp cap ∗ callUnwind pc') ∗ (ctx ∗ R)) ⊢
        (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) := by
      rw [hsp1]
      refine Entails.trans (Entails.of_eq (show
        ((StackBelow rb.sp cap ∗ callUnwind pc') ∗ (ctx ∗ R)) =
          ctx ∗ (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) by sep_perm)) ?_
      exact sepConj_elim_right ctx _
    exact Reaches.bupd_left (Entails.trans hdrop (hunw pc')) (Reaches.refl_post onExit pc' post)

private theorem drop_slice_ctx_unwind {addr : BitVec 64} {slice : List (BitVec 8)} {ctx rest : SepProp} :
    ((codeAt addr slice ∗ ctx) ∗ rest) ⊢ (ctx ∗ rest) :=
  sepConj_mono_left rest (sepConj_elim_right _ ctx)

private theorem step_atom_call26_addend_unwind_frameX30 {onExit : ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat} {spec : AbiSpec} {flavor : AbiFlavor}
    {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .call26)
    (hndef : pl.isUndefWeakTarget r.target = false)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : UnwindAbiCallOk onExit callUnwind (pl.callTargetAddend atom.id off r.target r.addend) ctx spec flavor)
    (hcont : ∀ rb', CalleeSavedPreservedFor flavor rb rb' →
      Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)
        post)
    (hunw : ∀ pc', (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) ⊢ |==> post pc') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
      post := by
  rw [← hx30.1 rb ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)]
  have hstand : isStandaloneRelocOffset atom off = true :=
    isStandaloneRelocOffset_of_kind hrel
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
  refine reaches_with_word_singleReloc hctx hrel hstand halign_atom fun wElf hsr halign_pc => ?_
  simp only [singleRelocRealizesWord, hkind, hndef,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  rcases hsr with ⟨hrange, hwElf⟩
  have hdest_eq : (pl.veneerAt atom.id off).getD (pl.resolveTarget r.target r.addend) =
      pl.callTargetAddend atom.id off r.target r.addend := rfl
  rw [hdest_eq] at hrange hwElf
  have hcode : (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 wElf) ∗ ctx) ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off)
          (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (pl.callTargetAddend atom.id off r.target r.addend))) := by
    rw [← hwElf]; exact sepConj_elim_left _ ctx
  have hok' := UnwindAbiCallOk.mono_ctx
    (sepConj_elim_right (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 wElf)) ctx) hok
  exact step_bl_unwind hcode halign_pc (decode_branchWord_bl hw0 hrange) hsp hcap hok'
    (fun rb' hcs => by
      rw [hx30.2 rb rb' ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)]
      exact Reaches.mono_pre drop_slice_ctx_unwind (hcont rb' hcs))
    hunw

private theorem step_atom_bl_noReloc_unwind_frameX30 {onExit : ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {imm entry : BitVec 64}
    {rb : MachineRegs} {cap : Nat} {spec : AbiSpec} {flavor : AbiFlavor}
    {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.bl imm))
    (htarget : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + imm = entry)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : UnwindAbiCallOk onExit callUnwind entry ctx spec flavor)
    (hcont : ∀ rb', CalleeSavedPreservedFor flavor rb rb' →
      Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)
        post)
    (hunw : ∀ pc', (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) ⊢ |==> post pc') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
      post := by
  have himm : imm = entry - (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
    rw [← htarget, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [himm] at hdec
  rw [← hx30.1 rb ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)]
  refine reaches_with_word_noReloc hctx hoff_align hoff_bound hnone halign_atom fun halign_pc => ?_
  have hcode : (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (word32OfBytesLE atom.bytes off)) ∗ ctx) ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (word32OfBytesLE atom.bytes off)) := sepConj_elim_left _ ctx
  have hok' := UnwindAbiCallOk.mono_ctx
    (sepConj_elim_right (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (leBytes32 (word32OfBytesLE atom.bytes off))) ctx) hok
  exact step_bl_unwind hcode halign_pc hdec hsp hcap hok'
    (fun rb' hcs => by
      rw [hx30.2 rb rb' ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)]
      exact Reaches.mono_pre drop_slice_ctx_unwind (hcont rb' hcs))
    hunw

private theorem step_atom_blr_unwind_frameX30 {onExit : ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {rb : MachineRegs} {cap : Nat} {spec : AbiSpec} {flavor : AbiFlavor}
    {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn))
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : UnwindAbiCallOk onExit callUnwind entry ctx spec flavor)
    (hcont : ∀ rb', CalleeSavedPreservedFor flavor rb rb' →
      Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)
        post)
    (hunw : ∀ pc', (StackBelow rb.sp cap ∗ callUnwind pc' ∗ R) ⊢ |==> post pc') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
      post := by
  rw [← hx30.1 rb ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)]
  refine reaches_with_word_noReloc hctx hoff_align hoff_bound hnone halign_atom fun halign_pc => ?_
  have hcode : (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (word32OfBytesLE atom.bytes off)) ∗ ctx) ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (word32OfBytesLE atom.bytes off)) := sepConj_elim_left _ ctx
  have hok' := UnwindAbiCallOk.mono_ctx
    (sepConj_elim_right (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (leBytes32 (word32OfBytesLE atom.bytes off))) ctx) hok
  exact step_blr_unwind hcode halign_pc hdec htarget hsp hcap hok'
    (fun rb' hcs => by
      rw [hx30.2 rb rb' ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)]
      exact Reaches.mono_pre drop_slice_ctx_unwind (hcont rb' hcs))
    hunw

private theorem tail_atom_jump26_addend_unwind {onExit : ProcessOutcome → Prop}
    {tailUnwind : BitVec 64 → SepProp} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat} {spec : AbiSpec} {flavor : AbiFlavor}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .jump26)
    (hndef : pl.isUndefWeakTarget r.target = false)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x14000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : UnwindAbiCallOk onExit tailUnwind (pl.callTargetAddend atom.id off r.target r.addend) ctx spec flavor) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)
      (fun pc' =>
        (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb')
        ∨ₛ
        (StackBelow rb.sp cap ∗ tailUnwind pc')) := by
  have hstand : isStandaloneRelocOffset atom off = true :=
    isStandaloneRelocOffset_of_kind hrel
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
  refine reaches_with_word_singleReloc hctx hrel hstand halign_atom fun wElf hsr halign_pc => ?_
  simp only [singleRelocRealizesWord, hkind, hndef,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  rcases hsr with ⟨hrange, hwElf⟩
  have hdest_eq : (pl.veneerAt atom.id off).getD (pl.resolveTarget r.target r.addend) =
      pl.callTargetAddend atom.id off r.target r.addend := rfl
  rw [hdest_eq] at hrange hwElf
  have hcode : (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 wElf) ∗ ctx) ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off)
          (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (pl.callTargetAddend atom.id off r.target r.addend))) := by
    rw [← hwElf]; exact sepConj_elim_left _ ctx
  have hok' := UnwindAbiCallOk.mono_ctx
    (sepConj_elim_right (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 wElf)) ctx) hok
  exact Reaches.step_pure_in_ctx hcode halign_pc (decode_branchWord_b hw0 hrange)
    (evalPureInstr?_branch_b _ _ rb) (hok' rb cap hsp hcap)

private theorem step_atom_tail_br_unwind {onExit : ProcessOutcome → Prop}
    {tailUnwind : BitVec 64 → SepProp} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {rb : MachineRegs} {cap : Nat} {spec : AbiSpec} {flavor : AbiFlavor}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.br rn))
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : UnwindAbiCallOk onExit tailUnwind entry ctx spec flavor) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)
      (fun pc' =>
        (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb')
        ∨ₛ
        (StackBelow rb.sp cap ∗ tailUnwind pc')) := by
  refine reaches_with_word_noReloc hctx hoff_align hoff_bound hnone halign_atom fun halign_pc => ?_
  have hcode : (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (word32OfBytesLE atom.bytes off)) ∗ ctx) ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (word32OfBytesLE atom.bytes off)) := sepConj_elim_left _ ctx
  have hok' := UnwindAbiCallOk.mono_ctx
    (sepConj_elim_right (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (leBytes32 (word32OfBytesLE atom.bytes off))) ctx) hok
  have heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.br rn) rb = some (entry, rb) := by
    change some (rb.readReg64 rn, rb) = _; rw [htarget]
  exact Reaches.step_pure_in_ctx hcode halign_pc hdec heval (hok' rb cap hsp hcap)

/-! ## 3. Shared Unwind Frame-Remerge & Non-Call Delegation Helpers -/

private theorem call_unwind_remerge_bupd {pl : LinkPlacement} {lay : FrameLayout}
    {atom : CodeAtom} {rb0 : MachineRegs} {st : FnLiftState} {env : List Val}
    {callUnwind onUnwind finalPost : BitVec 64 → SepProp} {R : SepProp} {pc' : BitVec 64}
    (hvalid : lay.checkValid = true)
    (hsp_bound : lay.frameSize ≤ rb0.sp.toNat)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ onUnwind pc'))
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ onUnwind pc') ⊢
        |==> finalPost pc') :
    (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      callUnwind pc' ∗
      (framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ R)) ⊢
      |==> finalPost pc' := by
  have hremerge := framePartition_remerge (pl := pl) (lay := lay) (rb0 := rb0)
    (env := env) (nextId := st.nextId) (slots := st.slots) (atomBase := pl.atomAddr atom.id) hvalid
  have hfree := stackBelow_free_uninit (sp := rb0.sp)
    (rem := lay.maxCalleeStack) (frame := lay.frameSize) hsp_bound
  rw [Nat.add_comm lay.maxCalleeStack lay.frameSize] at hfree
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono (hCallUnw pc') (sepConj_elim_left _ R))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← bupd_trans (finalPost pc')]
  refine bupd_mono ?_
  refine Entails.trans (Entails.of_eq (show
    StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      ((allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ onUnwind pc') ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id)) =
    (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ onUnwind pc') ∗
      (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id)) by sep_perm)) ?_
  refine Entails.trans (sepConj_mono_right _ hremerge) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← bupd_trans (finalPost pc')]
  refine bupd_mono ?_
  refine Entails.trans (Entails.of_eq (show
    (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ onUnwind pc') ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize =
    (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗ onUnwind pc' by sep_perm)) ?_
  rw [hfree]
  exact hUnwindPost pc'

private theorem tail_unwind_post_bupd {lay : FrameLayout} {rb0 : MachineRegs}
    {tailUnwind onUnwind finalPost : BitVec 64 → SepProp} {FR : SepProp} {pc' : BitVec 64}
    (hTailUnw : ∀ pc', tailUnwind pc' ⊢ |==> onUnwind pc')
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ onUnwind pc') ⊢
        |==> finalPost pc') :
    ((StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ tailUnwind pc') ∗ FR) ⊢
      |==> finalPost pc' := by
  refine Entails.trans (sepConj_elim_left _ FR) ?_
  refine Entails.trans (sepConj_mono_right _ (hTailUnw pc')) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← bupd_trans (finalPost pc')]
  exact bupd_mono (hUnwindPost pc')

private def emptyCallEnv (callees : CalleeEnv) : CalleeEnv where
  symAddr := callees.symAddr
  hasCall _ _ := False
  hasCallAddr _ _ := False
  hasTailCall _ _ := False
  hasCall_to_tail _ _ h := False.elim h

private def opIsCall : Op → Bool
  | .call .. | .callIndirect .. => true
  | _ => false

private theorem wpOpStep_change_callees_noCall {c1 c2 : CalleeEnv} {ab : AllocaId → BitVec 64}
    {op : Op} {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (hsym : c1.symAddr = c2.symAddr)
    (hno : opIsCall op = false)
    (h : wpOpStep c1 ab op env P k) :
    wpOpStep c2 ab op env P k := by
  cases op with
  | pure pOp args => simpa [wpOpStep, hsym] using h
  | call _ _ _ _ | callIndirect _ _ _ _ => simp [opIsCall] at hno
  | undef64 | load _ _ _ _ | loadPair64 _ | loadD _ | loadQ _ | loadPairQ _ | loadVecN _ _ _
  | store _ _ _ | storePair64 _ _ _ | storeD _ _ | storeQ _ _ | storePairQ _ _ _ | storeVecN _ _ _
  | loadAtomic _ _ _ | storeAtomic _ _ _ | atomicRmw _ _ _ _ _ | cas _ _ _ _ _ | stxr _ _ _ => exact h

private theorem wpOps_change_callees_noCall {c1 c2 : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (hsym : c1.symAddr = c2.symAddr)
    (hno : ∀ op ∈ ops, opIsCall op = false)
    (h : wpOps c1 ab ops env P k) :
    wpOps c2 ab ops env P k := by
  induction h with
  | nil hk => exact .nil hk
  | step hs _ ih =>
    exact .step
      (wpOpStep_change_callees_noCall hsym (hno _ (List.mem_cons_self ..)) hs)
      (fun env' P' hK => ih env' P' hK (fun o ho => hno o (List.mem_cons_of_mem _ ho)))
  | conseq hPQ _ ih => exact .conseq hPQ (ih hno)
  | bupd _ ih => exact .bupd (ih hno)
  | pure_left _ ih => exact .pure_left fun hφ => ih hφ hno
  | exists_left _ ih => exact .exists_left fun x => ih x hno
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len fun bs hbs => ih bs hbs hno

private abbrev NoCallExt (st st' : FnLiftState) : Prop :=
  ∃ d : List Op, st'.revOps = d ++ st.revOps ∧ ∀ op ∈ d, opIsCall op = false

private theorem noCallExt_refl (st : FnLiftState) : NoCallExt st st :=
  ⟨[], rfl, fun _ h => nomatch h⟩

private theorem noCallExt_trans {s0 s1 s2 : FnLiftState}
    (h1 : NoCallExt s0 s1) (h2 : NoCallExt s1 s2) : NoCallExt s0 s2 := by
  rcases h1 with ⟨d1, hd1, hno1⟩; rcases h2 with ⟨d2, hd2, hno2⟩
  refine ⟨d2 ++ d1, by rw [hd2, hd1, List.append_assoc], fun op hop => ?_⟩
  rcases List.mem_append.mp hop with h | h
  · exact hno2 op h
  · exact hno1 op h

private theorem noCallExt_pushOp (st : FnLiftState) (op : Op) (h : opIsCall op = false) :
    NoCallExt st (st.pushOp op).2 :=
  ⟨[op], rfl, fun o ho => by rcases List.mem_singleton.mp ho with rfl; exact h⟩

private theorem noCallExt_pushEffect (st : FnLiftState) (op : Op) (h : opIsCall op = false) :
    NoCallExt st (st.pushEffect op) :=
  ⟨[op], rfl, fun o ho => by rcases List.mem_singleton.mp ho with rfl; exact h⟩

private theorem noCallExt_writeGpr {st st' : FnLiftState} {rd : Reg} {sv : SymVal}
    (h : st.writeGpr rd sv = some st') : NoCallExt st st' :=
  ⟨[], (fnWriteGpr_meta h).1, fun _ hm => nomatch hm⟩

private theorem noCallExt_writeVreg {st st' : FnLiftState} {vd : VReg} {id : Nat}
    (h : st.writeVreg vd id = some st') : NoCallExt st st' :=
  ⟨[], (fnWriteVreg_meta h).1, fun _ hm => nomatch hm⟩

private theorem noCallExt_materializeEntrySp {lay : FrameLayout} {st st' : FnLiftState}
    {off : Int} {id : Nat} (h : materializeEntrySp lay st off = some (id, st')) :
    NoCallExt st st' := by
  unfold materializeEntrySp at h
  dsimp only at h
  split at h
  · split at h
    · cases h; exact noCallExt_pushOp st _ rfl
    · cases h
  · cases h

private theorem noCallExt_materialize64 {lay : FrameLayout} {st st' : FnLiftState}
    {sv : SymVal} {id : Nat} (h : materialize64 lay st sv = some (id, st')) :
    NoCallExt st st' := by
  cases sv with
  | ssa _ ty =>
    cases ty with
    | i64 => cases h; exact noCallExt_refl st
    | i32 => cases h; exact noCallExt_pushOp st _ rfl
    | v128 | flags => cases h
  | entrySp off => exact noCallExt_materializeEntrySp h
  | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
    cases h; exact noCallExt_pushOp st _ rfl

private theorem noCallExt_materialize32 {st st' : FnLiftState}
    {sv : SymVal} {id : Nat} (h : materialize32 st sv = some (id, st')) :
    NoCallExt st st' := by
  cases sv with
  | ssa _ ty =>
    cases ty with
    | i32 => cases h; exact noCallExt_refl st
    | i64 => cases h; exact noCallExt_pushOp st _ rfl
    | v128 | flags => cases h
  | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
    cases h
    exact noCallExt_trans (noCallExt_pushOp st _ rfl) (noCallExt_pushOp _ _ rfl)
  | entrySp _ => cases h

private theorem noCallExt_readReg64 {lay : FrameLayout} {st st' : FnLiftState}
    {r : Reg} {id : Nat} (h : st.readReg64 lay r = some (id, st')) : NoCallExt st st' := by
  cases r with
  | xzr => cases h; exact noCallExt_pushOp st _ rfl
  | sp => exact noCallExt_materializeEntrySp h
  | gpr idx =>
    unfold FnLiftState.readReg64 at h; dsimp only at h
    split at h
    · cases hget : st.gpr.get idx.toNat with
      | none => simp [hget] at h
      | some sv => simp only [hget] at h; exact noCallExt_materialize64 h
    · cases h

private theorem noCallExt_readReg32 {st st' : FnLiftState}
    {r : Reg} {id : Nat} (h : st.readReg32 r = some (id, st')) : NoCallExt st st' := by
  cases r with
  | xzr => cases h; exact noCallExt_pushOp st _ rfl
  | sp => cases h
  | gpr idx =>
    unfold FnLiftState.readReg32 at h; dsimp only at h
    split at h
    · cases hget : st.gpr.get idx.toNat with
      | none => simp [hget] at h
      | some sv => simp only [hget] at h; exact noCallExt_materialize32 h
    · cases h

private theorem noCallExt_readRegW {lay : FrameLayout} {st st' : FnLiftState}
    {w : RegWidth} {r : Reg} {id : Nat} (h : st.readRegW lay w r = some (id, st')) :
    NoCallExt st st' := by
  cases w with
  | W64 => exact noCallExt_readReg64 h
  | W32 => exact noCallExt_readReg32 h

private theorem noCallExt_liftReadLocList {lay : FrameLayout} :
    ∀ {locs : List (Loc × Ty)} {st st' : FnLiftState} {stackArgs : List (Option Nat)} {ids : List Nat},
      liftReadLocList lay st locs stackArgs = some (ids, st') → NoCallExt st st'
  | [], st, st', _, _, h => by cases h; exact noCallExt_refl st
  | (.stackArg idx, ty) :: rest, st, st', sa, ids, h => by
    unfold liftReadLocList at h; dsimp only at h
    split at h
    · cases h
    · cases hs : (sa[idx]?).join with
      | none => simp [hs] at h
      | some id0 =>
        simp only [hs, bind, Option.bind] at h
        cases hrest : liftReadLocList lay st rest sa with
        | none => simp [hrest] at h
        | some p =>
          rcases p with ⟨_, st2⟩; simp only [hrest, Option.some.injEq] at h
          cases h; exact noCallExt_liftReadLocList hrest
  | (loc, ty) :: rest, st, st', sa, ids, h => by
    have hrest_step : ∀ {st1 : FnLiftState} {id0 : Nat},
        NoCallExt st st1 →
        (do let (restIds, st2) ← liftReadLocList lay st1 rest sa; some (id0 :: restIds, st2)) = some (ids, st') →
        NoCallExt st st' := by
      intro st1 id0 h1 hr
      cases hrest : liftReadLocList lay st1 rest sa with
      | none => simp [hrest, bind, Option.bind] at hr
      | some p =>
        rcases p with ⟨_, st2⟩
        simp only [hrest, bind, Option.bind, Option.some.injEq] at hr
        cases hr; exact noCallExt_trans h1 (noCallExt_liftReadLocList hrest)
    cases loc with
    | stackArg idx =>
      unfold liftReadLocList at h; dsimp only at h
      split at h
      · cases h
      · cases hs : (sa[idx]?).join with
        | none => simp [hs] at h
        | some id0 =>
          simp only [hs, bind, Option.bind] at h
          exact hrest_step (noCallExt_refl st) h
    | gpr idx =>
      unfold liftReadLocList at h; dsimp only [bind, Option.bind] at h
      cases hget : st.getLoc (.gpr idx) with
      | some sv =>
        simp only [hget] at h
        cases ty with
        | i64 =>
          cases hm : materialize64 lay st sv with
          | none => simp [hm] at h
          | some p1 => simp only [hm] at h; exact hrest_step (noCallExt_materialize64 hm) h
        | i32 =>
          cases hm : materialize32 st sv with
          | none => simp [hm] at h
          | some p1 => simp only [hm] at h; exact hrest_step (noCallExt_materialize32 hm) h
        | v128 =>
          cases sv with
          | ssa _ t =>
            cases t with
            | v128 => exact hrest_step (noCallExt_refl st) h
            | i64 | i32 | flags => simp at h
          | _ => simp at h
        | flags => simp at h
      | none =>
        simp only [hget] at h
        cases ty with
        | i64 =>
          dsimp only at h
          by_cases hlt : idx.toNat < 31
          · rw [ite_eq_left hlt] at h; exact hrest_step (noCallExt_pushOp st _ rfl) h
          · rw [ite_eq_right hlt] at h; simp at h
        | i32 | v128 | flags => simp at h
    | vreg idx =>
      unfold liftReadLocList at h; dsimp only [bind, Option.bind] at h
      cases hget : st.getLoc (.vreg idx) with
      | some sv =>
        simp only [hget] at h
        cases ty with
        | i64 =>
          cases hm : materialize64 lay st sv with
          | none => simp [hm] at h
          | some p1 => simp only [hm] at h; exact hrest_step (noCallExt_materialize64 hm) h
        | i32 =>
          cases hm : materialize32 st sv with
          | none => simp [hm] at h
          | some p1 => simp only [hm] at h; exact hrest_step (noCallExt_materialize32 hm) h
        | v128 =>
          cases sv with
          | ssa _ t =>
            cases t with
            | v128 => exact hrest_step (noCallExt_refl st) h
            | i64 | i32 | flags => simp at h
          | _ => simp at h
        | flags => simp at h
      | none =>
        simp only [hget] at h
        cases ty with
        | v128 =>
          exact hrest_step
            (noCallExt_trans (noCallExt_pushOp st _ rfl)
              (noCallExt_trans (noCallExt_pushOp _ _ rfl)
                (noCallExt_trans (noCallExt_pushOp _ _ rfl) (noCallExt_pushOp _ _ rfl)))) h
        | i64 | i32 | flags => simp at h
    | slot sid =>
      unfold liftReadLocList at h; dsimp only [bind, Option.bind] at h
      cases hget : st.getLoc (.slot sid) with
      | some sv =>
        simp only [hget] at h
        cases ty with
        | i64 =>
          have hmat : ∀ (sv' : SymVal),
              (do let (id0, st1) ← materialize64 lay st sv'
                  let (restIds, st2) ← liftReadLocList lay st1 rest sa
                  some (id0 :: restIds, st2)) = some (ids, st') → NoCallExt st st' := by
            intro sv' hm0
            cases hm : materialize64 lay st sv' with
            | none => simp [hm, bind, Option.bind] at hm0
            | some p1 => simp only [hm, bind, Option.bind] at hm0; exact hrest_step (noCallExt_materialize64 hm) hm0
          cases sv with
          | ssa _ t =>
            cases t with
            | i32 => simp at h
            | i64 | v128 | flags => exact hmat _ (by simpa [bind, Option.bind] using h)
          | _ => exact hmat _ (by simpa [bind, Option.bind] using h)
        | i32 =>
          cases sv with
          | ssa _ t =>
            cases t with
            | i32 => exact hrest_step (noCallExt_refl st) h
            | i64 | v128 | flags => simp at h
          | _ => simp at h
        | v128 =>
          cases sv with
          | ssa _ t =>
            cases t with
            | v128 => exact hrest_step (noCallExt_refl st) h
            | i64 | i32 | flags => simp at h
          | _ => simp at h
        | flags => simp at h
      | none => simp only [hget] at h; cases ty <;> simp at h

private theorem noCallExt_liftFnReadRetRegs {lay : FrameLayout} :
    ∀ {rs : List (Reg × Ty)} {st st' : FnLiftState} {ids : List Nat},
      liftFnReadRetRegs lay st rs = some (ids, st') → NoCallExt st st'
  | [], st, st', _, h => by cases h; exact noCallExt_refl st
  | (r, .i64) :: rest, st, st', _, h => by
    unfold liftFnReadRetRegs at h
    cases hr : st.readReg64 lay r with
    | none => simp [hr] at h
    | some p1 =>
      rcases p1 with ⟨_, st1⟩; simp only [hr, bind, Option.bind] at h
      cases hrest : liftFnReadRetRegs lay st1 rest with
      | none => simp [hrest] at h
      | some p2 =>
        rcases p2 with ⟨_, st2⟩; simp only [hrest, Option.some.injEq] at h
        cases h
        exact noCallExt_trans (noCallExt_readReg64 hr) (noCallExt_liftFnReadRetRegs hrest)
  | (_, .i32) :: _, _, _, _, h | (_, .v128) :: _, _, _, _, h | (_, .flags) :: _, _, _, _, h => by
    simp [liftFnReadRetRegs] at h

private theorem ite_none_eq_some' {α : Type _} {c : Bool} {x : Option α} {v : α}
    (h : (if (!c) = true then none else x) = some v) : c = true ∧ x = some v := by
  cases c <;> simp at h; exact ⟨rfl, h⟩

private theorem noCallExt_liftFnJumpArgs {hints : FnHints} {st st' : FnLiftState}
    {bid : Nat} {sa : List (Option Nat)} {args : List Nat}
    (h : liftFnJumpArgs hints st bid sa = some (args, st')) : NoCallExt st st' := by
  unfold liftFnJumpArgs at h
  cases hbin : hints.blockIns[bid]? with
  | none => simp [hbin] at h
  | some bin =>
    simp only [hbin, bind, Option.bind] at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases hl : liftReadLocList hints.layout st bin.ssaLocs sa with
    | none => simp [hl] at h
    | some p =>
      rcases p with ⟨_, st1⟩; simp only [hl] at h
      obtain ⟨_, h⟩ := ite_none_eq_some' h
      split at h
      · cases hf : st1.flags with
        | none => simp [hf] at h
        | some _ => simp only [hf, Option.some.injEq] at h; cases h; exact noCallExt_liftReadLocList hl
      · cases h; exact noCallExt_liftReadLocList hl

private theorem noCallExt_liftFnSwitchArmsAux {fb : Nat → Option Nat} {hints : FnHints}
    {anchorOff shift : Nat} :
    ∀ {cases : List (BitVec 64 × Nat)} {st st' : FnLiftState} {sa : List (Option Nat)}
      {arms : List (BitVec 64 × BlockId × Nat × List Nat)},
      liftFnSwitchArmsAux fb hints anchorOff shift st cases sa = some (arms, st') → NoCallExt st st'
  | [], st, st', _, _, h => by cases h; exact noCallExt_refl st
  | (k, tgtOff) :: rest, st, st', sa, _, h => by
    unfold liftFnSwitchArmsAux at h
    split at h; · cases h
    cases hf : fb tgtOff with
    | none => simp [hf] at h
    | some tgt =>
      simp only [hf, bind, Option.bind] at h
      cases hja : liftFnJumpArgs hints st tgt sa with
      | none => simp [hja] at h
      | some p1 =>
        rcases p1 with ⟨_, st1⟩; simp only [hja] at h
        cases hrest : liftFnSwitchArmsAux fb hints anchorOff shift st1 rest sa with
        | none => simp [hrest] at h
        | some p2 =>
          rcases p2 with ⟨_, st2⟩; simp only [hrest, Option.some.injEq] at h
          cases h
          exact noCallExt_trans (noCallExt_liftFnJumpArgs hja) (noCallExt_liftFnSwitchArmsAux hrest)

/-! ## 4. Unwind Call-Return Helpers & Unwind Instruction Soundness -/

private theorem fnWriteVreg_stateRel_same' {pl : LinkPlacement} {lay : FrameLayout} {rb0 : MachineRegs}
    {st st' : FnLiftState} {env : List Val} {rb : MachineRegs}
    {vd : VReg} {id : Nat} {atomBase : BitVec 64}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hw : st.writeVreg vd id = some st') (hlt : id < st.nextId)
    (hget : envGet env (toDeBruijn st.nextId id) = .v128 (rb.readVReg128 vd)) :
    FnStateRel pl lay rb0 st' env rb atomBase := by
  have hr := fnWriteVreg_stateRel (val := rb.readVReg128 vd) hrel hw hlt hget
  refine ⟨hr.depth, hr.vdepth, hr.slots_len, hr.len_eq, hr.sp_bound, hr.sp_align,
    hr.sp_eq, hr.sp_range, hr.sp_off_align, ?_, ?_, ?_, hr.slots_wf, hr.flags_ok, hr.excl_ok⟩
  · intro c hc
    have h1 := hr.d_saved c hc
    have hite : (if c.toIdx = vd then rb.readVReg128 vd else rb.readVReg128 c.toIdx) =
        rb.readVReg128 c.toIdx := by split <;> simp_all
    rwa [SimdCalleeReg.read_eq_readVReg128, MachineRegs.readVReg128, MachineRegs.writeVReg128,
      SimdRegs.read_write, ← MachineRegs.readVReg128, hite,
      ← SimdCalleeReg.read_eq_readVReg128] at h1
  · intro idx sv hi hg
    have h1 := hr.gpr_ok idx sv hi hg
    have hread : (rb.writeVReg128 vd (rb.readVReg128 vd)).readReg64 (.gpr idx) = rb.readReg64 (.gpr idx) := by
      cases idx using fin32_elim <;> rfl
    rwa [hread] at h1
  · intro idx id' hg
    have h1 := hr.vreg_ok idx id' hg
    have hite : (if idx = vd then rb.readVReg128 vd else rb.readVReg128 idx) =
        rb.readVReg128 idx := by split <;> simp_all
    rwa [MachineRegs.readVReg128, MachineRegs.writeVReg128, SimdRegs.read_write,
      ← MachineRegs.readVReg128, hite] at h1

private theorem envGet_append_right_unw : ∀ (xs ys : List Val) (i : Nat), xs.length ≤ i →
    envGet (xs ++ ys) i = envGet ys (i - xs.length)
  | [], _, _, _ => by simp
  | x :: xs, ys, 0, hi => by simp at hi
  | x :: xs, ys, i + 1, hi => by
      dsimp only [List.cons_append, envGet, List.length_cons]
      have : i + 1 - (xs.length + 1) = i - xs.length := by omega
      rw [this]; exact envGet_append_right_unw xs ys i (by simpa using hi)

private theorem envGet_reverse_append_idx' (xs : List Val) :
    ∀ (ys : List Val) (j : Nat) (hj : j < xs.length),
      envGet (xs.reverse ++ ys) (xs.length - 1 - j) = xs[j] := by
  induction xs with
  | nil => intro _ _ hj; simp at hj
  | cons x xs ih =>
    intro ys j hj
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    cases j with
    | zero =>
      have hlen : xs.reverse.length = xs.length := List.length_reverse
      have heq : (x :: xs).length - 1 - 0 = xs.reverse.length := by simp [hlen]
      rw [heq, envGet_append_right_unw xs.reverse (x :: ys) xs.reverse.length (Nat.le_refl _)]
      simp [envGet]
    | succ j' =>
      have hj' : j' < xs.length := by simpa using hj
      have heq : (x :: xs).length - 1 - (j' + 1) = xs.length - 1 - j' := by simp; omega
      rw [heq]; exact ih (x :: ys) j' hj'

private theorem readCallVRetValsAux_getElem' (rb' : MachineRegs) :
    ∀ (i n k : Nat) (hk : k < n),
      (readCallVRetValsAux rb' i n)[k]'(by rw [length_readCallVRetValsAux]; exact hk) =
        .v128 (rb'.readVReg128 (BitVec.ofNat 5 (i + k)))
  | _, 0, _, hk => by omega
  | i, n + 1, 0, _ => by rfl
  | i, n + 1, k + 1, hk => by
      have hk' : k < n := by omega
      have hadd : i + 1 + k = i + (k + 1) := by omega
      simpa [readCallVRetValsAux, hadd] using readCallVRetValsAux_getElem' rb' (i + 1) n k hk'

private theorem readCallRetValsAll_length' {rb' : MachineRegs} {rc vrc : Nat} (hrc : rc ≤ 2) :
    (readCallRetValsAll rb' rc vrc).length = rc + vrc := by
  cases vrc with
  | zero => simpa [readCallRetValsAll] using readCallRetVals_length hrc
  | succ k => simp [readCallRetValsAll, readCallRetVals_length hrc, length_readCallVRetValsAux]

private theorem readCallRetValsAll_getElem_left' {rb' : MachineRegs} {rc vrc j : Nat}
    (hrc : rc ≤ 2) (hj : j < rc) :
    (readCallRetValsAll rb' rc vrc)[j]'(by rw [readCallRetValsAll_length' hrc]; omega) =
      (readCallRetVals rb' rc)[j]'(by rw [readCallRetVals_length hrc]; exact hj) := by
  cases vrc with
  | zero => rfl
  | succ _ => exact List.getElem_append_left (by rw [readCallRetVals_length hrc]; exact hj)

private theorem readCallRetValsAll_getElem_right' {rb' : MachineRegs} {rc vrc m : Nat}
    (hrc : rc ≤ 2) (hm : m < vrc) :
    (readCallRetValsAll rb' rc vrc)[rc + m]'(by rw [readCallRetValsAll_length' hrc]; omega) =
      .v128 (rb'.readVReg128 (BitVec.ofNat 5 m)) := by
  cases vrc with
  | zero => omega
  | succ k =>
    have hright : (readCallRetVals rb' rc ++ readCallVRetValsAux rb' 0 (k + 1))[rc + m]'(by
        rw [List.length_append, readCallRetVals_length hrc, length_readCallVRetValsAux]; omega) =
        (readCallVRetValsAux rb' 0 (k + 1))[rc + m - (readCallRetVals rb' rc).length]'(by
          rw [readCallRetVals_length hrc, length_readCallVRetValsAux]; omega) :=
      List.getElem_append_right (by rw [readCallRetVals_length hrc]; omega)
    have hsub : rc + m - (readCallRetVals rb' rc).length = m := by
      rw [readCallRetVals_length hrc]; omega
    exact hright.trans (by simpa [hsub] using readCallVRetValsAux_getElem' rb' 0 (k + 1) m hm)

private theorem bindCallVRetRegsAux_meta' :
    ∀ {i base n : Nat} {st st' : FnLiftState},
      bindCallVRetRegsAux i base n st = some st' →
      st'.revOps = st.revOps ∧ st'.nextId = st.nextId ∧ st'.slots = st.slots
  | _, _, 0, _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | i, base, n + 1, st, st', h => by
      unfold bindCallVRetRegsAux at h
      cases hw : st.writeVreg (BitVec.ofNat 5 i) base with
      | none => simp [hw, bind, Option.bind] at h
      | some st1 =>
        simp only [hw, bind, Option.bind] at h
        obtain ⟨h1, h2, h3, _, _, _⟩ := fnWriteVreg_meta hw
        obtain ⟨h1', h2', h3'⟩ := bindCallVRetRegsAux_meta' h
        exact ⟨h1'.trans h1, h2'.trans h2, h3'.trans h3⟩

private theorem bindCallRetRegs_meta' {st st' : FnLiftState} {retBase retCount vretCount : Nat}
    (h : bindCallRetRegs st retBase retCount vretCount = some st') :
    st'.revOps = st.revOps ∧ st'.nextId = st.nextId ∧ st'.slots = st.slots := by
  cases vretCount with
  | zero =>
    unfold bindCallRetRegs at h
    rcases retCount with _ | _ | _ | _
    · cases h; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3, _, _⟩ := fnWriteGpr_meta h; exact ⟨h1, h2, h3⟩
    · cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0, bind, Option.bind] at h
      | some st1 =>
        simp only [hw0, bind, Option.bind] at h
        obtain ⟨h1, h2, h3, _, _⟩ := fnWriteGpr_meta h
        obtain ⟨h1', h2', h3', _, _⟩ := fnWriteGpr_meta hw0
        exact ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩
    · cases h
  | succ _ =>
    unfold bindCallRetRegs at h
    rcases retCount with _ | _ | _ | _
    · exact bindCallVRetRegsAux_meta' h
    · cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0, bind, Option.bind] at h
      | some st1 =>
        simp only [hw0, bind, Option.bind] at h
        obtain ⟨h1, h2, h3, _, _⟩ := fnWriteGpr_meta hw0
        obtain ⟨h1', h2', h3'⟩ := bindCallVRetRegsAux_meta' h
        exact ⟨h1'.trans h1, h2'.trans h2, h3'.trans h3⟩
    · cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0, bind, Option.bind] at h
      | some st1 =>
        simp only [hw0, bind, Option.bind] at h
        cases hw1 : st1.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64) with
        | none => simp [hw1] at h
        | some st2 =>
          simp only [hw1] at h
          obtain ⟨h1, h2, h3, _, _⟩ := fnWriteGpr_meta hw0
          obtain ⟨h1', h2', h3', _, _⟩ := fnWriteGpr_meta hw1
          obtain ⟨h1'', h2'', h3''⟩ := bindCallVRetRegsAux_meta' h
          exact ⟨h1''.trans (h1'.trans h1), h2''.trans (h2'.trans h2), h3''.trans (h3'.trans h3)⟩
    · cases h

private theorem bindCallVRetRegsAux_stateRel' {pl : LinkPlacement} {lay : FrameLayout}
    {rb0 : MachineRegs} {env : List Val} {rb' : MachineRegs} {atomBase : BitVec 64} :
    ∀ {i base n : Nat} {st st' : FnLiftState},
      FnStateRel pl lay rb0 st env rb' atomBase →
      bindCallVRetRegsAux i base n st = some st' →
      base + n ≤ st.nextId →
      (∀ k, k < n →
        envGet env (toDeBruijn st.nextId (base + k)) =
          .v128 (rb'.readVReg128 (BitVec.ofNat 5 (i + k)))) →
      FnStateRel pl lay rb0 st' env rb' atomBase
  | _, _, 0, _, _, hrel, h, _, _ => by cases h; exact hrel
  | i, base, n + 1, st, st', hrel, h, hle, hget => by
      unfold bindCallVRetRegsAux at h
      cases hw : st.writeVreg (BitVec.ofNat 5 i) base with
      | none => simp [hw, bind, Option.bind] at h
      | some st1 =>
        simp only [hw, bind, Option.bind] at h
        obtain ⟨_, hn1, _, _, _, _⟩ := fnWriteVreg_meta hw
        have hrel1 := fnWriteVreg_stateRel_same' hrel hw (by omega) (by simpa using hget 0 (by omega))
        refine bindCallVRetRegsAux_stateRel' hrel1 h (by omega) fun k hk => ?_
        rw [hn1]
        have h1 : base + 1 + k = base + (k + 1) := by omega
        have h2 : i + 1 + k = i + (k + 1) := by omega
        rw [h1, h2]; exact hget (k + 1) (by omega)

private theorem bindCallRetRegs_stateRel' {pl : LinkPlacement} {lay : FrameLayout}
    {rb0 : MachineRegs} {env : List Val} {rb' : MachineRegs} {atomBase : BitVec 64}
    {st st' : FnLiftState} {retBase retCount vretCount : Nat}
    (hret_le : retCount ≤ 2)
    (hrel : FnStateRel pl lay rb0 st env rb' atomBase)
    (hbind : bindCallRetRegs st retBase retCount vretCount = some st')
    (hle : retBase + (retCount + vretCount) ≤ st.nextId)
    (hgetGpr : ∀ (j : Nat) (hj : j < retCount),
      envGet env (toDeBruijn st.nextId (retBase + j)) =
        (readCallRetVals rb' retCount)[j]'(by rw [readCallRetVals_length hret_le]; exact hj))
    (hgetV : ∀ (m : Nat), m < vretCount →
      envGet env (toDeBruijn st.nextId (retBase + retCount + m)) =
        .v128 (rb'.readVReg128 (BitVec.ofNat 5 m))) :
    FnStateRel pl lay rb0 st' env rb' atomBase := by
  have hstepGpr : ∀ {stG : FnLiftState},
      (match (generalizing := false) retCount with
       | 0 => some st
       | 1 => st.writeGpr (.gpr 0#5) (.ssa retBase .i64)
       | 2 => do
           let st4 ← st.writeGpr (.gpr 0#5) (.ssa retBase .i64)
           st4.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64)
       | _ => none) = some stG →
      FnStateRel pl lay rb0 stG env rb' atomBase ∧ stG.nextId = st.nextId := by
    intro stG hG
    revert hret_le hle hgetGpr
    rcases retCount with _ | _ | _ | _
    · intro _ _ _; cases hG; exact ⟨hrel, rfl⟩
    · intro _ hle hgetGpr
      have hget0 : envGet env (toDeBruijn st.nextId retBase) = .i64 rb'.x0 := by
        simpa [readCallRetVals] using hgetGpr 0 (by omega)
      have hw0' := fnWriteGpr_stateRel (v := rb'.x0) hrel hG (by dsimp [symValWf]; omega) hget0
      have hrb_id : rb'.writeReg64 (.gpr 0#5) rb'.x0 = rb' := by cases rb'; rfl
      rw [hrb_id] at hw0'; exact ⟨hw0', (fnWriteGpr_meta hG).2.1⟩
    · intro _ hle hgetGpr
      cases hw0r : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0r, bind, Option.bind] at hG
      | some st4 =>
        simp only [hw0r, bind, Option.bind] at hG
        have hget0 : envGet env (toDeBruijn st.nextId retBase) = .i64 rb'.x0 := by
          simpa [readCallRetVals] using hgetGpr 0 (by omega)
        have hw0' := fnWriteGpr_stateRel (v := rb'.x0) hrel hw0r (by dsimp [symValWf]; omega) hget0
        have hrb_id0 : rb'.writeReg64 (.gpr 0#5) rb'.x0 = rb' := by cases rb'; rfl
        rw [hrb_id0] at hw0'
        obtain ⟨_, hn4, _, _, _⟩ := fnWriteGpr_meta hw0r
        have hget1 : envGet env (toDeBruijn st4.nextId (retBase + 1)) = .i64 rb'.x1 := by
          rw [hn4]; simpa [readCallRetVals] using hgetGpr 1 (by omega)
        have hw1' := fnWriteGpr_stateRel (v := rb'.x1) hw0' hG (by dsimp [symValWf]; omega) hget1
        have hrb_id1 : rb'.writeReg64 (.gpr 1#5) rb'.x1 = rb' := by cases rb'; rfl
        rw [hrb_id1] at hw1'; exact ⟨hw1', (fnWriteGpr_meta hG).2.1.trans hn4⟩
    · intro hret_le _ _; omega
  cases vretCount with
  | zero => exact (hstepGpr hbind).1
  | succ k =>
    have hstepV : ∀ {stG : FnLiftState},
        FnStateRel pl lay rb0 stG env rb' atomBase → stG.nextId = st.nextId →
        bindCallVRetRegsAux 0 (retBase + retCount) (k + 1) stG = some st' →
        FnStateRel pl lay rb0 st' env rb' atomBase := by
      intro stG hrelG hnG hbv
      refine bindCallVRetRegsAux_stateRel' hrelG hbv (by rw [hnG]; omega) fun m hm => ?_
      rw [hnG]; simpa using hgetV m hm
    unfold bindCallRetRegs at hbind
    rcases retCount with _ | _ | _ | _
    · exact hstepV hrel rfl hbind
    · cases hw0r : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0r, bind, Option.bind] at hbind
      | some stG =>
        simp only [hw0r, bind, Option.bind] at hbind
        obtain ⟨hrelG, hnG⟩ := hstepGpr hw0r; exact hstepV hrelG hnG hbind
    · cases hw0r : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0r, bind, Option.bind] at hbind
      | some st4 =>
        simp only [hw0r, bind, Option.bind] at hbind
        cases hw1r : st4.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64) with
        | none => simp [hw1r] at hbind
        | some stG =>
          simp only [hw1r] at hbind
          obtain ⟨hrelG, hnG⟩ := hstepGpr (stG := stG) (by simp [hw0r, hw1r, bind, Option.bind])
          exact hstepV hrelG hnG hbind
    · omega

private def finishCallOp' (st1 : FnLiftState) (op : Op) (retCount : Nat)
    (flavor : AbiFlavor := .sysv) (preserveDMask : BitVec 8 := 0#8) (vretCount : Nat := 0) :
    Option FnLiftState :=
  let (retBase, st2) := st1.pushCallOp op (retCount + vretCount)
  let st3 := st2.clobberForCall flavor preserveDMask
  bindCallRetRegs st3 retBase retCount vretCount

private theorem finishCallOp_meta' {st1 st' : FnLiftState} {op : Op} {retCount : Nat}
    {flavor : AbiFlavor} {preserveDMask : BitVec 8} {vretCount : Nat}
    (hlift : finishCallOp' st1 op retCount flavor preserveDMask vretCount = some st') :
    let st3 := (st1.pushCallOp op (retCount + vretCount)).2.clobberForCall flavor preserveDMask
    ∃ dPres,
      st3.revOps = dPres ++ (op :: st1.revOps) ∧
      st'.revOps = dPres ++ (op :: st1.revOps) ∧
      st'.nextId = st3.nextId ∧
      st1.nextId + (retCount + vretCount) ≤ st3.nextId ∧
      st'.slots = st1.slots := by
  let st2 := (st1.pushCallOp op (retCount + vretCount)).2
  let st3 := st2.clobberForCall flavor preserveDMask
  obtain ⟨dPres, hPresRev, hPresLe, hPresSlots, _, _, _, _⟩ :=
    clobberForCall_meta st2 flavor preserveDMask
  obtain ⟨h1, h2, h3⟩ := bindCallRetRegs_meta' hlift
  exact ⟨dPres, hPresRev, h1.trans hPresRev, h2, hPresLe, h3.trans hPresSlots⟩

private theorem finishCallOp_afterCall' {pl : LinkPlacement} {lay : FrameLayout}
    {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {st1 st' : FnLiftState} {op : Op} {retCount vretCount : Nat}
    {flavor : AbiFlavor} {preserveDMask : BitVec 8}
    {env1 : List Val} {rb rb' : MachineRegs} {dPres opsTail : List Op}
    {P : SepProp} {k : List Val → SepProp → Prop}
    (hret_le : retCount ≤ 2)
    (hrel1 : FnStateRel pl lay rb0 st1 env1 rb atomBase)
    (hcs : CalleeSavedPreservedFor flavor rb rb')
    (hlift : finishCallOp' st1 op retCount flavor preserveDMask vretCount = some st')
    (hrev3 : ((st1.pushCallOp op (retCount + vretCount)).2.clobberForCall flavor preserveDMask).revOps =
      dPres ++ (op :: st1.revOps))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (dPres.reverse ++ opsTail)
      ((readCallRetValsAll rb' retCount vretCount).reverse ++ env1) P k) :
    ∃ env3,
      FnStateRel pl lay rb0 st' env3 rb' atomBase ∧
      (∀ id, id < st1.nextId →
        envGet env3 (toDeBruijn st'.nextId id) = envGet env1 (toDeBruijn st1.nextId id)) ∧
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env3 P k := by
  let retVals := readCallRetValsAll rb' retCount vretCount
  have hrlen : retVals.length = retCount + vretCount := readCallRetValsAll_length' hret_le
  obtain ⟨_, _, _, hnext', hle3, _⟩ := finishCallOp_meta' hlift
  obtain ⟨env3, hrel3, hpres23, hwp3⟩ :=
    fnClobberForCall_preserveD_exec (op := op) hrel1 hcs hrlen hrev3 hwp
  let st3 := (st1.pushCallOp op (retCount + vretCount)).2.clobberForCall flavor preserveDMask
  have hpres12 : ∀ id, id < st1.nextId →
      envGet (retVals.reverse ++ env1) (toDeBruijn (st1.nextId + (retCount + vretCount)) id) =
        envGet env1 (toDeBruijn st1.nextId id) := by
    intro id hid
    have hge : retVals.reverse.length ≤ toDeBruijn (st1.nextId + (retCount + vretCount)) id := by
      simp [toDeBruijn, hrlen]; omega
    have hsub : toDeBruijn (st1.nextId + (retCount + vretCount)) id - retVals.reverse.length =
        toDeBruijn st1.nextId id := by
      simp [toDeBruijn, hrlen]; omega
    rw [envGet_append_right_unw _ _ _ hge, hsub]
  have hpres13 : ∀ id, id < st1.nextId →
      envGet env3 (toDeBruijn st'.nextId id) = envGet env1 (toDeBruijn st1.nextId id) := fun id hid => by
    rw [hnext']; exact (hpres23 id (by omega)).trans (hpres12 id hid)
  have hget_ret : ∀ (j : Nat) (hj : j < retVals.length),
      envGet env3 (toDeBruijn st3.nextId (st1.nextId + j)) = retVals[j] := by
    intro j hj
    rw [hpres23 (st1.nextId + j) (by omega)]
    have hdb : toDeBruijn (st1.nextId + (retCount + vretCount)) (st1.nextId + j) =
        retVals.length - 1 - j := by simp [toDeBruijn, hrlen]; omega
    rw [hdb]; exact envGet_reverse_append_idx' retVals env1 j hj
  have hrel' : FnStateRel pl lay rb0 st' env3 rb' atomBase := by
    refine bindCallRetRegs_stateRel' hret_le hrel3 hlift hle3 ?_ ?_
    · intro j hj; exact (hget_ret j (by omega)).trans (readCallRetValsAll_getElem_left' hret_le hj)
    · intro m hm; rw [Nat.add_assoc]
      exact (hget_ret (retCount + m) (by omega)).trans (readCallRetValsAll_getElem_right' hret_le hm)
  exact ⟨env3, hrel', hpres13, hwp3⟩

private theorem wpOpStep_call_unpack' {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {symId : SymId} {argDbs : List Nat} {retCount vretCount : Nat}
    {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (h : wpOpStep callees allocaBase (.call symId argDbs retCount vretCount) env P k) :
    ∃ (spec : IRCallSpec) (R : SepProp),
      callees.hasCall symId spec ∧
      (P ⊢ spec.pre (envGetList env argDbs) ∗ R) ∧
      (∀ retVals, retValsValid retCount vretCount retVals →
        k (retVals.reverse ++ env) (spec.post (envGetList env argDbs) retVals ∗ R)) := by
  cases vretCount with
  | zero =>
    rcases h with ⟨spec, R, hcall, hpre, hpost⟩
    exact ⟨spec, R, hcall, hpre, fun rv hvalid => hpost rv hvalid.1 hvalid.2⟩
  | succ _ => exact h

private theorem wpOpStep_callIndirect_unpack' {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {target : VarId} {args : List VarId} {retCount : Nat} {isSret : Bool}
    {vargCount vretCount : Nat}
    {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (h : wpOpStep callees allocaBase (.callIndirect target args retCount isSret vargCount vretCount) env P k) :
    ∃ (spec : IRCallSpec) (R : SepProp),
      callees.hasCallAddr (envGet env target).as64 spec ∧
      spec.isSret = isSret ∧
      ((vargCount = 0 ∧ vretCount = 0) ∨ (spec.vargCount = vargCount ∧ spec.vretCount = vretCount)) ∧
      (P ⊢ spec.pre (envGetList env args) ∗ R) ∧
      (∀ retVals, retValsValid retCount vretCount retVals →
        k (retVals.reverse ++ env) (spec.post (envGetList env args) retVals ∗ R)) := by
  cases vargCount with
  | zero =>
    cases vretCount with
    | zero =>
      rcases h with ⟨spec, R, hcall, hsret, hpre, hpost⟩
      exact ⟨spec, R, hcall, hsret, Or.inl ⟨rfl, rfl⟩, hpre, fun rv hvalid => hpost rv hvalid.1 hvalid.2⟩
    | succ _ =>
      rcases h with ⟨spec, R, hcall, hsret, hvarg, hvret, hpre, hpost⟩
      exact ⟨spec, R, hcall, hsret, Or.inr ⟨hvarg, hvret⟩, hpre, hpost⟩
  | succ _ =>
    rcases h with ⟨spec, R, hcall, hsret, hvarg, hvret, hpre, hpost⟩
    exact ⟨spec, R, hcall, hsret, Or.inr ⟨hvarg, hvret⟩, hpre, hpost⟩

private theorem liftFnInst_call26_unwind_core {onExit : ProcessOutcome → Prop}
    {callUnwind tailUnwind onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {symId : SymId} {target : TargetRef} {argCount retCount : Nat} {preserveDMask : BitVec 8}
    {addend : Int} {vargCount vretCount : Nat}
    {st st1 st' : FnLiftState} {argDbs : List Nat} {delta opsTail : List Op}
    {env : List Val} {rb : MachineRegs} {r : RelocSite}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvUnwindTailSpOn onExit callUnwind tailUnwind atom pl ctx lay.maxCalleeStack
      (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp
      symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ onUnwind pc'))
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ onUnwind pc') ⊢ |==> post pc')
    (hlive : liveOff off)
    (harg_le : argCount ≤ 8) (hret_le : retCount ≤ 2)
    (hreloc : relocSiteAt atom.relocs off = some r)
    (hrkind : r.kind = .call26) (hradd : r.addend = addend) (hva : validCallAddend target addend = true) (hrtgt : r.target = target)
    (hw0 : (word32OfBytesLE atom.bytes off &&& 0xfc000000#32) = 0x94000000#32)
    (hsym_sig : symSigs[symId]? = some (effectiveCallTarget target addend, argCount, retCount))
    (hsym_simd : symSimdSigOf symSimdSigs symId = (vargCount, vretCount))
    (hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize))
    (prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
      valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount (envGetList env' argDbs)))
    (hlift : finishCallOp' st1 (.call symId argDbs retCount vretCount) retCount flavor preserveDMask vretCount = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  let callOp : Op := .call symId argDbs retCount vretCount
  obtain ⟨dPres, hrev3, hrev', _, _, hslots'⟩ := finishCallOp_meta' hlift
  have hdeq : delta = (dPres ++ [callOp]) ++ prA.delta :=
    List.append_cancel_right (hrev.symm.trans (by rw [hrev', prA.revOps_eq]; simp [callOp, List.append_assoc]))
  subst hdeq
  rw [List.reverse_append, List.append_assoc] at hwp
  obtain ⟨env1, hrel1, hpres01, hvm, hwp1⟩ := fnPureRun_exec prA prA.revOps_eq hrel hwp
  rw [List.reverse_append, List.append_assoc] at hwp1
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
  refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
  obtain ⟨irSpec, R, hhasCall, hpre_ir, hpost_ir⟩ := wpOpStep_call_unpack' hwp1
  obtain ⟨hundef_tgt, abiSpec, hx30, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
    hcallees.call26_ok off symId (effectiveCallTarget target addend) target addend argCount retCount irSpec
      hlive hhasCall hsym_sig rfl hva ⟨r, hreloc, hrkind, hradd, hrtgt⟩ harg_le hret_le
  rw [hsym_simd] at hpre_bridge hpost_bridge
  dsimp only at hpre_bridge hpost_bridge
  have hrb_sp_eq : rb.sp = rb0.sp - BitVec.ofNat 64 lay.frameSize := by
    rw [hrel.sp_eq, hsp_eq_off, BitVec.ofInt_neg, Int.ofNat_eq_natCast,
        BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  have hsp_align := fnStateRel_rb_sp_align16 hrel
  have hundef : pl.isUndefWeakTarget r.target = false := by rw [hrtgt]; exact hundef_tgt
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.pre rb ∗
      (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) := by
    rw [← hrb_sp_eq]
    have hpriv1 : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
      rw [prA.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
    have hpre_all : P ⊢ abiSpec.pre rb ∗ R :=
      Entails.trans hpre_ir (sepConj_mono_left R (hpre_bridge rb _ hrb_sp_eq hvm))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv1 hpre_all)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_atom_call26_addend_unwind_frameX30 hx30 hctx hreloc hrkind hundef hw0 hatom_align
    hsp_align hneed (by rw [hrtgt, hradd]; exact hok) (fun rb' hcs => ?_) (fun pc' => ?_)
  · let retVals := readCallRetValsAll rb' retCount vretCount
    obtain ⟨env3, hrel', hpres13, hwp3⟩ :=
      finishCallOp_afterCall' hret_le hrel1 hcs hlift hrev3
        (hpost_ir retVals (readCallRetValsAll_retValsValid hret_le))
    have hpriv2 : framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) := by
      rw [hslots']; exact framePrivateOwn_mono_env hpres13 hrel1.slots_wf
    have hpost_rw : ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.post rb rb' ∗
        (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) ⊢
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) ∗
        (irSpec.post (envGetList env1 argDbs) retVals ∗ R) := by
      rw [hrb_sp_eq]
      have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs
      refine Entails.trans (Entails.of_eq (show
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          abiSpec.post rb rb' ∗ (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) =
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ (abiSpec.post rb rb' ∗ R)
        by sep_perm)) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono hpriv2 (sepConj_mono_left R hpb))))
    rw [atomOff_add4]
    exact Reaches.conseq hpost_rw (fun _ => Entails.rfl) (hcont env3 _ rb' hrel' hwp3)
  · rw [hrb_sp_eq]
    exact call_unwind_remerge_bupd hvalid hrel.sp_bound hCallUnw hUnwindPost

private theorem liftFnInst_selfCall_unwind_core {onExit : ProcessOutcome → Prop}
    {callUnwind tailUnwind onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {imm : BitVec 64} {symId : SymId} {argCount retCount : Nat} {preserveDMask : BitVec 8}
    {vargCount vretCount : Nat}
    {st st1 st' : FnLiftState} {argDbs : List Nat} {delta opsTail : List Op}
    {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvUnwindTailSpOn onExit callUnwind tailUnwind atom pl ctx lay.maxCalleeStack
      (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp
      symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ onUnwind pc'))
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ onUnwind pc') ⊢ |==> post pc')
    (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.bl imm))
    (hzero : BitVec.ofNat 64 off + imm = 0#64)
    (harg_le : argCount ≤ 8) (hret_le : retCount ≤ 2)
    (hsym_sig : symSigs[symId]? = some (.atom atom.id 0, argCount, retCount))
    (hsym_simd : symSimdSigOf symSimdSigs symId = (vargCount, vretCount))
    (hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize))
    (prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
      valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount (envGetList env' argDbs)))
    (hlift : finishCallOp' st1 (.call symId argDbs retCount vretCount) retCount flavor preserveDMask vretCount = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  let callOp : Op := .call symId argDbs retCount vretCount
  obtain ⟨dPres, hrev3, hrev', _, _, hslots'⟩ := finishCallOp_meta' hlift
  have hdeq : delta = (dPres ++ [callOp]) ++ prA.delta :=
    List.append_cancel_right (hrev.symm.trans (by rw [hrev', prA.revOps_eq]; simp [callOp, List.append_assoc]))
  subst hdeq
  rw [List.reverse_append, List.append_assoc] at hwp
  obtain ⟨env1, hrel1, hpres01, hvm, hwp1⟩ := fnPureRun_exec prA prA.revOps_eq hrel hwp
  rw [List.reverse_append, List.append_assoc] at hwp1
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
  refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
  obtain ⟨irSpec, R, hhasCall, hpre_ir, hpost_ir⟩ := wpOpStep_call_unpack' hwp1
  obtain ⟨abiSpec, hx30, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
    hcallees.selfCall_ok off symId argCount retCount irSpec hhasCall hsym_sig hnone
      hoff_align hoff_bound ⟨imm, hdec⟩ harg_le hret_le
  rw [hsym_simd] at hpre_bridge hpost_bridge
  dsimp only at hpre_bridge hpost_bridge
  have hrb_sp_eq : rb.sp = rb0.sp - BitVec.ofNat 64 lay.frameSize := by
    rw [hrel.sp_eq, hsp_eq_off, BitVec.ofInt_neg, Int.ofNat_eq_natCast,
        BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  have hsp_align := fnStateRel_rb_sp_align16 hrel
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.pre rb ∗
      (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) := by
    rw [← hrb_sp_eq]
    have hpriv1 : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
      rw [prA.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
    have hpre_all : P ⊢ abiSpec.pre rb ∗ R :=
      Entails.trans hpre_ir (sepConj_mono_left R (hpre_bridge rb _ hrb_sp_eq hvm))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv1 hpre_all)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  have htarget : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + imm = pl.atomAddr atom.id := by
    rw [BitVec.add_assoc, hzero, BitVec.add_zero]
  refine step_atom_bl_noReloc_unwind_frameX30 hx30 hctx hoff_align hoff_bound hnone hatom_align hdec
    htarget hsp_align hneed hok (fun rb' hcs => ?_) (fun pc' => ?_)
  · let retVals := readCallRetValsAll rb' retCount vretCount
    obtain ⟨env3, hrel', hpres13, hwp3⟩ :=
      finishCallOp_afterCall' hret_le hrel1 hcs hlift hrev3
        (hpost_ir retVals (readCallRetValsAll_retValsValid hret_le))
    have hpriv2 : framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) := by
      rw [hslots']; exact framePrivateOwn_mono_env hpres13 hrel1.slots_wf
    have hpost_rw : ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.post rb rb' ∗
        (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) ⊢
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) ∗
        (irSpec.post (envGetList env1 argDbs) retVals ∗ R) := by
      rw [hrb_sp_eq]
      have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs
      refine Entails.trans (Entails.of_eq (show
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          abiSpec.post rb rb' ∗ (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) =
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ (abiSpec.post rb rb' ∗ R)
        by sep_perm)) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono hpriv2 (sepConj_mono_left R hpb))))
    rw [atomOff_add4]
    exact Reaches.conseq hpost_rw (fun _ => Entails.rfl) (hcont env3 _ rb' hrel' hwp3)
  · rw [hrb_sp_eq]
    exact call_unwind_remerge_bupd hvalid hrel.sp_bound hCallUnw hUnwindPost

private theorem liftFnInst_blr_unwind_core {onExit : ProcessOutcome → Prop}
    {callUnwind onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {flavor : AbiFlavor}
    {off : Nat} {rn : Reg} {argCount retCount : Nat} {preserveDMask : BitVec 8} {isSret : Bool}
    {vargCount vretCount : Nat}
    {st st2 st' : FnLiftState} {targetId : Nat} {argIds : List Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallAddr : CalleeAddrUnwindOk onExit callUnwind ctx lay.maxCalleeStack callees.hasCallAddr flavor)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ onUnwind pc'))
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ onUnwind pc') ⊢ |==> post pc')
    (ha : off % 4 = 0) (hb : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn))
    (harg_le : argCount ≤ 8) (hret_le : retCount ≤ 2)
    (hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize))
    (prTA : FnPureRun pl lay callees rb0 st st2 rb (fun env2 =>
      envGet env2 (toDeBruijn st2.nextId targetId) = .i64 (rb.readReg64 rn) ∧
      valsMatchCallArgsAll isSret rb argCount vargCount (envGetList env2 (argIds.map (toDeBruijn st2.nextId)))))
    (hlift : finishCallOp' st2
      (.callIndirect (toDeBruijn st2.nextId targetId) (argIds.map (toDeBruijn st2.nextId)) retCount isSret vargCount vretCount)
      retCount flavor preserveDMask vretCount = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  let dbTarget := toDeBruijn st2.nextId targetId
  let dbArgs := argIds.map (toDeBruijn st2.nextId)
  let callOp : Op := .callIndirect dbTarget dbArgs retCount isSret vargCount vretCount
  obtain ⟨dPres, hrev3, hrev', _, _, hslots'⟩ := finishCallOp_meta' hlift
  have hdeq : delta = (dPres ++ [callOp]) ++ prTA.delta :=
    List.append_cancel_right (hrev.symm.trans (by rw [hrev', prTA.revOps_eq]; simp [List.append_assoc, callOp, dbTarget, dbArgs]))
  subst hdeq
  rw [List.reverse_append, List.append_assoc] at hwp
  obtain ⟨env2, hrel2, hpres02, ⟨htgt_val, hvm0⟩, hwp2⟩ :=
    fnPureRun_exec prTA prTA.revOps_eq hrel hwp
  rw [List.reverse_append, List.append_assoc] at hwp2
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp2
  refine wpOps_step_reaches4 hwp2 fun P hwp2 => ?_
  obtain ⟨irSpec, R, hhasCall, hsret, hsimd, hpre_ir, hpost_ir⟩ := wpOpStep_callIndirect_unpack' hwp2
  have htgt_as64 : (envGet env2 dbTarget).as64 = rb.readReg64 rn := by rw [htgt_val]
  rw [htgt_as64] at hhasCall
  have hvm : valsMatchCallArgsAll irSpec.isSret rb argCount vargCount (envGetList env2 dbArgs) := by
    rw [hsret]; exact hvm0
  have hcall_spec :
      ∃ abiSpec : AbiSpec,
        abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ lay.maxCalleeStack ∧
        UnwindAbiCallOk onExit callUnwind (rb.readReg64 rn) ctx abiSpec flavor ∧
        (∀ rb' argVals, valsMatchCallArgsAll irSpec.isSret rb' argCount vargCount argVals →
          irSpec.pre argVals ⊢ abiSpec.pre rb') ∧
        (∀ rb' rb'' argVals, valsMatchCallArgsAll irSpec.isSret rb' argCount vargCount argVals →
          CalleeSavedPreservedFor flavor rb' rb'' →
          abiSpec.post rb' rb'' ⊢ irSpec.post argVals (readCallRetValsAll rb'' retCount vretCount)) := by
    rcases hsimd with ⟨rfl, rfl⟩ | ⟨hvarg, hvret⟩
    · obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩ :=
        hcallAddr.apply_zero hhasCall harg_le hret_le
      exact ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩
    · obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost, _⟩ :=
        hcallAddr (rb.readReg64 rn) argCount retCount irSpec hhasCall harg_le hret_le
      rw [hvarg] at hpre hpost; rw [hvret] at hpost
      exact ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩
  obtain ⟨abiSpec, hx30, hneed, hok, hpre_bridge, hpost_bridge⟩ := hcall_spec
  have hrb_sp_eq : rb.sp = rb0.sp - BitVec.ofNat 64 lay.frameSize := by
    rw [hrel.sp_eq, hsp_eq_off, BitVec.ofInt_neg, Int.ofNat_eq_natCast,
        BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  have hsp_align := fnStateRel_rb_sp_align16 hrel
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.pre rb ∗
      (framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) := by
    rw [← hrb_sp_eq]
    have hpriv2 : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) := by
      rw [prTA.slots_eq]; exact framePrivateOwn_mono_env hpres02 hrel.slots_wf
    have hpre_all : P ⊢ abiSpec.pre rb ∗ R :=
      Entails.trans hpre_ir (sepConj_mono_left R (hpre_bridge rb _ hvm))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv2 hpre_all)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_atom_blr_unwind_frameX30 hx30 hctx ha hb hnone hatom_align hdec rfl
    hsp_align hneed hok (fun rb' hcs => ?_) (fun pc' => ?_)
  · let retVals := readCallRetValsAll rb' retCount vretCount
    obtain ⟨env3, hrel', hpres23, hwp3⟩ :=
      finishCallOp_afterCall' hret_le hrel2 hcs hlift hrev3
        (hpost_ir retVals (readCallRetValsAll_retValsValid hret_le))
    have hpriv3 : framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) := by
      rw [hslots']; exact framePrivateOwn_mono_env hpres23 hrel2.slots_wf
    have hpost_rw : ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.post rb rb' ∗
        (framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) ⊢
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) ∗
        (irSpec.post (envGetList env2 dbArgs) retVals ∗ R) := by
      rw [hrb_sp_eq]
      have hpb := hpost_bridge rb rb' _ hvm hcs
      refine Entails.trans (Entails.of_eq (show
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          abiSpec.post rb rb' ∗ (framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) =
        ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ (abiSpec.post rb rb' ∗ R)
        by sep_perm)) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono hpriv3 (sepConj_mono_left R hpb))))
    rw [atomOff_add4]
    exact Reaches.conseq hpost_rw (fun _ => Entails.rfl) (hcont env3 _ rb' hrel' hwp3)
  · rw [hrb_sp_eq]
    exact call_unwind_remerge_bupd hvalid hrel.sp_bound hCallUnw hUnwindPost

private theorem wpOpStep_suffix' {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {op : Op} {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (h : wpOpStep callees allocaBase op env P k) :
    wpOpStep callees allocaBase op env P (fun env' P' => (∃ pref : List Val, env' = pref ++ env) ∧ k env' P') := by
  cases op with
  | pure _ _ => exact ⟨⟨[_], rfl⟩, h⟩
  | undef64 => intro v; exact ⟨⟨[_], rfl⟩, h v⟩
  | load _ _ _ _ => rcases h with ⟨dq, bs, R, h1, h2, h3⟩; exact ⟨dq, bs, R, h1, h2, ⟨⟨[_], rfl⟩, h3⟩⟩
  | loadPair64 _ => rcases h with ⟨dq, b1, b2, R, h1, h2, h3, h4⟩; exact ⟨dq, b1, b2, R, h1, h2, h3, ⟨⟨[_, _], rfl⟩, h4⟩⟩
  | loadD _ => rcases h with ⟨dq, bs, R, h1, h2, h3⟩; exact ⟨dq, bs, R, h1, h2, ⟨⟨[_], rfl⟩, h3⟩⟩
  | loadQ _ => rcases h with ⟨dq, bs, R, h1, h2, h3⟩; exact ⟨dq, bs, R, h1, h2, ⟨⟨[_], rfl⟩, h3⟩⟩
  | loadPairQ _ => rcases h with ⟨dq, b1, b2, R, h1, h2, h3, h4⟩; exact ⟨dq, b1, b2, R, h1, h2, h3, ⟨⟨[_, _], rfl⟩, h4⟩⟩
  | loadVecN _ _ _ => rcases h with ⟨dq, bs, R, h1, h2, h3⟩; exact ⟨dq, bs, R, h1, h2, ⟨⟨_, rfl⟩, h3⟩⟩
  | store _ _ _ => rcases h with ⟨R, h1, h2⟩; exact ⟨R, h1, ⟨⟨[], rfl⟩, h2⟩⟩
  | storePair64 _ _ _ => rcases h with ⟨R, h1, h2⟩; exact ⟨R, h1, ⟨⟨[], rfl⟩, h2⟩⟩
  | storeD _ _ => rcases h with ⟨R, h1, h2⟩; exact ⟨R, h1, ⟨⟨[], rfl⟩, h2⟩⟩
  | storeQ _ _ => rcases h with ⟨R, h1, h2⟩; exact ⟨R, h1, ⟨⟨[], rfl⟩, h2⟩⟩
  | storePairQ _ _ _ => rcases h with ⟨R, h1, h2⟩; exact ⟨R, h1, ⟨⟨[], rfl⟩, h2⟩⟩
  | storeVecN _ _ _ => rcases h with ⟨R, h1, h2⟩; exact ⟨R, h1, ⟨⟨[], rfl⟩, h2⟩⟩
  | loadAtomic _ _ _ => rcases h with ⟨h0, dq, bs, R, h1, h2, h3⟩; exact ⟨h0, dq, bs, R, h1, h2, ⟨⟨[_], rfl⟩, h3⟩⟩
  | storeAtomic _ _ _ => rcases h with ⟨h0, R, h1, h2⟩; exact ⟨h0, R, h1, ⟨⟨[], rfl⟩, h2⟩⟩
  | atomicRmw _ _ _ _ _ => rcases h with ⟨h0, bs, R, h1, h2, h3⟩; exact ⟨h0, bs, R, h1, h2, ⟨⟨[_], rfl⟩, h3⟩⟩
  | cas _ _ _ _ _ => rcases h with ⟨h0, bs, R, h1, h2, h3⟩; exact ⟨h0, bs, R, h1, h2, ⟨⟨[_], rfl⟩, h3⟩⟩
  | stxr _ _ _ => rcases h with ⟨h0, fuel, bs, R, h1, h2, h3, h4⟩; exact ⟨h0, fuel, bs, R, h1, h2, ⟨⟨[_], rfl⟩, h3⟩, fun hf => ⟨⟨[_], rfl⟩, h4 hf⟩⟩
  | call _ _ _ vrc =>
    cases vrc with
    | zero => rcases h with ⟨s, R, h1, h2, h3⟩; exact ⟨s, R, h1, h2, fun rv h4 h5 => ⟨⟨_, rfl⟩, h3 rv h4 h5⟩⟩
    | succ _ => rcases h with ⟨s, R, h1, h2, h3⟩; exact ⟨s, R, h1, h2, fun rv h4 => ⟨⟨_, rfl⟩, h3 rv h4⟩⟩
  | callIndirect _ _ _ _ vac vrc =>
    cases vac <;> cases vrc
    · rcases h with ⟨s, R, h1, h2, h3, h4⟩; exact ⟨s, R, h1, h2, h3, fun rv h5 h6 => ⟨⟨_, rfl⟩, h4 rv h5 h6⟩⟩
    · rcases h with ⟨s, R, h1, h2, h3, h4, h5, h6⟩; exact ⟨s, R, h1, h2, h3, h4, h5, fun rv h7 => ⟨⟨_, rfl⟩, h6 rv h7⟩⟩
    · rcases h with ⟨s, R, h1, h2, h3, h4, h5, h6⟩; exact ⟨s, R, h1, h2, h3, h4, h5, fun rv h7 => ⟨⟨_, rfl⟩, h6 rv h7⟩⟩
    · rcases h with ⟨s, R, h1, h2, h3, h4, h5, h6⟩; exact ⟨s, R, h1, h2, h3, h4, h5, fun rv h7 => ⟨⟨_, rfl⟩, h6 rv h7⟩⟩

private theorem wpOps_suffix' {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (h : wpOps callees allocaBase ops env P k) :
    wpOps callees allocaBase ops env P (fun env' P' => (∃ pref : List Val, env' = pref ++ env) ∧ k env' P') := by
  induction h with
  | nil hk => exact .nil ⟨⟨[], rfl⟩, hk⟩
  | step hs _ ih =>
    refine .step (wpOpStep_suffix' hs) ?_
    rintro env1 P1 ⟨⟨p1, heq1⟩, hK⟩
    exact wpOps_mono (fun env2 P2 ⟨⟨p2, heq2⟩, hk⟩ =>
      ⟨⟨p2 ++ p1, by rw [heq2, heq1, List.append_assoc]⟩, hk⟩) (ih env1 P1 hK)
  | conseq hPQ _ ih => exact .conseq hPQ ih
  | bupd _ ih => exact .bupd ih
  | pure_left _ ih => exact .pure_left fun hφ => ih hφ
  | exists_left _ ih => exact .exists_left fun x => ih x
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len fun bs hbs => ih bs hbs

private theorem emptyCallEnv_abiOk {onExit : ProcessOutcome → Prop} {atom : CodeAtom}
    {pl : LinkPlacement} {ctx : SepProp} {mcs tailMcs : Nat} {callSp tailSp : BitVec 64}
    {symSigs : List (TargetRef × Nat × Nat)} {callees : CalleeEnv} {liveOff : Nat → Prop}
    {sretSyms : List SymId} {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    (hsym : ∀ (symId : SymId) (target : TargetRef) (argCount retCount : Nat),
      symSigs[symId]? = some (target, argCount, retCount) →
      callees.symAddr symId = pl.targetBase target) :
    CalleeAbiEnvTailSpOn onExit atom pl ctx mcs tailMcs callSp tailSp symSigs
      (emptyCallEnv callees) liveOff sretSyms flavor symSimdSigs where
  call26_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
  jump26_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
  symAddr_ok := hsym
  selfCall_ok := fun _ _ _ _ _ h => False.elim h
  selfTailCall_ok := fun _ _ _ _ _ h => False.elim h

private theorem wpOps_nil_reaches5' {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post : BitVec 64 → SepProp} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {env : List Val} {A B C D E P : SepProp} {k : List Val → SepProp → Prop}
    (hwp : wpOps callees ab [] env P k)
    (h : ∀ Q, k env Q → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ Q) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ P) post := by
  have heq : ∀ Q, (A ∗ B ∗ C ∗ D ∗ E ∗ Q) = (A ∗ B) ∗ C ∗ D ∗ E ∗ Q :=
    fun Q => (sepConj_assoc A B _).symm
  rw [heq P]; exact wpOps_nil_reaches4 hwp fun Q hk => by rw [← heq Q]; exact h Q hk

private theorem liftFnInst_noCall_delegate {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {mi : FnMachInst} {allowGot : Bool}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hsym : ∀ (symId : SymId) (target : TargetRef) (argCount retCount : Nat),
      symSigs[symId]? = some (target, argCount, retCount) →
      callees.symAddr symId = pl.targetBase target)
    (hchk : checkFnMachInst atom off mi allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs mi sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st mi flavor stackArgs = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hno : NoCallExt st st')
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwnMon (evalExclMon env' st'.nextId st'.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hgot : ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t)
    (hlive : mi.reloc.isCall26 = true → liveOff off) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  rcases hno with ⟨d, hd, hnoD⟩
  have hdeq : delta = d := List.append_cancel_right (hrev.symm.trans hd)
  subst hdeq
  have hnoRev : ∀ op ∈ delta.reverse, opIsCall op = false := fun op hop =>
    hnoD op (List.mem_reverse.mp hop)
  have hwpSplit := wpOps_append_mp hwp
  have hwpEmpty : wpOps (emptyCallEnv callees) (allocaBaseOf lay rb0.sp) (delta.reverse ++ []) env P
      (fun env' P' => wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k) := by
    rw [List.append_nil]
    exact wpOps_change_callees_noCall (c1 := callees) (c2 := emptyCallEnv callees) rfl hnoRev hwpSplit
  refine liftFnInst_stack_sound_sp_on hvalid hctx hatom_align (emptyCallEnv_abiOk hsym)
    hchk hchkSym hlift hrev hrel hsa hwpEmpty ?_
    (fun _ _ _ _ h => False.elim h) hgot hlive
  intro env' P' rb' hrel' hsa' hnil
  exact wpOps_nil_reaches5' hnil fun Q htail => hcont env' Q rb' hrel' hsa' htail

private theorem liftFnInst_none_sound_unwind {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {flavor : AbiFlavor} {callees : CalleeEnv} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {allowGot : Bool}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .none } allowGot = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .none } flavor [] = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwnMon (evalExclMon env' st'.nextId st'.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  let F : SepProp := StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
    framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id)
  have hpreF : ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P = ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ F ∗ P := by
    dsimp only [F]; sep_perm
  let stC : FnLiftState := { st with exclMon := none }
  have hrelC : FnStateRel pl lay rb0 stC env rb (pl.atomAddr atom.id) := fnStateRel_clearExclMon hrel
  let k_suf : List Val → SepProp → Prop := fun env' P' =>
    (∃ pref : List Val, env' = pref ++ env) ∧ wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k
  have hwp_suf : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ []) env P k_suf := by
    rw [List.append_nil]
    exact wpOps_suffix (wpOps_append_mp hwp)
  have hcontMon : st'.exclMon = st.exclMon →
      (∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
        wpOps callees (allocaBaseOf lay rb0.sp) [] env' P' k_suf →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
          (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) := by
    intro hmeq env' P' rb' hrel' hnil
    refine wpOps_nil_reaches4 hnil fun Q ⟨hsuf, hwp'⟩ => ?_
    have heq_mon : evalExclMon env' st'.nextId st'.exclMon = evalExclMon env st.nextId st.exclMon := by
      rw [hmeq]; exact evalExclMon_of_suffix hrel.len_eq hrel'.len_eq hrel.excl_ok hsuf
    rw [← heq_mon]
    exact hcont env' Q rb' hrel' hwp'
  have hcontStore : st'.exclMon = none →
      (∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
        wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
          (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) := by
    intro hmnone env' P' rb' hrel' hwp'
    have hc := hcont env' P' rb' hrel' hwp'
    rw [hmnone, evalExclMon_none, regsOwnMon_none] at hc
    exact hc
  have hwrapAlu : st'.exclMon = st.exclMon →
      (∀ env' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
        st'.slots = st.slots →
        (∀ id, id < st.nextId →
          envGet env' (toDeBruijn st'.nextId id) = envGet env (toDeBruijn st.nextId id)) →
        wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P k →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
          (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb' ∗ F ∗ P) post) := by
    intro hmeq env' rb' hrel' hsl' hpres' hwp'
    have hpriv : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) := by
      rw [hsl']; exact framePrivateOwn_mono_env hpres' hrel.slots_wf
    have heq_mon : evalExclMon env' st'.nextId st'.exclMon = evalExclMon env st.nextId st.exclMon := by
      rw [hmeq]; exact evalExclMon_congr hrel.excl_ok hpres'
    have hent : ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb' ∗ F ∗ P ⊢
        ctx ∗ regsOwnMon (evalExclMon env' st'.nextId st'.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P := by
      rw [heq_mon]; dsimp only [F]
      refine Entails.trans (Entails.of_eq (by sep_perm)) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpriv)))
    exact Reaches.conseq hent (fun _ => Entails.rfl) (hcont env' P rb' hrel' hwp')
  have hchk0 : checkFnMachInst atom off { inst := inst, reloc := .none } = true := hchk
  cases inst with
  | nop | prfm _ _ | prfmLit _ _ =>
    obtain ⟨ha, hb, hnone, hdec⟩ := checkFnMachInst_none_spec hchk0
    simp only [liftFnInst, Option.some.injEq] at hlift; subst hlift
    have hd : delta = [] := List.append_cancel_right (hrev.symm.trans rfl); subst hd
    exact step_atom_pure_noReloc_mon hctx ha hb hnone hatom_align hdec
      (by dsimp only [evalPureInstr?]; rw [atomOff_add4]) (hcont env P rb hrel hwp)
  | hint imm =>
    obtain ⟨ha, hb, hnone, hdec⟩ := checkFnMachInst_none_spec hchk0
    dsimp only [liftFnInst] at hlift
    cases hp : isPureNopHint imm
    · simp [hp] at hlift
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hlift; subst hlift
      have hd : delta = [] := List.append_cancel_right (hrev.symm.trans rfl); subst hd
      exact step_atom_pure_noReloc_mon hctx ha hb hnone hatom_align hdec
        (by dsimp only [evalPureInstr?]; rw [hp, atomOff_add4]; rfl) (hcont env P rb hrel hwp)
  | barrier crm op2 =>
    obtain ⟨ha, hb, hnone, hdec⟩ := checkFnMachInst_none_spec hchk0
    unfold liftFnInst at hlift; dsimp only at hlift
    by_cases hop2 : op2 = 2#3
    · subst hop2
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlift; subst hlift
      have hd : delta = [] := List.append_cancel_right (hrev.symm.trans rfl); subst hd
      have hrel' : FnStateRel pl lay rb0 { st with exclMon := none } env rb (pl.atomAddr atom.id) :=
        fnStateRel_clearExclMon hrel
      have hc := hcont env P rb hrel' hwp
      simp only [evalExclMon_none, regsOwnMon_none] at hc
      exact step_fnAtom_clrex_mon hctx hatom_align hchk0 hc
    · have hne : (op2 == 2#3) = false := beq_false_of_ne hop2
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlift; subst hlift
      have hd : delta = [] := List.append_cancel_right (hrev.symm.trans rfl); subst hd
      by_cases hcoh : ((op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3) = true
      · have hword : ctx ⊢ ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
            codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 (word32OfBytesLE atom.bytes off)) :=
          Entails.trans hctx (codeAtomLoaded_word_noReloc ha hb hnone hatom_align)
        have hdup : (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) ⊢
            ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
            ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
              (leBytes32 (word32OfBytesLE atom.bytes off)) ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb) ∗
              (ctx ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P)) := by
          refine Entails.trans (extract_pers (Entails.trans (sepConj_elim_left ctx _) hword)) ?_
          rw [sepConj_assoc]; exact sepConj_mono_right _ (Entails.of_eq (by sep_perm))
        refine Reaches.mono_pre hdup (Reaches.pure_left fun halign_pc => ?_)
        have hstep : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
              (leBytes32 (word32OfBytesLE atom.bytes off)) ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb)
            (fun pc' => ⌜pc' = (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64⌝ ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb) := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcoh
          cases hmon : evalExclMon env st.nextId st.exclMon with
          | none =>
            simp only [regsOwnMon_none]
            rcases hcoh with ⟨rfl, hcrm⟩ | rfl
            · exact Reaches.step_dsb_ish_noop halign_pc hdec (by rcases hcrm with (rfl | rfl) | rfl <;> simp)
            · exact Reaches.step_isb_noop halign_pc hdec
          | some pmon =>
            rcases pmon with ⟨ea0, sz0⟩
            simp only [regsOwnMon_some]
            refine Reaches.step_pure_instr_exclAt (ea := ea0) (sz := sz0) halign_pc hdec (fun s hrun hpc hrb => ?_)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
               (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
               (fun _ h => by cases h; exact hop2 rfl), (fun h => by cases h)⟩ rfl (by intro _ h; cases h) rfl rfl (fun s _ _ _ => ?_)
            · rcases hcoh with ⟨rfl, hcrm⟩ | rfl
              · have hcond : (4#3 == (4#3 : BitVec 3) && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) = true := by
                  rcases hcrm with (rfl | rfl) | rfl <;> decide
                have hstep_eq : Arm64.execInstPure (.barrier crm 4#3) s = s.dsbIcache.advancePC := by
                  simp only [Arm64.execInstPure, hne, Bool.false_eq_true, ↓reduceIte, hcond]
                rw [hstep_eq]
                exact ⟨hrun, by simp [CpuState.advancePC, CpuState.dsbIcache, hpc], hrb,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · have hstep_eq : Arm64.execInstPure (.barrier crm 6#3) s = s.isbIcache.advancePC := by
                  simp [Arm64.execInstPure]
                rw [hstep_eq]
                exact ⟨hrun, by simp [CpuState.advancePC, CpuState.isbIcache, hpc], hrb,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rcases hcoh with ⟨rfl, hcrm⟩ | rfl
              · have hcond : (4#3 == (4#3 : BitVec 3) && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) = true := by
                  rcases hcrm with (rfl | rfl) | rfl <;> decide
                have hstep_eq : Arm64.execInstPure (.barrier crm 4#3) s = s.dsbIcache.advancePC := by
                  simp only [Arm64.execInstPure, hne, Bool.false_eq_true, ↓reduceIte, hcond]
                rw [hstep_eq]; rfl
              · have hstep_eq : Arm64.execInstPure (.barrier crm 6#3) s = s.isbIcache.advancePC := by
                  simp [Arm64.execInstPure]
                rw [hstep_eq]; rfl
        refine Reaches.bind (Reaches.frame _ hstep) fun pc' => ?_
        rw [sepConj_assoc]; refine Reaches.pure_left fun hpc' => ?_; subst hpc'
        rw [atomOff_add4]; exact Reaches.mono_pre (Entails.of_eq (by sep_perm)) (hcont env P rb hrel hwp)
      · exact step_atom_pure_noReloc_mon hctx ha hb hnone hatom_align hdec
          (by dsimp only [evalPureInstr?]; simp only [hne, Bool.false_or, hcoh, atomOff_add4]; rfl)
          (hcont env P rb hrel hwp) (fun _ h => by cases h; exact hop2 rfl)
  | moveWide _ _ _ _ _ => rw [hpreF]; exact liftFnInst_moveWide_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | addSubImm _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_addSubImm_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | addSubShift _ _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_addSubShift_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | addSubExt _ _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_addSubExt_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | addSubCarry _ _ _ _ _ => rw [hpreF]; exact liftFnInst_addSubCarry_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | logicalImm _ _ _ _ _ => rw [hpreF]; exact liftFnInst_logicalImm_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | logicalShift _ _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_logicalShift_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | condSelect _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_condSelect_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | condCompareReg _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_condCompareReg_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | condCompareImm _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_condCompareImm_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | dataProc1 _ _ _ _ => rw [hpreF]; exact liftFnInst_dataProc1_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | dataProc2 _ _ _ _ _ => rw [hpreF]; exact liftFnInst_dataProc2_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | dataProc3 _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_dataProc3_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | bitfield _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_bitfield_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | extr _ _ _ _ _ => rw [hpreF]; exact liftFnInst_extr_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | fmovGprVec _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_fmovGprVec_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdImmShift _ _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdImmShift_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdInsDup _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdInsDup_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdThreeSame _ _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdThreeSame_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdTwoRegMisc _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdTwoRegMisc_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdAcrossLanes _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdAcrossLanes_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdPermute _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdPermute_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdExt _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdExt_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdTbl _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdTbl_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdThreeDiff _ _ _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdThreeDiff_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdDupScalar _ _ _ => rw [hpreF]; exact liftFnInst_simdDupScalar_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdAddpScalar _ _ => rw [hpreF]; exact liftFnInst_simdAddpScalar_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdShlScalar _ _ _ => rw [hpreF]; exact liftFnInst_simdShlScalar_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | simdPmull _ _ _ _ _ => rw [hpreF]; exact liftFnInst_simdPmull_sound hctx hatom_align hchk0 hlift hrev hrel hwp (hwrapAlu (liftFnInst_none_exclMon hvalid hlift))
  | stp _ _ _ _ => exact liftFnInst_stp_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp (hcontStore (liftFnInst_none_exclMon_none hvalid hlift))
  | ldp _ _ _ _ _ => exact liftFnInst_ldp_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf (hcontMon (liftFnInst_none_exclMon hvalid hlift))
  | ldrSimd _ _ _ =>
    have hcm := hcontMon (liftFnInst_none_exclMon hvalid hlift)
    exact liftFnInst_ldrSimd_private_or_gen hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf hcm
      (fun hgen => liftFnInst_ldrSimd_sound hvalid hctx hatom_align hchk0 hgen hrev hrel hwp_suf hcm)
  | strSimd _ _ _ =>
    have hcs := hcontStore (liftFnInst_none_exclMon_none hvalid hlift)
    exact liftFnInst_strSimd_private_or_gen hvalid hctx hatom_align hchk0 hlift hrev hrel hwp hcs
      (fun hgen => liftFnStrSimdGen_sound (st := stC) hvalid hctx hatom_align hchk0 hgen hrev hrelC hwp hcs)
  | ldpSimd _ _ _ _ =>
    have hcm := hcontMon (liftFnInst_none_exclMon hvalid hlift)
    exact liftFnInst_ldpSimd_private_or_gen hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf hcm
      (fun hgen => liftFnLdpSimdGen_sound hvalid hctx hatom_align hchk0 hgen hrev hrel hwp_suf hcm)
  | stpSimd _ _ _ _ =>
    have hcs := hcontStore (liftFnInst_none_exclMon_none hvalid hlift)
    exact liftFnInst_stpSimd_private_or_gen hvalid hctx hatom_align hchk0 hlift hrev hrel hwp hcs
      (fun hgen => liftFnStpSimdGen_sound (st := stC) hvalid hctx hatom_align hchk0 hgen hrev hrelC hwp hcs)
  | st1SinglePost _ _ _ _ _ _ _ => exact liftFnInst_st1SinglePost_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp (hcontStore (liftFnInst_none_exclMon_none hvalid hlift))
  | simdLdSt1Single isLoad _ _ _ _ _ _ _ _ =>
    cases isLoad with
    | true => exact liftFnInst_simdLdSt1Single_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf (hcontMon (liftFnInst_none_exclMon hvalid hlift))
    | false => exact liftFnInst_simdLdSt1Single_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp (hcontStore (liftFnInst_none_exclMon_none hvalid hlift))
  | simdLdStSingle isLoad _ _ _ _ _ _ _ _ _ =>
    cases isLoad with
    | true => exact liftFnInst_simdLdStSingle_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf (hcontMon (liftFnInst_none_exclMon hvalid hlift))
    | false => exact liftFnInst_simdLdStSingle_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp (hcontStore (liftFnInst_none_exclMon_none hvalid hlift))
  | simdLdSt1Multi isLoad _ _ _ _ _ _ _ =>
    cases isLoad with
    | true => exact liftFnInst_simdLdSt1Multi_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf (hcontMon (liftFnInst_none_exclMon hvalid hlift))
    | false => exact liftFnInst_simdLdSt1Multi_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp (hcontStore (liftFnInst_none_exclMon_none hvalid hlift))
  | simdLdStMulti isLoad _ _ _ _ _ _ _ =>
    cases isLoad with
    | true => exact liftFnInst_simdLdStMulti_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf (hcontMon (liftFnInst_none_exclMon hvalid hlift))
    | false => exact liftFnInst_simdLdStMulti_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp (hcontStore (liftFnInst_none_exclMon_none hvalid hlift))
  | simdLd1r _ _ _ _ _ _ => exact liftFnInst_simdLd1r_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf (hcontMon (liftFnInst_none_exclMon hvalid hlift))
  | simdLd4r _ _ _ _ _ _ => exact liftFnInst_simdLd4r_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf (hcontMon (liftFnInst_none_exclMon hvalid hlift))
  | ldarStlr w isLoad rn rt =>
    cases isLoad with
    | true =>
      exact liftFnLoadAtomic_sound hvalid hctx hatom_align hchk0 rfl rfl
        (fun bs => by dsimp only [evalMemReadFinish?]; rw [atomOff_add4]; cases w <;> rfl)
        hlift hrev hrel hwp_suf (hcontMon (liftFnInst_none_exclMon hvalid hlift))
    | false => exact liftFnStoreAtomic_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp (hcontStore (liftFnInst_none_exclMon_none hvalid hlift))
  | ldxr _ _ _ _ =>
    exact liftFnLoadExcl_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp hcont
  | ldapr _ _ _ | atomicRmw _ _ _ _ _ _ _ | cas _ _ _ _ _ _ => simp [liftFnInst] at hlift
  | stxr _ _ _ _ _ => exact liftFnStxr_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp hcont
  | ldr rw mw signed rt addr =>
    have hcm := hcontMon (liftFnInst_none_exclMon hvalid hlift)
    have hnoSA : ∀ {rw' mw' signed'}
        (hn64 : ¬(rw' = .W64 ∧ mw' = .X64 ∧ signed' = false))
        (hn32 : ¬(rw' = .W32 ∧ mw' = .W32 ∧ signed' = false))
        (h : liftFnInst lay st { inst := .ldr rw' mw' signed' rt addr, reloc := .none } flavor [] = some st'),
        liftFnLdrGen lay st rw' mw' signed' rt addr = some st' := by
      intro rw' mw' signed' hn64 hn32 h
      unfold liftFnInst at h; dsimp only at h
      cases rw' <;> cases mw' <;> cases signed'
      all_goals first
        | exact absurd ⟨rfl, rfl, rfl⟩ hn64
        | exact absurd ⟨rfl, rfl, rfl⟩ hn32
        | (cases addr with
           | Offset _ _ | UnscaledOffset _ _ =>
             dsimp only at h
             split at h
             · simp at h
             · exact h
           | PostIndex base _ => cases base <;> exact h
           | _ => exact h)
    cases rw with
    | W32 =>
      cases mw with
      | B8 | H16 | X64 =>
        exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0
          (hnoSA (by rintro ⟨⟨⟩, _, _⟩) (by rintro ⟨_, ⟨⟩, _⟩) hlift) hrev hrel hwp_suf hcm
      | W32 =>
        cases signed with
        | true =>
          exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0
            (hnoSA (by rintro ⟨⟨⟩, _, _⟩) (by rintro ⟨_, _, ⟨⟩⟩) hlift) hrev hrel hwp_suf hcm
        | false =>
          unfold liftFnInst at hlift; dsimp only at hlift
          cases addr with
          | Offset rn imm | UnscaledOffset rn imm =>
            dsimp only at hlift
            cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
            | none =>
              rw [hres] at hlift; dsimp only at hlift
              cases hsa : resolveDirectStackArg lay rn st imm 4 with
              | some _ => simp [hsa] at hlift
              | none => rw [hsa] at hlift; exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf hcm
            | some slotId =>
              simp only [hres] at hlift
              cases hsl : (st.slots[slotId]?).join with
              | none => simp [hsl] at hlift
              | some sv =>
                simp only [hsl] at hlift
                cases sv with
                | ssa _ ty =>
                  cases ty with
                  | i32 => exact liftFnInst_private_ldr32_sound hvalid hctx hatom_align rfl hchk0 hres hsl hlift hrev hrel hwp_suf hcm
                  | _ => simp at hlift
                | _ => simp at hlift
          | _ => exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf hcm
    | W64 =>
      cases mw with
      | B8 | H16 | W32 =>
        exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0
          (hnoSA (by rintro ⟨_, ⟨⟩, _⟩) (by rintro ⟨⟨⟩, _, _⟩) hlift) hrev hrel hwp_suf hcm
      | X64 =>
        cases signed with
        | true =>
          exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0
            (hnoSA (by rintro ⟨_, _, ⟨⟩⟩) (by rintro ⟨⟨⟩, _, _⟩) hlift) hrev hrel hwp_suf hcm
        | false =>
          unfold liftFnInst at hlift; dsimp only at hlift
          cases addr with
          | Offset rn imm | UnscaledOffset rn imm =>
            dsimp only at hlift
            cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
            | none =>
              rw [hres] at hlift; dsimp only at hlift
              cases hsa : resolveDirectStackArg lay rn st imm 8 with
              | some _ => simp [hsa] at hlift
              | none => rw [hsa] at hlift; exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf hcm
            | some slotId =>
              simp only [hres, bind, Option.bind] at hlift
              cases hsl : readPrivateSlot64 st slotId with
              | none => simp [hsl] at hlift
              | some _ =>
                simp only [hsl] at hlift
                obtain ⟨hsl', hnon32⟩ := readPrivateSlot64_spec hsl
                exact liftFnInst_private_ldr_sound hvalid hctx hatom_align rfl hchk0 hres hsl' hnon32 hlift hrev hrel hwp_suf hcm
          | PostIndex rn imm =>
            cases rn with
            | gpr _ | xzr => exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf hcm
            | sp =>
              dsimp only at hlift
              cases hres : resolveDirectPrivateSlot lay .sp st 0#64 8 with
              | none => simp [hres] at hlift
              | some slotId =>
                simp only [hres, bind, Option.bind] at hlift
                cases hsl : readPrivateSlot64 st slotId with
                | none => simp [hsl] at hlift
                | some _ =>
                  simp only [hsl] at hlift
                  obtain ⟨hsl', hnon32⟩ := readPrivateSlot64_spec hsl
                  let newOff : Int := st.spOff + imm.toInt
                  by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
                      decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
                  · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                    exact liftFnInst_private_ldr_postSp_sound hvalid hctx hatom_align hchk0 hres hsl' hnon32
                      hcond.1.1 hcond.1.2 hcond.2 hlift hrev hrel hwp_suf hcm
                  · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift; cases hlift
          | _ => exact liftFnLdrGen_sound hvalid hctx hatom_align hchk0 hlift hrev hrel hwp_suf hcm
  | str mw rt addr =>
    have hcs := hcontStore (liftFnInst_none_exclMon_none hvalid hlift)
    unfold liftFnInst at hlift; dsimp only at hlift
    cases mw with
    | B8 | H16 => exact liftFnStrGen_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp hcs
    | W32 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
        dsimp only at hlift
        cases hres : resolveDirectPrivateSlot lay rn stC imm 8 with
        | none => dsimp only [stC] at hres; rw [hres] at hlift; exact liftFnStrGen_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp hcs
        | some slotId =>
          dsimp only [stC] at hres; simp only [hres, bind, Option.bind] at hlift
          cases hr : stC.readReg32 rt with
          | none => dsimp only [stC] at hr; simp [hr] at hlift
          | some _ =>
            dsimp only [stC] at hr; simp only [hr] at hlift
            exact liftFnInst_private_str32_sound (st := stC) hvalid hctx hatom_align rfl hchk0 hres hr hlift hrev hrelC hwp hcs
      | _ => exact liftFnStrGen_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp hcs
    | X64 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
        dsimp only at hlift
        cases hres : resolveDirectPrivateSlot lay rn stC imm 8 with
        | none => dsimp only [stC] at hres; rw [hres] at hlift; exact liftFnStrGen_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp hcs
        | some slotId =>
          dsimp only [stC] at hres; simp only [hres, bind, Option.bind] at hlift
          cases hsym : readRegSymForSlot64 stC rt with
          | none => dsimp only [stC] at hsym; simp [hsym] at hlift
          | some _ =>
            dsimp only [stC] at hsym; simp only [hsym] at hlift
            exact liftFnInst_private_str_sound (st := stC) hvalid hctx hatom_align rfl hchk0 hres hsym hlift hrev hrelC hwp hcs
      | PreIndex rn imm =>
        cases rn with
        | gpr _ | xzr => exact liftFnStrGen_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp hcs
        | sp =>
          dsimp only at hlift
          let newOff : Int := st.spOff + imm.toInt
          by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
              decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
          · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            cases hres : resolveDirectPrivateSlot lay .sp { stC with spOff := newOff } 0#64 8 with
            | none =>
              dsimp only [stC] at hres; simp only [newOff, hres, bind, Option.bind] at hlift
              cases hmat : materializeEntrySp lay stC (st.spOff + imm.toInt) with
              | none => dsimp only [stC] at hmat; simp [hmat] at hlift
              | some p1 =>
                rcases p1 with ⟨addrId, st1⟩; dsimp only [stC] at hmat; simp only [hmat] at hlift
                cases hval : st1.readReg64 lay rt with
                | none => simp [hval] at hlift
                | some p2 =>
                  rcases p2 with ⟨valId, st2⟩; simp only [hval, Option.some.injEq] at hlift; subst hlift
                  have haddr_ev : evalAddrModePure rb (.PreIndex .sp imm) =
                      (rb0.sp + BitVec.ofInt 64 (st.spOff + imm.toInt), some (.sp, rb.sp + imm)) := by
                    dsimp only [evalAddrModePure, MachineRegs.readReg64]
                    rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
                  exact liftFnInst_alloca_str_spWb_sound (st := stC) hvalid hctx hatom_align hchk0 haddr_ev
                    hcond.1.1 hcond.1.2 hcond.2 hmat hval hrev hrelC hwp hcs
            | some slotId =>
              dsimp only [stC] at hres; simp only [newOff, hres, bind, Option.bind] at hlift
              cases hsym : readRegSymForSlot64 stC rt with
              | none => dsimp only [stC] at hsym; simp [hsym] at hlift
              | some _ =>
                dsimp only [stC] at hsym; simp only [hsym] at hlift
                exact liftFnInst_private_str_preSp_sound (st := stC) hvalid hctx hatom_align hchk0
                  hcond.1.1 hcond.1.2 hcond.2 hres hsym hlift hrev hrelC hwp hcs
          · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift; cases hlift
      | PostIndex rn imm =>
        cases rn with
        | gpr _ | xzr => exact liftFnStrGen_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp hcs
        | sp =>
          dsimp only at hlift
          let newOff : Int := st.spOff + imm.toInt
          by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
              decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
          · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            cases hres : resolveDirectPrivateSlot lay .sp stC 0#64 8 with
            | none =>
              dsimp only [stC] at hres; simp only [hres, bind, Option.bind] at hlift
              cases hmat : materializeEntrySp lay stC st.spOff with
              | none => dsimp only [stC] at hmat; simp [hmat] at hlift
              | some p1 =>
                rcases p1 with ⟨addrId, st1⟩; dsimp only [stC] at hmat; simp only [hmat] at hlift
                cases hval : st1.readReg64 lay rt with
                | none => simp [hval] at hlift
                | some p2 =>
                  rcases p2 with ⟨valId, st2⟩; simp only [hval, Option.some.injEq] at hlift; subst hlift
                  have haddr_ev : evalAddrModePure rb (.PostIndex .sp imm) =
                      (rb0.sp + BitVec.ofInt 64 st.spOff, some (.sp, rb.sp + imm)) := by
                    dsimp only [evalAddrModePure, MachineRegs.readReg64]; rw [hrel.sp_eq]
                  exact liftFnInst_alloca_str_spWb_sound (st := stC) hvalid hctx hatom_align hchk0 haddr_ev
                    hcond.1.1 hcond.1.2 hcond.2 hmat hval hrev hrelC hwp hcs
            | some slotId =>
              dsimp only [stC] at hres; simp only [hres, bind, Option.bind] at hlift
              cases hsym : readRegSymForSlot64 stC rt with
              | none => dsimp only [stC] at hsym; simp [hsym] at hlift
              | some _ =>
                dsimp only [stC] at hsym; simp only [hsym] at hlift
                exact liftFnInst_private_str_postSp_sound (st := stC) hvalid hctx hatom_align hchk0
                  hcond.1.1 hcond.1.2 hcond.2 hres hsym hlift hrev hrelC hwp hcs
          · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift; cases hlift
      | _ => exact liftFnStrGen_sound (st := stC) hvalid hctx hatom_align hchk0 hlift hrev hrelC hwp hcs
  | _ => simp [liftFnInst] at hlift

private theorem liftFnInst_unwind_frameStackArgs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {mi : FnMachInst}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hstep : ∀ (k0 : List Val → SepProp → Prop),
      wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ []) env (stackArgsOwn rb0.sp dq stackVals ∗ P) k0 →
      (∀ env' PF rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
        wpOps callees (allocaBaseOf lay rb0.sp) [] env' PF k0 →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
          (ctx ∗ regsOwnMon (evalExclMon env' st'.nextId st'.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ PF) post) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P) post)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwnMon (evalExclMon env' st'.nextId st'.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  let F := stackArgsOwn rb0.sp dq stackVals
  let k0 : List Val → SepProp → Prop := fun env' PF =>
    ∃ P', (PF ⊢ F ∗ P') ∧ (∃ pref : List Val, env' = pref ++ env) ∧
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k
  have hwp_split := wpOps_suffix' (wpOps_append_mp hwp)
  have hwp_framed : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ []) env (F ∗ P) k0 := by
    rw [List.append_nil]
    refine wpOps.conseq (Entails.of_eq (sepConj_comm F P)) (wpOps_frame (k := k0) ?_)
    exact wpOps_mono (fun env' P' ⟨hsuf, htail⟩ => ⟨P', Entails.of_eq (sepConj_comm P' F), hsuf, htail⟩) hwp_split
  refine hstep k0 hwp_framed ?_
  intro env' PF rb' hrel' hnil
  refine wpOps_nil_reaches4 hnil fun Q ⟨P', hQF, hsuf, htail⟩ => ?_
  have hsa' := hsa.preserve hrel.len_eq hrel'.len_eq hsuf
  have hent := sepConj_mono_right ctx (sepConj_mono_right (regsOwnMon (evalExclMon env' st'.nextId st'.exclMon) rb')
    (sepConj_mono_right (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack)
      (sepConj_mono_right (framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id)) hQF)))
  exact Reaches.conseq hent (fun _ => Entails.rfl) (hcont env' P' rb' hrel' hsa' htail)

private theorem liftFnInst_unwind_stack_sound_sp_on {onExit : ProcessOutcome → Prop}
    {callUnwind tailUnwind onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {mi : FnMachInst} {allowGot : Bool}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvUnwindTailSpOn onExit callUnwind tailUnwind atom pl ctx lay.maxCalleeStack
      (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp
      symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ onUnwind pc'))
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ onUnwind pc') ⊢ |==> post pc')
    (hchk : checkFnMachInst atom off mi allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs mi sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st mi flavor stackArgs = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwnMon (evalExclMon env' st'.nextId st'.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hcallAddr : CalleeAddrUnwindOk onExit callUnwind ctx lay.maxCalleeStack callees.hasCallAddr flavor)
    (hgot : ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t)
    (hlive : mi.reloc.isCall26 = true → liveOff off) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  let stC : FnLiftState := { st with exclMon := none }
  have hrelocFrame : mi.reloc ≠ .none →
      (∀ (k0 : List Val → SepProp → Prop),
        wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ []) env (stackArgsOwn rb0.sp dq stackVals ∗ P) k0 →
        (∀ env' PF rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
          wpOps callees (allocaBaseOf lay rb0.sp) [] env' PF k0 →
          Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
            (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ PF) post) →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
            stackArgsOwn rb0.sp dq stackVals ∗ P) post) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
    intro hne hstep
    have hmon' : st'.exclMon = none := liftFnInst_reloc_exclMon hvalid hlift hne
    refine liftFnInst_unwind_frameStackArgs hrel hsa hwp (fun k0 hwp0 hcont0 => ?_) hcont
    refine reaches_weaken_regsOwnMon (evalExclMon env st.nextId st.exclMon) ?_
    refine hstep k0 hwp0 fun env' PF rb' hrel' hwp' => ?_
    have hc := hcont0 env' PF rb' hrel' hwp'
    rw [hmon', evalExclMon_none, regsOwnMon_none] at hc
    exact hc
  rcases mi with ⟨inst, reloc⟩
  cases reloc with
  | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _ | selfTailCall _ _ _ _ | tailBr _ _ | jumpTable _ =>
    simp [liftFnInst] at hlift
  | adrAnchor anchorOff =>
    refine liftFnInst_noCall_delegate hvalid hctx hatom_align hcallees.symAddr_ok hchk hchkSym
      hlift hrev ?_ hrel hsa hwp hcont hgot hlive
    unfold liftFnInst at hlift; dsimp only at hlift
    cases inst with
    | adr isAdrp rd _ =>
      cases isAdrp with
      | true => cases hlift
      | false =>
        dsimp only at hlift
        split at hlift
        · exact noCallExt_writeGpr (st := stC) hlift
        · cases hlift
    | _ => cases hlift
  | adrpAdd symId _ addend rd =>
    refine liftFnInst_noCall_delegate hvalid hctx hatom_align hcallees.symAddr_ok hchk hchkSym
      hlift hrev ?_ hrel hsa hwp hcont hgot hlive
    unfold liftFnInst at hlift; dsimp only at hlift
    exact noCallExt_trans (noCallExt_pushOp stC _ rfl) (noCallExt_writeGpr hlift)
  | adrpPage _ _ _ _ =>
    refine liftFnInst_noCall_delegate hvalid hctx hatom_align hcallees.symAddr_ok hchk hchkSym
      hlift hrev ?_ hrel hsa hwp hcont hgot hlive
    unfold liftFnInst at hlift; dsimp only at hlift
    split at hlift
    · exact noCallExt_writeGpr (st := stC) hlift
    · cases hlift
  | addLo12 _ _ _ _ _ =>
    refine liftFnInst_noCall_delegate hvalid hctx hatom_align hcallees.symAddr_ok hchk hchkSym
      hlift hrev ?_ hrel hsa hwp hcont hgot hlive
    unfold liftFnInst at hlift; dsimp only at hlift
    split at hlift
    · exact noCallExt_trans (noCallExt_pushOp stC _ rfl) (noCallExt_writeGpr hlift)
    · cases hlift
  | gotPair _ _ _ =>
    refine liftFnInst_noCall_delegate hvalid hctx hatom_align hcallees.symAddr_ok hchk hchkSym
      hlift hrev ?_ hrel hsa hwp hcont hgot hlive
    unfold liftFnInst at hlift; dsimp only at hlift
    exact noCallExt_trans (noCallExt_pushOp stC _ rfl) (noCallExt_writeGpr hlift)
  | adrGotPage _ _ _ =>
    refine liftFnInst_noCall_delegate hvalid hctx hatom_align hcallees.symAddr_ok hchk hchkSym
      hlift hrev ?_ hrel hsa hwp hcont hgot hlive
    unfold liftFnInst at hlift; dsimp only at hlift
    split at hlift
    · exact noCallExt_writeGpr (st := stC) hlift
    · cases hlift
  | ld64GotLo12 _ _ _ _ =>
    refine liftFnInst_noCall_delegate hvalid hctx hatom_align hcallees.symAddr_ok hchk hchkSym
      hlift hrev ?_ hrel hsa hwp hcont hgot hlive
    unfold liftFnInst at hlift; dsimp only at hlift
    split at hlift
    · exact noCallExt_trans (noCallExt_pushOp stC _ rfl) (noCallExt_writeGpr hlift)
    · cases hlift
  | ldstLo12 symId target addend kind =>
    refine liftFnInst_noCall_delegate hvalid hctx hatom_align hcallees.symAddr_ok hchk hchkSym
      hlift hrev ?_ hrel hsa hwp hcont hgot hlive
    cases inst with
    | ldr rw mw signed rt addr =>
      cases addr with
      | Offset rn imm =>
        by_cases himm : imm = 0#64
        · subst himm; simp only [liftFnInst] at hlift
          split at hlift
          · exact noCallExt_trans (noCallExt_pushOp stC _ rfl)
              (noCallExt_trans (noCallExt_pushOp _ _ rfl) (noCallExt_writeGpr hlift))
          · cases hlift
        · unfold liftFnInst at hlift; dsimp only at hlift; split at hlift <;> simp_all
      | _ => simp [liftFnInst] at hlift
    | str mw rt addr =>
      cases addr with
      | Offset rn imm =>
        by_cases himm : imm = 0#64
        · subst himm; simp only [liftFnInst] at hlift
          split at hlift
          · cases mw with
            | X64 =>
              cases hr : ({ st with exclMon := none }.emit0 (.symAddr symId addend)).2.readReg64 lay rt with
              | none => simp [hr, bind, Option.bind] at hlift
              | some p =>
                rcases p with ⟨_, st2⟩; simp only [hr, bind, Option.bind, Option.some.injEq] at hlift
                subst hlift
                exact noCallExt_trans (noCallExt_pushOp stC _ rfl)
                  (noCallExt_trans (noCallExt_readReg64 hr) (noCallExt_pushEffect st2 _ rfl))
            | W32 | H16 | B8 =>
              cases hr : ({ st with exclMon := none }.emit0 (.symAddr symId addend)).2.readReg32 rt with
              | none => simp [hr, bind, Option.bind] at hlift
              | some p =>
                rcases p with ⟨_, st2⟩; simp only [hr, bind, Option.bind, Option.some.injEq] at hlift
                subst hlift
                exact noCallExt_trans (noCallExt_pushOp stC _ rfl)
                  (noCallExt_trans (noCallExt_readReg32 hr) (noCallExt_pushEffect st2 _ rfl))
          · cases hlift
        · unfold liftFnInst at hlift; dsimp only at hlift; split at hlift <;> simp_all
      | _ => simp [liftFnInst] at hlift
    | ldrSimd sz vt addr =>
      cases sz with
      | Q128 | D64 =>
        cases addr with
        | Offset rn imm =>
          by_cases himm : imm = 0#64
          · subst himm; simp only [liftFnInst] at hlift
            split at hlift
            · exact noCallExt_trans (noCallExt_pushOp stC _ rfl)
                (noCallExt_trans (noCallExt_pushOp _ _ rfl) (noCallExt_writeVreg hlift))
            · cases hlift
          · unfold liftFnInst at hlift; dsimp only at hlift; split at hlift <;> simp_all
        | _ => simp [liftFnInst] at hlift
      | _ => simp [liftFnInst] at hlift
    | strSimd sz vt addr =>
      cases sz with
      | Q128 | D64 =>
        cases addr with
        | Offset rn imm =>
          by_cases himm : imm = 0#64
          · subst himm; simp only [liftFnInst] at hlift
            split at hlift
            · cases hr : ({ st with exclMon := none }.emit0 (.symAddr symId addend)).2.readVreg vt with
              | none => simp [hr, bind, Option.bind] at hlift
              | some _ =>
                simp only [hr, bind, Option.bind, Option.some.injEq] at hlift; subst hlift
                exact noCallExt_trans (noCallExt_pushOp stC _ rfl) (noCallExt_pushEffect _ _ rfl)
            · cases hlift
          · unfold liftFnInst at hlift; dsimp only at hlift; split at hlift <;> simp_all
        | _ => simp [liftFnInst] at hlift
      | _ => simp [liftFnInst] at hlift
    | _ => simp [liftFnInst] at hlift
  | stackProbeLoop limReg stepPages strBeforeCmp =>
    refine hrelocFrame (by intro h; cases h) (fun k0 hwp0 hcont0 => ?_)
    exact liftFnInst_stackProbeLoop_sound (flavor := flavor) hvalid hctx hatom_align hchk hlift hrev hrel hwp0 hcont0
  | call26 symId target argCount retCount preserveDMask addend vargCount vretCount =>
    refine hrelocFrame (by intro h; cases h) (fun k0 hwp0 hcont0 => ?_)
    obtain ⟨_, _, harg_le, hret_le, _, _, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_call26_spec hchk
    simp only [checkFnMachInstSym, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchkSym
    obtain ⟨⟨hnotSret, hsym_sig⟩, hsym_simd⟩ := hchkSym
    unfold liftFnInst at hlift; dsimp only at hlift
    by_cases hsp_full : (st.spOff != -(Int.ofNat lay.frameSize)) = true
    · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
    · have hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize) := by
        simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hsp_full
      simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte] at hlift
      cases hargs : liftCallAllArgs lay false argCount vargCount st with
      | none => simp [hargs] at hlift
      | some pa =>
        rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind] at hlift
        have prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
            valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount
              (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
          (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
            (fun _ h => by rw [hnotSret]; exact h.2)
        exact liftFnInst_call26_unwind_core hvalid hctx hatom_align hcallees hCallUnw hUnwindPost
          (hlive rfl) harg_le hret_le hreloc hrkind hradd hva hrtgt hw0 hsym_sig hsym_simd
          hsp_eq_off prA hlift hrev hrel hwp0 hcont0
  | call26Sret symId target argCount retCount preserveDMask addend vargCount vretCount =>
    refine hrelocFrame (by intro h; cases h) (fun k0 hwp0 hcont0 => ?_)
    obtain ⟨_, _, harg_le, hret_le, _, _, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_call26Sret_spec hchk
    simp only [checkFnMachInstSym, Bool.and_eq_true, beq_iff_eq] at hchkSym
    obtain ⟨⟨hSret, hsym_sig⟩, hsym_simd⟩ := hchkSym
    unfold liftFnInst at hlift; dsimp only at hlift
    by_cases hsp_full : (st.spOff != -(Int.ofNat lay.frameSize)) = true
    · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
    · have hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize) := by
        simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hsp_full
      simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte] at hlift
      cases hargs : liftCallAllArgs lay true argCount vargCount st with
      | none => simp [hargs] at hlift
      | some pa =>
        rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind] at hlift
        have prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
            valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount
              (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
          (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
            (fun _ h => by rw [hSret]; exact h.2)
        exact liftFnInst_call26_unwind_core hvalid hctx hatom_align hcallees hCallUnw hUnwindPost
          (hlive rfl) harg_le hret_le hreloc hrkind hradd hva hrtgt hw0 hsym_sig hsym_simd
          hsp_eq_off prA hlift hrev hrel hwp0 hcont0
  | selfCall symId argCount retCount isSret preserveDMask vargCount vretCount =>
    refine hrelocFrame (by intro h; cases h) (fun k0 hwp0 hcont0 => ?_)
    obtain ⟨ha, hb, hnone, hdec, harg_le, hret_le, _, _, imm, rfl, hzero⟩ := checkFnMachInst_selfCall_spec hchk
    simp only [checkFnMachInstSym, Bool.and_eq_true, beq_iff_eq] at hchkSym
    obtain ⟨⟨hSret, hsym_simd⟩, hsym_sig⟩ := hchkSym
    unfold liftFnInst at hlift; dsimp only at hlift
    by_cases hsp_full : (st.spOff != -(Int.ofNat lay.frameSize)) = true
    · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
    · have hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize) := by
        simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hsp_full
      simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte] at hlift
      cases hargs : liftCallAllArgs lay isSret argCount vargCount st with
      | none => simp [hargs] at hlift
      | some pa =>
        rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind] at hlift
        have prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
            valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount
              (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
          (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
            (fun _ h => by rw [hSret]; exact h.2)
        exact liftFnInst_selfCall_unwind_core hvalid hctx hatom_align hcallees hCallUnw hUnwindPost
          ha hb hnone hdec hzero harg_le hret_le hsym_sig hsym_simd hsp_eq_off prA hlift hrev hrel hwp0 hcont0
  | blr argCount retCount preserveDMask isSret vargCount vretCount =>
    refine hrelocFrame (by intro h; cases h) (fun k0 hwp0 hcont0 => ?_)
    obtain ⟨ha, hb, hnone, hdec, harg_le, hret_le, _, _⟩ := checkFnMachInst_blr_spec hchk
    unfold liftFnInst at hlift; dsimp only at hlift
    cases inst with
    | blr rn =>
      dsimp only at hlift
      split at hlift; · cases hlift
      split at hlift; · cases hlift
      rename_i hsp_not
      have hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize) := by
        simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hsp_not
      split at hlift; · cases hlift
      cases htr : st.readReg64 lay rn with
      | none => simp [htr] at hlift
      | some pt =>
        rcases pt with ⟨targetId, st1⟩; simp only [htr, bind, Option.bind] at hlift
        have prT := fnReadReg64_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid htr
        cases hargs : liftCallAllArgs lay isSret argCount vargCount st1 with
        | none => simp [hargs] at hlift
        | some pa =>
          rcases pa with ⟨argIds, st2⟩; simp only [hargs] at hlift
          have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
          have prTA : FnPureRun pl lay callees rb0 st st2 rb (fun env2 =>
              envGet env2 (toDeBruijn st2.nextId targetId) = .i64 (rb.readReg64 rn) ∧
              valsMatchCallArgsAll isSret rb argCount vargCount (envGetList env2 (argIds.map (toDeBruijn st2.nextId)))) :=
            (prT.bind prA).map (fun _ ⟨⟨_, ⟨htid_lt, htid_val⟩, hpres12⟩, hargs_ok⟩ =>
              ⟨(hpres12 targetId htid_lt).trans htid_val, hargs_ok.2⟩)
          exact liftFnInst_blr_unwind_core hvalid hctx hatom_align hcallAddr hCallUnw hUnwindPost
            ha hb hnone hdec harg_le hret_le hsp_eq_off prTA hlift hrev hrel hwp0 hcont0
    | _ => cases hlift
  | none =>
    have hfallback : liftFnInst lay st { inst := inst, reloc := .none } flavor stackArgs =
        liftFnInst lay st { inst := inst, reloc := .none } flavor [] →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
            stackArgsOwn rb0.sp dq stackVals ∗ P) post := fun heq =>
      liftFnInst_unwind_frameStackArgs hrel hsa hwp
        (fun k0 hwp0 hcont0 =>
          liftFnInst_none_sound_unwind hvalid hctx hatom_align hchk (heq ▸ hlift) hrev hrel hwp0 hcont0)
        hcont
    have hchk0 : checkFnMachInst atom off { inst := inst, reloc := .none } = true := hchk
    let k_suf : List Val → SepProp → Prop := fun env' P' =>
      (∃ pref, env' = pref ++ env) ∧ wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k
    have hwp_suf : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ []) env P k_suf := by
      rw [List.append_nil]; exact wpOps_suffix' (wpOps_append_mp hwp)
    have hcontMon : st'.exclMon = st.exclMon →
        (∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
          StackArgsRel lay stackVals stackArgs st'.nextId env' →
          wpOps callees (allocaBaseOf lay rb0.sp) [] env' P' k_suf →
          Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
            (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
              stackArgsOwn rb0.sp dq stackVals ∗ P') post) := by
      intro hmeq env' P' rb' hrel' hsa' hnil
      refine wpOps_nil_reaches5' hnil fun Q ⟨hsuf, hwp'⟩ => ?_
      have heq_mon : evalExclMon env' st'.nextId st'.exclMon = evalExclMon env st.nextId st.exclMon := by
        rw [hmeq]; exact evalExclMon_of_suffix hrel.len_eq hrel'.len_eq hrel.excl_ok hsuf
      rw [← heq_mon]; exact hcont env' Q rb' hrel' hsa' hwp'
    cases inst with
    | ldr rw mw signed rt addr =>
      have hcm := hcontMon (liftFnInst_none_exclMon hvalid hlift)
      have hldr_sa : ∀ (rn : Reg) (imm : BitVec 64),
          evalAddrModePure rb addr = (rb.readReg64 rn + imm, none) →
          (match resolveDirectStackArg lay rn st imm mw.bytes with
           | some (slotIdx, byteOff) => do
               let id ← (stackArgs[slotIdx]?).join
               liftReadStackArgScalar st rw mw signed rt id byteOff
           | none => liftFnLdrGen lay st rw mw signed rt addr) = some st' →
          (resolveDirectStackArg lay rn st imm mw.bytes = none →
            liftFnInst lay st { inst := .ldr rw mw signed rt addr, reloc := .none } flavor stackArgs =
              liftFnInst lay st { inst := .ldr rw mw signed rt addr, reloc := .none } flavor []) →
          Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
              stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
        intro rn imm haddr_eq hl1 heq_none
        cases hsarg : resolveDirectStackArg lay rn st imm mw.bytes with
        | none => exact hfallback (heq_none hsarg)
        | some p =>
          rcases p with ⟨slotIdx, byteOff⟩; simp only [hsarg, bind, Option.bind] at hl1
          cases hid : (stackArgs[slotIdx]?).join with
          | none => simp [hid] at hl1
          | some id =>
            simp only [hid] at hl1
            exact liftFnInst_stackArg_ldr_sound hctx hatom_align haddr_eq hchk0 hsarg hid hl1 hrev hrel hsa hwp_suf hcm
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
        cases rw with
        | W64 =>
          cases mw with
          | X64 =>
            cases signed with
            | false =>
              cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
              | some _ => exact hfallback (by simp [liftFnInst, hres])
              | none =>
                have hl1 := hlift; unfold liftFnInst at hl1; simp only [hres] at hl1
                exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hres, hn])
            | true =>
              have hl1 := hlift; unfold liftFnInst at hl1
              exact hldr_sa rn imm rfl hl1 (fun hn => by simp [MemWidth.bytes] at hn; simp [liftFnInst, hn])
          | W32 | H16 | B8 =>
            have hl1 := hlift; unfold liftFnInst at hl1
            exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hn])
        | W32 =>
          cases mw with
          | W32 =>
            cases signed with
            | false =>
              cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
              | some _ => exact hfallback (by simp [liftFnInst, hres])
              | none =>
                have hl1 := hlift; unfold liftFnInst at hl1; simp only [hres] at hl1
                exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hres, hn])
            | true =>
              have hl1 := hlift; unfold liftFnInst at hl1
              exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hn])
          | X64 | H16 | B8 =>
            have hl1 := hlift; unfold liftFnInst at hl1
            exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hn])
      | PostIndex base _ => exact hfallback (by cases base <;> cases rw <;> cases mw <;> cases signed <;> rfl)
      | _ => exact hfallback (by cases rw <;> cases mw <;> cases signed <;> rfl)
    | ldp w signed rt1 rt2 addr =>
      have hcm := hcontMon (liftFnInst_none_exclMon hvalid hlift)
      cases addr with
      | Offset rn imm =>
        by_cases heq : (rt1 == rt2) = true
        · cases w <;> cases signed <;> simp [liftFnInst, heq] at hlift
        · have heqf : (rt1 == rt2) = false := Bool.eq_false_iff.mpr heq
          cases w with
          | W64 =>
            cases signed with
            | false =>
              cases hpair : resolveDirectPrivateSlotPair lay rn st imm with
              | some _ => exact hfallback (by simp [liftFnInst, heqf, hpair])
              | none =>
                cases hsap : resolveDirectStackArgPair lay rn st imm with
                | none => exact hfallback (by simp [liftFnInst, heqf, hpair, hsap])
                | some p =>
                  rcases p with ⟨s1, s2⟩
                  have hl1 := hlift; unfold liftFnInst at hl1
                  simp only [heqf, Bool.false_eq_true, ↓reduceIte, hpair, hsap, bind, Option.bind] at hl1
                  cases hid1 : (stackArgs[s1]?).join with
                  | none => simp [hid1] at hl1
                  | some id1 =>
                    simp only [hid1] at hl1
                    cases hid2 : (stackArgs[s2]?).join with
                    | none => simp [hid2] at hl1
                    | some id2 =>
                      simp only [hid2] at hl1
                      cases hw1 : st.writeGpr rt1 (.ssa id1 .i64) with
                      | none => simp [hw1] at hl1
                      | some st1 =>
                        simp only [hw1] at hl1
                        exact liftFnInst_stackArg_ldp64_sound hctx hatom_align hchk0 hsap hid1 hid2 hw1 hl1 hrev hrel hsa hwp_suf hcm
            | true =>
              cases hsarg : resolveDirectStackArg lay rn st imm 8 with
              | none => exact hfallback (by simp [liftFnInst, heqf, hsarg])
              | some p =>
                rcases p with ⟨slotIdx, byteOff⟩
                cases byteOff with
                | succ _ => exact hfallback (by simp [liftFnInst, heqf, hsarg])
                | zero =>
                  have hl1 := hlift; unfold liftFnInst at hl1
                  simp only [heqf, Bool.false_eq_true, ↓reduceIte, hsarg, bind, Option.bind] at hl1
                  cases hid : (stackArgs[slotIdx]?).join with
                  | none => simp [hid] at hl1
                  | some id =>
                    simp only [hid] at hl1
                    exact liftFnInst_stackArg_ldpsw_sound hctx hatom_align hchk0 hsarg hid hl1 hrev hrel hsa hwp_suf hcm
          | W32 =>
            cases signed with
            | true => simp [liftFnInst] at hlift
            | false =>
              cases hsarg : resolveDirectStackArg lay rn st imm 8 with
              | none => exact hfallback (by simp [liftFnInst, heqf, hsarg])
              | some p =>
                rcases p with ⟨slotIdx, byteOff⟩
                cases byteOff with
                | succ _ => exact hfallback (by simp [liftFnInst, heqf, hsarg])
                | zero =>
                  have hl1 := hlift; unfold liftFnInst at hl1
                  simp only [heqf, Bool.false_eq_true, ↓reduceIte, hsarg, bind, Option.bind] at hl1
                  cases hid : (stackArgs[slotIdx]?).join with
                  | none => simp [hid] at hl1
                  | some id =>
                    simp only [hid] at hl1
                    exact liftFnInst_stackArg_ldp32_sound hctx hatom_align hchk0 hsarg hid hl1 hrev hrel hsa hwp_suf hcm
      | PostIndex base _ => exact hfallback (by cases base <;> cases w <;> cases signed <;> rfl)
      | _ => exact hfallback (by cases w <;> cases signed <;> rfl)
    | ldrSimd sz vt addr =>
      have hcm := hcontMon (liftFnInst_none_exclMon hvalid hlift)
      cases sz with
      | B8 | H16 | S32 => exact hfallback rfl
      | D64 =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm =>
          cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
          | some _ => exact hfallback (by simp [liftFnInst, hres])
          | none =>
            cases hsarg : resolveDirectStackArg lay rn st imm 8 with
            | none => exact hfallback (by simp [liftFnInst, hres, hsarg])
            | some p =>
              rcases p with ⟨slotIdx, byteOff⟩
              cases byteOff with
              | succ _ => exact hfallback (by simp [liftFnInst, hres, hsarg])
              | zero =>
                have hl1 := hlift; unfold liftFnInst at hl1
                simp only [hres, hsarg, bind, Option.bind] at hl1
                cases hid : (stackArgs[slotIdx]?).join with
                | none => simp [hid] at hl1
                | some id =>
                  simp only [hid] at hl1
                  exact liftFnInst_stackArg_ldrSimdD_sound hctx hatom_align rfl hchk0 hsarg hid hl1 hrev hrel hsa hwp_suf hcm
        | PostIndex base _ => exact hfallback (by cases base <;> rfl)
        | _ => exact hfallback rfl
      | Q128 =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm =>
          cases hsap : resolveDirectStackArgPair lay rn st imm with
          | none => exact hfallback (by simp [liftFnInst, hsap])
          | some p =>
            rcases p with ⟨s1, s2⟩
            have hl1 := hlift; unfold liftFnInst at hl1
            simp only [hsap, bind, Option.bind] at hl1
            cases hid1 : (stackArgs[s1]?).join with
            | none => simp [hid1] at hl1
            | some id1 =>
              simp only [hid1] at hl1
              cases hid2 : (stackArgs[s2]?).join with
              | none => simp [hid2] at hl1
              | some id2 =>
                simp only [hid2] at hl1
                exact liftFnInst_stackArg_ldrSimdQ_sound hctx hatom_align rfl hchk0 hsap hid1 hid2 hl1 hrev hrel hsa hwp_suf hcm
        | _ => exact hfallback rfl
    | simdPmull _ is64 _ _ _ => exact hfallback (by cases is64 <;> rfl)
    | ldarStlr _ isLoad _ _ => exact hfallback (by cases isLoad <;> rfl)
    | _ => exact hfallback rfl

private theorem liftFnInsts_unwind_stack_sound_tail_sp_on {onExit : ProcessOutcome → Prop}
    {callUnwind tailUnwind onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {insts : List FnMachInst} {off : Nat} {st st' : FnLiftState} {allowGot : Bool}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvUnwindTailSpOn onExit callUnwind tailUnwind atom pl ctx lay.maxCalleeStack
      (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp
      symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ onUnwind pc'))
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ onUnwind pc') ⊢ |==> post pc')
    (hchk : checkFnMachInsts atom off insts allowGot = true)
    (hchkSym : checkFnMachInstsSym symSigs insts sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInsts lay st insts flavor stackArgs = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + fnMachInstsByteLen insts))
        (ctx ∗ regsOwnMon (evalExclMon env' st'.nextId st'.exclMon) rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hcallAddr : CalleeAddrUnwindOk onExit callUnwind ctx lay.maxCalleeStack callees.hasCallAddr flavor)
    (hgot : ∀ mi ∈ insts, ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t)
    (hlive : ∀ off', off' ∈ fnMachInstsCallRelocOffsets off insts → liveOff off') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  induction insts generalizing off st delta env rb P with
  | nil =>
    simp only [liftFnInsts, Option.some.injEq] at hlift; subst hlift
    have hd : delta = [] := List.append_cancel_right (hrev.symm.trans rfl); subst hd
    simpa [fnMachInstsByteLen] using hcont env P rb hrel hsa hwp
  | cons mi rest ih =>
    unfold checkFnMachInsts at hchk; obtain ⟨hchk1, hchkRest⟩ := Bool.and_eq_true _ _ |>.mp hchk
    unfold checkFnMachInstsSym at hchkSym; obtain ⟨hchkSym1, hchkSymRest⟩ := Bool.and_eq_true _ _ |>.mp hchkSym
    unfold liftFnInsts at hlift
    cases h1 : liftFnInst lay st mi flavor stackArgs with
    | none => simp [h1] at hlift
    | some st1 =>
      simp only [h1, bind, Option.bind] at hlift
      obtain ⟨d1, hd1⟩ := liftFnInst_delta hvalid h1
      obtain ⟨d2, hd2⟩ := liftFnInsts_delta hvalid hlift
      have hdeq : delta = d2 ++ d1 :=
        List.append_cancel_right (hrev.symm.trans (by rw [hd2, hd1, List.append_assoc]))
      subst hdeq
      rw [List.reverse_append, List.append_assoc] at hwp
      refine liftFnInst_unwind_stack_sound_sp_on hvalid hctx hatom_align hcallees hCallUnw hUnwindPost
        hchk1 hchkSym1 h1 hd1 hrel hsa hwp ?_ hcallAddr
        (fun t ht => hgot mi (List.mem_cons_self ..) t ht)
        (fun hcall => hlive off (by simp [fnMachInstsCallRelocOffsets, hcall]))
      intro env1 P1 rb1 hrel1 hsa1 hwp1
      refine ih hchkRest hchkSymRest hlift hd2 hrel1 hsa1 hwp1 ?_
        (fun mi' hmi' t ht => hgot mi' (List.mem_cons_of_mem _ hmi') t ht)
        (fun off' hoff' => hlive off' (by unfold fnMachInstsCallRelocOffsets; cases mi.reloc.isCall26 <;> simp [hoff']))
      intro env2 P2 rb2 hrel2 hsa2 hwp2
      have hoff : off + mi.byteSize + fnMachInstsByteLen rest = off + fnMachInstsByteLen (mi :: rest) := by
        dsimp only [fnMachInstsByteLen]; omega
      rw [hoff]; exact hcont env2 P2 rb2 hrel2 hsa2 hwp2

/-! ## 5. Unwind Terminator Soundness (`liftFnTerm_unwind_stack_sound_tail_sp_on`) -/

private theorem checkAllCalleeRestored_sound' {pl : LinkPlacement} {lay : FrameLayout} {rb0 rb : MachineRegs}
    {atomBase : BitVec 64} {st : FnLiftState} {env : List Val} {flavor : AbiFlavor}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsp0 : st.spOff = 0) (hrest : checkAllCalleeRestored st flavor = true) :
    rb.x30 = rb0.x30 ∧ CalleeSavedPreservedFor flavor rb0 rb := by
  unfold checkAllCalleeRestored at hrest
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hrest
  obtain ⟨hrest, hd_eq⟩ := hrest
  have hreg : ∀ c : CalleeReg, c ∈ CalleeReg.allFor flavor → rb.readReg64 (.gpr c.toIdx) = c.read rb0 := by
    intro c hc
    have hlt : c.toIdx.toNat < 31 := by cases c <;> decide
    exact (hrel.gpr_ok c.toIdx (.savedCallee c) hlt (hrest c hc)).2
  have hsp : rb.sp = rb0.sp := by have := hrel.sp_eq; rw [hsp0] at this; simpa using this
  cases flavor with
  | goInternal => exact ⟨hreg .x30 (by decide), hreg .x28 (by decide), hreg .x29 (by decide), hsp⟩
  | sysv =>
    have hdFull : SimdCalleePreserved rb0 rb := (hd_eq ▸ hrel.d_saved).toFull
    exact ⟨hreg .x30 (by decide),
      ⟨hreg .x19 (by decide), hreg .x20 (by decide), hreg .x21 (by decide), hreg .x22 (by decide),
       hreg .x23 (by decide), hreg .x24 (by decide), hreg .x25 (by decide), hreg .x26 (by decide),
       hreg .x27 (by decide), hreg .x28 (by decide), hreg .x29 (by decide), hsp,
       hdFull.d8, hdFull.d9, hdFull.d10, hdFull.d11, hdFull.d12, hdFull.d13, hdFull.d14, hdFull.d15⟩⟩
  | fixedX18 =>
    have hdFull : SimdCalleePreserved rb0 rb := (hd_eq ▸ hrel.d_saved).toFull
    exact ⟨hreg .x30 (by decide),
      ⟨hreg .x19 (by decide), hreg .x20 (by decide), hreg .x21 (by decide), hreg .x22 (by decide),
       hreg .x23 (by decide), hreg .x24 (by decide), hreg .x25 (by decide), hreg .x26 (by decide),
       hreg .x27 (by decide), hreg .x28 (by decide), hreg .x29 (by decide), hsp,
       hdFull.d8, hdFull.d9, hdFull.d10, hdFull.d11, hdFull.d12, hdFull.d13, hdFull.d14, hdFull.d15⟩,
      hreg .x18 (by decide)⟩

private theorem isStandardRetLocs_spec' {retRegs : List (Reg × Ty)} {retVRegs : List VReg}
    (h : isStandardRetLocs retRegs retVRegs = true) :
    retRegs.length ≤ 2 ∧ retVRegs.length ≤ 8 ∧
    ∀ rb' : MachineRegs,
      valsMatchRetLocs rb' retRegs retVRegs (readCallRetValsAll rb' retRegs.length retVRegs.length) := by
  have hGpr : ∀ {rs : List (Reg × Ty)}, isStandardRetRegs rs = true →
      rs.length ≤ 2 ∧ ∀ rb' : MachineRegs, valsMatchRetRegs rb' rs (readCallRetVals rb' rs.length) := by
    intro rs hr; unfold isStandardRetRegs at hr
    split at hr
    · exact ⟨by decide, fun _ => trivial⟩
    · exact ⟨by decide, fun _ => ⟨rfl, trivial⟩⟩
    · exact ⟨by decide, fun _ => ⟨rfl, rfl, trivial⟩⟩
    · cases hr
  have hVec : ∀ (i : Nat) (vrs : List VReg), i ≤ 8 → isStandardRetVRegsAux i vrs = true →
      i + vrs.length ≤ 8 ∧ ∀ rb' : MachineRegs, valsMatchRetVRegs rb' vrs (readCallVRetValsAux rb' i vrs.length) := by
    intro i vrs; induction vrs generalizing i with
    | nil => intro hi _; exact ⟨by simpa using hi, fun _ => trivial⟩
    | cons v rest ih =>
      intro _ hv; unfold isStandardRetVRegsAux at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      obtain ⟨⟨hlt, hv'⟩, hrest⟩ := hv
      obtain ⟨hrest_le, hrest_match⟩ := ih (i + 1) (by omega) hrest
      refine ⟨by simp; omega, fun rb' => ?_⟩
      subst hv'; exact ⟨rfl, hrest_match rb'⟩
  cases hv : retVRegs with
  | nil => subst hv; obtain ⟨h1, h2⟩ := hGpr h; exact ⟨h1, by decide, h2⟩
  | cons v rest =>
    subst hv; unfold isStandardRetLocs isStandardRetVRegs at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hGpr h.1
    obtain ⟨h3, h4⟩ := hVec 0 (v :: rest) (by decide) h.2
    exact ⟨h1, by simpa using h3, fun rb' =>
      ⟨readCallRetVals rb' retRegs.length, readCallVRetValsAux rb' 0 (v :: rest).length, rfl, h2 rb', h4 rb'⟩⟩

private theorem tailCall_remerge_bupd' {pl : LinkPlacement} {lay : FrameLayout} {atom : CodeAtom}
    {rb0 rb : MachineRegs} {st : FnLiftState} {env : List Val}
    {ctx P R : SepProp} {irSpec : IRCallSpec} {abiSpec : AbiSpec} {argVals : List Val}
    (hvalid : lay.checkValid = true)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hrb_sp_eq : rb.sp = rb0.sp)
    (hpre_ir : P ⊢ irSpec.pre argVals ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ R)
    (hpre_bridge : irSpec.pre argVals ⊢ abiSpec.pre rb) :
    ctx ∗ regsOwn rb ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
    |==> ((ctx ∗ regsOwn rb ∗
      StackBelow rb.sp (lay.frameSize + lay.maxCalleeStack) ∗
      abiSpec.pre rb) ∗ R) := by
  have hremerge := framePartition_remerge (pl := pl) (lay := lay) (rb0 := rb0)
    (env := env) (nextId := st.nextId) (slots := st.slots) (atomBase := pl.atomAddr atom.id) hvalid
  have hfree := stackBelow_free_uninit (sp := rb0.sp)
    (rem := lay.maxCalleeStack) (frame := lay.frameSize) hrel.sp_bound
  rw [Nat.add_comm lay.maxCalleeStack lay.frameSize] at hfree
  have hpre_all := Entails.trans hpre_ir (sepConj_mono_left _ hpre_bridge)
  refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb)
    (sepConj_mono_right _ (sepConj_mono_right _ hpre_all)))) ?_
  refine Entails.trans (Entails.of_eq (show
    ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
      (abiSpec.pre rb ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ R) =
    (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      abiSpec.pre rb ∗ R) ∗
    (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id)) by sep_perm)) ?_
  refine Entails.trans (sepConj_mono_right _ hremerge) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  refine bupd_mono ?_
  rw [hrb_sp_eq]
  refine Entails.trans (Entails.of_eq (show
    (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      abiSpec.pre rb ∗ R) ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize =
    (ctx ∗ regsOwn rb ∗ (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗ abiSpec.pre rb) ∗ R by sep_perm)) ?_
  rw [hfree]; exact Entails.rfl

private theorem wpTerm_tailCall_unpack' {callees : CalleeEnv}
    {onJump : BlockId → List Val → SepProp → Prop} {onRet onTailRet : List Val → SepProp → Prop}
    {symId : SymId} {argDbs : List Nat} {env : List Val} {P : SepProp}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    (hterm : wpTerm callees onJump onRet (.tailCall symId argDbs) env P allocas allocaBase onTailRet) :
    ∃ (irSpec : IRCallSpec) (R : SepProp),
      callees.hasTailCall symId irSpec ∧
      (P ⊢ irSpec.pre (envGetList env argDbs) ∗ allocasUninit allocaBase allocas 0 ∗ R) ∧
      (∀ retVals : List Val,
        if allocas.isEmpty then onRet retVals (irSpec.post (envGetList env argDbs) retVals ∗ R)
        else onTailRet retVals (irSpec.post (envGetList env argDbs) retVals ∗ R)) := by
  cases allocas with
  | nil =>
    dsimp only [wpTerm] at hterm; rcases hterm with ⟨irSpec, R, h1, h2, h3⟩
    exact ⟨irSpec, R, h1, by simpa [allocasUninit, emp_sepConj] using h2, fun rv => h3 rv⟩
  | cons _ _ =>
    dsimp only [wpTerm] at hterm; rcases hterm with ⟨irSpec, R, h1, h2, h3⟩
    exact ⟨irSpec, R, h1, h2, fun rv => h3 rv⟩

private theorem wpTerm_tailCallIndirect_unpack' {callees : CalleeEnv}
    {onJump : BlockId → List Val → SepProp → Prop} {onRet onTailRet : List Val → SepProp → Prop}
    {targetIdx : VarId} {argDbs : List Nat} {vargCount vretCount : Nat} {env : List Val} {P : SepProp}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    (hterm : wpTerm callees onJump onRet (.tailCallIndirect targetIdx argDbs vargCount vretCount) env P allocas allocaBase onTailRet) :
    ∃ (irSpec : IRCallSpec) (R : SepProp),
      callees.hasCallAddr (envGet env targetIdx).as64 irSpec ∧
      irSpec.isSret = false ∧
      ((vargCount = 0 ∧ vretCount = 0) ∨ (irSpec.vargCount = vargCount ∧ irSpec.vretCount = vretCount)) ∧
      (P ⊢ irSpec.pre (envGetList env argDbs) ∗ allocasUninit allocaBase allocas 0 ∗ R) ∧
      (∀ retVals : List Val,
        if allocas.isEmpty then onRet retVals (irSpec.post (envGetList env argDbs) retVals ∗ R)
        else onTailRet retVals (irSpec.post (envGetList env argDbs) retVals ∗ R)) := by
  cases vargCount <;> cases vretCount <;> cases allocas
  all_goals dsimp only [wpTerm] at hterm
  · rcases hterm with ⟨s, R, h1, h2, h3, h4⟩
    exact ⟨s, R, h1, h2, Or.inl ⟨rfl, rfl⟩, by simpa [allocasUninit, emp_sepConj] using h3, fun rv => h4 rv⟩
  · rcases hterm with ⟨s, R, h1, h2, h3, h4⟩
    exact ⟨s, R, h1, h2, Or.inl ⟨rfl, rfl⟩, h3, fun rv => h4 rv⟩
  · rcases hterm with ⟨s, R, h1, h2, h3, h4, h5, h6⟩
    exact ⟨s, R, h1, h2, Or.inr ⟨h3, h4⟩, by simpa [allocasUninit, emp_sepConj] using h5, fun rv => h6 rv⟩
  · rcases hterm with ⟨s, R, h1, h2, h3, h4, h5, h6⟩
    exact ⟨s, R, h1, h2, Or.inr ⟨h3, h4⟩, h5, fun rv => h6 rv⟩
  · rcases hterm with ⟨s, R, h1, h2, h3, h4, h5, h6⟩
    exact ⟨s, R, h1, h2, Or.inr ⟨h3, h4⟩, by simpa [allocasUninit, emp_sepConj] using h5, fun rv => h6 rv⟩
  · rcases hterm with ⟨s, R, h1, h2, h3, h4, h5, h6⟩
    exact ⟨s, R, h1, h2, Or.inr ⟨h3, h4⟩, h5, fun rv => h6 rv⟩
  · rcases hterm with ⟨s, R, h1, h2, h3, h4, h5, h6⟩
    exact ⟨s, R, h1, h2, Or.inr ⟨h3, h4⟩, by simpa [allocasUninit, emp_sepConj] using h5, fun rv => h6 rv⟩
  · rcases hterm with ⟨s, R, h1, h2, h3, h4, h5, h6⟩
    exact ⟨s, R, h1, h2, Or.inr ⟨h3, h4⟩, h5, fun rv => h6 rv⟩

private theorem liftFnTerm_callNoRet_unwind_core {onExit : ProcessOutcome → Prop}
    {callUnwind tailUnwind onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {liveOff : Nat → Prop} {flavor : AbiFlavor}
    {st stEnd : FnLiftState} {termOff : Nat} {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {addend : Int} {vargCount vretCount : Nat} {argDbs : List Nat} {r : RelocSite}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {SA P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop}
    (hvalid : hints.layout.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvUnwindTailSpOn onExit callUnwind tailUnwind atom pl ctx
      hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees liveOff m.sretSyms flavor m.symSimdSigs)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf hints.layout rb0.sp) hints.layout.allocaSizes 0 ∗ onUnwind pc'))
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗ onUnwind pc') ⊢ |==> post pc')
    (hlive : liveOff termOff)
    (harg_le : argCount ≤ 8) (hret_le : retCount ≤ 2)
    (hreloc : relocSiteAt atom.relocs termOff = some r)
    (hrkind : r.kind = .call26) (hradd : r.addend = addend) (hva : validCallAddend target addend = true) (hrtgt : r.target = target)
    (hw0 : (word32OfBytesLE atom.bytes termOff &&& 0xfc000000#32) = 0x94000000#32)
    (hsym_sig : m.symSigs[symId]? = some (effectiveCallTarget target addend, argCount, retCount))
    (hsym_simd : symSimdSigOf m.symSimdSigs symId = (vargCount, vretCount))
    (hsp_eq_off : st.spOff = -(Int.ofNat hints.layout.frameSize))
    (prA : FnPureRun pl hints.layout callees rb0 st stEnd rb (fun env' =>
      valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount (envGetList env' argDbs)))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet (.callNoRet symId argDbs) env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet)) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ SA ∗ P) post := by
  let lay := hints.layout
  rw [← List.append_nil delta.reverse] at hwp
  obtain ⟨env1, _, hpres01, hvm, hterm⟩ := fnPureRun_exec prA hrev hrel hwp
  refine wpOps_nil_reaches5' hterm fun P hterm => ?_
  dsimp only [wpTerm] at hterm
  rcases hterm with ⟨irSpec, R, hhasCall, hpre_ir, hfalse⟩
  obtain ⟨hundef_tgt, abiSpec, hx30, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
    hcallees.call26_ok termOff symId (effectiveCallTarget target addend) target addend argCount retCount irSpec
      hlive hhasCall hsym_sig rfl hva ⟨r, hreloc, hrkind, hradd, hrtgt⟩ harg_le hret_le
  rw [hsym_simd] at hpre_bridge hpost_bridge; dsimp only at hpre_bridge hpost_bridge
  have hrb_sp_eq : rb.sp = rb0.sp - BitVec.ofNat 64 lay.frameSize := by
    rw [hrel.sp_eq, hsp_eq_off, BitVec.ofInt_neg, Int.ofNat_eq_natCast,
        BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  have hsp_align := fnStateRel_rb_sp_align16 hrel
  have hundef : pl.isUndefWeakTarget r.target = false := by rw [hrtgt]; exact hundef_tgt
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ SA ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.pre rb ∗
      (framePrivateOwn pl lay rb0 env1 stEnd.nextId stEnd.slots (pl.atomAddr atom.id) ∗ (SA ∗ R)) := by
    rw [← hrb_sp_eq]
    have hpriv1 : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env1 stEnd.nextId stEnd.slots (pl.atomAddr atom.id) := by
      rw [prA.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
    have hpre_all : P ⊢ abiSpec.pre rb ∗ R :=
      Entails.trans hpre_ir (sepConj_mono_left R (hpre_bridge rb _ hrb_sp_eq hvm))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv1 (sepConj_mono_right SA hpre_all))))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_atom_call26_addend_unwind_frameX30 hx30 hctx hreloc hrkind hundef hw0 hatom_align
    hsp_align hneed (by rw [hrtgt, hradd]; exact hok) (fun rb' hcs => ?_) (fun pc' => ?_)
  · have hbot : abiSpec.post rb rb' ⊢ ⌜False⌝ :=
      Entails.trans (hpost_bridge rb rb' _ hrb_sp_eq hvm hcs) (hfalse (readCallRetValsAll rb' retCount vretCount))
    refine Reaches.conseq (Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.post rb rb' ∗
        (framePrivateOwn pl lay rb0 env1 stEnd.nextId stEnd.slots (pl.atomAddr atom.id) ∗ (SA ∗ R)) =
      abiSpec.post rb rb' ∗ (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗
        (framePrivateOwn pl lay rb0 env1 stEnd.nextId stEnd.slots (pl.atomAddr atom.id) ∗ (SA ∗ R)))
      by sep_perm)) (sepConj_mono_left _ hbot)) (fun _ => Entails.rfl) ?_
    exact Reaches.pure_left False.elim
  · rw [hrb_sp_eq]
    exact call_unwind_remerge_bupd hvalid hrel.sp_bound hCallUnw hUnwindPost

private theorem liftFnTerm_noCall_delegate {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {liveOff : Nat → Prop} {flavor : AbiFlavor}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {st stEnd : FnLiftState} {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop} {allowGot : Bool}
    (hvalid : hints.layout.checkValid = true) (hall64 : hints.allBlockIn64 = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hsym : ∀ (symId : SymId) (target : TargetRef) (argCount retCount : Nat),
      m.symSigs[symId]? = some (target, argCount, retCount) → callees.symAddr symId = pl.targetBase target)
    (hchk : (match term? with | none => true | some t => checkFnMachInst atom termOff t allowGot) = true)
    (hchkSym : (match (generalizing := false) term? with | none => true | some t => checkFnMachInstSym m.symSigs t m.sretSyms (some atom.id) m.symSimdSigs) = true)
    (hsa_lt : ∀ (sidx id : Nat), (stackArgs[sidx]?).join = some id → id < st.nextId)
    (hlift : liftFnTerm m hints st termOff term? flavor stackArgs = some (irTerm, stEnd))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hno : NoCallExt st stEnd)
    (hnoTerm : ∀ env' P', wpTerm callees onJump onRet irTerm env' P' hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet →
      wpTerm (emptyCallEnv callees) onJump onRet irTerm env' P' hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet irTerm env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet))
    (hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
      ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧ initFnBlockState hints.layout bin = some (stTgt, paramTys))
    (hJumpOk : ∀ bid b bin stTgt paramTys args P',
      m.blocks[bid]? = some b → hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (stTgt, paramTys) →
      FnStateRel pl hints.layout rb0 stTgt args.reverse rb (pl.atomAddr atom.id) →
      (StackArgsRel hints.layout stackVals stackArgs st.nextId env →
        ∀ stTgtSA, blockStackArgs hints.layout bin = some stTgtSA →
          StackArgsRel hints.layout stackVals stTgtSA stTgt.nextId args.reverse) →
      onJump bid args P' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 b.startOff)
        (ctx ∗ regsOwnMon (evalExclMon args.reverse stTgt.nextId bin.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse stTgt.nextId stTgt.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hRetOk : ∀ retVals P',
      CalleeSavedPreservedFor flavor rb0 rb → valsMatchRetLocs rb hints.retRegs hints.retVRegs retVals →
      onRet retVals P' →
      Reaches onExit rb0.x30
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hTailOk : ∀ (rb' : MachineRegs) (retVals : List Val) (Q : SepProp),
      CalleeSavedPreservedFor flavor rb0 rb' → valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (if hints.layout.allocaSizes.isEmpty then onRet retVals Q else onTailRet retVals Q) →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ Q) ⊢ |==> post rb0.x30)
    (hlive : ∀ t, term? = some t → t.reloc.isCallOrJump26 = true → liveOff termOff) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  rcases hno with ⟨d, hd, hnoD⟩
  have hdeq : delta = d := List.append_cancel_right (hrev.symm.trans hd)
  subst hdeq
  have hnoRev : ∀ op ∈ delta.reverse, opIsCall op = false := fun op hop => hnoD op (List.mem_reverse.mp hop)
  have hwpEmpty := wpOps_mono hnoTerm
    (wpOps_change_callees_noCall (c1 := callees) (c2 := emptyCallEnv callees) rfl hnoRev hwp)
  exact liftFnTerm_stack_sound_tail_sp_on (allowGot := allowGot) hvalid hall64 hctx hatom_align (emptyCallEnv_abiOk hsym)
    (fun _ _ _ _ h => False.elim h) hchk hchkSym hsa_lt hlift hrev hrel hwpEmpty
    hInitOfMach hJumpOk hRetOk hTailOk hlive

private theorem liftFnTerm_unwind_stack_sound_tail_sp_on {onExit : ProcessOutcome → Prop}
    {callUnwind tailUnwind onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {liveOff : Nat → Prop} {flavor : AbiFlavor}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {st stEnd : FnLiftState} {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop} {allowGot : Bool}
    (hvalid : hints.layout.checkValid = true) (hall64 : hints.allBlockIn64 = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvUnwindTailSpOn onExit callUnwind tailUnwind atom pl ctx
      hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees liveOff m.sretSyms flavor m.symSimdSigs)
    (hcallAddr : CalleeAddrUnwindOk onExit callUnwind ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf hints.layout rb0.sp) hints.layout.allocaSizes 0 ∗ onUnwind pc'))
    (hTailUnw : ∀ pc', tailUnwind pc' ⊢ |==> onUnwind pc')
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗ onUnwind pc') ⊢ |==> post pc')
    (hchk : (match term? with | none => true | some t => checkFnMachInst atom termOff t allowGot) = true)
    (hchkSym : (match (generalizing := false) term? with | none => true | some t => checkFnMachInstSym m.symSigs t m.sretSyms (some atom.id) m.symSimdSigs) = true)
    (hsa_lt : ∀ (sidx id : Nat), (stackArgs[sidx]?).join = some id → id < st.nextId)
    (hlift : liftFnTerm m hints st termOff term? flavor stackArgs = some (irTerm, stEnd))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet irTerm env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet))
    (hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
      ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧ initFnBlockState hints.layout bin = some (stTgt, paramTys))
    (hJumpOk : ∀ bid b bin stTgt paramTys args P',
      m.blocks[bid]? = some b → hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (stTgt, paramTys) →
      FnStateRel pl hints.layout rb0 stTgt args.reverse rb (pl.atomAddr atom.id) →
      (StackArgsRel hints.layout stackVals stackArgs st.nextId env →
        ∀ stTgtSA, blockStackArgs hints.layout bin = some stTgtSA →
          StackArgsRel hints.layout stackVals stTgtSA stTgt.nextId args.reverse) →
      onJump bid args P' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 b.startOff)
        (ctx ∗ regsOwnMon (evalExclMon args.reverse stTgt.nextId bin.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse stTgt.nextId stTgt.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hRetOk : ∀ retVals P',
      CalleeSavedPreservedFor flavor rb0 rb → valsMatchRetLocs rb hints.retRegs hints.retVRegs retVals →
      onRet retVals P' →
      Reaches onExit rb0.x30
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hTailOk : ∀ (rb' : MachineRegs) (retVals : List Val) (Q : SepProp),
      CalleeSavedPreservedFor flavor rb0 rb' → valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (if hints.layout.allocaSizes.isEmpty then onRet retVals Q else onTailRet retVals Q) →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ Q) ⊢ |==> post rb0.x30)
    (hlive : ∀ t, term? = some t → t.reloc.isCallOrJump26 = true → liveOff termOff) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwnMon (evalExclMon env st.nextId st.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  let lay := hints.layout
  let SA := stackArgsOwn rb0.sp dq stackVals
  cases term? with
  | none =>
    have hno : NoCallExt st stEnd ∧ (∀ e Q, wpTerm callees onJump onRet irTerm e Q lay.allocaSizes (allocaBaseOf lay rb0.sp) onTailRet →
        wpTerm (emptyCallEnv callees) onJump onRet irTerm e Q lay.allocaSizes (allocaBaseOf lay rb0.sp) onTailRet) := by
      unfold liftFnTerm at hlift
      cases ht : m.findBlockByOff termOff with
      | none => simp [ht] at hlift
      | some tgt =>
        simp only [ht, bind, Option.bind] at hlift
        cases hja : liftFnJumpArgs hints st tgt stackArgs with
        | none => simp [hja] at hlift
        | some p =>
          rcases p with ⟨_, _⟩; simp only [hja, Option.some.injEq] at hlift
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
          exact ⟨noCallExt_liftFnJumpArgs hja, fun _ _ h => h⟩
    exact liftFnTerm_noCall_delegate (allowGot := allowGot) hvalid hall64 hctx hatom_align hcallees.symAddr_ok
      rfl rfl
      hsa_lt hlift hrev hno.1 hno.2 hrel hwp hInitOfMach hJumpOk hRetOk hTailOk hlive
  | some mi =>
    rcases mi with ⟨inst, reloc⟩
    cases reloc with
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | adrAnchor _ | selfCall _ _ _ _ _ _ _ | stackProbeLoop _ _ _ =>
      simp [liftFnTerm] at hlift
    | jumpTable cases =>
      have hno : NoCallExt st stEnd ∧ (∀ e Q, wpTerm callees onJump onRet irTerm e Q lay.allocaSizes (allocaBaseOf lay rb0.sp) onTailRet →
          wpTerm (emptyCallEnv callees) onJump onRet irTerm e Q lay.allocaSizes (allocaBaseOf lay rb0.sp) onTailRet) := by
        unfold liftFnTerm at hlift; dsimp only at hlift
        cases inst with
        | br rn =>
          dsimp only at hlift; split at hlift; · cases hlift
          split at hlift; · cases hlift
          cases hrg : st.readGpr rn with
          | none => simp [hrg] at hlift
          | some sv =>
            cases sv with
            | codeTarget anchorOff offId shift =>
              simp only [hrg, bind, Option.bind] at hlift
              cases ha : liftFnSwitchArmsAux m.findBlockByOff hints anchorOff shift st cases stackArgs with
              | none => simp [ha] at hlift
              | some p =>
                rcases p with ⟨_, _⟩; simp only [ha, Option.some.injEq] at hlift
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                exact ⟨noCallExt_liftFnSwitchArmsAux ha, fun _ _ h => h⟩
            | _ => simp [hrg] at hlift
        | _ => cases hlift
      exact liftFnTerm_noCall_delegate (allowGot := allowGot) hvalid hall64 hctx hatom_align hcallees.symAddr_ok
        (by simpa using hchk) (by simpa using hchkSym)
        hsa_lt hlift hrev hno.1 hno.2 hrel hwp hInitOfMach hJumpOk hRetOk hTailOk hlive
    | none =>
      have hno : NoCallExt st stEnd ∧ (∀ e Q, wpTerm callees onJump onRet irTerm e Q lay.allocaSizes (allocaBaseOf lay rb0.sp) onTailRet →
          wpTerm (emptyCallEnv callees) onJump onRet irTerm e Q lay.allocaSizes (allocaBaseOf lay rb0.sp) onTailRet) := by
        unfold liftFnTerm at hlift; dsimp only at hlift
        cases inst with
        | ret rn =>
          by_cases hrn : rn = .gpr 30#5
          · subst hrn
            by_cases h1 : (st.spOff != 0) = true
            · rw [ite_eq_left h1] at hlift; cases hlift
            · rw [ite_eq_right h1] at hlift
              by_cases h2 : (!checkAllCalleeRestored st flavor) = true
              · rw [ite_eq_left h2] at hlift; cases hlift
              · rw [ite_eq_right h2] at hlift
                cases hr : liftFnReadRetRegs hints.layout st hints.retRegs with
                | none => simp [hr] at hlift
                | some p =>
                  rcases p with ⟨_, st1⟩; simp only [hr, bind, Option.bind] at hlift
                  cases hrv : hints.retVRegs with
                  | nil =>
                    simp only [hrv, Option.some.injEq] at hlift; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                    exact ⟨noCallExt_liftFnReadRetRegs hr, fun _ _ h => h⟩
                  | cons v rest =>
                    simp only [hrv] at hlift
                    cases hvr : liftFnReadRetVRegs st1 (v :: rest) with
                    | none => simp [hvr] at hlift
                    | some _ =>
                      simp only [hvr, Option.some.injEq] at hlift; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                      exact ⟨noCallExt_liftFnReadRetRegs hr, fun _ _ h => h⟩
          · split at hlift <;> simp_all
        | b imm =>
          cases ht : resolveFnBranchTarget m termOff imm with
          | none => simp [ht] at hlift
          | some tgt =>
            simp only [ht, bind, Option.bind] at hlift
            cases hja : liftFnJumpArgs hints st tgt stackArgs with
            | none => simp [hja] at hlift
            | some p =>
              rcases p with ⟨_, _⟩; simp only [hja, Option.some.injEq] at hlift
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
              exact ⟨noCallExt_liftFnJumpArgs hja, fun _ _ h => h⟩
        | bCond _ imm =>
          cases hfl : st.flags with
          | none => simp [hfl] at hlift
          | some _ =>
            simp only [hfl, bind, Option.bind] at hlift
            cases ht : resolveFnBranchTarget m termOff imm with
            | none => simp [ht] at hlift
            | some tBid =>
              simp only [ht] at hlift
              cases hf : m.findBlockByOff (termOff + 4) with
              | none => simp [hf] at hlift
              | some fBid =>
                simp only [hf] at hlift
                cases hta : liftFnJumpArgs hints st tBid stackArgs with
                | none => simp [hta] at hlift
                | some pt =>
                  rcases pt with ⟨_, st1⟩; simp only [hta] at hlift
                  cases hfa : liftFnJumpArgs hints st1 fBid stackArgs with
                  | none => simp [hfa] at hlift
                  | some pf =>
                    rcases pf with ⟨_, _⟩; simp only [hfa, Option.some.injEq] at hlift
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                    exact ⟨noCallExt_trans (noCallExt_liftFnJumpArgs hta) (noCallExt_liftFnJumpArgs hfa), fun _ _ h => h⟩
        | cbz w _ rt imm =>
          cases hv : st.readRegW hints.layout w rt with
          | none => simp [hv] at hlift
          | some p0 =>
            rcases p0 with ⟨_, st0⟩; simp only [hv, bind, Option.bind] at hlift
            cases ht : resolveFnBranchTarget m termOff imm with
            | none => simp [ht] at hlift
            | some tBid =>
              simp only [ht] at hlift
              cases hf : m.findBlockByOff (termOff + 4) with
              | none => simp [hf] at hlift
              | some fBid =>
                simp only [hf] at hlift
                cases hta : liftFnJumpArgs hints st0 tBid stackArgs with
                | none => simp [hta] at hlift
                | some pt =>
                  rcases pt with ⟨_, st1⟩; simp only [hta] at hlift
                  cases hfa : liftFnJumpArgs hints st1 fBid stackArgs with
                  | none => simp [hfa] at hlift
                  | some pf =>
                    rcases pf with ⟨_, _⟩; simp only [hfa, Option.some.injEq] at hlift
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                    exact ⟨noCallExt_trans (noCallExt_readRegW hv)
                      (noCallExt_trans (noCallExt_liftFnJumpArgs hta) (noCallExt_liftFnJumpArgs hfa)), fun _ _ h => h⟩
        | tbz _ _ rt _ imm =>
          cases hv : st.readReg64 hints.layout rt with
          | none => simp [hv] at hlift
          | some p0 =>
            rcases p0 with ⟨_, st0⟩; simp only [hv, bind, Option.bind] at hlift
            cases ht : resolveFnBranchTarget m termOff imm with
            | none => simp [ht] at hlift
            | some tBid =>
              simp only [ht] at hlift
              cases hf : m.findBlockByOff (termOff + 4) with
              | none => simp [hf] at hlift
              | some fBid =>
                simp only [hf] at hlift
                cases hta : liftFnJumpArgs hints st0 tBid stackArgs with
                | none => simp [hta] at hlift
                | some pt =>
                  rcases pt with ⟨_, st1⟩; simp only [hta] at hlift
                  cases hfa : liftFnJumpArgs hints st1 fBid stackArgs with
                  | none => simp [hfa] at hlift
                  | some pf =>
                    rcases pf with ⟨_, _⟩; simp only [hfa, Option.some.injEq] at hlift
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                    exact ⟨noCallExt_trans (noCallExt_readReg64 hv)
                      (noCallExt_trans (noCallExt_liftFnJumpArgs hta) (noCallExt_liftFnJumpArgs hfa)), fun _ _ h => h⟩
        | _ => simp at hlift
      exact liftFnTerm_noCall_delegate (allowGot := allowGot) hvalid hall64 hctx hatom_align hcallees.symAddr_ok
        (by simpa using hchk) (by simpa using hchkSym)
        hsa_lt hlift hrev hno.1 hno.2 hrel hwp hInitOfMach hJumpOk hRetOk hTailOk hlive
    | call26 symId target argCount retCount _ addend vargCount vretCount =>
      refine reaches_weaken_regsOwnMon (evalExclMon env st.nextId st.exclMon) ?_
      obtain ⟨_, _, harg_le, hret_le, hvarg_le, hvret_le, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_call26_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchkSym
      obtain ⟨⟨hnotSret, hsym_sig⟩, hsym_simd⟩ := hchkSym
      unfold liftFnTerm at hlift; dsimp only at hlift
      by_cases hsp_full : (st.spOff != -(Int.ofNat hints.layout.frameSize)) = true
      · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
      · have hsp_eq_off : st.spOff = -(Int.ofNat hints.layout.frameSize) := by
          simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hsp_full
        simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true harg_le, decide_eq_true hret_le,
          decide_eq_true hvarg_le, decide_eq_true hvret_le, Bool.not_true, Bool.or_self] at hlift
        cases hargs : liftCallAllArgs hints.layout false argCount vargCount st with
        | none => simp [hargs] at hlift
        | some pa =>
          rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
          have prA : FnPureRun pl hints.layout callees rb0 st st1 rb (fun env' =>
              valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
            (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
              (fun _ h => by rw [hnotSret]; exact h.2)
          exact liftFnTerm_callNoRet_unwind_core hvalid hctx hatom_align hcallees hCallUnw hUnwindPost
            (hlive _ rfl rfl) harg_le hret_le hreloc hrkind hradd hva hrtgt hw0 hsym_sig hsym_simd
            hsp_eq_off prA hrev hrel hwp
    | call26Sret symId target argCount retCount _ addend vargCount vretCount =>
      refine reaches_weaken_regsOwnMon (evalExclMon env st.nextId st.exclMon) ?_
      obtain ⟨_, _, harg_le, hret_le, hvarg_le, hvret_le, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_call26Sret_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true, beq_iff_eq] at hchkSym
      obtain ⟨⟨hSret, hsym_sig⟩, hsym_simd⟩ := hchkSym
      unfold liftFnTerm at hlift; dsimp only at hlift
      by_cases hsp_full : (st.spOff != -(Int.ofNat hints.layout.frameSize)) = true
      · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
      · have hsp_eq_off : st.spOff = -(Int.ofNat hints.layout.frameSize) := by
          simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hsp_full
        simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true harg_le, decide_eq_true hret_le,
          decide_eq_true hvarg_le, decide_eq_true hvret_le, Bool.not_true, Bool.or_self] at hlift
        cases hargs : liftCallAllArgs hints.layout true argCount vargCount st with
        | none => simp [hargs] at hlift
        | some pa =>
          rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
          have prA : FnPureRun pl hints.layout callees rb0 st st1 rb (fun env' =>
              valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
            (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
              (fun _ h => by rw [hSret]; exact h.2)
          exact liftFnTerm_callNoRet_unwind_core hvalid hctx hatom_align hcallees hCallUnw hUnwindPost
            (hlive _ rfl rfl) harg_le hret_le hreloc hrkind hradd hva hrtgt hw0 hsym_sig hsym_simd
            hsp_eq_off prA hrev hrel hwp
    | jump26 symId target argCount addend vargCount =>
      refine reaches_weaken_regsOwnMon (evalExclMon env st.nextId st.exclMon) ?_
      obtain ⟨_, _, harg_le, _, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_jump26_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true, Bool.not_eq_true'] at hchkSym
      have hnotSret : m.sretSyms.contains symId = false := hchkSym.1.1
      cases inst with
      | b imm =>
        unfold liftFnTerm at hlift; dsimp only at hlift
        by_cases h1 : (imm != 0#64) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            have hsp0 : st.spOff = 0 := by simpa [bne_iff_ne] using Bool.eq_false_iff.mpr h2
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              have hcs : checkAllCalleeRestored st flavor = true := by simpa using Bool.eq_false_iff.mpr h3
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  have hstd : isStandardRetLocs hints.retRegs hints.retVRegs = true := by simpa using Bool.eq_false_iff.mpr h6
                  by_cases h7 : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = true
                  · rw [ite_eq_left h7] at hlift; cases hlift
                  · rw [ite_eq_right h7] at hlift
                    have hsym_sig : m.symSigs[symId]? = some (effectiveCallTarget target addend, argCount, hints.retRegs.length) := by
                      simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr h7
                    by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
                    · rw [ite_eq_left h8] at hlift; cases hlift
                    · rw [ite_eq_right h8] at hlift
                      have hsym_simd : symSimdSigOf m.symSimdSigs symId = (vargCount, hints.retVRegs.length) := by
                        simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr h8
                      cases hargs : liftCallAllArgs hints.layout false argCount vargCount st with
                      | none => simp [hargs] at hlift
                      | some pa =>
                        rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                        have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
                        rw [← List.append_nil delta.reverse] at hwp
                        obtain ⟨env1, _, _, hargs_ok, hterm⟩ := fnPureRun_exec prA hrev hrel hwp
                        refine wpOps_nil_reaches5' hterm fun P hterm => ?_
                        obtain ⟨irSpec, R, hhasCall, hpre_ir, hnext⟩ := wpTerm_tailCall_unpack' hterm
                        obtain ⟨hret_le, _, hret_match⟩ := isStandardRetLocs_spec' hstd
                        obtain ⟨hundef_tgt, abiSpec, _, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
                          hcallees.jump26_ok termOff symId (effectiveCallTarget target addend) target addend argCount hints.retRegs.length irSpec
                            (hlive _ rfl rfl) hhasCall hsym_sig rfl hva ⟨r, hreloc, hrkind, hradd, hrtgt⟩ harg_le hret_le
                        rw [hsym_simd] at hpre_bridge hpost_bridge; dsimp only at hpre_bridge hpost_bridge
                        have hvm : valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                            (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) := by rw [hnotSret]; exact hargs_ok.2
                        obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound' hrel hsp0 hcs
                        have hrb_sp_eq : rb.sp = rb0.sp := hcal.sp_eq
                        have hpre_ir_sa : SA ∗ P ⊢ irSpec.pre (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) ∗
                            allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ (SA ∗ R) :=
                          Entails.trans (sepConj_mono_right SA hpre_ir) (Entails.of_eq (by sep_perm))
                        refine Reaches.bupd_left (tailCall_remerge_bupd' hvalid hrel hrb_sp_eq hpre_ir_sa (hpre_bridge rb _ hrb_sp_eq hvm)) ?_
                        have hok' : UnwindAbiCallOk onExit tailUnwind (pl.callTargetAddend atom.id termOff r.target r.addend) ctx abiSpec flavor := by
                          rw [hrtgt, hradd]; exact hok
                        have htail := Reaches.frame (SA ∗ R)
                          (tail_atom_jump26_addend_unwind (cap := lay.frameSize + lay.maxCalleeStack)
                            hctx hreloc hrkind (by rw [hrtgt]; exact hundef_tgt) hw0 hatom_align
                            (by rw [hrb_sp_eq]; exact hrel.sp_align) hneed hok')
                        refine Reaches.bupd_post (Reaches.mono_post ?_ htail)
                        intro pc'; rw [sepOr_sepConj_left]; refine sepOr_elim ?_ ?_
                        · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc' => ?_
                          rw [hpc', hx30, sepExists_sepConj_left]; refine sepExists_elim fun rb' => ?_
                          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hcs' => ?_
                          rw [hrb_sp_eq]
                          have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs'
                          have hfin := hTailOk rb' (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length)
                            (irSpec.post (envGetList env1 (argIds.map (toDeBruijn st1.nextId)))
                              (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length) ∗ R)
                            (CalleeSavedPreservedFor.trans hcal hcs') (hret_match rb') (hnext _)
                          refine Entails.trans (Entails.of_eq (show
                            (regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.post rb rb') ∗ (SA ∗ R) =
                            regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ SA ∗ (abiSpec.post rb rb' ∗ R) by sep_perm)) ?_
                          exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA (sepConj_mono_left R hpb)))) hfin
                        · rw [hrb_sp_eq]; exact tail_unwind_post_bupd hTailUnw hUnwindPost
      | _ => simp [liftFnTerm] at hlift
    | jump26Sret symId target argCount addend vargCount =>
      refine reaches_weaken_regsOwnMon (evalExclMon env st.nextId st.exclMon) ?_
      obtain ⟨_, _, harg_le, _, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_jump26Sret_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true] at hchkSym
      have hSret : m.sretSyms.contains symId = true := hchkSym.1.1
      cases inst with
      | b imm =>
        unfold liftFnTerm at hlift; dsimp only at hlift
        by_cases h1 : (imm != 0#64) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            have hsp0 : st.spOff = 0 := by simpa [bne_iff_ne] using Bool.eq_false_iff.mpr h2
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              have hcs : checkAllCalleeRestored st flavor = true := by simpa using Bool.eq_false_iff.mpr h3
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  have hstd : isStandardRetLocs hints.retRegs hints.retVRegs = true := by simpa using Bool.eq_false_iff.mpr h6
                  by_cases h7 : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = true
                  · rw [ite_eq_left h7] at hlift; cases hlift
                  · rw [ite_eq_right h7] at hlift
                    have hsym_sig : m.symSigs[symId]? = some (effectiveCallTarget target addend, argCount, hints.retRegs.length) := by
                      simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr h7
                    by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
                    · rw [ite_eq_left h8] at hlift; cases hlift
                    · rw [ite_eq_right h8] at hlift
                      have hsym_simd : symSimdSigOf m.symSimdSigs symId = (vargCount, hints.retVRegs.length) := by
                        simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr h8
                      cases hargs : liftCallAllArgs hints.layout true argCount vargCount st with
                      | none => simp [hargs] at hlift
                      | some pa =>
                        rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                        have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
                        rw [← List.append_nil delta.reverse] at hwp
                        obtain ⟨env1, _, _, hargs_ok, hterm⟩ := fnPureRun_exec prA hrev hrel hwp
                        refine wpOps_nil_reaches5' hterm fun P hterm => ?_
                        obtain ⟨irSpec, R, hhasCall, hpre_ir, hnext⟩ := wpTerm_tailCall_unpack' hterm
                        obtain ⟨hret_le, _, hret_match⟩ := isStandardRetLocs_spec' hstd
                        obtain ⟨hundef_tgt, abiSpec, _, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
                          hcallees.jump26_ok termOff symId (effectiveCallTarget target addend) target addend argCount hints.retRegs.length irSpec
                            (hlive _ rfl rfl) hhasCall hsym_sig rfl hva ⟨r, hreloc, hrkind, hradd, hrtgt⟩ harg_le hret_le
                        rw [hsym_simd] at hpre_bridge hpost_bridge; dsimp only at hpre_bridge hpost_bridge
                        have hvm : valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                            (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) := by rw [hSret]; exact hargs_ok.2
                        obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound' hrel hsp0 hcs
                        have hrb_sp_eq : rb.sp = rb0.sp := hcal.sp_eq
                        have hpre_ir_sa : SA ∗ P ⊢ irSpec.pre (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) ∗
                            allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ (SA ∗ R) :=
                          Entails.trans (sepConj_mono_right SA hpre_ir) (Entails.of_eq (by sep_perm))
                        refine Reaches.bupd_left (tailCall_remerge_bupd' hvalid hrel hrb_sp_eq hpre_ir_sa (hpre_bridge rb _ hrb_sp_eq hvm)) ?_
                        have hok' : UnwindAbiCallOk onExit tailUnwind (pl.callTargetAddend atom.id termOff r.target r.addend) ctx abiSpec flavor := by
                          rw [hrtgt, hradd]; exact hok
                        have htail := Reaches.frame (SA ∗ R)
                          (tail_atom_jump26_addend_unwind (cap := lay.frameSize + lay.maxCalleeStack)
                            hctx hreloc hrkind (by rw [hrtgt]; exact hundef_tgt) hw0 hatom_align
                            (by rw [hrb_sp_eq]; exact hrel.sp_align) hneed hok')
                        refine Reaches.bupd_post (Reaches.mono_post ?_ htail)
                        intro pc'; rw [sepOr_sepConj_left]; refine sepOr_elim ?_ ?_
                        · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc' => ?_
                          rw [hpc', hx30, sepExists_sepConj_left]; refine sepExists_elim fun rb' => ?_
                          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hcs' => ?_
                          rw [hrb_sp_eq]
                          have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs'
                          have hfin := hTailOk rb' (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length)
                            (irSpec.post (envGetList env1 (argIds.map (toDeBruijn st1.nextId)))
                              (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length) ∗ R)
                            (CalleeSavedPreservedFor.trans hcal hcs') (hret_match rb') (hnext _)
                          refine Entails.trans (Entails.of_eq (show
                            (regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.post rb rb') ∗ (SA ∗ R) =
                            regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ SA ∗ (abiSpec.post rb rb' ∗ R) by sep_perm)) ?_
                          exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA (sepConj_mono_left R hpb)))) hfin
                        · rw [hrb_sp_eq]; exact tail_unwind_post_bupd hTailUnw hUnwindPost
      | _ => simp [liftFnTerm] at hlift
    | selfTailCall symId argCount isSret vargCount =>
      refine reaches_weaken_regsOwnMon (evalExclMon env st.nextId st.exclMon) ?_
      obtain ⟨ha, hb, hnone, hdec, harg_le, _, imm, rfl, hzero⟩ := checkFnMachInst_selfTailCall_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true, beq_iff_eq] at hchkSym
      obtain ⟨⟨hsret_eq, _⟩, hsym_chk⟩ := hchkSym
      unfold liftFnTerm at hlift; dsimp only at hlift
      by_cases h2 : (st.spOff != 0) = true
      · rw [ite_eq_left h2] at hlift; cases hlift
      · rw [ite_eq_right h2] at hlift
        have hsp0 : st.spOff = 0 := by simpa [bne_iff_ne] using Bool.eq_false_iff.mpr h2
        by_cases h3 : (!checkAllCalleeRestored st flavor) = true
        · rw [ite_eq_left h3] at hlift; cases hlift
        · rw [ite_eq_right h3] at hlift
          have hcs : checkAllCalleeRestored st flavor = true := by simpa using Bool.eq_false_iff.mpr h3
          by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
          · rw [ite_eq_left h4] at hlift; cases hlift
          · rw [ite_eq_right h4] at hlift
            by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
            · rw [ite_eq_left h6] at hlift; cases hlift
            · rw [ite_eq_right h6] at hlift
              have hstd : isStandardRetLocs hints.retRegs hints.retVRegs = true := by simpa using Bool.eq_false_iff.mpr h6
              by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
              · rw [ite_eq_left h8] at hlift; cases hlift
              · rw [ite_eq_right h8] at hlift
                have hsym_simd : symSimdSigOf m.symSimdSigs symId = (vargCount, hints.retVRegs.length) := by
                  simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr h8
                cases hget : m.symSigs[symId]? with
                | none => simp [hget] at hlift
                | some s =>
                  rcases s with ⟨t, ac, rc⟩
                  simp only [hget, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsym_chk
                  obtain ⟨⟨ht_eq, hac⟩, _⟩ := hsym_chk; subst ht_eq; subst ac
                  simp only [hget] at hlift
                  by_cases h7 : (argCount != argCount || rc != hints.retRegs.length) = true
                  · rw [ite_eq_left h7] at hlift; cases hlift
                  · rw [ite_eq_right h7] at hlift
                    have hrc_eq : rc = hints.retRegs.length := by
                      have hf := Bool.eq_false_iff.mpr h7
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf; exact hf.2
                    subst hrc_eq
                    cases hargs : liftCallAllArgs hints.layout isSret argCount vargCount st with
                    | none => simp [hargs] at hlift
                    | some pa =>
                      rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                      have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
                      rw [← List.append_nil delta.reverse] at hwp
                      obtain ⟨env1, _, _, hargs_ok, hterm⟩ := fnPureRun_exec prA hrev hrel hwp
                      refine wpOps_nil_reaches5' hterm fun P hterm => ?_
                      obtain ⟨irSpec, R, hhasCall, hpre_ir, hnext⟩ := wpTerm_tailCall_unpack' hterm
                      obtain ⟨hret_le, _, hret_match⟩ := isStandardRetLocs_spec' hstd
                      obtain ⟨abiSpec, _, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
                        hcallees.selfTailCall_ok termOff symId argCount hints.retRegs.length irSpec hhasCall hget hnone harg_le hret_le
                      rw [hsym_simd] at hpre_bridge hpost_bridge; dsimp only at hpre_bridge hpost_bridge
                      have hvm : valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                          (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) := by rw [hsret_eq]; exact hargs_ok.2
                      obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound' hrel hsp0 hcs
                      have hrb_sp_eq : rb.sp = rb0.sp := hcal.sp_eq
                      have hpre_ir_sa : SA ∗ P ⊢ irSpec.pre (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) ∗
                          allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ (SA ∗ R) :=
                        Entails.trans (sepConj_mono_right SA hpre_ir) (Entails.of_eq (by sep_perm))
                      refine Reaches.bupd_left (tailCall_remerge_bupd' hvalid hrel hrb_sp_eq hpre_ir_sa (hpre_bridge rb _ hrb_sp_eq hvm)) ?_
                      have hnextPc : (pl.atomAddr atom.id + BitVec.ofNat 64 termOff) + imm = pl.atomAddr atom.id := by
                        rw [BitVec.add_assoc, hzero, BitVec.add_zero]
                      refine Reaches.conseq (Entails.of_eq (show
                        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.pre rb) ∗ (SA ∗ R) =
                        ctx ∗ regsOwn rb ∗ ((StackBelow rb.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.pre rb) ∗ (SA ∗ R)) by sep_perm))
                        (fun _ => Entails.rfl) ?_
                      refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                        (nextPc := pl.atomAddr atom.id) (rb' := rb) (by dsimp only [evalPureInstr?]; rw [hnextPc]) ?_
                      have htail := Reaches.frame (SA ∗ R)
                        (hok rb (lay.frameSize + lay.maxCalleeStack) (by rw [hrb_sp_eq]; exact hrel.sp_align) hneed)
                      refine Reaches.bupd_post (Reaches.conseq (Entails.of_eq (by sep_perm)) (fun pc' => ?_) htail)
                      rw [sepOr_sepConj_left]; refine sepOr_elim ?_ ?_
                      · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc' => ?_
                        rw [hpc', hx30, sepExists_sepConj_left]; refine sepExists_elim fun rb' => ?_
                        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hcs' => ?_
                        rw [hrb_sp_eq]
                        have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs'
                        have hfin := hTailOk rb' (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length)
                          (irSpec.post (envGetList env1 (argIds.map (toDeBruijn st1.nextId)))
                            (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length) ∗ R)
                          (CalleeSavedPreservedFor.trans hcal hcs') (hret_match rb') (hnext _)
                        refine Entails.trans (Entails.of_eq (show
                          (regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.post rb rb') ∗ (SA ∗ R) =
                          regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ SA ∗ (abiSpec.post rb rb' ∗ R) by sep_perm)) ?_
                        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA (sepConj_mono_left R hpb)))) hfin
                      · rw [hrb_sp_eq]; exact tail_unwind_post_bupd hTailUnw hUnwindPost
    | tailBr argCount vargCount =>
      refine reaches_weaken_regsOwnMon (evalExclMon env st.nextId st.exclMon) ?_
      obtain ⟨ha, hb, hnone, hdec, harg_le, _⟩ := checkFnMachInst_tailBr_spec hchk
      cases inst with
      | br rn =>
        unfold liftFnTerm at hlift; dsimp only at hlift
        by_cases h1 : (rn == .sp) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            have hsp0 : st.spOff = 0 := by simpa [bne_iff_ne] using Bool.eq_false_iff.mpr h2
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              have hcs : checkAllCalleeRestored st flavor = true := by simpa using Bool.eq_false_iff.mpr h3
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  have hstd : isStandardRetLocs hints.retRegs hints.retVRegs = true := by simpa using Bool.eq_false_iff.mpr h6
                  cases htr : st.readReg64 hints.layout rn with
                  | none => simp [htr] at hlift
                  | some pt =>
                    rcases pt with ⟨targetId, st1⟩; simp only [htr, bind, Option.bind] at hlift
                    cases hargs : liftCallAllArgs hints.layout false argCount vargCount st1 with
                    | none => simp [hargs] at hlift
                    | some pa =>
                      rcases pa with ⟨argIds, st2⟩; simp only [hargs, Option.some.injEq] at hlift
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                      have prT := fnReadReg64_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid htr
                      have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
                      rw [← List.append_nil delta.reverse] at hwp
                      obtain ⟨env2, _, _, ⟨⟨_, ⟨htid_lt, htid_val⟩, hpres12⟩, hargs_ok⟩, hterm⟩ :=
                        fnPureRun_exec (prT.bind prA) hrev hrel hwp
                      refine wpOps_nil_reaches5' hterm fun P hterm => ?_
                      obtain ⟨irSpec, R, hhasCall, hsret, hsimd, hpre_ir, hnext⟩ := wpTerm_tailCallIndirect_unpack' hterm
                      have htgt_as64 : (envGet env2 (toDeBruijn st2.nextId targetId)).as64 = rb.readReg64 rn := by
                        rw [(hpres12 targetId htid_lt).trans htid_val]
                      rw [htgt_as64] at hhasCall
                      obtain ⟨hret_le, _, hret_match⟩ := isStandardRetLocs_spec' hstd
                      have hcall_spec :
                          ∃ abiSpec : AbiSpec,
                            abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ lay.maxCalleeStack ∧
                            UnwindAbiCallOk onExit callUnwind (rb.readReg64 rn) ctx abiSpec flavor ∧
                            (∀ rb' argVals, valsMatchCallArgsAll irSpec.isSret rb' argCount vargCount argVals →
                              irSpec.pre argVals ⊢ abiSpec.pre rb') ∧
                            (∀ rb' rb'' argVals, valsMatchCallArgsAll irSpec.isSret rb' argCount vargCount argVals →
                              CalleeSavedPreservedFor flavor rb' rb'' →
                              abiSpec.post rb' rb'' ⊢ irSpec.post argVals
                                (readCallRetValsAll rb'' hints.retRegs.length hints.retVRegs.length)) := by
                        rcases hsimd with ⟨rfl, hvret0⟩ | ⟨hvarg, hvret⟩
                        · obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩ := hcallAddr.apply_zero hhasCall harg_le hret_le
                          rw [hvret0]; exact ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩
                        · obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost, _⟩ :=
                            hcallAddr (rb.readReg64 rn) argCount hints.retRegs.length irSpec hhasCall harg_le hret_le
                          rw [hvarg] at hpre hpost; rw [hvret] at hpost
                          exact ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩
                      obtain ⟨abiSpec, _, hneed, hok, hpre_bridge, hpost_bridge⟩ := hcall_spec
                      have hvm : valsMatchCallArgsAll irSpec.isSret rb argCount vargCount
                          (envGetList env2 (argIds.map (toDeBruijn st2.nextId))) := by rw [hsret]; exact hargs_ok.2
                      obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound' hrel hsp0 hcs
                      have hrb_sp_eq : rb.sp = rb0.sp := hcal.sp_eq
                      have hpre_ir_sa : SA ∗ P ⊢ irSpec.pre (envGetList env2 (argIds.map (toDeBruijn st2.nextId))) ∗
                          allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ (SA ∗ R) :=
                        Entails.trans (sepConj_mono_right SA hpre_ir) (Entails.of_eq (by sep_perm))
                      refine Reaches.bupd_left (tailCall_remerge_bupd' hvalid hrel hrb_sp_eq hpre_ir_sa (hpre_bridge rb _ hvm)) ?_
                      have htail := Reaches.frame (SA ∗ R)
                        (step_atom_tail_br_unwind (cap := lay.frameSize + lay.maxCalleeStack)
                          hctx ha hb hnone hatom_align hdec rfl
                          (by rw [hrb_sp_eq]; exact hrel.sp_align)
                          (Nat.le_trans hneed (Nat.le_add_left lay.maxCalleeStack lay.frameSize)) hok)
                      refine Reaches.bupd_post (Reaches.mono_post ?_ htail)
                      intro pc'; rw [sepOr_sepConj_left]; refine sepOr_elim ?_ ?_
                      · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc' => ?_
                        rw [hpc', hx30, sepExists_sepConj_left]; refine sepExists_elim fun rb' => ?_
                        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hcs' => ?_
                        rw [hrb_sp_eq]
                        have hpb := hpost_bridge rb rb' _ hvm hcs'
                        have hfin := hTailOk rb' (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length)
                          (irSpec.post (envGetList env2 (argIds.map (toDeBruijn st2.nextId)))
                            (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length) ∗ R)
                          (CalleeSavedPreservedFor.trans hcal hcs') (hret_match rb') (hnext _)
                        refine Entails.trans (Entails.of_eq (show
                          (regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.post rb rb') ∗ (SA ∗ R) =
                          regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ SA ∗ (abiSpec.post rb rb' ∗ R) by sep_perm)) ?_
                        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA (sepConj_mono_left R hpb)))) hfin
                      · rw [hrb_sp_eq]
                        exact tail_unwind_post_bupd
                          (fun pc'' => Entails.trans (hCallUnw pc'') (bupd_mono (sepConj_elim_right _ _)))
                          hUnwindPost
      | _ => simp [liftFnTerm] at hlift

/-! ## 6. Block Induction & Top-Level `liftFnAtom_unwind_sound_tail_gotAt_sp_on` -/

private theorem liftFnBlocks_getElem?' (flavor : AbiFlavor) (m : FnMachCFG) (hints : FnHints) :
    ∀ (idx : Nat) (mbs : List FnMachBlock) (irbs : List BasicBlock) (k : Nat) (irb : BasicBlock),
      liftFnBlocks m hints idx mbs flavor = some irbs → irbs[k]? = some irb →
      ∃ mb, mbs[k]? = some mb ∧ liftFnBlock m hints (idx + k) mb flavor = some irb := by
  intro idx mbs; induction mbs generalizing idx with
  | nil => intro _ _ _ h hget; simp only [liftFnBlocks, Option.some.injEq] at h; subst h; simp at hget
  | cons mb rest ih =>
    intro irbs k irb h hget; unfold liftFnBlocks at h
    cases hb : liftFnBlock m hints idx mb flavor with
    | none => simp [hb] at h
    | some irb0 =>
      simp only [hb, bind, Option.bind] at h
      cases hrest : liftFnBlocks m hints (idx + 1) rest flavor with
      | none => simp [hrest] at h
      | some irRest =>
        simp only [hrest, Option.some.injEq] at h; subst h
        cases k with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget; exact ⟨mb, rfl, by simpa using hb⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨mb', hmb', hlb'⟩ := ih (idx + 1) irRest k' irb hrest hget
          exact ⟨mb', hmb', by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hlb'⟩

private theorem liftFnBlocks_of_mach_getElem?' (flavor : AbiFlavor) (m : FnMachCFG) (hints : FnHints) :
    ∀ (idx : Nat) (mbs : List FnMachBlock) (irbs : List BasicBlock) (k : Nat) (mb : FnMachBlock),
      liftFnBlocks m hints idx mbs flavor = some irbs → mbs[k]? = some mb →
      ∃ irb, liftFnBlock m hints (idx + k) mb flavor = some irb := by
  intro idx mbs; induction mbs generalizing idx with
  | nil => intro _ _ _ _ hget; simp at hget
  | cons mb0 rest ih =>
    intro irbs k mb h hget; unfold liftFnBlocks at h
    cases hb : liftFnBlock m hints idx mb0 flavor with
    | none => simp [hb] at h
    | some irb0 =>
      simp only [hb, bind, Option.bind] at h
      cases hrest : liftFnBlocks m hints (idx + 1) rest flavor with
      | none => simp [hrest] at h
      | some irRest =>
        cases k with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget; exact ⟨irb0, by simpa using hb⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨irb', hlb'⟩ := ih (idx + 1) irRest k' mb hrest hget
          exact ⟨irb', by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hlb'⟩

private theorem wpOps_nil_unreachable_reaches'
    {onExit : ProcessOutcome → Prop} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {pc : BitVec 64} {F : SepProp}
    {post : BitVec 64 → SepProp} {ops : List Op} {env : List Val} {P : SepProp}
    {k : List Val → SepProp → Prop}
    (hops : ops = []) (hk : ∀ e Q, k e Q → False)
    (hwp : wpOps callees allocaBase ops env P k) :
    Reaches onExit pc (F ∗ P) post := by
  induction hwp with
  | nil h => exact False.elim (hk _ _ h)
  | step _ _ _ => cases hops
  | conseq hpre _ ih => exact Reaches.conseq (sepConj_mono_right F hpre) (fun _ => Entails.rfl) (ih hops hk)
  | bupd _ ih => exact Reaches.bupd_left (bupd_frame_l F _) (ih hops hk)
  | @pure_left _ _ φ P0 _ _ ih =>
      refine Reaches.conseq (Entails.of_eq (show F ∗ (⌜φ⌝ ∗ P0) = ⌜φ⌝ ∗ (F ∗ P0) by sep_perm)) (fun _ => Entails.rfl) ?_
      exact Reaches.pure_left fun hφ => ih hφ hops hk
  | @exists_left α _ _ f _ _ ih =>
      refine Reaches.conseq (Entails.of_eq (show F ∗ (∃ₛ x, f x) = ∃ₛ x, (F ∗ f x) by simp only [sepExists_sepConj_right])) (fun _ => Entails.rfl) ?_
      exact Reaches.exists_left fun x => ih x hops hk
  | @materialize_uninit _ _ R _ addr len _ ih =>
      exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
        (Reaches.materialize_uninit addr len fun bs hbs =>
          Reaches.conseq (by sep_perm) (fun _ => Entails.rfl) (ih bs hbs hops hk))

/-- Unwind-aware block-level transfer from `IRReachesExit` to machine-level `Reaches`. -/
theorem liftFnBlock_reaches_unwind_sp_on {onExit : ProcessOutcome → Prop}
    {callUnwind tailUnwind onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)}
    {irPost irTailPost : List Val → SepProp}
    {exitHook : BlockId → List Val → SepProp → Prop}
    {finalPost : BitVec 64 → SepProp}
    {bid : BlockId} {args : List Val} {P : SepProp}
    {mb : FnMachBlock} {bin : FnBlockInHint} {st0 : FnLiftState} {paramTys : List Ty}
    {blockSA : List (Option Nat)} {rb : MachineRegs}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hsp_bound : hints.layout.frameSize ≤ rb0.sp.toNat)
    (hcallees : CalleeAbiEnvUnwindTailSpOn onExit callUnwind tailUnwind atom pl ctx
      hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hCallUnw : ∀ pc', callUnwind pc' ⊢
      |==> (allocasUninit (allocaBaseOf hints.layout rb0.sp) hints.layout.allocaSizes 0 ∗ onUnwind pc'))
    (hTailUnw : ∀ pc', tailUnwind pc' ⊢ |==> onUnwind pc')
    (hUnwindPost : ∀ pc',
      (StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗ onUnwind pc') ⊢
        |==> finalPost pc')
    (hreach : IRReachesExit fn callees (allocaBaseOf hints.layout rb0.sp) irPost irTailPost exitHook bid args P)
    (hRetAlloca : ∀ (retVals : List Val),
      irPost retVals ⊢ |==>
        (allocasUninit (allocaBaseOf hints.layout rb0.sp) hints.layout.allocaSizes 0 ∗
          (if hints.layout.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)))
    (hRetPost : ∀ (rb' : MachineRegs) (retVals : List Val),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        stackArgsOwn rb0.sp dq stackVals ∗
        (if hints.layout.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ⊢
        |==> finalPost rb0.x30)
    (hExitHook : ∀ bid args P mb bin st0 paramTys blockSA rb,
      exitHook bid args P → m.blocks[bid]? = some mb → hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) → blockStackArgs hints.layout bin = some blockSA →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P)
        finalPost)
    (hmb : m.blocks[bid]? = some mb) (hbin : hints.blockIns[bid]? = some bin)
    (hinit : initFnBlockState hints.layout bin = some (st0, paramTys))
    (hba : blockStackArgs hints.layout bin = some blockSA)
    (hrel : FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse)
    (hcallAddr : CalleeAddrUnwindOk onExit callUnwind ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
      (ctx ∗ regsOwnMon (evalExclMon args.reverse st0.nextId bin.exclMon) rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P)
      finalPost := by
  unfold checkFnDecompiledGotAt at hdec
  obtain ⟨hchkAtom, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hdec
  have hlift : liftFnAt m hints flavor = some fn := beq_iff_eq.mp hliftEq
  unfold liftFnAt at hlift
  by_cases hvalid : hints.layout.checkValid = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
    by_cases hlen : (hints.blockIns.length != m.blocks.length) = true
    · simp [hlen] at hlift
    · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte] at hlift
      cases hentryBin : hints.blockIns[m.entry]? with
      | none => simp [hentryBin] at hlift
      | some entryBin =>
        simp only [hentryBin, bind, Option.bind] at hlift
        cases hEntryMb : m.blocks[m.entry]? with
        | none => simp [hEntryMb] at hlift
        | some entryMb =>
          simp only [hEntryMb] at hlift
          by_cases hOff0 : (entryMb.startOff != m.entryOff) = true
          · simp [hOff0] at hlift
          · simp only [Bool.eq_false_iff.mpr hOff0, Bool.false_eq_true, ↓reduceIte] at hlift
            by_cases hEchk : checkEntryBin entryBin hints.layout.numStackArgs = true
            · simp only [hEchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
              cases hirBlocks : liftFnBlocks m hints 0 m.blocks flavor with
              | none => simp [hirBlocks] at hlift
              | some irBlocks =>
                simp only [hirBlocks, Option.some.injEq] at hlift; subst hlift
                let lay := hints.layout
                let SA := stackArgsOwn rb0.sp dq stackVals
                have hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
                    ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧
                      initFnBlockState lay bin = some (stTgt, paramTys) := by
                  intro bid b hb
                  obtain ⟨_, hlb⟩ := liftFnBlocks_of_mach_getElem?' flavor m hints 0 m.blocks irBlocks bid b hirBlocks hb
                  rw [Nat.zero_add] at hlb; unfold liftFnBlock at hlb
                  cases hbin' : hints.blockIns[bid]? with
                  | none => simp [hbin'] at hlb
                  | some bin' =>
                    simp only [hbin', bind, Option.bind] at hlb
                    cases hinit' : initFnBlockState hints.layout bin' with
                    | none => simp [hinit'] at hlb
                    | some p0 => exact ⟨bin', p0.1, p0.2, rfl, hinit'⟩
                induction hreach generalizing mb bin st0 paramTys blockSA rb with
                | exit_hook hex =>
                  exact reaches_weaken_regsOwnMon (evalExclMon _ st0.nextId bin.exclMon)
                    (hExitHook _ _ _ mb bin st0 paramTys blockSA rb hex hmb hbin hinit hba hrel hsa)
                | conseq hpre _ ih =>
                  exact Reaches.conseq (sepConj_mono_right ctx (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA hpre)))))
                    (fun _ => Entails.rfl) (ih hmb hbin hinit hba hrel hsa)
                | bupd hupd _ ih =>
                  refine Reaches.bupd_left
                    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA hupd)))))
                      (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                        (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l SA _)))))
                        (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                          (sepConj_mono_right _ (bupd_frame_l _ _))))
                          (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _ (bupd_frame_l _ _)))
                            (Entails.trans (sepConj_mono_right ctx (bupd_frame_l _ _)) (bupd_frame_l _ _))))))
                    (ih hmb hbin hinit hba hrel hsa)
                | @pure_left _ args' φ P0 _ ih =>
                  refine Reaches.conseq (Entails.of_eq (show
                    ctx ∗ regsOwnMon (evalExclMon args'.reverse st0.nextId bin.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ SA ∗ (⌜φ⌝ ∗ P0) =
                    ⌜φ⌝ ∗ (ctx ∗ regsOwnMon (evalExclMon args'.reverse st0.nextId bin.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ SA ∗ P0) by sep_perm))
                    (fun _ => Entails.rfl) (Reaches.pure_left fun hφ => ih hφ hmb hbin hinit hba hrel hsa)
                | @exists_left α _ args' Φ _ ih =>
                  refine Reaches.conseq (Entails.of_eq (show
                    ctx ∗ regsOwnMon (evalExclMon args'.reverse st0.nextId bin.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ SA ∗ (∃ₛ x, Φ x) =
                    ∃ₛ x, (ctx ∗ regsOwnMon (evalExclMon args'.reverse st0.nextId bin.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ SA ∗ Φ x)
                    by simp only [sepExists_sepConj_right])) (fun _ => Entails.rfl)
                    (Reaches.exists_left fun x => ih x hmb hbin hinit hba hrel hsa)
                | @materialize_uninit _ args' R addr len _ ih =>
                  exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
                    (Reaches.materialize_uninit addr len fun bs hbs =>
                      Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
                        (ih bs hbs hmb hbin hinit hba hrel hsa))
                | @step_block bid' args' P' irb K hgetIr hwp _ ih =>
                  obtain ⟨mb', hmb', hlb⟩ :=
                    liftFnBlocks_getElem?' flavor m hints 0 m.blocks irBlocks bid' irb hirBlocks hgetIr
                  rw [hmb] at hmb'; simp only [Option.some.injEq] at hmb'; subst hmb'
                  rw [Nat.zero_add] at hlb; unfold liftFnBlock at hlb
                  have hinit' : initFnBlockState hints.layout bin = some (st0, paramTys) := hinit
                  have hba' : blockStackArgs hints.layout bin = some blockSA := hba
                  simp only [hbin, hinit', hba', bind, Option.bind] at hlb
                  by_cases hbu : mb.isUnreachable = true
                  · simp only [hbu, ↓reduceIte, Option.some.injEq] at hlb; subst hlb
                    unfold wpBlock at hwp; dsimp only [wpTerm] at hwp
                    exact Reaches.conseq (Entails.of_eq (show
                      ctx ∗ regsOwnMon (evalExclMon args'.reverse st0.nextId bin.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                        framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ SA ∗ P' =
                      (ctx ∗ regsOwnMon (evalExclMon args'.reverse st0.nextId bin.exclMon) rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                        framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ SA) ∗ P'
                      by sep_perm)) (fun _ => Entails.rfl)
                      (wpOps_nil_unreachable_reaches' rfl (fun _ _ h => h) hwp)
                  simp only [Bool.eq_false_iff.mpr hbu, Bool.false_eq_true, ↓reduceIte] at hlb
                  cases hinsts : liftFnInsts hints.layout st0 mb.insts flavor blockSA with
                  | none => simp [hinsts] at hlb
                  | some st1 =>
                    simp only [hinsts] at hlb
                    cases hterm : liftFnTerm m hints st1 (mb.startOff + fnMachInstsByteLen mb.insts) mb.term flavor blockSA with
                    | none => simp [hterm] at hlb
                    | some p2 =>
                      rcases p2 with ⟨irTerm, st2⟩
                      simp only [hterm, Option.some.injEq] at hlb; subst hlb
                      obtain ⟨hatom_al, hchkB, hchkSymInsts⟩ := checkFnMachAtom_block hchkAtom hmb
                      have hchkTermSym := checkFnMachAtom_block_term_sym hchkAtom hmb
                      unfold checkFnMachBlock at hchkB
                      obtain ⟨hchkInsts, hchkTerm⟩ := Bool.and_eq_true _ _ |>.mp hchkB
                      have hrev0 : st0.revOps = [] := (initFnBlockState_spec hinit).2.2.2.2.2.2.2.1
                      have hst0_mon : st0.exclMon = bin.exclMon := initFnBlockState_exclMon hinit
                      obtain ⟨dInsts, hdInsts⟩ := liftFnInsts_delta hvalid hinsts
                      obtain ⟨dTerm, hdTerm⟩ := liftFnTerm_delta hvalid hall64 hterm
                      have hops_eq : st2.revOps.reverse = dInsts.reverse ++ dTerm.reverse := by
                        rw [hdTerm, hdInsts, hrev0, List.append_nil, List.reverse_append]
                      unfold wpBlock at hwp; dsimp only at hwp; rw [hops_eq] at hwp
                      have hbu_false : mb.isUnreachable = false := Bool.eq_false_iff.mpr hbu
                      rw [← hst0_mon]
                      refine liftFnInsts_unwind_stack_sound_tail_sp_on hvalid hctx hatom_al hcallees hCallUnw hUnwindPost
                        hchkInsts hchkSymInsts hinsts hdInsts hrel hsa hwp ?_ hcallAddr
                        (fun mi hmi t ht => gotSlotsOk_of_mem_block_inst hgot (List.mem_of_getElem? hmb) hmi ht)
                        (fun off' hoff' => mem_liveCallOffsets_of_inst_off (List.mem_of_getElem? hmb) hbu_false hoff')
                      intro env1 Q1 rb1 hrel1 hsa1 hwp1
                      have hsa1_lt : ∀ (sidx id : Nat), (blockSA[sidx]?).join = some id → id < st1.nextId :=
                        fun sidx id hg => (hsa1.ok sidx id hg).1
                      refine liftFnTerm_unwind_stack_sound_tail_sp_on hvalid hall64 hctx hatom_al hcallees hcallAddr
                        hCallUnw hTailUnw hUnwindPost hchkTerm hchkTermSym hsa1_lt hterm hdTerm hrel1 hwp1 hInitOfMach
                        ?_ ?_ ?_ (fun t ht hcall => mem_liveCallOffsets_of_term (List.mem_of_getElem? hmb) hbu_false ht hcall)
                      · intro nextBid nextMb nextBin nextSt0 nextPT nextArgs Q2
                            hnextMb hnextBin hnextInit hnextRel hsaTrans hK2
                        obtain ⟨nextSA, hnextSA⟩ := initFnBlockState_has_blockStackArgs hnextInit
                        exact ih nextBid nextArgs Q2 hK2 hnextMb hnextBin hnextInit hnextSA hnextRel
                          (hsaTrans hsa1 nextSA hnextSA)
                      · intro retVals Q2 hcs hretMatch hpostIr
                        have hq_alloca :
                            Q2 ⊢ |==> (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                              (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) := by
                          rw [← bupd_trans]; exact Entails.trans hpostIr (bupd_mono (hRetAlloca retVals))
                        refine Reaches.bupd_left
                          (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA hq_alloca)))))
                            (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                              (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l SA _)))))
                              (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                                (sepConj_mono_right _ (bupd_frame_l _ _))))
                                (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1) (bupd_frame_l _ _)))
                                  (Entails.trans (sepConj_mono_right ctx (bupd_frame_l _ _)) (bupd_frame_l _ _)))))) ?_
                        have hremerge := framePartition_remerge (pl := pl) (lay := lay) (rb0 := rb0)
                          (env := env1) (nextId := st1.nextId) (slots := st1.slots) (atomBase := pl.atomAddr atom.id) hvalid
                        have hfree := stackBelow_free_uninit (sp := rb0.sp)
                          (rem := lay.maxCalleeStack) (frame := lay.frameSize) hsp_bound
                        rw [Nat.add_comm lay.maxCalleeStack lay.frameSize] at hfree
                        have hbupd_fin :
                            ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
                              SA ∗ (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                                (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ⊢
                            |==> finalPost rb0.x30 := by
                          refine Entails.trans (Entails.of_eq (show
                            ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
                              SA ∗ (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                                (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) =
                            (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              SA ∗ (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ∗
                            (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id)) by sep_perm)) ?_
                          refine Entails.trans (sepConj_mono_right _ hremerge) ?_
                          refine Entails.trans (bupd_frame_l _ _) ?_
                          rw [← bupd_trans (finalPost rb0.x30)]
                          refine bupd_mono ?_
                          refine Entails.trans (Entails.of_eq (show
                            (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              SA ∗ (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ∗
                            ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize =
                            ctx ∗ regsOwn rb1 ∗
                              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                                ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗
                              SA ∗ (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals) by sep_perm)) ?_
                          rw [hfree]
                          exact Entails.trans (sepConj_elim_right ctx _) (hRetPost rb1 retVals hcs hretMatch)
                        exact Reaches.bupd_left hbupd_fin (Reaches.refl_post onExit rb0.x30 finalPost)
                      · intro rb' retVals Q2 hcs hretMatch hpostIr
                        have hq : Q2 ⊢ |==> (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals) := by
                          cases hA : hints.layout.allocaSizes <;> simpa [lay, hA] using hpostIr
                        refine Entails.trans (sepConj_mono_right (regsOwn rb') (sepConj_mono_right _ (sepConj_mono_right SA hq))) ?_
                        refine Entails.trans (sepConj_mono_right (regsOwn rb') (sepConj_mono_right _ (bupd_frame_l SA _))) ?_
                        refine Entails.trans (sepConj_mono_right (regsOwn rb') (bupd_frame_l _ _)) ?_
                        refine Entails.trans (bupd_frame_l _ _) ?_
                        rw [← bupd_trans (finalPost rb0.x30)]
                        exact bupd_mono (hRetPost rb' retVals hcs hretMatch)
            · simp [Bool.eq_false_iff.mpr hEchk] at hlift
  · simp [Bool.eq_false_iff.mpr hvalid] at hlift

private theorem valsMatchEntryLocsStack_len' {rb0 : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val}, valsMatchEntryLocsStack rb0 stackVals locs vs → vs.length = locs.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | (loc, ty) :: _, vs, h => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest => cases v <;> try exact False.elim h
                        all_goals simp [valsMatchEntryLocsStack_len' h.2]

private theorem valsMatchEntryLocsStack_gpr_getElem?' {rb0 : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val} {k : Nat} {idx : BitVec 5},
      valsMatchEntryLocsStack rb0 stackVals locs vs → locs[k]? = some (.gpr idx, .i64) →
      vs[k]? = some (.i64 (rb0.readReg64 (.gpr idx)))
  | [], _, _, _, _, hget => by simp at hget
  | (loc, ty) :: _, vs, k, idx, h, hget => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest =>
        cases v <;> try exact False.elim h
        all_goals cases k with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget; cases hget.1 <;> simp [h.1]
          | succ k' => simp only [List.getElem?_cons_succ] at hget ⊢; exact valsMatchEntryLocsStack_gpr_getElem?' h.2 hget

private theorem valsMatchEntryLocsStack_vreg_getElem?' {rb0 : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val} {k : Nat} {idx : BitVec 5},
      valsMatchEntryLocsStack rb0 stackVals locs vs → locs[k]? = some (.vreg idx, .v128) →
      vs[k]? = some (.v128 (rb0.readVReg128 idx))
  | [], _, _, _, _, hget => by simp at hget
  | (loc, ty) :: _, vs, k, idx, h, hget => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest =>
        cases v <;> try exact False.elim h
        all_goals cases k with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget; cases hget.1 <;> simp [h.1]
          | succ k' => simp only [List.getElem?_cons_succ] at hget ⊢; exact valsMatchEntryLocsStack_vreg_getElem?' h.2 hget

private theorem valsMatchEntryLocsStack_stackArg_getElem?' {rb0 : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val} {k sidx : Nat},
      valsMatchEntryLocsStack rb0 stackVals locs vs → locs[k]? = some (.stackArg sidx, .i64) →
      ∃ v : BitVec 64, stackVals[sidx]? = some v ∧ vs[k]? = some (.i64 v)
  | [], _, _, _, _, hget => by simp at hget
  | (loc, ty) :: _, vs, k, sidx, h, hget => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest =>
        cases v <;> try exact False.elim h
        all_goals cases k with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget; cases hget.1 <;> exact ⟨_, h.1, rfl⟩
          | succ k' => simp only [List.getElem?_cons_succ] at hget ⊢; exact valsMatchEntryLocsStack_stackArg_getElem?' h.2 hget

private theorem envGet_reverse_of_getElem?'' (xs : List Val) (k : Nat) (v : Val)
    (hget : xs[k]? = some v) : envGet xs.reverse (toDeBruijn xs.length k) = v := by
  have hk : k < xs.length :=
    Nat.lt_of_not_ge fun h => by rw [List.getElem?_eq_none h] at hget; cases hget
  have hget' : xs[k] = v := by rw [List.getElem?_eq_getElem hk] at hget; exact Option.some.inj hget
  have hrev := envGet_reverse_append_idx' xs [] k hk
  simp only [List.append_nil] at hrev
  simpa [toDeBruijn, hget'] using hrev

private theorem initFnBlockState_entry_stack_sound' {pl : LinkPlacement} {lay : FrameLayout}
    {entryBin : FnBlockInHint} {st0 : FnLiftState} {paramTys : List Ty}
    {entrySA : List (Option Nat)} {rb0 : MachineRegs} {stackVals : List (BitVec 64)}
    {entryArgs : List Val} {atomBase : BitVec 64}
    (hchk : checkEntryBin entryBin lay.numStackArgs = true)
    (hinit : initFnBlockState lay entryBin = some (st0, paramTys))
    (hsa_blk : blockStackArgs lay entryBin = some entrySA)
    (hsp_bound : lay.frameSize ≤ rb0.sp.toNat) (hsp_align : rb0.sp.toNat % 16 = 0)
    (hvm : valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs entryArgs) :
    FnStateRel pl lay rb0 st0 entryArgs.reverse rb0 atomBase ∧
    StackArgsRel lay stackVals entrySA st0.nextId entryArgs.reverse ∧
    st0.slots = List.replicate lay.numSlots none := by
  unfold checkEntryBin at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hsp0, hfl0⟩, hsymAll⟩, hssaAll⟩, _⟩, _⟩ := hchk
  obtain ⟨hd, hvd, hspT, hspLo, hspHi, hspAl, hslLen, _, hflNext, hgprT, hvregT, hslotT⟩ := initFnBlockState_spec hinit
  simp only [hfl0, Bool.false_eq_true, ↓reduceIte] at hflNext
  have hlen := valsMatchEntryLocsStack_len' hvm
  have hslots_none : ∀ (sid : Nat) (sv : SymVal), (st0.slots[sid]?).join = some sv → False := by
    intro sid sv hs
    rcases hslotT sid sv hs with ⟨_, hmem⟩ | ⟨_, _, _, hgetk, _, _⟩
    · have := hsymAll (.slot sid, sv) hmem; simp at this
    · have := hssaAll (.slot sid, _) (List.mem_of_getElem? hgetk); simp at this
  have hslots_eq : st0.slots = List.replicate lay.numSlots none := by
    apply List.ext_getElem
    · simp [hslLen]
    · intro i hi1 _
      rw [List.getElem_replicate]
      cases hget : st0.slots[i] with
      | none => rfl
      | some sv => exact (hslots_none i sv (by rw [List.getElem?_eq_getElem hi1, hget]; rfl)).elim
  have hsa_rel : StackArgsRel lay stackVals entrySA st0.nextId entryArgs.reverse := by
    obtain ⟨hlen_sa, hok_sa⟩ := blockStackArgs_spec hsa_blk
    refine ⟨hlen_sa, fun sidx id hget => ?_⟩
    obtain ⟨k, hk, hgetk, rfl⟩ := hok_sa sidx id hget
    obtain ⟨v, hv_stack, hvs_k⟩ := valsMatchEntryLocsStack_stackArg_getElem?' hvm hgetk
    have hrev_k := envGet_reverse_of_getElem?'' entryArgs id _ hvs_k
    rw [hlen, ← hflNext.2] at hrev_k
    exact ⟨by rw [hflNext.2]; exact hk, v, hv_stack, hrev_k⟩
  refine ⟨{
    depth := hd, vdepth := hvd, slots_len := hslLen, len_eq := by simp [hlen, hflNext.2],
    sp_bound := hsp_bound, sp_align := hsp_align, sp_eq := by rw [hspT, hsp0]; simp,
    sp_range := by rw [hspT]; exact ⟨hspLo, hspHi⟩, sp_off_align := by rw [hspT]; exact hspAl,
    d_saved := SimdCalleePreservedMask.refl _ rb0,
    gpr_ok := ?_,
    vreg_ok := by
      intro idx id hv
      obtain ⟨k, hk, hgetk, rfl⟩ := hvregT idx id hv
      have hrev_v := envGet_reverse_of_getElem?'' entryArgs id _ (valsMatchEntryLocsStack_vreg_getElem?' hvm hgetk)
      rw [hlen, ← hflNext.2] at hrev_v
      exact ⟨by rw [hflNext.2]; exact hk, hrev_v⟩,
    slots_wf := fun sid sv hs => (hslots_none sid sv hs).elim,
    flags_ok := fun _ hf => (by rw [hflNext.1] at hf; cases hf),
    excl_ok := initFnBlockState_exclMon_lt hinit }, hsa_rel, hslots_eq⟩
  intro idx sv h31 hg
  rcases hgprT idx sv h31 hg with ⟨_, hmem⟩ | ⟨k, ty, hk, hgetk, _, rfl⟩
  · have h1 := hsymAll (.gpr idx, sv) hmem
    cases sv with
    | savedCallee c =>
      have hidx : idx = c.toIdx := beq_iff_eq.mp h1; subst hidx
      exact ⟨trivial, (CalleeReg.read_eq_readReg64 rb0 c).symm⟩
    | _ => simp at h1
  · have h1 := hssaAll (.gpr idx, ty) (List.mem_of_getElem? hgetk)
    cases ty with
    | i64 =>
      have hrev_v := envGet_reverse_of_getElem?'' entryArgs k _ (valsMatchEntryLocsStack_gpr_getElem?' hvm hgetk)
      rw [hlen, ← hflNext.2] at hrev_v
      exact ⟨by rw [hflNext.2]; exact hk, hrev_v⟩
    | _ => simp at h1

private theorem checkFnDecompiledGotAt_entry' {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints}
    {fn : IRFn} {flavor : AbiFlavor} {entryBin : FnBlockInHint}
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) :
    hints.layout.checkValid = true ∧ fn.entry = m.entry ∧ fn.allocas = hints.layout.allocaSizes ∧
    checkEntryBin entryBin hints.layout.numStackArgs = true ∧
    ∃ entryMb stEntry entryParamTys,
      m.blocks[m.entry]? = some entryMb ∧ entryMb.startOff = m.entryOff ∧
      initFnBlockState hints.layout entryBin = some (stEntry, entryParamTys) := by
  unfold checkFnDecompiledGotAt at hdec
  have hlift : liftFnAt m hints flavor = some fn := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hdec).2
  unfold liftFnAt at hlift
  by_cases hvalid : hints.layout.checkValid = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
    by_cases hlen : (hints.blockIns.length != m.blocks.length) = true
    · simp [hlen] at hlift
    · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte, hentryBin, bind, Option.bind] at hlift
      cases hEntryMb : m.blocks[m.entry]? with
      | none => simp [hEntryMb] at hlift
      | some entryMb =>
        simp only [hEntryMb] at hlift
        by_cases hOff0 : (entryMb.startOff != m.entryOff) = true
        · simp [hOff0] at hlift
        · have hStart0 : entryMb.startOff = m.entryOff := by simpa [bne_iff_ne] using Bool.eq_false_iff.mpr hOff0
          simp only [Bool.eq_false_iff.mpr hOff0, Bool.false_eq_true, ↓reduceIte] at hlift
          by_cases hEchk : checkEntryBin entryBin hints.layout.numStackArgs = true
          · simp only [hEchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
            cases hirBlocks : liftFnBlocks m hints 0 m.blocks flavor with
            | none => simp [hirBlocks] at hlift
            | some irBlocks =>
              simp only [hirBlocks, Option.some.injEq] at hlift; subst hlift
              obtain ⟨_, hlb⟩ := liftFnBlocks_of_mach_getElem?' flavor m hints 0 m.blocks irBlocks m.entry entryMb hirBlocks hEntryMb
              rw [Nat.zero_add] at hlb; unfold liftFnBlock at hlb
              simp only [hentryBin, bind, Option.bind] at hlb
              cases hinit : initFnBlockState hints.layout entryBin with
              | none => simp [hinit] at hlb
              | some p0 => exact ⟨hvalid, rfl, rfl, hEchk, entryMb, p0.1, p0.2, rfl, hStart0, rfl⟩
          · simp [Bool.eq_false_iff.mpr hEchk] at hlift
  · simp [Bool.eq_false_iff.mpr hvalid] at hlift

/-- **Unwind-Aware SP- and Alloca-Layout-Aware Lifter Soundness Theorem**:
    exact unwind mirror of `liftFnAtom_sound_tail_gotAt_sp_on`, concluding
    `UnwindAbiCallOk onExit onUnwind (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor`. -/
theorem liftFnAtom_unwind_sound_tail_gotAt_sp_on {onExit : ProcessOutcome → Prop}
    {onUnwind : BitVec 64 → SepProp} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callUnwind tailUnwind : BitVec 64 → BitVec 64 → SepProp)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvUnwindTailSpOn onExit (callUnwind sp0) (tailUnwind sp0) atom pl ctx
        hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hCallUnw : ∀ (sp0 pc' : BitVec 64),
      callUnwind sp0 pc' ⊢
        |==> (allocasUninit (allocaBaseOf hints.layout sp0) hints.layout.allocaSizes 0 ∗ onUnwind pc'))
    (hTailUnw : ∀ (sp0 pc' : BitVec 64), tailUnwind sp0 pc' ⊢ |==> onUnwind pc')
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) fn (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrUnwindOk onExit (callUnwind sp0) ctx hints.layout.maxCalleeStack
        (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    UnwindAbiCallOk onExit onUnwind (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
      ctx abiSpec flavor := by
  apply UnwindAbiCallOk.of_exact_stack
  intro rb0 hsp_align
  rw [hbridge.stackEq]
  obtain ⟨hvalid, hfnEntry, hfnAllocas, hEchk, entryMb, stEntry, entryParamTys,
    hEntryMb, hStart0, hinitEntry⟩ := checkFnDecompiledGotAt_entry' hdec hentryBin
  let lay := hints.layout
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.post rb0 rb')
    ∨ₛ
    (StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ onUnwind pc')
  have halloc : StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ⊢
      ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
        ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize := by
    have hle : StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ⊢
        ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
          StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) := by
      unfold StackBelow
      refine pure_sepConj_elim_left fun hcap =>
        pure_sepConj_intro_left hcap (pure_sepConj_intro_left hcap Entails.rfl)
    refine Entails.trans hle ?_
    have h := stackBelow_alloc (sp := rb0.sp) (cap := lay.frameSize + lay.maxCalleeStack)
      (frame := lay.frameSize) (Nat.le_add_right _ _)
    exact sepConj_mono_right _ (by simpa [Nat.add_sub_cancel_left] using h)
  have hbridgeStack := hbridge.toStackSp
  refine Reaches.conseq (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
    (sepConj_mono halloc (hbridgeStack.bridge_ok rb0)))) (fun _ => Entails.rfl) ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun dq => ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun stackVals => ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun entryArgs => ?_
  refine Reaches.conseq (Entails.of_eq (show
    ctx ∗ regsOwn rb0 ∗
      (⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗ ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗
      (⌜valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs entryArgs ∧
        ∀ (rb' : MachineRegs) (retVals : List Val),
          CalleeSavedPreservedFor flavor rb0 rb' →
          valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
          stackArgsOwn rb0.sp dq stackVals ∗ (irSpec rb0.sp).post entryArgs retVals ⊢ abiSpec.post rb0 rb'⌝ ∗
        (stackArgsOwn rb0.sp dq stackVals ∗ (irSpec rb0.sp).pre entryArgs)) =
    ⌜valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs entryArgs ∧
      ∀ (rb' : MachineRegs) (retVals : List Val),
        CalleeSavedPreservedFor flavor rb0 rb' →
        valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
        stackArgsOwn rb0.sp dq stackVals ∗ (irSpec rb0.sp).post entryArgs retVals ⊢ abiSpec.post rb0 rb'⌝ ∗
      ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗ ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize ∗
        stackArgsOwn rb0.sp dq stackVals ∗ (irSpec rb0.sp).pre entryArgs) by sep_perm))
    (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun ⟨hEntryArgs, hPostBridge⟩ => Reaches.pure_left fun hcap_bound => Reaches.pure_left fun hsp_bound => ?_
  let SA := stackArgsOwn rb0.sp dq stackVals
  obtain ⟨entrySA, hentrySA⟩ := initFnBlockState_has_blockStackArgs hinitEntry
  obtain ⟨hrelEntry, hsaEntry, hslotsEntry⟩ :=
    initFnBlockState_entry_stack_sound' (atomBase := pl.atomAddr atom.id)
      hEchk hinitEntry hentrySA hsp_bound hsp_align hEntryArgs
  have hsplit := framePartition_split (pl := pl) (rb0 := rb0) (env := entryArgs.reverse)
    (nextId := stEntry.nextId) (atomBase := pl.atomAddr atom.id) hvalid
  rw [← hslotsEntry] at hsplit
  refine Reaches.conseq (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
    (sepConj_mono_right _ (sepConj_mono_left _ hsplit)))) (Entails.of_eq (show
    ctx ∗ regsOwn rb0 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
        framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id)) ∗
      (SA ∗ (irSpec rb0.sp).pre entryArgs) =
    ctx ∗ regsOwn rb0 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id) ∗
      SA ∗ ((irSpec rb0.sp).pre entryArgs ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0) by sep_perm)))
    (fun _ => Entails.rfl) ?_
  have hva_ent :
      ctx ∗ regsOwn rb0 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id) ∗
        SA ∗ ((irSpec rb0.sp).pre entryArgs ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0) ⊢
      ⌜∀ (i sz : Nat), lay.allocaSizes[i]? = some sz → (allocaBaseOf lay rb0.sp i).toNat + sz ≤ USER_VA_LIMIT⌝ :=
    Entails.trans (sepConj_elim_right ctx _) (Entails.trans (sepConj_elim_right (regsOwn rb0) _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right SA _) (Entails.trans (sepConj_elim_right ((irSpec rb0.sp).pre entryArgs) _)
          (allocasUninit_va_bounds_all (fun i sz hi => frameLayout_alloca_pos hvalid hi)))))))
  refine Reaches.assert_pure hva_ent fun hva_all => ?_
  have hir0 := (hok rb0.sp).toExit (exitHook := fun _ _ _ _ _ => False) (allocaBaseOf lay rb0.sp) entryArgs
    (hinv rb0.sp hvalid hcap_bound hsp_align hva_all)
  rw [hfnEntry, hfnAllocas] at hir0
  have hrun := liftFnBlock_reaches_unwind_sp_on (finalPost := finalPost)
    hctx hgot hdec hall64 hsp_bound (hcallees rb0.sp) (hCallUnw rb0.sp) (hTailUnw rb0.sp)
    (fun pc' => Entails.trans (sepOr_intro_right _ _) (bupd_intro _))
    hir0
    (fun retVals => by
      cases hA : lay.allocaSizes with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte, allocasUninit]; exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _)
      | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (bupd_intro _))
    (fun rb' retVals hcs hretMatch => by
      have hpost_body :
          SA ∗ (if lay.allocaSizes.isEmpty then (irSpec rb0.sp).post entryArgs retVals ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0
                else (match lay.allocaSizes with
                      | [] => fun rv => (irSpec rb0.sp).post entryArgs rv ∗ allocasUninit (allocaBaseOf lay rb0.sp) [] 0
                      | _ => (irSpec rb0.sp).post entryArgs) retVals) ⊢ abiSpec.post rb0 rb' := by
        cases hA : lay.allocaSizes with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte, allocasUninit, sepConj_emp]; exact hPostBridge rb' retVals hcs hretMatch
        | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; exact hPostBridge rb' retVals hcs hretMatch
      refine Entails.trans (sepConj_mono_right (regsOwn rb') (sepConj_mono_right _ hpost_body)) ?_
      refine Entails.trans ?_ (Entails.trans (sepOr_intro_left _ _) (bupd_intro _))
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono (pure_intro rfl) ?_)
      refine Entails.trans ?_ (sepExists_intro
        (fun rb'' => ⌜CalleeSavedPreservedFor flavor rb0 rb''⌝ ∗ regsOwn rb'' ∗
          StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.post rb0 rb'') rb')
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono (pure_intro hcs) Entails.rfl))
    (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
    hEntryMb hentryBin hinitEntry hentrySA hrelEntry hsaEntry (hcallAddr rb0.sp)
  have hentryMon : entryBin.exclMon = none := by
    unfold checkEntryBin at hEchk
    simp only [Bool.and_eq_true] at hEchk
    exact Option.isNone_iff_eq_none.mp hEchk.2
  rw [hStart0, hentryMon, evalExclMon_none, regsOwnMon_none] at hrun
  exact hrun

end VDec.Lift
