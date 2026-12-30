/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Core.V4.L2.Raise

/-!
# `NoTpidr` + `tailAllocCallees` Regression Tests (`Arm64NoTpidrTailAllocTests`)

Kernel-checked (`decide +kernel`) regression tests for
`arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc` and
`arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc_liveVeneers` covering an atom with
`.localAlloca 0 16` + `.saved × 2` (`frameSize = 32`, `frameChunksTopNonAllocaBytes = 16`)
that calls the SAME target (`.sym "helper" false`) via:
1. a regular `.call26` `Op.call` (`sym := 0` in `hints.callees`, `calleeStack ≤ maxCalleeStack`), and
2. a `.jump26` tail call (`sym := 1` in `hints.tailAllocCallees`, `tailAllocStack = 32 + maxCalleeStack > 16`,
   reclaiming `allocaRes`) with ZERO `tpidrOwn` obligations.

Also checks negative `checkArm64Atom = false` cases, L2 `raiseFn` composition, `FnSpecAt` lifting,
and strict `#print axioms` purity.

- **Layer / Role**: AArch64 V4 atom-bridge unit tests (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.L2
open ProofLib.Arm64.V4

namespace ProofLib.Arm64.Testing.V4.Arm64NoTpidrTailAllocTests

private def mixedFnAtomId : AtomId := ⟨"mixed_tail_alloc.o", 0⟩

/-- Synthetic AArch64 atom with `.localAlloca 0 16` + `.saved × 2` (`x29`, `x30`) calling the same
    symbol `helper` via regular `.call26` (`BL` at `+0x10`) on the non-zero branch and `.jump26`
    tail call (`B` at `+0x2c`) on the zero branch. -/
private def mixedFnAtom : CodeAtom :=
  { id := mixedFnAtomId
    debugName := "mixed_fn"
    align := 4
    bytes := [
      0xff#8, 0x83#8, 0x00#8, 0xd1#8, -- 0x00: sub sp, sp, #32
      0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, -- 0x04: stp x29, x30, [sp, #16]
      0xe0#8, 0x03#8, 0x00#8, 0xf9#8, -- 0x08: str x0, [sp]
      0xa0#8, 0x00#8, 0x00#8, 0xb4#8, -- 0x0c: cbz x0, +20 (-> 0x20)
      0x00#8, 0x00#8, 0x00#8, 0x94#8, -- 0x10: bl helper
      0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, -- 0x14: ldp x29, x30, [sp, #16]
      0xff#8, 0x83#8, 0x00#8, 0x91#8, -- 0x18: add sp, sp, #32
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, -- 0x1c: ret
      0xe0#8, 0x03#8, 0x40#8, 0xf9#8, -- 0x20: ldr x0, [sp]
      0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, -- 0x24: ldp x29, x30, [sp, #16]
      0xff#8, 0x83#8, 0x00#8, 0x91#8, -- 0x28: add sp, sp, #32
      0x00#8, 0x00#8, 0x00#8, 0x14#8  -- 0x2c: b helper
    ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym "helper" false, addend := 0 },
      { offset := 0x2c, kind := .jump26, target := .sym "helper" false, addend := 0 }
    ] }

private def mixedCc : CallConv Arm64Loc :=
  { argLocs := [Arm64Loc.x0]
    retLocs := [Arm64Loc.x0]
    preservedLocs := Arm64Loc.aapcs64Preserved
    argTys := [.int .w64]
    retTys := [.int .w64]
    stackAlign := 16
    callerReturnSlot := false }

private def mixedCcEntries : List (CallConvId × CallConv Arm64Loc) :=
  [(0, mixedCc), (1, mixedCc)]

private def mixedCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (mixedCcEntries.find? fun p => p.1 == id).map Prod.snd }

private def mixedCallDesc : Arm64AtomCalleeDesc :=
  { sym := 0, target := .sym "helper" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }

private def mixedTailDesc : Arm64AtomCalleeDesc :=
  { sym := 1, target := .sym "helper" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }

private def savedX29Spilled : List (Arm64Loc × SavedLocState) :=
  [ (Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg),
    (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg),
    (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg),
    (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64),
    (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg),
    (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg),
    (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg) ]

private def mixedHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 0
    chunks := [.localAlloca 0 16, .saved, .saved]
    spills := [{ slot := 0, offsetFromEntrySp := -32, size := 16 }]
    callees := [mixedCallDesc]
    blocks := [
      { off := 0x0, insnsLen := 4
        entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
        spOff := 0
        saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp mixedCc
        retState := .inReg
        freeSlots := [-16, -8]
        dead := false },
      { off := 0x10, insnsLen := 4
        entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
        spOff := -32
        saved := savedX29Spilled
        retState := .spilled (-8) .w64
        freeSlots := []
        dead := false },
      { off := 0x20, insnsLen := 4
        entryLocs := []
        spOff := -32
        saved := savedX29Spilled
        retState := .spilled (-8) .w64
        freeSlots := []
        dead := false }
    ]
    tailAllocCallees := [mixedTailDesc] }

private def mixedL1 : V4Fn :=
  { cc := 0
    entry := 0
    allocas := [{ size := 16, align := 16 }]
    blocks := [
      { params := [.int .w64]
        ops := [
          .pure (.allocaAddr 0 0) [],
          .store .w64 0 1,
          .pure (.const .w64 0#64) [],
          .pure (.cmp .eq .w64) [2, 0]
        ]
        term := .condBr 0 2 [] 1 [3] },
      { params := [.int .w64]
        ops := [.call 0 1 [0]]
        term := .ret [0] },
      { params := []
        ops := [.pure (.allocaAddr 0 0) [], .load .w64 0]
        term := .tailCall 1 1 [0] }
    ] }

private def mixedL2 : V4Fn :=
  raiseFn .erased mixedL1 L2Hints.default

/-- Positive Cert 1 check: distinct `sym := 0` (`callees`) and `sym := 1` (`tailAllocCallees`)
    for the exact same target `.sym "helper" false`. -/
theorem mixedFn_atom_ok :
    checkArm64Atom mixedFnAtom mixedCcTable mixedHints mixedL1 = true := by
  decide +kernel

/-- Positive `NoTpidr` TLS-free check on `mixedL1`. -/
theorem mixedFn_no_tls : fnUsesTlsBase mixedL1 = false := by
  decide +kernel

/-- Positive `checkAtomNoTpidr` check on `mixedFnAtom` with non-empty `tailAllocCallees`. -/
theorem mixedFn_no_tpidr : checkAtomNoTpidr mixedFnAtom mixedHints = true := by
  decide +kernel

/-- Negative Cert 1 check: when `tailAllocCallees` has a mismatched `sym` (`sym := 99`),
    `checkArm64Atom` rejects the `.jump26` tail call. -/
theorem mixedFn_bad_tail_sym_fails :
    checkArm64Atom mixedFnAtom mixedCcTable
      { mixedHints with tailAllocCallees := [{ mixedTailDesc with sym := 99 }] } mixedL1 = false := by
  decide +kernel

/-- Negative Cert 1 check: moving the tail-call descriptor out of `tailAllocCallees` while leaving
    only `sym := 0` in `callees` rejects the `Term.tailCall 1 1 [0]` terminator. -/
theorem mixedFn_missing_tail_pool_fails :
    checkArm64Atom mixedFnAtom mixedCcTable
      { mixedHints with tailAllocCallees := [] } mixedL1 = false := by
  decide +kernel

/-- End-to-end `NoTpidr` lowering with `AtomLiveVeneersLoaded` and raised L2 `mixedL2`, matching
    the exact shape emitted by `arm64-decompile` (`v4_tail_alloc_callees = true`). -/
theorem mixedFn_lowerSoundWith_tailAlloc_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (ctx : SepProp) [hPers : SepPersistent ctx]
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (tailAllocStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded mixedFnAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded mixedFnAtom mixedHints pl)
    (hStackLe : ∀ d ∈ mixedHints.callees, calleeStack d ≤ maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ mixedHints.tailAllocCallees,
      tailAllocStack d ≤ mixedHints.frameSize + maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout mixedHints.frameSize mixedHints.chunks ab →
      desc ∈ mixedHints.callees →
      mixedCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailAllocCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout mixedHints.frameSize mixedHints.chunks ab →
      desc ∈ mixedHints.tailAllocCallees →
      mixedCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ∃ calleeSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes mixedL2.allocas ab ∗ calleeSpec.pre args)) ∧
        (∀ args rets, calleeSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig calleeSpec))) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr mixedFnAtom.id) ctx envCtx
      mixedCc (mixedHints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout mixedHints.frameSize mixedHints.chunks) mixedL2 :=
  Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines (fnHi := mixedL2) (fnLo := mixedL1)
    (hPers := hPers) rfl (Entails.refl ctx)
    (raiseFn_refines_term arm64V4Arch .erased ctx hPers mixedL1
      L2Hints.default
      (rodataCtxOk_nil arm64V4Arch ctx)
      (rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc_liveVeneers onExit mixedFnAtom pl ctx
      mixedCcTable mixedCc mixedHints mixedL1 envCtx maxCalleeStack calleeStack
      (tailAllocStack := tailAllocStack)
      (hcc := rfl) (hPres := fun _ h => h) (hNoTls := mixedFn_no_tls)
      (hCode := hCode) (hVen := hVen) (hChk := mixedFn_atom_ok)
      (hStackLe := hStackLe) (hTailAllocStackLe := hTailAllocStackLe)
      (hCalls := hCalls) (hTailAllocCalls := hTailAllocCalls)
      (hNoPlainTailAlloca := Or.inr (Or.inl rfl)))

/-- End-to-end `NoTpidr` lowering with `AtomVeneersLoaded` and concrete distinct specs for regular
    `Op.call` (`sym := 0`, `calleeStack = 16`) vs `.jump26` tail call (`sym := 1`,
    `tailAllocStack = 48 > frameChunksTopNonAllocaBytes = 16`) targeting the exact same `helper`. -/
theorem mixedFn_distinct_specs_over_same_target
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (helperSpec : V4CallSpec SepProp)
    (sigCall sigTail : CallSig)
    (hSigCall : callConvToCallSig? mixedCc 16 .sysv = some sigCall)
    (hSigTail : callConvToCallSig? mixedCc 48 .sysv = some sigTail)
    (hNotUndef : pl.isUndefWeakTarget (.sym "helper" false) = false)
    (hCode : ctx ⊢ CodeAtomLoaded mixedFnAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded mixedFnAtom pl)
    (hHelperCall : ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym "helper" false) 0)
      (V4CallSpec.toCallSpec sigCall helperSpec))
    (hHelperTail : ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym "helper" false) 0)
      (V4CallSpec.toCallSpec sigTail helperSpec)) :
    let envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx := fun ab =>
      { symAddr := fun _ => 0#64
        calls := fun sym ccId spec =>
          ccId = 1 ∧
          ((sym = 0 ∧ spec = helperSpec) ∨
           (sym = 1 ∧
             spec = { helperSpec with pre := fun args => allocaRes mixedL1.allocas ab ∗ helperSpec.pre args }))
        callsInd := fun _ _ _ => False }
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr mixedFnAtom.id) ctx envCtx
      mixedCc (mixedHints.frameSize + 16) .sysv
      (FrameChunksAbLayout mixedHints.frameSize mixedHints.chunks) mixedL1 := by
  intro envCtx
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc onExit mixedFnAtom pl ctx
    mixedCcTable mixedCc mixedHints mixedL1 envCtx 16 (fun _ => 16)
    (tailAllocStack := fun _ => 48)
    (hcc := rfl) (hPres := fun _ h => h) (hNoTls := mixedFn_no_tls)
    (hCode := hCode) (hVen := hVen) (hChk := mixedFn_atom_ok)
    (hStackLe := fun _ _ => Nat.le_refl _)
    (hTailAllocStackLe := fun _ _ => by decide)
    (hCalls := ?_) (hTailAllocCalls := ?_)
    (hNoPlainTailAlloca := Or.inr (Or.inl rfl))
  · intro ab desc calleeCc sig spec _ hMem hCc hSig hCall
    simp only [mixedHints, List.mem_singleton] at hMem
    subst hMem
    simp only [mixedCallDesc, mixedCcTable, mixedCcEntries, List.find?] at hCc
    cases hCc
    simp only [mixedCallDesc] at hSig hCall
    rcases hCall with ⟨_, ⟨_, rfl⟩ | ⟨hZeroEqOne, _⟩⟩
    · rw [hSigCall] at hSig
      cases hSig
      exact ⟨hNotUndef, hHelperCall⟩
    · cases hZeroEqOne
  · intro ab desc calleeCc sig spec _ hMem hCc hSig hCall
    simp only [mixedHints, List.mem_singleton] at hMem
    subst hMem
    simp only [mixedTailDesc, mixedCcTable, mixedCcEntries, List.find?] at hCc
    cases hCc
    simp only [mixedTailDesc] at hSig hCall
    rcases hCall with ⟨_, ⟨hOneEqZero, _⟩ | ⟨_, rfl⟩⟩
    · cases hOneEqZero
    · rw [hSigTail] at hSig
      cases hSig
      exact ⟨hNotUndef, helperSpec, fun args => bupd_intro _, fun _ _ => Entails.rfl, hHelperTail⟩

/-- Polymorphic `FnSpecAt` lifting on top of `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca` with
    ZERO `tpidrOwn` or `SepNoTpidr` obligations. -/
theorem mixedFn_fnSpecAt_of_tailAlloc
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (spec : V4CallSpec SepProp) (sig : CallSig)
    (hSig : callConvToCallSig? mixedCc 48 .sysv = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx envCtx
      mixedCc 48 .sysv (FrameChunksAbLayout mixedHints.frameSize mixedHints.chunks) mixedL1)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      FrameChunksAbLayout mixedHints.frameSize mixedHints.chunks ab →
      spec.pre args ∗ allocaRes mixedL1.allocas ab ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } mixedL1 ab
          (fun rets => |==> (allocaRes mixedL1.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermNoTpidrWithTailAlloca hSig hLower hWp

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64NoTpidrTailAllocTests.0.ProofLib.Arm64.Testing.V4.Arm64NoTpidrTailAllocTests.mixedFn_lowerSoundWith_tailAlloc_liveVeneers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mixedFn_lowerSoundWith_tailAlloc_liveVeneers

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64NoTpidrTailAllocTests.0.ProofLib.Arm64.Testing.V4.Arm64NoTpidrTailAllocTests.mixedFn_distinct_specs_over_same_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mixedFn_distinct_specs_over_same_target

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64NoTpidrTailAllocTests.0.ProofLib.Arm64.Testing.V4.Arm64NoTpidrTailAllocTests.mixedFn_fnSpecAt_of_tailAlloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mixedFn_fnSpecAt_of_tailAlloc

end ProofLib.Arm64.Testing.V4.Arm64NoTpidrTailAllocTests
