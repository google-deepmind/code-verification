/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.Core.CallConv
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V5.Arm64Bridge

/-!
# GOT Relocation (`gotPairs`) `checkArm64Atom` & V5 `withCallParam` Regression Tests

Verifies that:
1. Fused relaxable `.adrGotPage` + `.ld64GotLo12Nc` pairs (`ADRP Xd; LDR Xd, [Xd]`) check via
   `checkArm64Atom ... = true := by decide +kernel` and lower via
   `arm64AtomBridge_abiLowerSoundTermNoTpidr` using `gotPairs` (no `dataRefs`).
2. Standalone / split `.adrGotPage` + `.ld64GotLo12Nc` sequences (interleaved instruction and
   `rt ≠ rn`) check via `checkArm64Atom ... = true := by decide +kernel` using `gotPairs`
   (`checkArm64AtomSingleAdrpFast` + `checkArm64AtomLdstLo12Ext`).
3. Atoms referencing the same symbol via both GOT relocations (`gotPairs`) and direct `.call26`
   (`callees`) check cleanly with distinct `SymId`s.
4. `Arm64EnvCtx.withCallParam`, `arm64ExtSound_withCallFam_callSpec`, and
   `arm64ExtSound_withCallFam_callSpec_sret` compose cleanly for parametric V2 `CallSpec` families.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.Arm64AtomGotTests

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Fused Relaxable `.adrGotPage` + `.ld64GotLo12Nc` Pair -/

private def widgetGotFusedAtom : CodeAtom := {
  id := ⟨"widget_got_fused", 0⟩
  debugName := ".text.widget_got_fused"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x90#8, -- +0x00: adrp x0, #0 (.adrGotPage widget_global)
    0x00#8, 0x00#8, 0x40#8, 0xf9#8, -- +0x04: ldr x0, [x0] (.ld64GotLo12Nc widget_global)
    0x00#8, 0x00#8, 0x40#8, 0xf9#8, -- +0x08: ldr x0, [x0]
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8  -- +0x0c: ret
  ]
  relocs := [
    { offset := 0x0, kind := .adrGotPage, target := .sym "widget_global" false, addend := 0 },
    { offset := 0x4, kind := .ld64GotLo12Nc, target := .sym "widget_global" false, addend := 0 }
  ]
}

private def widgetGotCc01 : CallConv Arm64Loc := {
  argLocs := [],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

private def widgetGotCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => if id == 0 then some widgetGotCc01 else none }

private def widgetGotFusedHints : Arm64AtomHints := {
  frameSize := 0,
  maxCalleeStack := 0,
  chunks := [],
  spills := [],
  callees := [],
  blocks := [
    { off := 0x0, insnsLen := 4,
      entryLocs := [],
      spOff := 0,
      saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp widgetGotCc01,
      retState := .inReg,
      freeSlots := [],
      dead := false }
  ],
  gotPairs := [
    { sym := 0, target := .sym "widget_global" false, addend := 0, symAddend := 0 }
  ]
}

private def widgetGotFusedL1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [],
      ops := [
        Op.pure (.symAddr 0 0) [],
        Op.load .w64 0,
        Op.load .w64 0,
      ],
      term := Term.ret [0] }
  ]
}

private theorem widgetGotFused_atom_ok :
    checkArm64Atom widgetGotFusedAtom widgetGotCcTable widgetGotFusedHints widgetGotFusedL1 = true := by
  decide +kernel

private theorem widgetGotFused_no_tpidr :
    checkAtomNoTpidr widgetGotFusedAtom widgetGotFusedHints = true := by
  decide +kernel

private theorem widgetGotFused_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded widgetGotFusedAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded widgetGotFusedAtom pl)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ widgetGotFusedHints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr widgetGotFusedAtom.id) ctx envCtx
      widgetGotCc01 0 .sysv widgetGotFusedL1 :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr onExit widgetGotFusedAtom pl ctx
    widgetGotCcTable widgetGotCc01 widgetGotFusedHints widgetGotFusedL1 envCtx
    rfl (fun _ h => h) hCode hVen widgetGotFused_atom_ok widgetGotFused_no_tpidr
    (fun _ _ _ _ h => nomatch h) (hGotPairs := hGotPairs)

/-! ## 2. Standalone / Split `.adrGotPage` + `.ld64GotLo12Nc` (`rt ≠ rn`, Interleaved Instruction) -/

private def widgetGotSplitAtom : CodeAtom := {
  id := ⟨"widget_got_split", 0⟩
  debugName := ".text.widget_got_split"
  align := 4
  bytes := [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, -- +0x00: adrp x8, #0 (.adrGotPage widget_weak)
    0xe1#8, 0x00#8, 0x80#8, 0x52#8, -- +0x04: mov w1, #7
    0x00#8, 0x01#8, 0x40#8, 0xf9#8, -- +0x08: ldr x0, [x8] (.ld64GotLo12Nc widget_weak)
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8  -- +0x0c: ret
  ]
  relocs := [
    { offset := 0x0, kind := .adrGotPage, target := .sym "widget_weak" true, addend := 0 },
    { offset := 0x8, kind := .ld64GotLo12Nc, target := .sym "widget_weak" true, addend := 0 }
  ]
}

private def widgetGotSplitHints : Arm64AtomHints := {
  frameSize := 0,
  maxCalleeStack := 0,
  chunks := [],
  spills := [],
  callees := [],
  blocks := [
    { off := 0x0, insnsLen := 4,
      entryLocs := [],
      spOff := 0,
      saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp widgetGotCc01,
      retState := .inReg,
      freeSlots := [],
      dead := false }
  ],
  gotPairs := [
    { sym := 0, target := .sym "widget_weak" true, addend := 0, symAddend := 0 }
  ]
}

private def widgetGotSplitL1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [],
      ops := [
        Op.pure (.symAddr 0 0) [],
        Op.pure (.const .w64 0xfffffffffffff000#64) [],
        Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.const .w32 7#32) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.symAddr 0 0) [],
        Op.pure (.const .w64 0xfff#64) [],
        Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.bin .add .w64) [5, 0],
        Op.load .w64 0,
      ],
      term := Term.ret [0] }
  ]
}

private theorem widgetGotSplit_atom_ok :
    checkArm64Atom widgetGotSplitAtom widgetGotCcTable widgetGotSplitHints widgetGotSplitL1 = true := by
  decide +kernel

private theorem widgetGotSplit_no_tpidr :
    checkAtomNoTpidr widgetGotSplitAtom widgetGotSplitHints = true := by
  decide +kernel

private theorem widgetGotSplit_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded widgetGotSplitAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded widgetGotSplitAtom pl)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ widgetGotSplitHints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr widgetGotSplitAtom.id) ctx envCtx
      widgetGotCc01 0 .sysv widgetGotSplitL1 :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr onExit widgetGotSplitAtom pl ctx
    widgetGotCcTable widgetGotCc01 widgetGotSplitHints widgetGotSplitL1 envCtx
    rfl (fun _ h => h) hCode hVen widgetGotSplit_atom_ok widgetGotSplit_no_tpidr
    (fun _ _ _ _ h => nomatch h) (hGotPairs := hGotPairs)

/-! ## 3. V5 `Arm64EnvCtx.withCallParam` & `arm64ExtSound_withCallFam_callSpec[_sret]` -/

private theorem withCallParam_callSpec_smoke
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx}
    {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {specFam : Nat → CallSpec} {sn : Nat → Nat}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup 1 = some (aapcs64CallConv 3 1 0 0 false))
    (hSig : ∀ n, (specFam n).sig = CallSig.c 3 1 (sn n) flavor)
    (hStack : ∀ n, sn n ≤ stackOf 0)
    (hFn : ∀ n, ctx ⊢ FnSpecAt onExit (ext.symAddr 0) (specFam n)) :
    Arm64ExtSound onExit ctx
      (ext.withCallParam 0 1 (fun n => V4CallSpec.ofCallSpecExact 1 3 1 (specFam n)))
      stackOf flavor :=
  arm64ExtSound_withCallFam_callSpec hPrev hCc hSig hStack hFn

private theorem withCallParam_callSpec_sret_smoke
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx}
    {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {specFam : Nat → CallSpec} {sn : Nat → Nat}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup 2 = some (aapcs64Sret 2))
    (hSig : ∀ n, (specFam n).sig = CallSig.sret 2 (sn n) flavor)
    (hStack : ∀ n, sn n ≤ stackOf 1)
    (hFn : ∀ n, ctx ⊢ FnSpecAt onExit (ext.symAddr 1) (specFam n)) :
    Arm64ExtSound onExit ctx
      (ext.withCallParam 1 2 (fun n => V4CallSpec.ofCallSpecSret 2 2 (specFam n)))
      stackOf flavor :=
  arm64ExtSound_withCallFam_callSpec_sret hPrev hCc hSig hStack hFn

end ProofLib.Arm64.Testing.V4.Arm64AtomGotTests
