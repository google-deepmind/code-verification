/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Core.V4.L2.Raise
public import ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms

/-!
# Placement-Generic ProofLib V4 AtomBridge Certificate for `jtTable`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 6, frame: 0B, maxCalleeStack: 0B, callees: 0, syms: 1.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtTableSingle

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms

/-- Entry AAPCS64 calling convention for `jtTable` (`CallConv Arm64Loc`). -/
@[expose] public def jtTable_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `jtTable`. -/
@[expose] public def jtTable_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, jtTable_cc),
]

/-- Data-driven `CallConvTable` for `jtTable`. -/
@[expose] public def jtTable_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (jtTable_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `jtTable` (`checkArm64Atom`). -/
@[expose] public def jtTable_hints : Arm64AtomHints := {
  frameSize := 0,
  maxCalleeStack := 0,
  chunks := [],
  spills := [],
  callees := [],
  blocks := [
    { off := 0x0, insnsLen := 2, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtTable_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x8, insnsLen := 6, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtTable_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x20, insnsLen := 3, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtTable_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x2c, insnsLen := 2, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtTable_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x34, insnsLen := 2, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtTable_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x3c, insnsLen := 2, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtTable_cc, retState := .inReg, freeSlots := [], dead := false },
  ],
  dataRefs := [
    { sym := 1, target := .atom (jtTableAtom).id 0, addend := (0), symAddend := (0) },
  ],
  syms := [
    { sym := 0, target := .atom jtByteTblAtomId 0, addend := (0) },
  ],
  jumpTables := [
    { off := 0x1c, selfSym := 1, shift := 0, scrutLoc := Arm64Loc.x0, armOffsets := [0x20, 0x2c, 0x34], isStride := false },
  ]
}

/-- Lowered De Bruijn L1 `V4Fn` for `jtTable`. -/
@[expose] public def jtTable_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4],
        Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 5 [] 1 [9] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.symAddr 0 (0)) [],
        Op.pure (.bin .add .w64) [0, 1],
        Op.load .w8 0,
        Op.pure (.zext .w8 .w64) [0],
        Op.pure (.symAddr 1 (32)) [],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .shl .w64) [1, 0],
        Op.pure (.bin .add .w64) [4, 0],
        Op.pure (.symAddr 1 (32)) [],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.cmp .eq .w64) [12, 0],
        Op.pure (.symAddr 1 (44)) [],
        Op.pure (.select (.int .w64)) [1, 0, 3],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.cmp .eq .w64) [16, 0],
        Op.pure (.symAddr 1 (52)) [],
        Op.pure (.select (.int .w64)) [1, 0, 3],
        Op.pure (.cmp .eq .w64) [9, 0],
        Op.assert 0,
      ],
      term := Term.switch 20 [(2, []), (3, []), (4, [])] none },
    { params := [],
      ops := [
        Op.pure (.const .w64 (10#64)) [],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w64 (20#64)) [],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w64 (30#64)) [],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
      ],
      term := Term.ret [0] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64Atom`) for `jtTable`. -/
public theorem jtTable_atom_ok :
    checkArm64Atom (jtTableAtom) jtTable_ccTable jtTable_hints jtTable_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `jtTable`. -/
public theorem jtTable_no_tpidr :
    checkAtomNoTpidr (jtTableAtom) jtTable_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidr` certificate for `jtTable`. -/
public theorem jtTable_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr (jtTableAtom) jtTable_ccTable jtTable_hints jtTable_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨jtTable_atom_ok, jtTable_no_tpidr⟩

/-- Raised L2 `V4Fn` for `jtTable` (`raiseFn .erased jtTable_l1 L2Hints.default`). -/
@[expose] public def jtTable_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased jtTable_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `jtTable` (`jtTable_l2`). -/
public theorem jtTable_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (jtTableAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (jtTableAtom) pl))
    (hSyms : ∀ desc ∈ jtTable_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ jtTable_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (jtTableAtom).id) ctx envCtx
        jtTable_cc (jtTable_hints.frameSize + jtTable_hints.maxCalleeStack) .sysv jtTable_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := jtTable_l2) (fnLo := jtTable_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers jtTable_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr onExit (jtTableAtom) pl ctx
    jtTable_ccTable jtTable_cc jtTable_hints jtTable_l1 envCtx
    rfl (fun _ h => h) hCode hVen jtTable_atom_ok jtTable_no_tpidr (fun _ _ _ _ h => nomatch h) (hDataRefs := hDataRefs) (hSyms := hSyms))

/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `jtTable` (`jtTable_l2`). -/
public theorem jtTable_lowerSoundWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (jtTableAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (jtTableAtom) pl))
    (hSyms : ∀ desc ∈ jtTable_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ jtTable_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr (jtTableAtom).id) ctx envCtx
        jtTable_cc (jtTable_hints.frameSize + jtTable_hints.maxCalleeStack) .sysv
        (FrameChunksAbLayout jtTable_hints.frameSize jtTable_hints.chunks) jtTable_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := jtTable_l2) (fnLo := jtTable_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers jtTable_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit (jtTableAtom) pl ctx
    jtTable_ccTable jtTable_cc jtTable_hints jtTable_l1 envCtx jtTable_hints.maxCalleeStack (fun _ => 0)
    rfl (fun _ h => h) hCode hVen jtTable_atom_ok jtTable_no_tpidr (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (hDataRefs := hDataRefs) (hSyms := hSyms))

end ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtTableSingle
