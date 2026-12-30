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
# Placement-Generic ProofLib V4 AtomBridge Certificate for `jtLdrsh`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 6, frame: 0B, maxCalleeStack: 0B, callees: 0, syms: 0.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtLdrshSingle

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms

/-- Entry AAPCS64 calling convention for `jtLdrsh` (`CallConv Arm64Loc`). -/
@[expose] public def jtLdrsh_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `jtLdrsh`. -/
@[expose] public def jtLdrsh_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, jtLdrsh_cc),
]

/-- Data-driven `CallConvTable` for `jtLdrsh`. -/
@[expose] public def jtLdrsh_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (jtLdrsh_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `jtLdrsh` (`checkArm64Atom`). -/
@[expose] public def jtLdrsh_hints : Arm64AtomHints := {
  frameSize := 0,
  maxCalleeStack := 0,
  chunks := [],
  spills := [],
  callees := [],
  blocks := [
    { off := 0x0, insnsLen := 2, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtLdrsh_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x8, insnsLen := 6, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtLdrsh_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x20, insnsLen := 2, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtLdrsh_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x28, insnsLen := 2, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtLdrsh_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x30, insnsLen := 2, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtLdrsh_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x38, insnsLen := 2, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp jtLdrsh_cc, retState := .inReg, freeSlots := [], dead := false },
  ],
  dataRefs := [
    { sym := 0, target := .atom jtSignedTblAtomId 0, addend := (0), symAddend := (0) },
  ],
  jumpTablesExt := [
    { off := 0x8, tblSym := 0, tblAddend := (0), entries := [0xfffe#16, 0x0#16, 0x2#16], arms := [2, 3, 4] },
  ]
}

/-- Lowered De Bruijn L1 `V4Fn` for `jtLdrsh`. -/
@[expose] public def jtLdrsh_l1 : V4Fn := {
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
      ],
      term := Term.switch 0 [(2, []), (3, []), (4, [])] none },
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

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64Atom`) for `jtLdrsh`. -/
public theorem jtLdrsh_atom_ok :
    checkArm64Atom (jtLdrshAtom) jtLdrsh_ccTable jtLdrsh_hints jtLdrsh_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `jtLdrsh`. -/
public theorem jtLdrsh_no_tpidr :
    checkAtomNoTpidr (jtLdrshAtom) jtLdrsh_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidr` certificate for `jtLdrsh`. -/
public theorem jtLdrsh_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr (jtLdrshAtom) jtLdrsh_ccTable jtLdrsh_hints jtLdrsh_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨jtLdrsh_atom_ok, jtLdrsh_no_tpidr⟩

/-- L2 raising pass hints for `jtLdrsh`. -/
@[expose] public def jtLdrsh_l2Hints : ProofLib.V4.L2.L2Hints :=
  ProofLib.V4.L2.L2Hints.default

@[expose] public def jtLdrsh_l2_blk0 : V4Block :=
  { params := [.int .w64], ops := [.pure (.const .w64 0x2#64) [], .pure (.cmp .ugt .w64) [1, 0]], term := .condBr 0 5 [] 1 [2] }

@[expose] public def jtLdrsh_l2_blk1 : V4Block :=
  { params := [.int .w64], ops := [], term := .switch 0 [(2, []), (3, []), (4, [])] none }

@[expose] public def jtLdrsh_l2_blk2 : V4Block :=
  { params := [], ops := [.pure (.const .w64 0xa#64) []], term := .ret [0] }

@[expose] public def jtLdrsh_l2_blk3 : V4Block :=
  { params := [], ops := [.pure (.const .w64 0x14#64) []], term := .ret [0] }

@[expose] public def jtLdrsh_l2_blk4 : V4Block :=
  { params := [], ops := [.pure (.const .w64 0x1e#64) []], term := .ret [0] }

@[expose] public def jtLdrsh_l2_blk5 : V4Block :=
  { params := [], ops := [.pure (.const .w64 0x0#64) []], term := .ret [0] }

/-- Materialized L2 `V4Fn` for `jtLdrsh`. -/
@[expose] public def jtLdrsh_l2 : V4Fn :=
  { jtLdrsh_l1 with blocks := [jtLdrsh_l2_blk0, jtLdrsh_l2_blk1, jtLdrsh_l2_blk2, jtLdrsh_l2_blk3, jtLdrsh_l2_blk4, jtLdrsh_l2_blk5] }

/-- Kernel-checked Cert 2 certificate (`checkRaise .erased jtLdrsh_l1 jtLdrsh_l2Hints jtLdrsh_l2 = true`). -/
public theorem jtLdrsh_l2_checkRaise :
    ProofLib.V4.L2.checkRaise .erased jtLdrsh_l1 jtLdrsh_l2Hints jtLdrsh_l2 = true := by
  decide +kernel

/-- Placement-generic cyclic V4 lowering soundness for `jtLdrsh` (`jtLdrsh_l2`). -/
public theorem jtLdrsh_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (jtLdrshAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (jtLdrshAtom) pl))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ jtLdrsh_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ jtLdrsh_hints.jumpTablesExt →
      AtomSep.Entails ctx (AtomSep.ptsTo
        (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16)))
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (jtLdrshAtom).id) ctx envCtx
        jtLdrsh_cc (jtLdrsh_hints.frameSize + jtLdrsh_hints.maxCalleeStack) .sysv jtLdrsh_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := jtLdrsh_l2) (fnLo := jtLdrsh_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers jtLdrsh_l1 jtLdrsh_l2 jtLdrsh_l2Hints
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
      jtLdrsh_l2_checkRaise)
    (arm64AtomBridge_abiLowerSoundTermNoTpidr_noTls onExit (jtLdrshAtom) pl ctx
    jtLdrsh_ccTable jtLdrsh_cc jtLdrsh_hints jtLdrsh_l1 envCtx
    rfl (fun _ h => h) (by decide +kernel) hCode hVen jtLdrsh_atom_ok (fun _ _ _ _ h => nomatch h) (hDataRefs := hDataRefs) (hJumpTablesExt := hJumpTablesExt))

/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `jtLdrsh` (`jtLdrsh_l2`). -/
public theorem jtLdrsh_lowerSoundWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (jtLdrshAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (jtLdrshAtom) pl))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ jtLdrsh_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ jtLdrsh_hints.jumpTablesExt →
      AtomSep.Entails ctx (AtomSep.ptsTo
        (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16)))
    : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr (jtLdrshAtom).id) ctx envCtx
        jtLdrsh_cc (jtLdrsh_hints.frameSize + jtLdrsh_hints.maxCalleeStack) .sysv
        (FrameChunksAbLayout jtLdrsh_hints.frameSize jtLdrsh_hints.chunks) jtLdrsh_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := jtLdrsh_l2) (fnLo := jtLdrsh_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers jtLdrsh_l1 jtLdrsh_l2 jtLdrsh_l2Hints
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
      jtLdrsh_l2_checkRaise)
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit (jtLdrshAtom) pl ctx
    jtLdrsh_ccTable jtLdrsh_cc jtLdrsh_hints jtLdrsh_l1 envCtx jtLdrsh_hints.maxCalleeStack (fun _ => 0)
    rfl (fun _ h => h) (by decide +kernel) hCode hVen jtLdrsh_atom_ok (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (hDataRefs := hDataRefs) (hJumpTablesExt := hJumpTablesExt))

end ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.JtLdrshSingle
