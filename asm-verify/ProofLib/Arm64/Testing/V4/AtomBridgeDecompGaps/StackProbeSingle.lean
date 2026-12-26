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
# Placement-Generic ProofLib V4 AtomBridge Certificate for `stackProbe`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 1, frame: 4256B, maxCalleeStack: 0B, callees: 0, syms: 0.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.StackProbeSingle

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms

/-- Entry AAPCS64 calling convention for `stackProbe` (`CallConv Arm64Loc`). -/
@[expose] public def stackProbe_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `stackProbe`. -/
@[expose] public def stackProbe_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, stackProbe_cc),
]

/-- Data-driven `CallConvTable` for `stackProbe`. -/
@[expose] public def stackProbe_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (stackProbe_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `stackProbe` (`checkArm64Atom`). -/
@[expose] public def stackProbe_hints : Arm64AtomHints := {
  frameSize := 4256,
  maxCalleeStack := 0,
  chunks := [.localAlloca 0 4240, .saved, .saved],
  spills := [{ slot := 0, offsetFromEntrySp := (-4256), size := 4240 }],
  callees := [],
  blocks := [
    { off := 0x0, insnsLen := 9, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp stackProbe_cc, retState := .inReg, freeSlots := [(-16), (-8)], dead := false },
  ]
}

/-- Lowered De Bruijn L1 `V4Fn` for `stackProbe`. -/
@[expose] public def stackProbe_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 4240, align := 16 }],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (144)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.store .w64 1 0,
        Op.pure (.allocaAddr 0 (0)) [],
        Op.store .w64 0 3,
        Op.pure (.allocaAddr 0 (0)) [],
        Op.load .w64 0,
      ],
      term := Term.ret [0] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64Atom`) for `stackProbe`. -/
public theorem stackProbe_atom_ok :
    checkArm64Atom (stackProbeAtom) stackProbe_ccTable stackProbe_hints stackProbe_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `stackProbe`. -/
public theorem stackProbe_no_tpidr :
    checkAtomNoTpidr (stackProbeAtom) stackProbe_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidr` certificate for `stackProbe`. -/
public theorem stackProbe_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr (stackProbeAtom) stackProbe_ccTable stackProbe_hints stackProbe_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨stackProbe_atom_ok, stackProbe_no_tpidr⟩

/-- Raised L2 `V4Fn` for `stackProbe` (`raiseFn .erased stackProbe_l1 L2Hints.default`). -/
@[expose] public def stackProbe_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased stackProbe_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `stackProbe` (`stackProbe_l2`). -/
public theorem stackProbe_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (stackProbeAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (stackProbeAtom) pl))
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (stackProbeAtom).id) ctx envCtx
        stackProbe_cc (stackProbe_hints.frameSize + stackProbe_hints.maxCalleeStack) .sysv stackProbe_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := stackProbe_l2) (fnLo := stackProbe_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers stackProbe_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr onExit (stackProbeAtom) pl ctx
    stackProbe_ccTable stackProbe_cc stackProbe_hints stackProbe_l1 envCtx
    rfl (fun _ h => h) hCode hVen stackProbe_atom_ok stackProbe_no_tpidr (fun _ _ _ _ h => nomatch h))

/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `stackProbe` (`stackProbe_l2`). -/
public theorem stackProbe_lowerSoundWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (stackProbeAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (stackProbeAtom) pl))
    : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr (stackProbeAtom).id) ctx envCtx
        stackProbe_cc (stackProbe_hints.frameSize + stackProbe_hints.maxCalleeStack) .sysv
        (FrameChunksAbLayout stackProbe_hints.frameSize stackProbe_hints.chunks) stackProbe_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := stackProbe_l2) (fnLo := stackProbe_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers stackProbe_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit (stackProbeAtom) pl ctx
    stackProbe_ccTable stackProbe_cc stackProbe_hints stackProbe_l1 envCtx stackProbe_hints.maxCalleeStack (fun _ => 0)
    rfl (fun _ h => h) hCode hVen stackProbe_atom_ok stackProbe_no_tpidr (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (hTailTop := Or.inr (Or.inr (fun _ h => nomatch h))))

end ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.StackProbeSingle
