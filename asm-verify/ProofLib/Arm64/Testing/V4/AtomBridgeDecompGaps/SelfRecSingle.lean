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
# Placement-Generic ProofLib V4 AtomBridge Certificate for `selfRec`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 3, frame: 16B, maxCalleeStack: 64B, callees: 1, syms: 0.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.SelfRecSingle

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms

/-- Entry AAPCS64 calling convention for `selfRec` (`CallConv Arm64Loc`). -/
@[expose] public def selfRec_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `selfRec`. -/
@[expose] public def selfRec_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, selfRec_cc),
]

/-- Data-driven `CallConvTable` for `selfRec`. -/
@[expose] public def selfRec_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (selfRec_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `selfRec` (`checkArm64Atom`). -/
@[expose] public def selfRec_hints : Arm64AtomHints := {
  frameSize := 16,
  maxCalleeStack := 64,
  chunks := [.saved, .saved],
  spills := [],
  callees := [
    { sym := 0, target := .atom (selfRecAtom).id 0, addend := (0), ccId := 0, stackNeed := 64, flavor := .sysv },
  ],
  blocks := [
    { off := 0x0, insnsLen := 2, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp selfRec_cc, retState := .inReg, freeSlots := [(-16), (-8)], dead := false },
    { off := 0x8, insnsLen := 4, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3], spOff := (-16), saved := [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-8) .w64, freeSlots := [], dead := false },
    { off := 0x18, insnsLen := 4, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3], spOff := (-16), saved := [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-8) .w64, freeSlots := [], dead := false },
  ]
}

/-- Lowered De Bruijn L1 `V4Fn` for `selfRec`. -/
@[expose] public def selfRec_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [4, 0],
      ],
      term := Term.condBr 0 2 [4, 3, 2] 1 [5, 4, 3, 2] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [4, 0],
        Op.call 0 0 [0, 4, 3, 2],
      ],
      term := Term.ret [0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [2, 1],
        Op.pure (.bin .add .w64) [0, 1],
      ],
      term := Term.ret [0] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64Atom`) for `selfRec`. -/
public theorem selfRec_atom_ok :
    checkArm64Atom (selfRecAtom) selfRec_ccTable selfRec_hints selfRec_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `selfRec`. -/
public theorem selfRec_no_tpidr :
    checkAtomNoTpidr (selfRecAtom) selfRec_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidr` certificate for `selfRec`. -/
public theorem selfRec_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr (selfRecAtom) selfRec_ccTable selfRec_hints selfRec_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨selfRec_atom_ok, selfRec_no_tpidr⟩

/-- Raised L2 `V4Fn` for `selfRec` (`raiseFn .erased selfRec_l1 L2Hints.default`). -/
@[expose] public def selfRec_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased selfRec_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `selfRec` (`selfRec_l2`). -/
public theorem selfRec_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (selfRecAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (selfRecAtom) pl))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ selfRec_hints.callees →
      selfRec_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (selfRecAtom).id) ctx envCtx
        selfRec_cc (selfRec_hints.frameSize + selfRec_hints.maxCalleeStack) .sysv selfRec_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := selfRec_l2) (fnLo := selfRec_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers selfRec_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr onExit (selfRecAtom) pl ctx
    selfRec_ccTable selfRec_cc selfRec_hints selfRec_l1 envCtx
    rfl (fun _ h => h) hCode hVen selfRec_atom_ok selfRec_no_tpidr hCalls)

/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `selfRec` (`selfRec_l2`). -/
public theorem selfRec_lowerSoundWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (selfRecAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (selfRecAtom) pl))
    (hStackLe : ∀ d ∈ selfRec_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ selfRec_hints.callees →
      selfRec_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr (selfRecAtom).id) ctx envCtx
        selfRec_cc (selfRec_hints.frameSize + maxCalleeStack) .sysv
        (FrameChunksAbLayout selfRec_hints.frameSize selfRec_hints.chunks) selfRec_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := selfRec_l2) (fnLo := selfRec_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers selfRec_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit (selfRecAtom) pl ctx
    selfRec_ccTable selfRec_cc selfRec_hints selfRec_l1 envCtx maxCalleeStack calleeStack
    rfl (fun _ h => h) hCode hVen selfRec_atom_ok selfRec_no_tpidr hStackLe hCalls)

end ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.SelfRecSingle
