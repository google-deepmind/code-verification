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
# LLVM Inline Stack-Probe Loop & `x29`-Relative Local Access Regression Tests

Kernel-checked (`decide +kernel`) regression tests for `Arm64AtomBridge` + `Arm64StackProbe`
covering >16 KiB frames with:
1. LLVM's 5-instruction inline stack-probe loop (`K ∈ {6, 7, 8}`, both `cmp; str` and `str; cmp`
   orderings) right after `d8..d15` / `x19,x20,x29,x30` saves and `add x29, sp, #0x40`.
2. `x29`-relative local address computation (`sub x1/x6, x29, #0x70`) and SIMD pair loads/stores
   (`stp/ldp q0, q1, [x29, #-0x70]`) preserved across a direct `.call26` callee.
3. End-to-end placement-generic `Arm64AbiLowerSoundTermNoTpidr` over raised L2 (`raiseFn`).
4. Negative `checkArm64Atom = false` tests rejecting interior relocations, `K = 0`, unsaved
   callee-saved `limReg`, and mismatched probe-store offsets.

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

namespace ProofLib.Arm64.Testing.V4.Arm64StackProbeFpTests

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap AsmCore.leBytes32

private def probeEntryCc : CallConv Arm64Loc :=
  { argLocs := [Arm64Loc.x0, Arm64Loc.v0, Arm64Loc.v1]
    retLocs := [Arm64Loc.x0, Arm64Loc.v0, Arm64Loc.v1]
    preservedLocs := Arm64Loc.aapcs64Preserved
    argTys := [.int .w64, .v128, .v128]
    retTys := [.int .w64, .v128, .v128]
    stackAlign := 16
    callerReturnSlot := false }

private def probeCcEntries : List (CallConvId × CallConv Arm64Loc) :=
  [ (0, probeEntryCc)
  , (1, { argLocs := [Arm64Loc.x0, Arm64Loc.x1]
          retLocs := [Arm64Loc.x0]
          preservedLocs := Arm64Loc.aapcs64Preserved
          argTys := [.int .w64, .int .w64]
          retTys := [.int .w64]
          stackAlign := 16
          callerReturnSlot := false }) ]

private def probeCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (probeCcEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Construct the 28-instruction >16 KiB frame atom parameterized by probe page count `kPages`,
    loop-body order `strBeforeCmp`, and optional extra relocation list. -/
private def mkProbeWords (kPages : Nat) (strBeforeCmp : Bool) (limReg : Nat := 9) : List (BitVec 32) :=
  let subLim : BitVec 32 := 0xd14003e0#32 ||| (BitVec.ofNat 32 kPages <<< 10) ||| BitVec.ofNat 32 limReg
  let addSpK : BitVec 32 := 0x914003ff#32 ||| (BitVec.ofNat 32 kPages <<< 10)
  let cmpWord : BitVec 32 := 0xeb2063ff#32 ||| (BitVec.ofNat 32 limReg <<< 16)
  let strWord : BitVec 32 := 0xf90003ff#32
  let (mid1, mid2) := if strBeforeCmp then (strWord, cmpWord) else (cmpWord, strWord)
  [ 0x6dba3bef#32 -- +0x00: stp d15, d14, [sp, #-0x60]!
  , 0x6d0133ed#32 -- +0x04: stp d13, d12, [sp, #0x10]
  , 0x6d022beb#32 -- +0x08: stp d11, d10, [sp, #0x20]
  , 0x6d0323e9#32 -- +0x0c: stp d9, d8, [sp, #0x30]
  , 0xa9047bfd#32 -- +0x10: stp x29, x30, [sp, #0x40]
  , 0xa9054ff4#32 -- +0x14: stp x20, x19, [sp, #0x50]
  , 0x910103fd#32 -- +0x18: add x29, sp, #0x40
  , subLim        -- +0x1c: sub x<limReg>, sp, #K, lsl #12
  , 0xd14007ff#32 -- +0x20: sub sp, sp, #1, lsl #12
  , mid1          -- +0x24: cmp sp, x<limReg>  (or str xzr, [sp])
  , mid2          -- +0x28: str xzr, [sp]      (or cmp sp, x<limReg>)
  , 0x54ffffa1#32 -- +0x2c: b.ne #-12
  , 0xd10c83ff#32 -- +0x30: sub sp, sp, #0x320
  , 0xd101c3a1#32 -- +0x34: sub x1, x29, #0x70
  , 0xad3c87a0#32 -- +0x38: stp q0, q1, [x29, #-0x70]
  , 0x94000000#32 -- +0x3c: bl callee_helper
  , 0xad7c87a0#32 -- +0x40: ldp q0, q1, [x29, #-0x70]
  , 0xd101c3a6#32 -- +0x44: sub x6, x29, #0x70
  , 0x8b060000#32 -- +0x48: add x0, x0, x6
  , 0x910c83ff#32 -- +0x4c: add sp, sp, #0x320
  , addSpK        -- +0x50: add sp, sp, #K, lsl #12
  , 0xa9454ff4#32 -- +0x54: ldp x20, x19, [sp, #0x50]
  , 0xa9447bfd#32 -- +0x58: ldp x29, x30, [sp, #0x40]
  , 0x6d4323e9#32 -- +0x5c: ldp d9, d8, [sp, #0x30]
  , 0x6d422beb#32 -- +0x60: ldp d11, d10, [sp, #0x20]
  , 0x6d4133ed#32 -- +0x64: ldp d13, d12, [sp, #0x10]
  , 0x6cc63bef#32 -- +0x68: ldp d15, d14, [sp], #0x60
  , 0xd65f03c0#32 -- +0x6c: ret
  ]

private def mkProbeAtom (name : String) (kPages : Nat) (strBeforeCmp : Bool)
    (limReg : Nat := 9) (extraRelocs : List RelocSite := []) : CodeAtom :=
  { id := ⟨name, 0⟩
    debugName := name
    align := 4
    bytes := wordsToBytesLE (mkProbeWords kPages strBeforeCmp limReg)
    relocs :=
      { offset := 0x3c
        kind := .call26
        target := .sym "callee_helper" false
        addend := 0 } :: extraRelocs }

private def mkProbeHints (kPages : Nat) : Arm64AtomHints :=
  let frameSize := 0x60 + kPages * 4096 + 0x320
  let localSize := frameSize - 0x60
  { frameSize := frameSize
    maxCalleeStack := 0
    chunks :=
      [ .localAlloca 0 localSize
      , .saved, .saved, .saved, .saved, .saved, .saved
      , .saved, .saved, .saved, .saved, .saved, .saved ]
    spills := [{ slot := 0, offsetFromEntrySp := -(frameSize : Int), size := localSize }]
    callees :=
      [ { sym := 0
          target := .sym "callee_helper" false
          addend := 0
          ccId := 1
          stackNeed := 0
          flavor := .sysv } ]
    blocks :=
      [ { off := 0x0
          insnsLen := 28
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq
            [Arm64Loc.x0, Arm64Loc.v0, Arm64Loc.v1]
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp probeEntryCc
          retState := .inReg
          freeSlots := [-96, -88, -80, -72, -64, -56, -48, -40, -32, -24, -16, -8]
          dead := false } ] }

/-- Exact L1 `V4Fn` emitted by `vdec-arm64` for `mkProbeAtom _ kPages _`. -/
private def mkProbeL1 (kPages : Nat) : V4Fn :=
  let frameSize := 0x60 + kPages * 4096 + 0x320
  let localSize := frameSize - 0x60
  let fpOff : Int := (frameSize : Int) - 0x20
  let probeOps : List Op :=
    (List.range kPages).flatMap fun i =>
      let probeOff : Int := (frameSize : Int) - 0x60 - Int.ofNat ((i + 1) * 4096)
      [ Op.pure (.allocaAddr 0 probeOff) []
      , Op.pure (.const .w64 0#64) []
      , Op.store .w64 1 0 ]
  -- Each probe iteration pushes 2 values (`allocaAddr`, `const 0`), shifting `x29` and params.
  let s : Nat := 2 * kPages
  { cc := 0
    entry := 0
    allocas := [{ size := localSize, align := 16 }]
    blocks :=
      [ { params := [.int .w64, .v128, .v128]
          ops :=
            [ Op.pure (.allocaAddr 0 fpOff) [] ] ++
            probeOps ++
            [ Op.pure (.const .w64 112#64) []
            , Op.pure (.bin .sub .w64) [s + 1, 0]
            , Op.pure (.const .w64 (BitVec.ofInt 64 (-112))) []
            , Op.pure (.bin .add .w64) [s + 3, 0]
            , Op.store .w128 0 (s + 6)
            , Op.pure (.const .w64 16#64) []
            , Op.pure (.bin .add .w64) [1, 0]
            , Op.store .w128 0 (s + 7)
            , Op.call 0 1 [s + 9, 4]
            , Op.pure (.const .w64 (BitVec.ofInt 64 (-112))) []
            , Op.pure (.bin .add .w64) [s + 8, 0]
            , Op.load .w128 0
            , Op.pure (.const .w64 16#64) []
            , Op.pure (.bin .add .w64) [2, 0]
            , Op.load .w128 0
            , Op.pure (.const .w64 112#64) []
            , Op.pure (.bin .sub .w64) [s + 14, 0]
            , Op.pure (.bin .add .w64) [8, 0] ]
          term := Term.ret [0, 6, 3] } ] }

/-! ## 1. Positive `K = 6, 7, 8` (`cmp; str` & `str; cmp`) + `x29`-Relative Local Checks -/

private def probeK6Atom : CodeAtom := mkProbeAtom "probe_k6" 6 false
private def probeK6Hints : Arm64AtomHints := mkProbeHints 6
private def probeK6L1 : V4Fn := mkProbeL1 6
private def probeK6L2 : V4Fn := raiseFn .erased probeK6L1 L2Hints.default

theorem probeK6_checkArm64Atom :
    checkArm64Atom probeK6Atom probeCcTable probeK6Hints probeK6L1 = true := by
  decide +kernel

theorem probeK6_checkNoTpidr :
    checkAtomNoTpidr probeK6Atom probeK6Hints = true := by
  decide +kernel

theorem probeK6_checkRaise :
    checkRaise .erased probeK6L1 L2Hints.default probeK6L2 = true := by
  decide +kernel

private def probeK7Atom : CodeAtom := mkProbeAtom "probe_k7" 7 false
private def probeK7Hints : Arm64AtomHints := mkProbeHints 7
private def probeK7L1 : V4Fn := mkProbeL1 7
private def probeK7L2 : V4Fn := raiseFn .erased probeK7L1 L2Hints.default

theorem probeK7_checkArm64Atom :
    checkArm64Atom probeK7Atom probeCcTable probeK7Hints probeK7L1 = true := by
  decide +kernel

theorem probeK7_checkRaise :
    checkRaise .erased probeK7L1 L2Hints.default probeK7L2 = true := by
  decide +kernel

private def probeK8Atom : CodeAtom := mkProbeAtom "probe_k8" 8 true
private def probeK8Hints : Arm64AtomHints := mkProbeHints 8
private def probeK8L1 : V4Fn := mkProbeL1 8
private def probeK8L2 : V4Fn := raiseFn .erased probeK8L1 L2Hints.default

theorem probeK8_checkArm64Atom :
    checkArm64Atom probeK8Atom probeCcTable probeK8Hints probeK8L1 = true := by
  decide +kernel

theorem probeK8_checkRaise :
    checkRaise .erased probeK8L1 L2Hints.default probeK8L2 = true := by
  decide +kernel

/-! ## 2. End-to-End Placement-Generic Soundness (`Arm64AbiLowerSoundTermNoTpidr`) -/

theorem probeK6_lowerSound_noTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (ctx : SepProp) [hPers : SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : Entails ctx (CodeAtomLoaded probeK6Atom pl))
    (hVen : Entails ctx (AtomVeneersLoaded probeK6Atom pl))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ probeK6Hints.callees →
      probeCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      Entails ctx (FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr probeK6Atom.id) ctx envCtx
      probeEntryCc (probeK6Hints.frameSize + probeK6Hints.maxCalleeStack) .sysv probeK6L2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := probeK6L2) (fnLo := probeK6L1)
    (hPers := hPers) rfl (Entails.refl ctx)
    (raiseFn_refines_term arm64V4Arch .erased ctx hPers probeK6L1 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch ctx) (rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr onExit probeK6Atom pl ctx
      probeCcTable probeEntryCc probeK6Hints probeK6L1 envCtx
      rfl (fun _ h => h) hCode hVen probeK6_checkArm64Atom probeK6_checkNoTpidr hCalls)

/-! ## 3. Negative Tests (`checkArm64Atom = false`) -/

/-- A relocation on an interior word (`+0x24`) of the probe loop must be rejected. -/
private def probeK6BadRelocAtom : CodeAtom :=
  mkProbeAtom "probe_k6_bad_reloc" 6 false 9
    [ { offset := 0x24
        kind := .call26
        target := .sym "bogus" false
        addend := 0 } ]

theorem probeK6_badReloc_rejected :
    checkArm64Atom probeK6BadRelocAtom probeCcTable probeK6Hints probeK6L1 = false := by
  decide +kernel

/-- Zero total probe pages (`K = 0`) must be rejected. -/
private def probeK0Atom : CodeAtom := mkProbeAtom "probe_k0" 0 false
private def probeK0Hints : Arm64AtomHints := mkProbeHints 0
private def probeK0L1 : V4Fn := mkProbeL1 0

theorem probeK0_rejected :
    checkArm64Atom probeK0Atom probeCcTable probeK0Hints probeK0L1 = false := by
  decide +kernel

/-- Clobbering an unsaved callee-saved register (`x21`) as `limReg` must be rejected. -/
private def probeK6UnsavedLimAtom : CodeAtom := mkProbeAtom "probe_k6_unsaved_lim" 6 false 21

theorem probeK6_unsavedLim_rejected :
    checkArm64Atom probeK6UnsavedLimAtom probeCcTable probeK6Hints probeK6L1 = false := by
  decide +kernel

/-- A corrupted probe-store offset in the L1 op sequence must be rejected. -/
private def probeK6BadOffL1 : V4Fn :=
  { probeK6L1 with
    blocks := probeK6L1.blocks.map fun b =>
      { b with
        ops := match b.ops with
          | o0 :: Op.pure (.allocaAddr 0 off) [] :: rest =>
              o0 :: Op.pure (.allocaAddr 0 (off + 8)) [] :: rest
          | ops => ops } }

theorem probeK6_badProbeOff_rejected :
    checkArm64Atom probeK6Atom probeCcTable probeK6Hints probeK6BadOffL1 = false := by
  decide +kernel

end ProofLib.Arm64.Testing.V4.Arm64StackProbeFpTests
