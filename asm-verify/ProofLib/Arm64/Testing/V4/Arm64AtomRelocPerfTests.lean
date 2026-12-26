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

/-!
# Large-Offset Relocation `remBytes` Kernel-Perf Regression Tests

Verifies that `checkArm64Atom`, `checkArm64AtomBlocksSlice`, and `checkAtomNoTpidr` stay fast and
low-RSS under `decide +kernel` when checking dozens of standalone `.adrpHi21` / `.ldst128Lo12` /
`.addLo12` relocations, adjacent non-relaxable `ADRP + ADD` pairs (exercising `prevW?`), and fused
relaxable `ADRP + ADD` pairs located at large byte offsets (`>= 16 KiB`) inside a `> 20 KiB` atom.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.Arm64AtomRelocPerfTests

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2

private def wordToBytesLE (w : BitVec 32) : List (BitVec 8) :=
  [ w.extractLsb' 0 8,
    w.extractLsb' 8 8,
    w.extractLsb' 16 8,
    w.extractLsb' 24 8 ]

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap wordToBytesLE

private def perfCc1In1Out : CallConv Arm64Loc :=
  aapcs64CallConv 1 1 0 0 false

private def perfCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, perfCc1In1Out)]

private def largeOffBase : Nat := 0x4000

private def relocChunkCount : Nat := 10

private def oneRelocChunkWords : List (BitVec 32) :=
  [ 0x90000008#32, -- adrp x8, roTbl
    0x3dc00100#32, -- ldr  q0, [x8, #:lo12:roTbl]
    0x3d800100#32, -- str  q0, [x8, #:lo12:roTbl]
    0x91000109#32  -- add  x9, x8, #:lo12:roTbl
  ]

private def oneRelocChunkOps : List Op :=
  [ -- adrp x8, roTbl (pushes 3; x8 = 0)
    .pure (.symAddr 0 0) [],
    .pure (.const .w64 0xfffffffffffff000#64) [],
    .pure (.bin .and .w64) [1, 0],
    -- ldr q0, [x8, #:lo12:roTbl] (pushes 5; v0 = 0, x8 = 5)
    .pure (.symAddr 0 0) [],
    .pure (.const .w64 0xfff#64) [],
    .pure (.bin .and .w64) [1, 0],
    .pure (.bin .add .w64) [3, 0],
    .load .w128 0,
    -- str q0, [x8, #:lo12:roTbl] (pushes 4; v0 = 4, x8 = 9)
    .pure (.symAddr 0 0) [],
    .pure (.const .w64 0xfff#64) [],
    .pure (.bin .and .w64) [1, 0],
    .pure (.bin .add .w64) [8, 0],
    .store .w128 0 4,
    -- add x9, x8, #:lo12:roTbl (pushes 4; x9 = 0, v0 = 8, x8 = 13)
    .pure (.symAddr 0 0) [],
    .pure (.const .w64 0xfff#64) [],
    .pure (.bin .and .w64) [1, 0],
    .pure (.bin .add .w64) [12, 0] ]

private def mkRelocChunkSites (baseOff : Nat) : Nat → List RelocSite
  | 0 => []
  | k + 1 =>
      let idx := relocChunkCount - (k + 1)
      let off := baseOff + idx * 16
      [ { offset := off,      kind := .adrpHi21,    target := .sym "roTbl" false, addend := 0 },
        { offset := off + 4,  kind := .ldst128Lo12, target := .sym "roTbl" false, addend := 0 },
        { offset := off + 8,  kind := .ldst128Lo12, target := .sym "roTbl" false, addend := 0 },
        { offset := off + 12, kind := .addLo12,     target := .sym "roTbl" false, addend := 0 } ] ++
      mkRelocChunkSites baseOff k

private def tailPairOff : Nat := largeOffBase + relocChunkCount * 16

private def tailWords : List (BitVec 32) :=
  [ 0x90000008#32, -- +0x00: adrp x8, roTbl (adjacent non-relaxable pair, rd = x8)
    0x91000109#32, -- +0x04: add  x9, x8, #:lo12:roTbl (rd = x9 ≠ x8; tests prevW?)
    0x9000000a#32, -- +0x08: adrp x10, roTbl (fused relaxable pair)
    0x9100014a#32, -- +0x0c: add  x10, x10, #:lo12:roTbl
    0xd65f03c0#32  -- +0x10: ret
  ]

private def tailOps : List Op :=
  [ -- adrp x8, roTbl (pushes 3; x8 = 0)
    .pure (.symAddr 0 0) [],
    .pure (.const .w64 0xfffffffffffff000#64) [],
    .pure (.bin .and .w64) [1, 0],
    -- add x9, x8, #:lo12:roTbl (pushes 4; x9 = 0)
    .pure (.symAddr 0 0) [],
    .pure (.const .w64 0xfff#64) [],
    .pure (.bin .and .w64) [1, 0],
    .pure (.bin .add .w64) [3, 0],
    -- fused adrp x10 + add x10 (pushes 1; x10 = 0)
    .pure (.symAddr 0 0) [] ]

private def tailRelocs : List RelocSite :=
  [ { offset := tailPairOff,      kind := .adrpHi21, target := .sym "roTbl" false, addend := 0 },
    { offset := tailPairOff + 4,  kind := .addLo12,  target := .sym "roTbl" false, addend := 0 },
    { offset := tailPairOff + 8,  kind := .adrpHi21, target := .sym "roTbl" false, addend := 0 },
    { offset := tailPairOff + 12, kind := .addLo12,  target := .sym "roTbl" false, addend := 0 } ]

/-- Synthetic `> 20 KiB` `CodeAtom` with an entry jump to `0x4000`, `16,380` bytes of leading
    padding, 40 standalone `.adrpHi21`/`.ldst128Lo12`/`.addLo12` relocs, an adjacent
    non-relaxable `ADRP+ADD` pair, a fused relaxable `ADRP+ADD` pair, and `4 KiB` of trailing
    padding. -/
private def largeOffRelocAtom : CodeAtom :=
  { id := ⟨"widget_large_off_reloc", 0⟩
    debugName := ".text.widget_large_off_reloc"
    align := 4
    bytes :=
      wordToBytesLE 0x14001000#32 ++ -- 0x0000: b +0x4000
      List.replicate (largeOffBase - 4) 0#8 ++
      (List.replicate relocChunkCount oneRelocChunkWords).flatten.flatMap wordToBytesLE ++
      wordsToBytesLE tailWords ++
      List.replicate 4096 0#8
    relocs := mkRelocChunkSites largeOffBase relocChunkCount ++ tailRelocs }

private def largeOffRelocHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 1
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq perfCc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp perfCc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := largeOffBase
          insnsLen := relocChunkCount * 4 + 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq perfCc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp perfCc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs :=
      [ { sym := 0, symAddend := 0, target := .sym "roTbl" false, addend := 0 } ] }

private def largeOffRelocL1Fn : V4Fn :=
  { entry := 0
    cc := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops := []
          term := .br 1 [0] },
        { params := [.int .w64]
          ops := (List.replicate relocChunkCount oneRelocChunkOps).flatten ++ tailOps
          term := .ret [relocChunkCount * 16 + 8] } ] }

theorem largeOffRelocAtom_size_ge_20k :
    20480 ≤ largeOffRelocAtom.bytes.length := by
  decide +kernel

theorem largeOffRelocAtom_check_ok :
    checkArm64Atom largeOffRelocAtom perfCcTable largeOffRelocHints largeOffRelocL1Fn = true := by
  decide +kernel

theorem largeOffRelocAtom_checkSlice_ok :
    checkArm64AtomBlocksSlice largeOffRelocAtom perfCcTable perfCc1In1Out
      largeOffRelocHints largeOffRelocL1Fn 1 1 = true := by
  decide +kernel

theorem largeOffRelocAtom_checkNoTpidr_ok :
    checkAtomNoTpidr largeOffRelocAtom largeOffRelocHints = true := by
  decide +kernel

/-- Confirm `checkArm64AtomBlockInsnsFast_eq_slow` preserves its public signature verbatim. -/
theorem largeOffRelocAtom_fast_eq_slow_sig_check :
    checkArm64AtomBlockInsnsFast largeOffRelocAtom perfCcTable perfCc1In1Out
      largeOffRelocHints (mcfgOfBase 0#64 0 largeOffRelocHints.blocks) []
      (fun b => (largeOffRelocHints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (largeOffRelocHints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (largeOffRelocHints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (largeOffRelocHints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      (some (frameChunksLocalBaseOff largeOffRelocHints.frameSize largeOffRelocHints.chunks))
      (largeOffRelocHints.blocks.any fun b => !b.d64Spills.isEmpty)
      (.ret [relocChunkCount * 16 + 8])
      (relocChunkCount * 4 + 5) largeOffBase (largeOffRelocAtom.bytes.drop largeOffBase)
      { locMap := @LocMap.ofParams Arm64Loc arm64LocDecEq perfCc1In1Out.argLocs
        spOffset := 0
        savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp perfCc1In1Out
        retState := .inReg
        spills := [] } [] []
      ((List.replicate relocChunkCount oneRelocChunkOps).flatten ++ tailOps) =
    checkArm64AtomBlockInsnsSlow largeOffRelocAtom perfCcTable perfCc1In1Out
      largeOffRelocHints (mcfgOfBase 0#64 0 largeOffRelocHints.blocks) []
      (.ret [relocChunkCount * 16 + 8])
      (relocChunkCount * 4 + 5) largeOffBase
      { locMap := @LocMap.ofParams Arm64Loc arm64LocDecEq perfCc1In1Out.argLocs
        spOffset := 0
        savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp perfCc1In1Out
        retState := .inReg
        spills := [] } [] []
      ((List.replicate relocChunkCount oneRelocChunkOps).flatten ++ tailOps) :=
  checkArm64AtomBlockInsnsFast_eq_slow largeOffRelocAtom perfCcTable perfCc1In1Out
    largeOffRelocHints (mcfgOfBase 0#64 0 largeOffRelocHints.blocks) []
    (.ret [relocChunkCount * 16 + 8])
    (relocChunkCount * 4 + 5) largeOffBase (largeOffRelocAtom.bytes.drop largeOffBase)
    _ [] [] _ rfl (fun _ => by decide)

theorem largeOffRelocAtom_abiLowerSoundNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded largeOffRelocAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded largeOffRelocAtom pl)
    (hDataRef : envCtx.symAddr 0 + BitVec.ofInt 64 0 = pl.resolveTarget (.sym "roTbl" false) 0) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr largeOffRelocAtom.id) ctx envCtx
      perfCc1In1Out 0 .sysv largeOffRelocL1Fn := by
  have hCc : perfCcTable.lookup largeOffRelocL1Fn.cc = some perfCc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ perfCc1In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr onExit largeOffRelocAtom pl ctx perfCcTable
    perfCc1In1Out largeOffRelocHints largeOffRelocL1Fn envCtx hCc hPres hCode hVen
    largeOffRelocAtom_check_ok largeOffRelocAtom_checkNoTpidr_ok
    (by intro _ _ _ _ h; cases h)
    (by
      intro desc hMem
      simp only [largeOffRelocHints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      exact hDataRef)
    (by intro _ _ _ _ h; cases h)

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomRelocPerfTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomRelocPerfTests.largeOffRelocAtom_abiLowerSoundNoTpidr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms largeOffRelocAtom_abiLowerSoundNoTpidr

end ProofLib.Arm64.Testing.V4.Arm64AtomRelocPerfTests
