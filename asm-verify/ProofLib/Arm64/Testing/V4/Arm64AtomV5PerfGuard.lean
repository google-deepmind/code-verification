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
# V5 Cert 1 (`checkArm64AtomNoTpidrFast` / `checkArm64AtomBlocksSliceNoTpidr`) Kernel-Perf Guard

Exercises the hot ProofLib V5 Cert 1 fast path (`decodeFastBytes4`, shift-free `FastLocMap`,
68-bit `inRegMask`, `BytesCursor`, `IdxTree`, single-pass `stripPrefixOps?`, direct `arm64OpEq`,
and SP-relative local-alloca `str`/`ldr` with non-empty `hints.spills`) across a multi-block,
`> 17 KiB` synthetic `CodeAtom` (`widget_v5_perf_guard`, 396 instructions mixing ALU, `MUL`/
`UMULH`, `ADDS`/`ADC`, SP-alloca `STR`/`LDR`, `B`, and `RET`).

Checked in CI by `scripts/dev/check-v5-cert1-leanchecker-rss.sh` under `leanchecker` to catch
regressions in kernel peak RSS or wall/user time.

- **Layer / Role**: Untrusted kernel-performance regression test (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.Arm64AtomV5PerfGuard

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2

private def wordToBytesLE (w : BitVec 32) : List (BitVec 8) :=
  [ w.extractLsb' 0 8,
    w.extractLsb' 8 8,
    w.extractLsb' 16 8,
    w.extractLsb' 24 8 ]

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap wordToBytesLE

private def guardCc : CallConv Arm64Loc :=
  aapcs64CallConv 4 1 0 0 false

private def guardCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, guardCc)]

private def padBaseOff : Nat := 0x4000

/-- 8-instruction hot round mixing ALU, `MUL`/`UMULH`, flag-setting `ADDS`/`ADC`, and SP-relative
    local-alloca `STR`/`LDR`. -/
private def oneRoundWords : List (BitVec 32) :=
  [ 0x8b010000#32, -- add   x0, x0, x1
    0xca020021#32, -- eor   x1, x1, x2
    0x9b037c42#32, -- mul   x2, x2, x3
    0x9bc27c03#32, -- umulh x3, x0, x2
    0xab030000#32, -- adds  x0, x0, x3
    0x9a020021#32, -- adc   x1, x1, x2
    0xf90007e0#32, -- str   x0, [sp, #8]
    0xf94007e2#32  -- ldr   x2, [sp, #8]
  ]

/-- Shared tail ops of `oneRoundWords` after `umulh` resets `(x0, x1, x2, x3) = (5, 4, 1, 0)`. -/
private def roundTailOps : List Op :=
  [ -- adds x0, x0, x3 (+6 ops)
    .pure (.bin .add .w64) [5, 0],
    .pure (.const .w64 0#64) [],
    .pure (.cmp .slt .w64) [1, 0],
    .pure (.cmp .eq .w64) [2, 1],
    .pure (.ovf .addU .w64) [9, 4],
    .pure (.ovf .addS .w64) [10, 5],
    -- adc x1, x1, x2 (+1 op)
    .pure (.adc .w64) [10, 7, 1],
    -- str x0, [sp, #8] (+1 op; store pushes 0)
    .pure (.allocaAddr 0 8) [],
    .store .w64 0 7,
    -- ldr x2, [sp, #8] (+2 ops)
    .pure (.allocaAddr 0 8) [],
    .load .w64 0 ]

private def round0Ops : List Op :=
  [ .pure (.bin .add .w64) [3, 2],
    .pure (.bin .xor .w64) [3, 2],
    .pure (.const .w64 0#64) [],
    .pure (.bin .mul .w64) [4, 3],
    .pure (.bin .add .w64) [1, 0],
    .pure (.bin .mulhU .w64) [4, 0] ] ++ roundTailOps

private def roundNextOps : List Op :=
  [ .pure (.bin .add .w64) [9, 3],
    .pure (.bin .xor .w64) [4, 1],
    .pure (.const .w64 0#64) [],
    .pure (.bin .mul .w64) [3, 13],
    .pure (.bin .add .w64) [1, 0],
    .pure (.bin .mulhU .w64) [4, 0] ] ++ roundTailOps

private def roundsPerBlock : Nat := 6
private def hotBlockCount : Nat := 8

private def blockWords : List (BitVec 32) :=
  (List.replicate roundsPerBlock oneRoundWords).flatten ++ [0x14000001#32] -- b +4

private def blockOps : List Op :=
  round0Ops ++ (List.replicate (roundsPerBlock - 1) roundNextOps).flatten

private def blockInsnsLen : Nat := roundsPerBlock * 8 + 1
private def blockByteLen : Nat := blockInsnsLen * 4

private def entryParams : List Ty := [.int .w64, .int .w64, .int .w64, .int .w64]

private def entryLocsInit : LocMap Arm64Loc :=
  @LocMap.ofParams Arm64Loc arm64LocDecEq guardCc.argLocs

private def allSavedInReg : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp guardCc

private def mkHotBlockHints : Nat → List Arm64AtomBlockHint
  | 0 => []
  | k + 1 =>
      let idx := hotBlockCount - (k + 1)
      { off := padBaseOff + idx * blockByteLen
        insnsLen := blockInsnsLen
        entryLocs := entryLocsInit
        spOff := -64
        saved := allSavedInReg
        retState := .inReg
        freeSlots := []
        dead := false } :: mkHotBlockHints k

private def mkHotBlocks : Nat → List V4Block
  | 0 => []
  | k + 1 =>
      let idx := hotBlockCount - (k + 1)
      { params := entryParams
        ops := blockOps
        term := .br (idx + 2) [9, 3, 0, 10] } :: mkHotBlocks k

/-- Tail-recursive 32-byte zero prepender (depth `n` for `32 * n` bytes, zero `List.append`). -/
private def prependZeros32 : Nat → List (BitVec 8) → List (BitVec 8)
  | 0, acc => acc
  | k + 1, acc =>
      prependZeros32 k
        (0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 ::
         0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 ::
         0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 ::
         0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: acc)

private def widgetPerfBytes : List (BitVec 8) :=
  let tail :=
    (List.replicate hotBlockCount blockWords).flatten.flatMap wordToBytesLE ++
    wordsToBytesLE [0x910103ff#32, 0xd65f03c0#32] -- add sp, sp, #64; ret
  let padded := prependZeros32 511 (0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 ::
    0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 ::
    0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: 0#8 :: tail)
  wordsToBytesLE [0xd10103ff#32, 0x14000fff#32] ++ padded

/-- Synthetic `> 17 KiB` multi-block `CodeAtom`:
    - Block 0 (`0x0000`): `sub sp, sp, #64; b +0x3ffc` (jumps over `~16 KiB` padding)
    - Blocks 1..8 (`0x4000..`): 8 contiguous 49-instruction blocks (`392` hot instructions)
    - Block 9: `add sp, sp, #64; ret` -/
private def widgetPerfAtom : CodeAtom :=
  { id := ⟨"widget_v5_perf_guard", 0⟩
    debugName := ".text.widget_v5_perf_guard"
    align := 4
    bytes := widgetPerfBytes
    relocs := [] }

private def widgetPerfHints : Arm64AtomHints :=
  { frameSize := 64
    maxCalleeStack := 0
    chunks := [.localAlloca 0 64]
    spills := [{ slot := 0, offsetFromEntrySp := -64, size := 64 }]
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 2
          entryLocs := entryLocsInit
          spOff := 0
          saved := allSavedInReg
          retState := .inReg
          freeSlots := []
          dead := false } ] ++
      mkHotBlockHints hotBlockCount ++
      [ { off := padBaseOff + hotBlockCount * blockByteLen
          insnsLen := 2
          entryLocs := entryLocsInit
          spOff := -64
          saved := allSavedInReg
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def widgetPerfL1Fn : V4Fn :=
  { entry := 0
    cc := 0
    allocas := [{ size := 64 }]
    blocks :=
      [ { params := entryParams
          ops := []
          term := .br 1 [3, 2, 1, 0] } ] ++
      mkHotBlocks hotBlockCount ++
      [ { params := entryParams
          ops := []
          term := .ret [3] } ] }

/-- Full-atom V5 Cert 1 check (~396 instructions across 10 blocks inside a `> 17 KiB` atom). -/
theorem widgetPerfAtom_noTpidrFast_ok :
    checkArm64AtomNoTpidrFast widgetPerfAtom guardCcTable widgetPerfHints widgetPerfL1Fn = true := by
  decide +kernel

/-- Sharded V5 Cert 1 block-slice check at large byte offset (`>= 16 KiB`). -/
theorem widgetPerfAtom_sliceNoTpidr_ok :
    checkArm64AtomBlocksSliceNoTpidr widgetPerfAtom guardCcTable guardCc
      widgetPerfHints widgetPerfL1Fn 4 4 = true := by
  decide +kernel

/-- Full soundness bridge from `checkArm64AtomNoTpidrFast` to `Arm64AbiLowerSoundTermNoTpidr`. -/
theorem widgetPerfAtom_abiLowerSoundNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded widgetPerfAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded widgetPerfAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr widgetPerfAtom.id) ctx envCtx
      guardCc 64 .sysv widgetPerfL1Fn := by
  have hCc : guardCcTable.lookup widgetPerfL1Fn.cc = some guardCc := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ guardCc.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr onExit widgetPerfAtom pl ctx guardCcTable
    guardCc widgetPerfHints widgetPerfL1Fn envCtx hCc hPres hCode hVen
    (checkArm64Atom_of_noTpidrFast widgetPerfAtom guardCcTable widgetPerfHints widgetPerfL1Fn
      widgetPerfAtom_noTpidrFast_ok)
    (checkAtomNoTpidr_of_noTpidrFast widgetPerfAtom guardCcTable widgetPerfHints widgetPerfL1Fn
      widgetPerfAtom_noTpidrFast_ok)
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomV5PerfGuard.0.ProofLib.Arm64.Testing.V4.Arm64AtomV5PerfGuard.widgetPerfAtom_abiLowerSoundNoTpidr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms widgetPerfAtom_abiLowerSoundNoTpidr

end ProofLib.Arm64.Testing.V4.Arm64AtomV5PerfGuard
