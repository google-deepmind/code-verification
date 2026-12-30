/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.BV.FastDecodeWord
public import ProofLib.Arm64.V4.Arm64FastState
public import ProofLib.Arm64.V4.Arm64FastHelpers
public import ProofLib.Arm64.V4.Arm64FastRulesDefs
public import ProofLib.Arm64.V4.Arm64FastRulesMemDefs

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.Checkers`

Frame-chunk layout helpers and `@[expose]` per-instruction, relocation, fast/rem, and whole-atom checkers.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

public section

@[expose] def frameChunksBytes : List FrameChunk → Nat
  | [] => 0
  | c :: cs => c.bytes + frameChunksBytes cs

/-- Collect initial callee-saved spill-slot offsets relative to `entrySp`, starting from
    `curOff = -(frameSize : Int)`. -/
@[expose] def frameChunksInitSlots (curOff : Int) : List FrameChunk → List Int
  | [] => []
  | .saved :: cs => curOff :: frameChunksInitSlots (curOff + 8) cs
  | .localAlloca _ sz :: cs => frameChunksInitSlots (curOff + (sz : Int)) cs
  | .pad sz :: cs => frameChunksInitSlots (curOff + (sz : Int)) cs

/-- Resolve the `entrySp`-relative offset of `localAlloca slot` in `chunks` (defaulting to
    `-(frameSize : Int)` if absent). -/
@[expose] def frameChunkAllocaOffAux (curOff : Int) (target : AllocaId) :
    List FrameChunk → Option Int
  | [] => none
  | .localAlloca s sz :: cs =>
      if s == target then some curOff else frameChunkAllocaOffAux (curOff + (sz : Int)) target cs
  | c :: cs => frameChunkAllocaOffAux (curOff + (c.bytes : Int)) target cs

/-- `entrySp`-relative offset of local alloca `slot` in `chunks` starting at `baseOff`
    (defaulting to `baseOff` if absent). -/
@[expose] def frameChunkAllocaOffAt (baseOff : Int) (chunks : List FrameChunk)
    (slot : AllocaId) : Int :=
  (frameChunkAllocaOffAux baseOff slot chunks).getD baseOff

/-- Base offset (relative to `entrySp`) of local alloca slot `0` starting at `baseOff`
    (or `baseOff` if absent). -/
@[expose] def frameChunksLocalBaseOffAt (baseOff : Int) (chunks : List FrameChunk) : Int :=
  (frameChunkAllocaOffAux baseOff 0 chunks).getD baseOff

/-- Alloca base map derived from `chunks` starting at `entrySp`-relative offset `baseOff`. -/
@[expose] def frameChunksAbAt (entrySp : BitVec 64) (baseOff : Int) (chunks : List FrameChunk)
    (slot : AllocaId) : BitVec 64 :=
  let off := (frameChunkAllocaOffAux baseOff slot chunks).getD baseOff
  entrySp + intToBv64 off

/-- `entrySp`-relative offset of local alloca `slot` in `chunks` (defaulting to
    `-(frameSize : Int)` if absent). -/
@[expose] def frameChunkAllocaOff (frameSize : Nat) (chunks : List FrameChunk)
    (slot : AllocaId) : Int :=
  (frameChunkAllocaOffAux (-(frameSize : Int)) slot chunks).getD (-(frameSize : Int))

/-- Base offset (relative to `entrySp`) of local alloca slot `0` (or `-frameSize` if absent). -/
@[expose] def frameChunksLocalBaseOff (frameSize : Nat) (chunks : List FrameChunk) : Int :=
  (frameChunkAllocaOffAux (-(frameSize : Int)) 0 chunks).getD (-(frameSize : Int))

/-- Alloca base map derived from `chunks` and `frameSize`. -/
@[expose] def frameChunksAb (entrySp : BitVec 64) (frameSize : Nat) (chunks : List FrameChunk)
    (slot : AllocaId) : BitVec 64 :=
  let off := (frameChunkAllocaOffAux (-(frameSize : Int)) slot chunks).getD (-(frameSize : Int))
  entrySp + intToBv64 off

/-- Recover the call-site stack pointer `entrySp - frameSize` from the carved alloca base map
    `ab = frameChunksAbAt entrySp (-(frameSize : Int) - 8) chunks` under Go's `-8(sp)` red zone. -/
@[expose] def goFrameChunksCallerSp (frameSize : Nat) (chunks : List FrameChunk)
    (ab : AllocaId → BitVec 64) : BitVec 64 :=
  ab 0 - intToBv64 (frameChunksLocalBaseOffAt (-(frameSize : Int) - 8) chunks) -
    BitVec.ofNat 64 frameSize

theorem goFrameChunksCallerSp_frameChunksAbAt (entrySp : BitVec 64) (frameSize : Nat)
    (chunks : List FrameChunk) :
    goFrameChunksCallerSp frameSize chunks
      (frameChunksAbAt entrySp (-(frameSize : Int) - 8) chunks) =
      entrySp - BitVec.ofNat 64 frameSize := by
  simp only [goFrameChunksCallerSp, frameChunksAbAt, frameChunksLocalBaseOffAt]
  bv_omega

/-- Recover the call-site stack pointer `entrySp - frameSize` from the carved alloca base map
    `ab = frameChunksAb entrySp frameSize chunks`. -/
@[expose] def frameChunksCallerSp (frameSize : Nat) (chunks : List FrameChunk)
    (ab : AllocaId → BitVec 64) : BitVec 64 :=
  ab 0 - intToBv64 (frameChunksLocalBaseOff frameSize chunks) - BitVec.ofNat 64 frameSize

theorem frameChunksCallerSp_frameChunksAb (entrySp : BitVec 64) (frameSize : Nat)
    (chunks : List FrameChunk) :
    frameChunksCallerSp frameSize chunks (frameChunksAb entrySp frameSize chunks) =
      entrySp - BitVec.ofNat 64 frameSize := by
  simp only [frameChunksCallerSp, frameChunksAb, frameChunksLocalBaseOff]
  bv_omega

theorem frameChunksCallerSp_eq_ab0 {frameSize : Nat} {chunks : List FrameChunk}
    {ab : AllocaId → BitVec 64}
    (hOff : frameChunksLocalBaseOff frameSize chunks = -(frameSize : Int)) :
    frameChunksCallerSp frameSize chunks ab = ab 0 := by
  simp only [frameChunksCallerSp, hOff, intToBv64, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  bv_omega

/-- Resolve the `entrySp`-relative offset of `slot` in `chunks`. -/
@[expose] def frameChunksAbOffsetAux (curOff : Int) (chunks : List FrameChunk)
    (slot : AllocaId) : Option Int :=
  frameChunkAllocaOffAux curOff slot chunks

/-- Relative-offset relation satisfied by `frameChunksAb`: every `.localAlloca` slot in `chunks`
    sits at its exact byte offset relative to `ab 0`. -/
@[expose] def frameChunksAbRel (frameSize : Nat) (chunks : List FrameChunk)
    (ab : AllocaId → BitVec 64) : Prop :=
  ∀ (slot : AllocaId) (off : Int),
    frameChunksAbOffsetAux (-(frameSize : Int)) chunks slot = some off →
    ab slot = ab 0 + BitVec.ofInt 64 (off - frameChunksLocalBaseOff frameSize chunks)

/-- `frameChunksAb` satisfies `frameChunksAbRel` for any `entrySp`. -/
theorem frameChunksAb_satisfies_rel (entrySp : BitVec 64) (frameSize : Nat)
    (chunks : List FrameChunk) :
    frameChunksAbRel frameSize chunks (frameChunksAb entrySp frameSize chunks) := by
  intro slot off hOff
  simp only [frameChunksAb, frameChunksLocalBaseOff, frameChunksAbOffsetAux] at hOff ⊢
  rw [hOff, Option.getD_some]
  let baseOff := (frameChunkAllocaOffAux (-(frameSize : Int)) 0 chunks).getD (-(frameSize : Int))
  have hSub : intToBv64 baseOff + BitVec.ofInt 64 (off - baseOff) = intToBv64 off := by
    simp only [intToBv64, ← BitVec.ofInt_add]
    congr 1; omega
  rw [BitVec.add_assoc, hSub]

/-- Check that `chunks` matches `fn.allocas` (each `.localAlloca idx sz` appears once in order
    `0, 1, ...` with matching `size`) and sums to `frameSize`. -/
@[expose] def checkFrameChunksAllocasAux (nextIdx : Nat) :
    List FrameChunk → List AllocaSlot → Bool
  | [], [] => true
  | .localAlloca slot sz :: cs, a :: al =>
      (slot == nextIdx) && (sz == a.size) && checkFrameChunksAllocasAux (nextIdx + 1) cs al
  | .saved :: cs, al => checkFrameChunksAllocasAux nextIdx cs al
  | .pad _ :: cs, al => checkFrameChunksAllocasAux nextIdx cs al
  | _, _ => false

/-- Check that every `SpillSlotDesc` in `spills` points to the exact `entrySp`-relative offset of
    its alloca slot in `chunks` starting at `baseOff`. -/
@[expose] def checkSpillDescsAt (baseOff : Int) (chunks : List FrameChunk)
    (spills : List SpillSlotDesc) : Bool :=
  spills.all fun d =>
    let expectedOff :=
      (frameChunkAllocaOffAux baseOff d.slot chunks).getD baseOff
    decide (d.offsetFromEntrySp = expectedOff)

/-- Check that every `SpillSlotDesc` in `spills` points to the exact `entrySp`-relative offset of
    its alloca slot in `chunks`. -/
@[expose] def checkSpillDescs (frameSize : Nat) (chunks : List FrameChunk)
    (spills : List SpillSlotDesc) : Bool :=
  checkSpillDescsAt (-(frameSize : Int)) chunks spills

/-- Uninitialized ownership of all currently-free 8-byte callee-saved stack slots. -/
@[expose] def freeSlotsRes (entrySp : BitVec 64) : List Int → SepProp
  | [] => emp
  | off :: rest => ptsToUninit (entrySp + intToBv64 off) 8 ∗ freeSlotsRes entrySp rest

/-- Unused padding ownership across all `.pad` chunks. -/
@[expose] def frameChunksPadRes (entrySp : BitVec 64) (curOff : Int) : List FrameChunk → SepProp
  | [] => emp
  | .pad sz :: cs =>
      ptsToUninit (entrySp + intToBv64 curOff) sz ∗
        frameChunksPadRes entrySp (curOff + (sz : Int)) cs
  | c :: cs => frameChunksPadRes entrySp (curOff + (c.bytes : Int)) cs

/-- Remove the first occurrence of `off` from `slots`. -/
@[expose] def removeSlot? (off : Int) : List Int → Option (List Int)
  | [] => none
  | x :: xs =>
      if x == off then some xs
      else (removeSlot? off xs).map (x :: ·)

/-- Check that two free-slot lists are permutations of one another. -/
@[expose] def permSlots : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, ys =>
      match removeSlot? x ys with
      | some ys' => permSlots xs ys'
      | none => false
  | _, _ => false

/-- Ownership of all active callee-saved `D8..D15` 8-byte spill slots. -/
@[expose] def d64SpillsRes (fs : FrameState Arm64Loc) : List (Arm64Loc × Int) → SepProp
  | [] => emp
  | (loc, off) :: rest => d64SpillRes fs loc off ∗ d64SpillsRes fs rest

/-- Remove the first occurrence of `(loc, off)` from an active `D8..D15` spill list. -/
@[expose] def removeD64Spill? (loc : Arm64Loc) (off : Int) :
    List (Arm64Loc × Int) → Option (List (Arm64Loc × Int))
  | [] => none
  | (l, o) :: xs =>
      if arm64LocEq l loc && (o == off) then some xs
      else (removeD64Spill? loc off xs).map ((l, o) :: ·)

/-- Check that two active `D8..D15` spill lists are permutations of one another. -/
@[expose] def permD64Spills : List (Arm64Loc × Int) → List (Arm64Loc × Int) → Bool
  | [], [] => true
  | (l, o) :: xs, ys =>
      match removeD64Spill? l o ys with
      | some ys' => permD64Spills xs ys'
      | none => false
  | _, _ => false

/-- Decidable check that no live block of `hints` contains a callee-saved `D8..D15` epilogue
    reload (`LDR`/`LDP D8..D15`), ensuring exact 128-bit vector preservation for
    `CallConvPreserved` bridge theorems. -/
@[expose] def atomHasNoD64Spill (atom : CodeAtom) (hints : Arm64AtomHints) : Bool :=
  hints.blocks.all fun b =>
    b.dead || (b.d64Spills.isEmpty &&
      (List.range b.insnsLen).all fun i =>
        let off := b.off + i * 4
        if (relocSiteAt atom.relocs off).isSome then true
        else
          match _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
          | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt
          | some (.ldpSimd .D64 vt1 vt2 _) => !arm64IsD8To15 vt1 || !arm64IsD8To15 vt2
          | _ => true)

/-- Synthetic `MachCFG Instr` built from block byte offsets relative to `base`.
    Only `MachBlock.addr` is inspected by branch-target checkers. -/
@[expose] def mcfgOfBase (base : BitVec 64) (entry : BlockId) (blocks : List Arm64AtomBlockHint) :
    MachCFG Instr where
  blocks := blocks.map fun h =>
    { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] }
  entry := entry

/-- GPR-only callee-saved registers (`x19..x29`) guaranteed preserved across any AAPCS64 call. -/
@[expose] def arm64GprCalleeSaved : List Arm64Loc :=
  [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24,
   Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29]

/-- GPR callee-saved registers guaranteed preserved across a call under `flavor`:
    - `.sysv` / `.fixedX18`: `x19..x29`.
    - `.goInternal`: `x28` (`g`) and `x29` (FP) only (`x19..x27` are caller-saved scratch). -/
@[expose] def arm64GprCalleeSavedFor : AbiFlavor → List Arm64Loc
  | .goInternal => [Arm64Loc.x28, Arm64Loc.x29]
  | _ => arm64GprCalleeSaved

/-- Build a canonical `Arm64.State` from a register bank `rb` and TLS base `tp`. -/
@[expose] def arm64StateOfRegs (rb : MachineRegs) (tp : BitVec 64) : _root_.Arm64.State :=
  arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }

/-- Compatibility invariant connecting the dynamic `FrameState.savedPreserved` map (whose
    upper 64 bits of `v8..v15` may be refreshed after external AAPCS64 calls) to the
    entry register bank `rb0`. -/
@[expose] def FsCompat (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) : Prop :=
  fs.entrySp = rb0.sp ∧
  fs.retAddr = rb0.x30 ∧
  fs.ab = ab ∧
  (∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) ∧
  (∀ l ∈ arm64GprCalleeSaved, fs.savedPreserved l = Arm64Loc.readMachineRegs rb0 l) ∧
  (fs.savedPreserved .sp = Arm64Loc.readMachineRegs rb0 .sp) ∧
  (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
    (fs.savedPreserved (.v n)).as128.truncate 64 =
      (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)

/-- Locations in `locMap` that survive a `FnSpecAt` call under `flavor`:
    - `.sysv` / `.fixedX18`: `sp` and `x19..x29`.
    - `.goInternal`: `sp`, `x28`, and `x29` only. -/
@[expose] def arm64AtomCallSurvivingLocFor (flavor : AbiFlavor) (l : Arm64Loc) : Bool :=
  arm64LocEq l Arm64Loc.sp || (arm64GprCalleeSavedFor flavor).any fun pl => arm64LocEq pl l

/-- Locations in `locMap` that survive a `.call26` AAPCS64 `FnSpecAt` call (`sp` and `x19..x29`).
    Note: 128-bit `v8..v15` are NOT listed because AAPCS64 preserves only their low 64 bits. -/
@[expose] def arm64AtomCallSurvivingLoc (l : Arm64Loc) : Bool :=
  arm64LocEq l Arm64Loc.sp || arm64GprCalleeSaved.any fun pl => arm64LocEq pl l

/-- Post-call `LocMap` across a `FnSpecAt` call under `flavor`. -/
@[expose] def arm64AtomCallNextLocMapFor (flavor : AbiFlavor) (locMap : LocMap Arm64Loc)
    (calleeCc : CallConv Arm64Loc) : LocMap Arm64Loc :=
  let kept := locMap.filter fun p => arm64AtomCallSurvivingLocFor flavor p.1
  @LocMap.pushLocs Arm64Loc arm64LocDecEq kept calleeCc.retLocs

/-- Post-call `LocMap` across an AAPCS64 `.call26` call. -/
@[expose] def arm64AtomCallNextLocMap (locMap : LocMap Arm64Loc)
    (calleeCc : CallConv Arm64Loc) : LocMap Arm64Loc :=
  let kept := locMap.filter fun p => arm64AtomCallSurvivingLoc p.1
  @LocMap.pushLocs Arm64Loc arm64LocDecEq kept calleeCc.retLocs

/-- True iff every entry in `savedMap` is sound across an AAPCS64 `FnSpecAt` call without
    spilled `v8..v15` entries: in-register entries are in `x19..x29` or `v8..v15`, and spilled
    entries exclude `v8..v15`. -/
@[expose] def arm64SavedOkAcrossFnSpecCall (savedMap : PreservedMap Arm64Loc) : Bool :=
  savedMap.all fun (l, st) =>
    match st with
    | .spilled _ _ =>
        match l with
        | .v n => !(decide (8 ≤ n.val ∧ n.val ≤ 15))
        | _ => true
    | .inReg =>
        match l with
        | .x n => decide (19 ≤ n.val ∧ n.val ≤ 29)
        | .v n => decide (8 ≤ n.val ∧ n.val ≤ 15)
        | _ => false

/-- Flavor-parameterized `savedMap` validity across a call without `d64` spills:
    under `.goInternal`, only `x28`/`x29` may remain `.inReg` (any spilled register is safe);
    under `.sysv`/`.fixedX18`, reduces to `arm64SavedOkAcrossFnSpecCall`. -/
@[expose] def arm64SavedOkAcrossFnSpecCallFor (flavor : AbiFlavor)
    (savedMap : PreservedMap Arm64Loc) : Bool :=
  match flavor with
  | .goInternal =>
      savedMap.all fun (l, st) =>
        match st with
        | .spilled _ _ => true
        | .inReg =>
            match l with
            | .x n => decide (n.val = 28 ∨ n.val = 29)
            | _ => false
  | _ => arm64SavedOkAcrossFnSpecCall savedMap

/-- True iff every entry in `savedMap` is sound across an AAPCS64 `FnSpecAt` call:
    in-register entries are in `x19..x29` or `v8..v15` (whose low 64 bits `d8..d15` are
    preserved by `CalleeSavedPreservedFor` and re-synced in `fs`), and any spilled `v8..v15`
    entry is a 64-bit spill (`.w64`) with no duplicate `.inReg` entry for the same register. -/
@[expose] def arm64SavedOkAcrossFnSpecCallD64 (savedMap : PreservedMap Arm64Loc) : Bool :=
  savedMap.all fun (l, st) =>
    match st with
    | .spilled _ w =>
        match l with
        | .v n =>
            if decide (8 ≤ n.val ∧ n.val ≤ 15) then
              (w == .w64) && !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq savedMap (.v n)
            else true
        | _ => true
    | .inReg =>
        match l with
        | .x n => decide (19 ≤ n.val ∧ n.val ≤ 29)
        | .v n => decide (8 ≤ n.val ∧ n.val ≤ 15)
        | _ => false

/-- Flavor-parameterized `savedMap` validity across a call (with optional `d64` spills):
    under `.goInternal`, only `x28`/`x29` may remain `.inReg` (all spilled entries are safe, and
    neither `x19..x27` nor `v8..v15` are assumed preserved in registers); under `.sysv`/`.fixedX18`,
    reduces to `arm64SavedOkAcrossFnSpecCallD64`. -/
@[expose] def arm64SavedOkAcrossFnSpecCallD64For (flavor : AbiFlavor)
    (savedMap : PreservedMap Arm64Loc) : Bool :=
  match flavor with
  | .goInternal =>
      savedMap.all fun (l, st) =>
        match st with
        | .spilled _ _ => true
        | .inReg =>
            match l with
            | .x n => decide (n.val = 28 ∨ n.val = 29)
            | _ => false
  | _ => arm64SavedOkAcrossFnSpecCallD64 savedMap

/-- True iff `v8..v15` are all tracked `.inReg` in `savedMap`. -/
@[expose] def arm64V8To15InReg (savedMap : PreservedMap Arm64Loc) : Bool :=
  [Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11,
   Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15].all fun vl =>
    savedMap.any fun (l, st) => arm64LocEq l vl && SavedLocState.beq st .inReg

/-- Flavor-parameterized check for `v8..v15` `.inReg` tracking: vacuous (`true`) for
    `.goInternal` calls (which do not preserve `v8..v15`), and `arm64V8To15InReg` otherwise. -/
@[expose] def arm64V8To15InRegFor (flavor : AbiFlavor) (savedMap : PreservedMap Arm64Loc) : Bool :=
  match flavor with
  | .goInternal => true
  | _ => arm64V8To15InReg savedMap

/-- True iff tail-calling a callee of `calleeFlavor` from a caller with `cc` preserves the
    caller's ABI contract (an AAPCS64 caller preserving `x19` cannot tail-call a `.goInternal`
    callee that clobbers `x19..x27`). -/
@[expose] def arm64TailFlavorOk (cc : CallConv Arm64Loc) (calleeFlavor : AbiFlavor) : Bool :=
  (calleeFlavor != .goInternal) || !(cc.preservedLocs.any fun l => arm64LocEq l Arm64Loc.x19)

/-- True iff `v8..v15` are all tracked in `savedMap` as either `.inReg` or `.spilled _ .w64`. -/
@[expose] def arm64V8To15Tracked (savedMap : PreservedMap Arm64Loc) : Bool :=
  [Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11,
   Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15].all fun vl =>
    savedMap.any fun (l, st) =>
      arm64LocEq l vl &&
      match st with
      | .inReg => true
      | .spilled _ .w64 => true
      | .spilled _ _ => false

/-- Check a relocated `.call26` `BL` instruction against `hints.callees` and `ccTable` with
    all `v8..v15` tracked `.inReg`. -/
@[expose] def checkArm64AtomCall26 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState)
    (op : Op) : Option Arm64StepState :=
  match op with
  | .call sym ccId argVars =>
      match relocSiteAt atom.relocs off with
      | none => none
      | some r =>
          match hints.callees.find? fun c =>
              (c.sym == sym) && (c.ccId == ccId) &&
              (c.target == r.target) && (c.addend == r.addend) with
          | none => none
          | some desc =>
              match ccTable.lookup ccId with
              | none => none
              | some calleeCc =>
                  let w0 := word32OfBytesLE atom.bytes off
                  if (r.kind == .call26) &&
                     decide (r.offset = off) &&
                     ((w0 &&& 0xfc000000#32) == 0x94000000#32) &&
                     !calleeCc.callerReturnSlot &&
                     decide (calleeCc.stackAlign = 16) &&
                     decide (st.spOffset = -(hints.frameSize : Int)) &&
                     decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
                     (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                     !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                     checkLocsVars st.locMap calleeCc.argLocs argVars &&
                     @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                       st.retState [Arm64Loc.x30] &&
                     arm64SavedOkAcrossFnSpecCall st.savedMap &&
                     arm64V8To15InReg st.savedMap then
                    some { st with locMap := arm64AtomCallNextLocMap st.locMap calleeCc }
                  else none
  | _ => none

/-- Strip an exact expected `Op` prefix from `ops` using `arm64OpEq`. -/
@[expose] def stripArm64OpsPrefix : List Op → List Op → Option (List Op)
  | [], rest => some rest
  | e :: es, o :: os => if arm64OpEq e o then stripArm64OpsPrefix es os else none
  | _ :: _, [] => none

/-- Check an unrelocated self-recursive `BL` instruction (`(off + disp).toNat = 0`) against a
    matching self-callee entry (`target = .atom atom.id 0`, `addend = 0`) in `hints.callees`. -/
@[expose] def checkArm64AtomSelfCall (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (disp : BitVec 64)
    (st : Arm64StepState) (op : Op) : Option Arm64StepState :=
  match op with
  | .call sym ccId argVars =>
      if !decide ((BitVec.ofNat 64 off + disp).toNat = 0) then none
      else
        match hints.callees.find? fun c =>
            (c.sym == sym) && (c.ccId == ccId) &&
            (c.target == .atom atom.id 0) && (c.addend == 0) with
        | none => none
        | some desc =>
            match ccTable.lookup ccId with
            | none => none
            | some calleeCc =>
                let callSpecOk :=
                  if hints.goFpRedZone then
                    (desc.flavor == .goInternal) &&
                    !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30)
                  else
                    (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                    !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30)
                if !calleeCc.callerReturnSlot &&
                   decide (calleeCc.stackAlign = 16) &&
                   decide (st.spOffset = -(hints.frameSize : Int)) &&
                   decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
                   callSpecOk &&
                   checkLocsVars st.locMap calleeCc.argLocs argVars &&
                   @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                     st.retState [Arm64Loc.x30] &&
                   arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap then
                  some { st with locMap := arm64AtomCallNextLocMapFor desc.flavor st.locMap calleeCc }
                else none
  | _ => none

/-- Check an unrelocated self-recursive `BL` instruction against the head of `remOps`. -/
@[expose] def checkArm64AtomSelfCallOpt (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match insn, remOps with
  | .bl disp, op :: opsRest =>
      (checkArm64AtomSelfCall atom ccTable cc hints off disp st op).map fun st' => (st', opsRest)
  | _, _ => none

/-- True iff `(kind, w0)` is a standalone SIMD `:lo12:` load/store (`ldr/str d` or `ldr/str q`). -/
@[expose] def isStandaloneSimdLdst (kind : Arm64.Obj.RelocKind) (w0 : BitVec 32) : Bool :=
  let hdr := w0 &&& 0xffc00000#32
  match kind with
  | .ldst64Lo12 => (hdr == 0xfd400000#32) || (hdr == 0xfd000000#32)
  | .ldst128Lo12 => (hdr == 0x3dc00000#32) || (hdr == 0x3d800000#32)
  | _ => false

/-- Canonical L1 op sequence and next `Arm64StepState` for a standalone single-instruction
    relocation (`.adrpHi21`, `.addLo12`, `.ldst64Lo12` GPR/SIMD `LDR`/`STR`, `.ldst128Lo12`
    SIMD `LDR`/`STR`, or `.ldst32Lo12` `LDR`/`STR`), plus direct jumps into the second word of
    a relaxable `ADRP + ADD` pair (emitting a page-base assertion so both unrelaxed `ADD :lo12:`
    and linker-relaxed `ADR` produce the exact target). -/
@[expose] def standaloneRelocOps? (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (off : Nat) (r : RelocSite) (sym : SymId) (symAddend : Int) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  if !(isStandaloneRelocOffset atom off) then
    if r.kind == .addLo12 && decide (4 ≤ off) then
      match relaxableAdrpAddAt atom (off - 4) with
      | some (rdBits, r1) =>
          if (r1.target == r.target) && (r1.addend == r.addend) then
            let rd := Reg.fromZRBits (rdBits.setWidth 5)
            match arm64GprLoc? rd with
            | none => none
            | some rdLoc =>
                match arm64Lookup st.locMap rdLoc with
                | none => none
                | some rnVar =>
                    let ops : List Op :=
                      [ .pure (.symAddr sym symAddend) [],
                        .pure (.const .w64 (~~~0xfff#64)) [],
                        .pure (.bin .and .w64) [1, 0],
                        .pure (.cmp .eq .w64) [rnVar + 3, 0],
                        .assert 0 ]
                    match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 4) 3 with
                    | none => none
                    | some lm' => some (ops, { st with locMap := lm' })
          else none
      | none => none
    else none
  else
    let w0 := word32OfBytesLE atom.bytes off
    match r.kind with
    | .adrpHi21 =>
        if (w0 &&& 0x9f000000#32) == 0x90000000#32 then
          let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
          let ops : List Op :=
            [ .pure (.symAddr sym symAddend) [],
              .pure (.const .w64 (~~~0xfff#64)) [],
              .pure (.bin .and .w64) [1, 0] ]
          match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 0 with
          | none => none
          | some lm' => some (ops, { st with locMap := lm' })
        else none
    | .addLo12 =>
        if (w0 &&& 0xffc00000#32) == 0x91000000#32 then
          let rd := Reg.fromSPBits (w0.extractLsb' 0 5)
          let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
          match arm64GprLoc? rn with
          | none => none
          | some rnLoc =>
              match arm64Lookup st.locMap rnLoc with
              | none => none
              | some rnVar =>
                  let ops : List Op :=
                    [ .pure (.symAddr sym symAddend) [],
                      .pure (.const .w64 0xfff#64) [],
                      .pure (.bin .and .w64) [1, 0],
                      .pure (.bin .add .w64) [rnVar + 3, 0] ]
                  match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 4) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
        else none
    | .ldst64Lo12 =>
        let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rn with
        | none => none
        | some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                let eaOps : List Op :=
                  [ .pure (.symAddr sym symAddend) [],
                    .pure (.const .w64 0xfff#64) [],
                    .pure (.bin .and .w64) [1, 0],
                    .pure (.bin .add .w64) [rnVar + 3, 0] ]
                let hdr := w0 &&& 0xffc00000#32
                if hdr == 0xf9400000#32 then
                  let ops := eaOps ++ [.load .w64 0]
                  match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 5) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
                else if hdr == 0xf9000000#32 then
                  match lookupRegOps (LocMap.shift st.locMap 4) rt with
                  | none => none
                  | some (vOps, kv, vVar) =>
                      let ops := eaOps ++ vOps ++ [.store .w64 kv vVar]
                      some (ops, { st with locMap := LocMap.shift st.locMap (4 + kv) })
                else if hdr == 0xfd400000#32 then
                  let vt : VReg := w0.extractLsb' 0 5
                  let ops := eaOps ++ [.load .w64 0, .isaRaw 0x103 [0]]
                  match checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap 6) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
                else if hdr == 0xfd000000#32 then
                  let vt : VReg := w0.extractLsb' 0 5
                  match @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) (Arm64Loc.ofVReg vt) with
                  | none => none
                  | some vVar =>
                      let ops := eaOps ++ [.isaRaw 0x107 [vVar], .store .w64 1 0]
                      some (ops, { st with locMap := LocMap.shift st.locMap 5 })
                else none
    | .ldst128Lo12 =>
        let vt : VReg := w0.extractLsb' 0 5
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rn with
        | none => none
        | some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                let eaOps : List Op :=
                  [ .pure (.symAddr sym symAddend) [],
                    .pure (.const .w64 0xfff#64) [],
                    .pure (.bin .and .w64) [1, 0],
                    .pure (.bin .add .w64) [rnVar + 3, 0] ]
                let hdr := w0 &&& 0xffc00000#32
                if hdr == 0x3dc00000#32 then
                  let ops := eaOps ++ [.load .w128 0]
                  match checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap 5) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
                else if hdr == 0x3d800000#32 then
                  match @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) (Arm64Loc.ofVReg vt) with
                  | none => none
                  | some vVar =>
                      let ops := eaOps ++ [.store .w128 0 vVar]
                      some (ops, { st with locMap := LocMap.shift st.locMap 4 })
                else none
    | .ldst32Lo12 =>
        let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rn with
        | none => none
        | some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                let eaOps : List Op :=
                  [ .pure (.symAddr sym symAddend) [],
                    .pure (.const .w64 0xfff#64) [],
                    .pure (.bin .and .w64) [1, 0],
                    .pure (.bin .add .w64) [rnVar + 3, 0] ]
                let hdr := w0 &&& 0xffc00000#32
                if hdr == 0xb9400000#32 then
                  let ops := eaOps ++ [.load .w32 0, .pure (.zext .w32 .w64) [0]]
                  match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 6) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
                else if hdr == 0xb9000000#32 then
                  match lookupRegOps (LocMap.shift st.locMap 4) rt with
                  | none => none
                  | some (vOps, kv, vVar) =>
                      let ops := eaOps ++ vOps ++ [.pure (.trunc .w64 .w32) [vVar], .store .w32 (kv + 1) 0]
                      some (ops, { st with locMap := LocMap.shift st.locMap (4 + kv + 1) })
                else none
    | _ => none

/-- Check a standalone single-instruction relocation (`.adrpHi21`, `.addLo12`, `.ldst64Lo12`,
    `.ldst128Lo12`, or `.ldst32Lo12`) at `off` against `hints.dataRefs` and the head of `remOps`. -/
@[expose] def checkArm64AtomStandaloneReloc (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (st : Arm64StepState)
    (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] :: _ =>
      match hints.dataRefs.find? fun d =>
          (d.sym == sym) && (d.symAddend == symAddend) &&
          (d.target == r.target) && (d.addend == r.addend) with
      | none => none
      | some _ =>
          match standaloneRelocOps? atom cc off r sym symAddend st with
          | none => none
          | some (expected, st') =>
              match stripArm64OpsPrefix expected remOps with
              | none => none
              | some opsRest => some (st', opsRest)
  | _ => none

/-- Check a relocated `.call26` `BL` instruction against `hints.callees` and `ccTable`,
    allowing `v8..v15` to be either `.inReg` or `.spilled _ .w64`. -/
@[expose] def checkArm64AtomCall26D64 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState)
    (op : Op) : Option Arm64StepState :=
  match op with
  | .call sym ccId argVars =>
      match relocSiteAt atom.relocs off with
      | none => none
      | some r =>
          match hints.callees.find? fun c =>
              (c.sym == sym) && (c.ccId == ccId) &&
              (c.target == r.target) && (c.addend == r.addend) with
          | none => none
          | some desc =>
              match ccTable.lookup ccId with
              | none => none
              | some calleeCc =>
                  let w0 := word32OfBytesLE atom.bytes off
                  let callSpecOk :=
                    if hints.goFpRedZone then
                      (desc.flavor == .goInternal) &&
                      !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30)
                    else
                      (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                      !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30)
                  if (r.kind == .call26) &&
                     decide (r.offset = off) &&
                     ((w0 &&& 0xfc000000#32) == 0x94000000#32) &&
                     !calleeCc.callerReturnSlot &&
                     decide (calleeCc.stackAlign = 16) &&
                     decide (st.spOffset = -(hints.frameSize : Int)) &&
                     decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
                     callSpecOk &&
                     (desc.flavor != .goInternal || desc.preserveDRegs.isEmpty) &&
                     checkLocsVars st.locMap calleeCc.argLocs argVars &&
                     @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                       st.retState [Arm64Loc.x30] &&
                     arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap then
                    some { st with locMap := arm64AtomCallNextLocMapFor desc.flavor st.locMap calleeCc }
                  else none
  | _ => none

/-- Check trailing `Op.isaRaw 0x118 [srcVar]` ops that preserve the low 64 bits (`d8..d15`)
    of caller-live `v8..v15` registers across a `.call26` `FnSpecAt` call.
    For each `k ∈ regs` (requiring `8 ≤ k ≤ 15`), if `.v ⟨k, _⟩` was bound to `var0` in
    `preLocMap`, consumes one `.isaRaw 0x118 [var0 + shift]` op and binds `.v ⟨k, _⟩` to
    the fresh SSA variable `0` (shifting prior entries by `+1`). If `.v ⟨k, _⟩` was not
    in `preLocMap`, skips `k` without consuming an op. -/
@[expose] def checkPreserveLow64Ops (preLocMap : LocMap Arm64Loc) :
    Nat → LocMap Arm64Loc → List Nat → List Op → Option (LocMap Arm64Loc × List Op)
  | _, curLocMap, [], remOps => some (curLocMap, remOps)
  | shift, curLocMap, k :: ks, remOps =>
      if hk : 8 ≤ k ∧ k ≤ 15 then
        let loc : Arm64Loc := .v ⟨k, by omega⟩
        match arm64Lookup preLocMap loc with
        | none => checkPreserveLow64Ops preLocMap shift curLocMap ks remOps
        | some var0 =>
            match remOps with
            | .isaRaw 0x118 [srcVar] :: opsRest =>
                if srcVar == var0 + shift then
                  let curLocMap' :=
                    @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift curLocMap 1) loc 0
                  checkPreserveLow64Ops preLocMap (shift + 1) curLocMap' ks opsRest
                else none
            | _ => none
      else none

/-- Check a `.call26` relocated `BL` instruction followed by any trailing `Op.isaRaw 0x118`
    low-64-bit `d8..d15` preservation ops declared in `desc.preserveDRegs`.
    When `desc.preserveDRegs = []`, behaves identically to `checkArm64AtomCall26D64` (1 op). -/
@[expose] def checkArm64AtomCall26Ops (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState)
    (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match remOps with
  | .call sym ccId argVars :: opsRest =>
      match checkArm64AtomCall26D64 atom ccTable cc hints off st (.call sym ccId argVars) with
      | none => none
      | some stMid =>
          match relocSiteAt atom.relocs off with
          | none => none
          | some r =>
              match hints.callees.find? fun c =>
                  (c.sym == sym) && (c.ccId == ccId) &&
                  (c.target == r.target) && (c.addend == r.addend) with
              | none => none
              | some desc =>
                  match ccTable.lookup ccId with
                  | none => none
                  | some calleeCc =>
                      match checkPreserveLow64Ops st.locMap calleeCc.retLocs.length stMid.locMap
                          desc.preserveDRegs opsRest with
                      | none => none
                      | some (locMap', opsAfter) =>
                          some ({ stMid with locMap := locMap' }, opsAfter)
  | _ => none

/-- Check a callee-saved 64-bit SIMD pair spill `STP Dt1, Dt2, [SP, #imm]` for `d8..d15`
    (consuming 0 IR ops and two free 8-byte stack spill slots). -/
@[expose] def checkArm64AtomStpD64Spill (insn : Instr) (st : Arm64StepState)
    (freeSlots : List Int) : Option (Arm64StepState × List Int) :=
  match insn with
  | .stpSimd .D64 rt1 rt2 addr =>
      let imm? : Option (BitVec 64) :=
        match addr with
        | .Offset .sp imm | .UnscaledOffset .sp imm => some imm
        | _ => none
      match imm? with
      | none => none
      | some imm =>
          if (rt1 != rt2) &&
             decide (8 ≤ rt1.toNat ∧ rt1.toNat ≤ 15) &&
             decide (8 ≤ rt2.toNat ∧ rt2.toNat ≤ 15) &&
             decide (st.spOffset % 16 = 0) then
            let eaOff := st.spOffset + imm.toInt
            let l1 := Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩
            let l2 := Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩
            if (@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 == some .inReg) then
              let sm1 := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 (.spilled eaOff .w64)
              if (@PreservedMap.lookup Arm64Loc arm64LocDecEq sm1 l2 == some .inReg) then
                let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq sm1 l2 (.spilled (eaOff + 8) .w64)
                match removeSlot? eaOff freeSlots with
                | some fs1 =>
                    match removeSlot? (eaOff + 8) fs1 with
                    | some fs2 => some ({ st with savedMap := sm2 }, fs2)
                    | none => none
                | none => none
              else none
            else none
          else none
  | _ => none

/-- Check a callee-saved 64-bit SIMD pair reload `LDP Dt1, Dt2, [SP, #imm]` for `d8..d15`
    (consuming 0 IR ops, restoring both spill slots to `freeSlots`, and killing `v_rt1`/`v_rt2`
    in `locMap`). -/
@[expose] def checkArm64AtomLdpD64Reload (insn : Instr) (st : Arm64StepState)
    (freeSlots : List Int) : Option (Arm64StepState × List Int) :=
  match insn with
  | .ldpSimd .D64 rt1 rt2 addr =>
      let imm? : Option (BitVec 64) :=
        match addr with
        | .Offset .sp imm | .UnscaledOffset .sp imm => some imm
        | _ => none
      match imm? with
      | none => none
      | some imm =>
          if (rt1 != rt2) &&
             decide (8 ≤ rt1.toNat ∧ rt1.toNat ≤ 15) &&
             decide (8 ≤ rt2.toNat ∧ rt2.toNat ≤ 15) &&
             decide (st.spOffset % 16 = 0) then
            let eaOff := st.spOffset + imm.toInt
            let l1 := Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩
            let l2 := Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩
            if (st.savedMap.all fun (l, sl) =>
                  !(arm64LocEq l l1 || arm64LocEq l l2) ||
                  match sl with | .spilled _ .w64 => true | _ => false) &&
               (@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 == some (.spilled eaOff .w64)) then
              let sm1 := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 .inReg
              if (@PreservedMap.lookup Arm64Loc arm64LocDecEq sm1 l2 == some (.spilled (eaOff + 8) .w64)) then
                let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq sm1 l2 .inReg
                let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l1
                let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
                some ({ st with locMap := lm2, savedMap := sm2 }, eaOff :: (eaOff + 8) :: freeSlots)
              else none
            else none
          else none
  | _ => none

/-- Check a relocated 2-instruction `ADRP + ADD` pair at `off` and `off + 4` against
    `hints.dataRefs` or `hints.syms` using `checkArm64AdrpAddPairReloc`. Handles both unrelaxed
    `ADRP + ADD` (including distinct-destination pairs) and linker-relaxed `NOP + ADR`. -/
@[expose] def checkArm64AtomAdrpAdd (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r1 : RelocSite) (st : Arm64StepState)
    (op : Op) : Option Arm64StepState :=
  if !(decide (off % 4 = 0 ∧ off + 8 ≤ atom.bytes.length)) then none
  else
    match relocSiteAt atom.relocs (off + 4) with
    | none => none
    | some r2 =>
        let w0 := word32OfBytesLE atom.bytes off
        let w1 := word32OfBytesLE atom.bytes (off + 4)
        if (r1.kind == .adrpHi21) &&
           (r2.kind == .addLo12) &&
           (r1.target == r2.target) &&
           (r1.addend == r2.addend) &&
           isAdrpWord w0 &&
           isAddImm64Word w1 then
          let insn1 : Instr := .adr true (Reg.fromZRBits (w0.extractLsb' 0 5)) 0#64
          let insn2 : Instr := .addSubImm .W64 .ADD
            (Reg.fromSPBits (w1.extractLsb' 0 5))
            (Reg.fromSPBits (w1.extractLsb' 5 5)) 0#12 false
          match checkArm64AdrpAddPairReloc cc insn1 insn2 st [op] with
          | some (sym, opAddend, st') =>
              if (hints.dataRefs.any fun d =>
                    (d.sym == sym) && (d.symAddend == opAddend) &&
                    (d.target == r1.target) && (d.addend == r1.addend)) ||
                 (hints.syms.any fun d =>
                    (d.sym == sym) && (d.target == r1.target) &&
                    (d.addend + opAddend == r1.addend)) then
                some st'
              else none
          | none => none
        else none

/-- True iff `chunks` contains no `.localAlloca` slots (so `allocaRes fn.allocas ab = emp`). -/
@[expose] def frameChunksNoLocalAllocas (chunks : List FrameChunk) : Bool :=
  chunks.all fun c =>
    match c with
    | .localAlloca _ _ => false
    | .saved | .pad _ => true

/-- Total bytes of the trailing non-alloca (`.saved` / `.pad`) suffix of `chunks` immediately
    below `entrySp` (above the last `.localAlloca`). -/
@[expose] def frameChunksTopNonAllocaBytes : List FrameChunk → Nat
  | [] => 0
  | c :: cs =>
      if frameChunksNoLocalAllocas (c :: cs) then frameChunksBytes (c :: cs)
      else frameChunksTopNonAllocaBytes cs

/-- Whether `atom` contains any `.jump26` tail-call relocation targeting callee descriptor `d`. -/
@[expose] def arm64CalleeHasJump26 (atom : CodeAtom) (d : Arm64AtomCalleeDesc) : Bool :=
  atom.relocs.any fun r => (r.kind == .jump26) && (r.target == d.target) && (r.addend == d.addend)

/-- Discharge the `hTailTop` third branch whenever no callee descriptor in `callees` is targeted by
    any `.jump26` relocation in `atom`. -/
theorem arm64TailTop_of_all_not_jump26 {atom : CodeAtom} {callees : List Arm64AtomCalleeDesc}
    {P : Arm64AtomCalleeDesc → Prop}
    (hAll : callees.all (fun d => !arm64CalleeHasJump26 atom d) = true) :
    ∀ d ∈ callees, arm64CalleeHasJump26 atom d = true → P d := by
  intro d hd hJmp
  have h := List.all_eq_true.mp hAll d hd
  simp [hJmp] at h

/-- Check leading demonic untracked reads (`Op.undef ty`) at block entry, binding each
    `l ∈ undefLocs` to `0` in `st.locMap`. -/
@[expose] def checkArm64AtomUndefLocs (cc : CallConv Arm64Loc) :
    List Arm64Loc → Arm64StepState → List Op → Option (Arm64StepState × List Op)
  | [], st, ops => some (st, ops)
  | l :: ls, st, .undef ty :: rest =>
      if arm64TyEq ty (Arm64Loc.ty l) && canClobberLoc cc st l then
        let st' := { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) l 0 }
        checkArm64AtomUndefLocs cc ls st' rest
      else none
  | _ :: _, _, _ => none

/-- Match an expected prefix of `Op`s against `remOps` via `arm64OpEq`. -/
@[expose] def matchArm64OpPrefix : List Op → List Op → Option (List Op)
  | [], ops => some ops
  | e :: es, o :: os => if arm64OpEq e o then matchArm64OpPrefix es os else none
  | _ :: _, [] => none

/-- Match `expected` as an exact prefix of `ops`, returning the remaining suffix. -/
@[expose] def atomMatchOpsPrefix : List Op → List Op → Option (List Op)
  | [], rest => some rest
  | e :: es, o :: os => if arm64OpEq o e then atomMatchOpsPrefix es os else none
  | _ :: _, [] => none

/-- Check a fused 2-instruction `.adrGotPage` + `.ld64GotLo12Nc` GOT pair at `off` against
    `hints.gotPairs`, lowering to `[.pure (.symAddr sym symAddend) [], .load .w64 0]`. Handles all
    three linker outcomes (`ADRP+LDR`, GOT-relaxed `ADRP+ADD`, and GOT-relaxed `NOP+ADR`) via
    `relaxableGotPairAt` + `GotSlotFrozen`. -/
@[expose] def checkArm64AtomGotPair (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] :: .load .w64 0 :: opsRest =>
      match relaxableGotPairAt atom off with
      | none => none
      | some (rdBits, r1) =>
          match hints.gotPairs.find? fun g =>
              (g.sym == sym) && (g.symAddend == symAddend) &&
              (g.target == r1.target) && (g.addend == r1.addend) with
          | none => none
          | some _ =>
              let rd := Reg.fromZRBits (rdBits.setWidth 5)
              match arm64GprLoc? rd with
              | none => none
              | some loc =>
                  if canClobberLoc cc st loc then
                    some ({ st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 2) loc 0 },
                          opsRest)
                  else none
  | _ => none

/-- Detect a static-ELF 4-instruction TLSDESC relocation sequence starting at `off`:
    `off+0` (`.tlsdescAdrPage21`), `off+4` (`.tlsdescLd64Lo12`), `off+8` (`.tlsdescAddLo12`),
    and `off+12` (`.tlsdescCall`), where the first two share `(target, addend)`. -/
@[expose] def tlsDescSeqAt (atom : CodeAtom) (off : Nat) : Option RelocSite :=
  match relocSiteAt atom.relocs off,
        relocSiteAt atom.relocs (off + 4),
        relocSiteAt atom.relocs (off + 8),
        relocSiteAt atom.relocs (off + 12) with
  | some r0, some r1, some r2, some r3 =>
      if (r0.kind == .tlsdescAdrPage21) &&
         (r1.kind == .tlsdescLd64Lo12) &&
         (r2.kind == .tlsdescAddLo12) &&
         (r3.kind == .tlsdescCall) &&
         (r1.target == r0.target) && (r1.addend == r0.addend) then
        some r0
      else none
  | _, _, _, _ => none

/-- Check a static-ELF 4-instruction TLSDESC sequence at `off` against `hints.tlsDescRefs`,
    lowering to `[.pure (.symAddr sym symAddend) []]` writing `x0`. -/
@[expose] def checkArm64AtomTlsDesc (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (op : Op) :
    Option Arm64StepState :=
  match op with
  | .pure (.symAddr sym symAddend) [] =>
      match tlsDescSeqAt atom off with
      | none => none
      | some r0 =>
          match hints.tlsDescRefs.find? fun d =>
              (d.sym == sym) && (d.symAddend == symAddend) &&
              (d.target == r0.target) && (d.addend == r0.addend) with
          | none => none
          | some _ =>
              if canClobberLoc cc st Arm64Loc.x0 then
                some { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0 }
              else none
  | _ => none

/-- True iff `(sym, symAddend)` matches `(target, addend)` in either `hints.dataRefs` or
    `hints.syms`. -/
@[expose] def matchAtomDataOrSymRef (hints : Arm64AtomHints)
    (sym : SymId) (symAddend : Int) (target : TargetRef) (addend : Int) : Bool :=
  (hints.dataRefs.any fun d =>
    (d.sym == sym) && (d.symAddend == symAddend) &&
    (d.target == target) && (d.addend == addend)) ||
  (hints.syms.any fun d =>
    (d.sym == sym) && (d.target == target) &&
    (d.addend + symAddend == addend))

/-- Flat 1-op matcher for `.pure (.symAddr sym symAddend) []`. -/
@[expose] def matchSymAddrOp? : Op → Option (SymId × Int)
  | .pure (.symAddr sym symAddend) [] => some (sym, symAddend)
  | _ => none

/-- Flat 1-op matcher for `.pure (.const .w64 c) []` equal to `v`. -/
@[expose] def matchConstW64Op (v : BitVec 64) : Op → Bool
  | .pure (.const .w64 c) [] => c == v
  | _ => false

/-- Flat 1-op matcher for `.pure (.bin .and .w64) [1, 0]`. -/
@[expose] def matchBinAndW64_1_0 : Op → Bool
  | .pure (.bin .and .w64) [1, 0] => true
  | _ => false

/-- Flat 1-op matcher for `.pure (.bin .add .w64) [lhsV, 0]`. -/
@[expose] def matchBinAddW64_0? : Op → Option Nat
  | .pure (.bin .add .w64) [lhsV, 0] => some lhsV
  | _ => none

/-- Flat 1-op matcher for `.pure (.cmp .eq .w64) [lhsV, 0]`. -/
@[expose] def matchCmpEqW64_0? : Op → Option Nat
  | .pure (.cmp .eq .w64) [lhsV, 0] => some lhsV
  | _ => none

/-- Flat 1-op matcher for `.assert 0`. -/
@[expose] def matchAssert0 : Op → Bool
  | .assert 0 => true
  | _ => false

/-- Flat 1-op matcher for `.load mw 0`. -/
@[expose] def matchLoad0? : Op → Option MemW
  | .load mw 0 => some mw
  | _ => none

/-- Flat matcher for standalone `ADRP` ops: `[symAddr, const ~0xfff, and 1 0] ++ opsRest`. -/
@[expose] def matchSingleAdrpOps? : List Op → Option (SymId × Int × List Op)
  | o0 :: o1 :: o2 :: opsRest =>
      match matchSymAddrOp? o0 with
      | some (sym, symAddend) =>
          if matchConstW64Op 0xfffffffffffff000#64 o1 && matchBinAndW64_1_0 o2 then
            some (sym, symAddend, opsRest)
          else none
      | none => none
  | _ => none

/-- Flat matcher for standalone `:lo12:` address ops: `[symAddr, const 0xfff, and 1 0, add lhsV 0] ++ opsRest`. -/
@[expose] def matchLo12AddOps? : List Op → Option (SymId × Int × Nat × List Op)
  | o0 :: o1 :: o2 :: o3 :: opsRest =>
      match matchSymAddrOp? o0 with
      | some (sym, symAddend) =>
          if matchConstW64Op 0xfff#64 o1 && matchBinAndW64_1_0 o2 then
            match matchBinAddW64_0? o3 with
            | some lhsV => some (sym, symAddend, lhsV, opsRest)
            | none => none
          else none
      | none => none
  | _ => none

/-- Flat matcher for standalone `:lo12:` load ops: `matchLo12AddOps?` followed by `.load mw 0`. -/
@[expose] def matchLo12LoadOps? : List Op → Option (SymId × Int × Nat × MemW × List Op)
  | ops =>
      match matchLo12AddOps? ops with
      | some (sym, symAddend, lhsV, o4 :: tailOps) =>
          match matchLoad0? o4 with
          | some mw => some (sym, symAddend, lhsV, mw, tailOps)
          | none => none
      | _ => none

/-- Flat matcher for GOT `LDR` ops: `[symAddr page 0, cmp eq lhsV 0, assert 0, symAddr target 0] ++ opsRest`. -/
@[expose] def matchGotLdrOps? : List Op → Option (SymId × Nat × SymId × List Op)
  | o0 :: o1 :: o2 :: o3 :: opsRest =>
      match matchSymAddrOp? o0 with
      | some (pageSym, 0) =>
          match matchCmpEqW64_0? o1 with
          | some lhsV =>
              if matchAssert0 o2 then
                match matchSymAddrOp? o3 with
                | some (targetSym, 0) => some (pageSym, lhsV, targetSym, opsRest)
                | _ => none
              else none
          | none => none
      | _ => none
  | _ => none

private theorem matchSymAddrOp?_eq_some {op : Op} {sym : SymId} {off : Int} :
    matchSymAddrOp? op = some (sym, off) → op = .pure (.symAddr sym off) [] := by
  cases op with
  | pure p a => cases p <;> cases a <;> simp [matchSymAddrOp?]
  | _ => simp [matchSymAddrOp?]

private theorem matchConstW64Op_eq_true {v : BitVec 64} {op : Op} :
    matchConstW64Op v op = true → op = .pure (.const .w64 v) [] := by
  cases op with
  | pure p a =>
      cases p <;> cases a <;> simp [matchConstW64Op]
      rename_i w c; cases w <;> simp
  | _ => simp [matchConstW64Op]

private theorem matchBinAndW64_1_0_eq_true {op : Op} :
    matchBinAndW64_1_0 op = true → op = .pure (.bin .and .w64) [1, 0] := by
  cases op with
  | pure p a =>
      cases p <;> simp [matchBinAndW64_1_0]
      rename_i b w; cases b <;> cases w <;> simp
      rcases a with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try simp
      rcases x with _ | _ | _ <;> rcases y with _ | _ <;> simp
  | _ => simp [matchBinAndW64_1_0]

private theorem matchBinAddW64_0?_eq_some {op : Op} {lhsV : Nat} :
    matchBinAddW64_0? op = some lhsV → op = .pure (.bin .add .w64) [lhsV, 0] := by
  cases op with
  | pure p a =>
      cases p <;> simp [matchBinAddW64_0?]
      rename_i b w; cases b <;> cases w <;> simp
      rcases a with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try simp
      cases y <;> simp
  | _ => simp [matchBinAddW64_0?]

private theorem matchCmpEqW64_0?_eq_some {op : Op} {lhsV : Nat} :
    matchCmpEqW64_0? op = some lhsV → op = .pure (.cmp .eq .w64) [lhsV, 0] := by
  cases op with
  | pure p a =>
      cases p <;> simp [matchCmpEqW64_0?]
      rename_i c w; cases c <;> cases w <;> simp
      rcases a with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try simp
      cases y <;> simp
  | _ => simp [matchCmpEqW64_0?]

private theorem matchAssert0_eq_true {op : Op} :
    matchAssert0 op = true → op = .assert 0 := by
  cases op with
  | assert a => cases a <;> simp [matchAssert0]
  | _ => simp [matchAssert0]

private theorem matchLoad0?_eq_some {op : Op} {mw : MemW} :
    matchLoad0? op = some mw → op = .load mw 0 := by
  cases op with
  | load m a => cases a <;> simp [matchLoad0?]
  | _ => simp [matchLoad0?]

theorem matchSingleAdrpOps?_eq_some {ops opsRest : List Op} {sym : SymId} {symAddend : Int} :
    matchSingleAdrpOps? ops = some (sym, symAddend, opsRest) ↔
      ops = .pure (.symAddr sym symAddend) [] ::
            .pure (.const .w64 0xfffffffffffff000#64) [] ::
            .pure (.bin .and .w64) [1, 0] :: opsRest := by
  constructor
  · intro h
    match ops with
    | o0 :: o1 :: o2 :: rest =>
        simp only [matchSingleAdrpOps?] at h
        cases h0 : matchSymAddrOp? o0 with
        | none => simp [h0] at h
        | some p0 =>
            rcases p0 with ⟨s0, a0⟩; simp only [h0] at h
            split at h
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              rw [matchSymAddrOp?_eq_some h0, matchConstW64Op_eq_true hc.1, matchBinAndW64_1_0_eq_true hc.2]
            · cases h
    | [] | [_] | [_, _] => simp [matchSingleAdrpOps?] at h
  · rintro rfl; rfl

theorem matchLo12AddOps?_eq_some {ops opsRest : List Op} {sym : SymId} {symAddend : Int} {lhsV : Nat} :
    matchLo12AddOps? ops = some (sym, symAddend, lhsV, opsRest) ↔
      ops = .pure (.symAddr sym symAddend) [] ::
            .pure (.const .w64 0xfff#64) [] ::
            .pure (.bin .and .w64) [1, 0] ::
            .pure (.bin .add .w64) [lhsV, 0] :: opsRest := by
  constructor
  · intro h
    match ops with
    | o0 :: o1 :: o2 :: o3 :: rest =>
        simp only [matchLo12AddOps?] at h
        cases h0 : matchSymAddrOp? o0 with
        | none => simp [h0] at h
        | some p0 =>
            rcases p0 with ⟨s0, a0⟩; simp only [h0] at h
            split at h
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              cases h3 : matchBinAddW64_0? o3 with
              | none => simp [h3] at h
              | some lv =>
                  simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  rw [matchSymAddrOp?_eq_some h0, matchConstW64Op_eq_true hc.1,
                    matchBinAndW64_1_0_eq_true hc.2, matchBinAddW64_0?_eq_some h3]
            · cases h
    | [] | [_] | [_, _] | [_, _, _] => simp [matchLo12AddOps?] at h
  · rintro rfl; rfl

theorem matchLo12LoadOps?_eq_some {ops tailOps : List Op} {sym : SymId} {symAddend : Int}
    {lhsV : Nat} {mw : MemW} :
    matchLo12LoadOps? ops = some (sym, symAddend, lhsV, mw, tailOps) ↔
      ops = .pure (.symAddr sym symAddend) [] ::
            .pure (.const .w64 0xfff#64) [] ::
            .pure (.bin .and .w64) [1, 0] ::
            .pure (.bin .add .w64) [lhsV, 0] ::
            .load mw 0 :: tailOps := by
  constructor
  · intro h
    simp only [matchLo12LoadOps?] at h
    cases hA : matchLo12AddOps? ops with
    | none => simp [hA] at h
    | some r =>
        rcases r with ⟨s, a, lv, rest⟩
        simp only [hA] at h
        cases rest with
        | nil => cases h
        | cons o4 tail =>
            cases h4 : matchLoad0? o4 with
            | none => simp [h4] at h
            | some mw' =>
                simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                rw [matchLo12AddOps?_eq_some.mp hA, matchLoad0?_eq_some h4]
  · rintro rfl; rfl

theorem matchGotLdrOps?_eq_some {ops opsRest : List Op} {pageSym targetSym : SymId} {lhsV : Nat} :
    matchGotLdrOps? ops = some (pageSym, lhsV, targetSym, opsRest) ↔
      ops = .pure (.symAddr pageSym 0) [] ::
            .pure (.cmp .eq .w64) [lhsV, 0] ::
            .assert 0 ::
            .pure (.symAddr targetSym 0) [] :: opsRest := by
  constructor
  · intro h
    match ops with
    | o0 :: o1 :: o2 :: o3 :: rest =>
        simp only [matchGotLdrOps?] at h
        cases h0 : matchSymAddrOp? o0 with
        | none => simp [h0] at h
        | some p0 =>
            rcases p0 with ⟨s0, a0⟩; simp only [h0] at h
            by_cases ha0 : a0 = 0
            · subst ha0
              cases h1 : matchCmpEqW64_0? o1 with
              | none => simp [h1] at h
              | some lv =>
                  simp only [h1] at h
                  cases h2 : matchAssert0 o2 with
                  | false => simp [h2] at h
                  | true =>
                      simp only [h2, ↓reduceIte] at h
                      cases h3 : matchSymAddrOp? o3 with
                      | none => simp [h3] at h
                      | some p3 =>
                          rcases p3 with ⟨s3, a3⟩; simp only [h3] at h
                          by_cases ha3 : a3 = 0
                          · subst ha3
                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl, rfl, rfl⟩
                            rw [matchSymAddrOp?_eq_some h0, matchCmpEqW64_0?_eq_some h1,
                              matchAssert0_eq_true h2, matchSymAddrOp?_eq_some h3]
                          · split at h
                            · rename_i heq; cases heq; exact absurd rfl ha3
                            · cases h
            · split at h
              · rename_i heq; cases heq; exact absurd rfl ha0
              · cases h
    | [] | [_] | [_, _] | [_, _, _] => simp [matchGotLdrOps?] at h
  · rintro rfl; rfl

/-- Check a standalone `.adrpHi21` (against `hints.dataRefs` or `hints.syms`) or `.adrGotPage`
    (against `hints.gotPairs`) instruction at `off`, computing `symAddr &&& 0xfffffffffffff000#64`
    (3 ops) and writing the destination GPR. -/
@[expose] def checkArm64AtomSingleAdrp (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if isStandaloneRelocOffset atom off &&
         ((w0 &&& 0x9f000000#32) == 0x90000000#32) then
        match matchSingleAdrpOps? remOps with
        | some (sym, symAddend, opsRest) =>
            let matched : Bool :=
              if r.kind == .adrpHi21 then
                matchAtomDataOrSymRef hints sym symAddend r.target r.addend
              else if r.kind == .adrGotPage then
                hints.gotPairs.any fun g =>
                  (g.sym == sym) && (g.symAddend == symAddend) &&
                  (g.target == r.target) && (g.addend == r.addend)
              else false
            if matched then
              let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
              match arm64GprLoc? rd with
              | none => none
              | some loc =>
                  if canClobberLoc cc st loc then
                    some ({ st with
                      locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) loc 0 },
                      opsRest)
                  else none
            else none
        | none => none
      else none

/-- Check a standalone `.addLo12` instruction at `off` against `hints.dataRefs` or `hints.syms`,
    computing `rn + (symAddr &&& 0xfff#64)` (4 ops) and writing the destination GPR. -/
@[expose] def checkArm64AtomSingleAddLo12 (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if (r.kind == .addLo12) &&
         isStandaloneRelocOffset atom off &&
         ((w0 &&& 0xffc00000#32) == 0x91000000#32) then
        let rd := Reg.fromSPBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rd, arm64GprLoc? rn with
        | some rdLoc, some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                match matchLo12AddOps? remOps with
                | some (sym, symAddend, lhsV, opsRest) =>
                    if (lhsV == rnVar + 3) && canClobberLoc cc st rdLoc &&
                       matchAtomDataOrSymRef hints sym symAddend r.target r.addend then
                      some ({ st with
                        locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) rdLoc 0 },
                        opsRest)
                    else none
                | none => none
        | _, _ => none
      else none

/-- Check a standalone `.ldst{8,16,32,64}Lo12` GPR load or store instruction at `off` against
    `hints.dataRefs` or `hints.syms`, computing `ea := rn + (symAddr &&& 0xfff#64)` followed by
    the memory op. -/
@[expose] def checkArm64AtomLdstLo12 (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      match lo12RelocScale? r.kind with
      | none => none
      | some scale =>
          if !(decide (scale ≤ 3)) || !isStandaloneRelocOffset atom off then none
          else
            let w0 := word32OfBytesLE atom.bytes off
            match decodeLo12MemWord? scale w0 0#64 with
            | some (.ldr rw sz signed rt (.Offset rn _)) =>
                match arm64GprLoc? rn with
                | none => none
                | some rnLoc =>
                    match arm64Lookup st.locMap rnLoc with
                    | none => none
                    | some rnVar =>
                        match matchLo12LoadOps? remOps with
                        | some (sym, symAddend, lhsV, mw, tailOps) =>
                            if (lhsV == rnVar + 3) && arm64MemWEq mw (arm64MemWidthToMemW sz) &&
                               matchAtomDataOrSymRef hints sym symAddend r.target r.addend then
                              let extOps := loadExtOps rw sz signed
                              match matchArm64OpPrefix extOps tailOps with
                              | none => none
                              | some opsRest =>
                                  let totalShift := 5 + extOps.length
                                  match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
                                  | none => none
                                  | some lm' => some ({ st with locMap := lm' }, opsRest)
                            else none
                        | none => none
            | some (.str sz rt (.Offset rn _)) =>
                match arm64GprLoc? rn with
                | none => none
                | some rnLoc =>
                    match arm64Lookup st.locMap rnLoc with
                    | none => none
                    | some rnVar =>
                        match matchLo12AddOps? remOps with
                        | some (sym, symAddend, lhsV, tailOps) =>
                            if (lhsV == rnVar + 3) &&
                               matchAtomDataOrSymRef hints sym symAddend r.target r.addend then
                              let mw := arm64MemWidthToMemW sz
                              let iw := arm64MemWidthToW sz
                              match rt with
                              | .xzr =>
                                  match matchArm64OpPrefix [.pure (.const iw 0) [], .store mw 1 0] tailOps with
                                  | none => none
                                  | some opsRest =>
                                      some ({ st with locMap := LocMap.shift st.locMap 5 }, opsRest)
                              | .gpr _ =>
                                  match arm64GprLoc? rt with
                                  | none => none
                                  | some rtLoc =>
                                      match arm64Lookup st.locMap rtLoc with
                                      | none => none
                                      | some rtVar =>
                                          match sz with
                                          | .X64 =>
                                              match matchArm64OpPrefix [.store .w64 0 (rtVar + 4)] tailOps with
                                              | none => none
                                              | some opsRest =>
                                                  some ({ st with locMap := LocMap.shift st.locMap 4 }, opsRest)
                                          | .B8 | .H16 | .W32 =>
                                              match matchArm64OpPrefix [.pure (.trunc .w64 iw) [rtVar + 4], .store mw 1 0] tailOps with
                                              | none => none
                                              | some opsRest =>
                                                  some ({ st with locMap := LocMap.shift st.locMap 5 }, opsRest)
                              | .sp => none
                            else none
                        | none => none
            | _ => none

/-- Decode template for standalone `.ldst{8,16,32,64,128}Lo12` and `.ld64GotLo12Nc` GPR/SIMD
    unsigned-offset load/store instructions with symbolic immediate `imm`. -/
@[expose] def ldstLo12DecodeTemplate (kind : Arm64.Obj.RelocKind) (w0 : BitVec 32)
    (imm : BitVec 64) : Option Instr :=
  let hdr := w0 &&& 0xffc00000#32
  let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
  let vt : VReg := w0.extractLsb' 0 5
  let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
  let addr := AddrMode.Offset rn imm
  match kind with
  | .ldst8Lo12 =>
      if hdr == 0x39400000#32 then some (.ldr .W32 .B8 false rt addr)
      else if hdr == 0x39000000#32 then some (.str .B8 rt addr)
      else if hdr == 0x39800000#32 then some (.ldr .W64 .B8 true rt addr)
      else if hdr == 0x39c00000#32 then some (.ldr .W32 .B8 true rt addr)
      else if hdr == 0x3d400000#32 then some (.ldrSimd .B8 vt addr)
      else if hdr == 0x3d000000#32 then some (.strSimd .B8 vt addr)
      else none
  | .ldst16Lo12 =>
      if hdr == 0x79400000#32 then some (.ldr .W32 .H16 false rt addr)
      else if hdr == 0x79000000#32 then some (.str .H16 rt addr)
      else if hdr == 0x79800000#32 then some (.ldr .W64 .H16 true rt addr)
      else if hdr == 0x79c00000#32 then some (.ldr .W32 .H16 true rt addr)
      else if hdr == 0x7d400000#32 then some (.ldrSimd .H16 vt addr)
      else if hdr == 0x7d000000#32 then some (.strSimd .H16 vt addr)
      else none
  | .ldst32Lo12 =>
      if hdr == 0xb9400000#32 then some (.ldr .W32 .W32 false rt addr)
      else if hdr == 0xb9000000#32 then some (.str .W32 rt addr)
      else if hdr == 0xb9800000#32 then some (.ldr .W64 .W32 true rt addr)
      else if hdr == 0xbd400000#32 then some (.ldrSimd .S32 vt addr)
      else if hdr == 0xbd000000#32 then some (.strSimd .S32 vt addr)
      else none
  | .ldst64Lo12 =>
      if hdr == 0xf9400000#32 then some (.ldr .W64 .X64 false rt addr)
      else if hdr == 0xf9000000#32 then some (.str .X64 rt addr)
      else if hdr == 0xfd400000#32 then some (.ldrSimd .D64 vt addr)
      else if hdr == 0xfd000000#32 then some (.strSimd .D64 vt addr)
      else none
  | .ldst128Lo12 =>
      if hdr == 0x3dc00000#32 then some (.ldrSimd .Q128 vt addr)
      else if hdr == 0x3d800000#32 then some (.strSimd .Q128 vt addr)
      else none
  | .ld64GotLo12Nc =>
      if hdr == 0xf9400000#32 then some (.ldr .W64 .X64 false rt addr)
      else none
  | _ => none

/-- True iff `k` is a standalone lo12 load/store relocation (`.ldst{8,16,32,64,128}Lo12` or
    `.ld64GotLo12Nc`). -/
@[expose] def isLdstLo12RelocKind : Arm64.Obj.RelocKind → Bool
  | .ldst8Lo12 | .ldst16Lo12 | .ldst32Lo12 | .ldst64Lo12 | .ldst128Lo12 | .ld64GotLo12Nc => true
  | _ => false

/-- Expected tail ops and next state for a standalone `.ldst*Lo12` / `.ld64GotLo12Nc` instruction
    after computing `ea := rn + ((symAddr sym symAddend) &&& 0xfff#64)` (4 pushed values, `ea = 0`). -/
@[expose] def ldstLo12TailCheck (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (tmpl : Instr) : Option (List Op × Arm64StepState) :=
  match tmpl with
  | .ldr w sz signed rt _ =>
      let extOps := loadExtOps w sz signed
      let ops := [.load (arm64MemWidthToMemW sz) 0] ++ extOps
      let totalShift := 4 + 1 + extOps.length
      (checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0).map fun lm' =>
        (ops, { st with locMap := lm' })
  | .str sz rt _ =>
      match lookupRegOps (LocMap.shift st.locMap 4) rt with
      | none => none
      | some (vOps, kv, vVar) =>
          let ti := strTruncInfo sz 0 vVar kv
          let ops := vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
          let totalShift := 4 + kv + ti.2.1
          some (ops, { st with locMap := LocMap.shift st.locMap totalShift })
  | .ldrSimd sz vt _ =>
      let mw := simdMemW sz
      match v128FromRawId? sz with
      | none =>
          (checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap 5) 0).map fun lm' =>
            ([.load mw 0], { st with locMap := lm' })
      | some rid =>
          (checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap 6) 0).map fun lm' =>
            ([.load mw 0, .isaRaw rid [0]], { st with locMap := lm' })
  | .strSimd sz vt _ =>
      let mw := simdMemW sz
      let lm0 := LocMap.shift st.locMap 4
      match @LocMap.lookup Arm64Loc arm64LocDecEq lm0 (Arm64Loc.ofVReg vt) with
      | none => none
      | some vVar =>
          match v128ToRawId? sz with
          | none => some ([.store mw 0 vVar], { st with locMap := lm0 })
          | some rid =>
              some ([.isaRaw rid [vVar], .store mw 1 0],
                    { st with locMap := LocMap.shift st.locMap 5 })
  | _ => none

/-- Check a standalone `.ldst{8,16,32,64,128}Lo12` (against `hints.dataRefs` or `hints.syms`) or
    `.ld64GotLo12Nc` (against `hints.gotPairs`) load/store instruction at `off`. -/
@[expose] def checkArm64AtomLdstLo12Ext (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] :: rest =>
      match relocSiteAt atom.relocs off with
      | none => none
      | some r =>
          let w0 := word32OfBytesLE atom.bytes off
          if isLdstLo12RelocKind r.kind && isStandaloneRelocOffset atom off then
            let matched : Bool :=
              if r.kind == .ld64GotLo12Nc then
                hints.gotPairs.any fun g =>
                  (g.sym == sym) && (g.symAddend == symAddend) &&
                  (g.target == r.target) && (g.addend == r.addend)
              else
                matchAtomDataOrSymRef hints sym symAddend r.target r.addend
            if matched then
              match ldstLo12DecodeTemplate r.kind w0 0#64 with
              | none => none
              | some tmpl =>
                  let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
                  match arm64GprLoc? rn with
                  | none => none
                  | some rnLoc =>
                      match arm64Lookup st.locMap rnLoc with
                      | none => none
                      | some rnVar =>
                          match ldstLo12TailCheck cc st tmpl with
                          | none => none
                          | some (tailOps, st') =>
                              let expected : List Op :=
                                [ .pure (.const .w64 0xfff#64) [],
                                  .pure (.bin .and .w64) [1, 0],
                                  .pure (.bin .add .w64) [rnVar + 3, 0] ] ++ tailOps
                              (atomMatchOpsPrefix expected rest).map fun opsRest => (st', opsRest)
            else none
          else none
  | _ => none

/-- Check a standalone `.adrGotPage` instruction at `off` against `hints.gotRefs`, loading
    `pageSym` (`pageOf (pl.gotSlot target)`) into the destination GPR. -/
@[expose] def checkArm64AtomAdrpGot (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if (r.kind == .adrGotPage) &&
         isStandaloneRelocOffset atom off &&
         ((w0 &&& 0x9f000000#32) == 0x90000000#32) then
        match remOps with
        | .pure (.symAddr pageSym 0) [] :: opsRest =>
            match hints.gotRefs.find? fun d =>
                (d.pageSym == pageSym) && (d.target == r.target) with
            | none => none
            | some _ =>
                let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
                match arm64GprLoc? rd with
                | none => none
                | some loc =>
                    if canClobberLoc cc st loc then
                      some ({ st with
                        locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc 0 },
                        opsRest)
                    else none
        | _ => none
      else none

/-- Check a standalone `.ld64GotLo12Nc` instruction at `off` against `hints.gotRefs`, asserting
    that `rn` holds `pageSym` and loading `targetSym` (`pl.targetBase target`) into `rt`. -/
@[expose] def checkArm64AtomGotLdr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if (r.kind == .ld64GotLo12Nc) &&
         isStandaloneRelocOffset atom off &&
         ((w0 &&& 0xffc00000#32) == 0xf9400000#32) then
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
        match arm64GprLoc? rn, arm64GprLoc? rt with
        | some rnLoc, some rtLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                match matchGotLdrOps? remOps with
                | some (pageSym, lhsV, targetSym, opsRest) =>
                    if (lhsV == rnVar + 1) && canClobberLoc cc st rtLoc then
                      match hints.gotRefs.find? fun d =>
                          (d.pageSym == pageSym) && (d.targetSym == targetSym) &&
                          (d.target == r.target) with
                      | none => none
                      | some _ =>
                          some ({ st with
                            locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) rtLoc 0 },
                            opsRest)
                    else none
                | none => none
        | _, _ => none
      else none

/-- Bind any syscall argument registers (`x0..x5`) absent from `lm` by consuming leading
    `Op.undef .w64` ops, returning `(boundLocMap, numBound, restOps)`. -/
@[expose] def bindMissingSvcArgs (locs : List Arm64Loc) (lm : LocMap Arm64Loc)
    (nBound : Nat) (remOps : List Op) : Option (LocMap Arm64Loc × Nat × List Op) :=
  match locs with
  | [] => some (lm, nBound, remOps)
  | l :: ls =>
      match arm64Lookup lm l with
      | some _ => bindMissingSvcArgs ls lm nBound remOps
      | none =>
          match remOps with
          | .undef (.int .w64) :: opsRest =>
              bindMissingSvcArgs ls
                (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lm 1) l 0)
                (nBound + 1) opsRest
          | _ => none

/-- Check a non-exiting `SVC #0` instruction (`Op.syscall`), accepting either a direct prefix
    `.syscall nrVar sysArgs` (for live argument prefixes) or leading `Op.undef (.int .w64)` ops
    binding any untracked argument registers in `x0..x5`. -/
@[expose] def checkArm64AtomSvc (cc : CallConv Arm64Loc) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match insn with
  | .system false 0#16 =>
      match remOps with
      | .syscall nrVar sysArgs :: opsRest =>
          let stNext :=
            { st with
              locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0 }
          if checkArm64SvcNoExitInsn cc insn st stNext [.syscall nrVar sysArgs] then
            some (stNext, opsRest)
          else none
      | _ =>
          match bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 remOps with
          | none => none
          | some (lmBind, nBound, opsAfterBind) =>
              match opsAfterBind with
              | .syscall nrVar sysArgs :: opsRest =>
                  let stBind := { st with locMap := lmBind }
                  let stBindNext :=
                    { st with
                      locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
                  if checkArm64SvcNoExitInsn cc insn stBind stBindNext [.syscall nrVar sysArgs] then
                    some ({ st with
                      locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0 },
                      opsRest)
                  else none
              | _ => none
  | _ => none

/-- Predicate testing whether a frame chunk layout contains any `.localAlloca` chunk. -/
@[expose] def hasLocalAllocaChunk (chunks : List FrameChunk) : Bool :=
  chunks.any fun | .localAlloca _ _ => true | _ => false

/-- Check a non-relocated `BLR rn` indirect call instruction against `hints.indCalls` (or
    `hints.indCallees` / `hints.indCalleesExt`) and `ccTable`, lowering to
    `[.callInd fnPtrVar ccId argVars]`. -/
@[expose] def checkArm64AtomBlr (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (insn : Instr)
    (st : Arm64StepState) (op : Op) : Option Arm64StepState :=
  match insn, op with
  | .blr rn, .callInd fnPtrVar ccId argVars =>
      match arm64GprLoc? rn with
      | none => none
      | some fnLoc =>
          match hints.indCalls.find? fun c => (c.offset == off) && (c.ccId == ccId) && !c.isTail with
          | some desc =>
              match ccTable.lookup ccId with
              | none => none
              | some calleeCc =>
                  let callSpecOk :=
                    if hints.goFpRedZone then
                      (desc.flavor == .goInternal) &&
                      !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30)
                    else
                      (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
                      !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30)
                  if (arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
                     !calleeCc.callerReturnSlot &&
                     decide (calleeCc.stackAlign = 16) &&
                     decide (st.spOffset = -(hints.frameSize : Int)) &&
                     callSpecOk &&
                     checkLocsVars st.locMap calleeCc.argLocs argVars &&
                     @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                       st.retState [Arm64Loc.x30] &&
                     arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap then
                    some { st with locMap := arm64AtomCallNextLocMapFor desc.flavor st.locMap calleeCc }
                  else none
          | none =>
              if hints.goFpRedZone then none
              else
              match hints.indCallees.find? fun c => (c.off == off) && (c.ccId == ccId) with
              | none =>
                  match hints.indCalleesExt.find? fun c => (c.off == off) && (c.ccId == ccId) with
                  | none => none
                  | some desc =>
                      match ccTable.lookup ccId with
                      | none => none
                      | some calleeCc =>
                          if (arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
                             !calleeCc.callerReturnSlot &&
                             decide (calleeCc.stackAlign = 16) &&
                             decide (st.spOffset = -(hints.frameSize : Int)) &&
                             (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
                             !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                             checkLocsVars st.locMap calleeCc.argLocs argVars &&
                             @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                               st.retState [Arm64Loc.x30] &&
                             arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap then
                            some { st with locMap := arm64AtomCallNextLocMapFor desc.flavor st.locMap calleeCc }
                          else none
              | some desc =>
                  match ccTable.lookup ccId with
                  | none => none
                  | some calleeCc =>
                      if (arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
                         !calleeCc.callerReturnSlot &&
                         decide (calleeCc.stackAlign = 16) &&
                         decide (st.spOffset = -(hints.frameSize : Int)) &&
                         decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
                         (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                         !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                         checkLocsVars st.locMap calleeCc.argLocs argVars &&
                         @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                           st.retState [Arm64Loc.x30] &&
                         arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap then
                        some { st with locMap := arm64AtomCallNextLocMapFor desc.flavor st.locMap calleeCc }
                      else none
  | _, _ => none

/-- Check a non-relocated `BR rn` indirect tail-call instruction against `hints.indCalls` (or
    `hints.indCallees` / `hints.indCalleesExt` / `hints.tailAllocIndCallees`) and `ccTable`,
    lowering to `Term.tailCallInd fnPtrVar ccId argVars`. -/
@[expose] def checkArm64AtomTailBr (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) (term : Term) : Bool :=
  if hints.goFpRedZone then false
  else
  match insn, remOps, term with
  | .br rn, [], .tailCallInd fnPtrVar ccId argVars =>
      match arm64GprLoc? rn with
      | none => false
      | some fnLoc =>
          match hints.indCalls.find? fun c => (c.offset == off) && (c.ccId == ccId) && c.isTail with
          | some desc =>
              match ccTable.lookup ccId with
              | none => false
              | some calleeCc =>
                  (arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
                  !(hints.chunks.any fun | .localAlloca _ _ => true | _ => false) &&
                  !cc.callerReturnSlot &&
                  !calleeCc.callerReturnSlot &&
                  decide (calleeCc.stackAlign = 16) &&
                  decide (st.spOffset = 0) &&
                  (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
                  arm64TailFlavorOk cc desc.flavor &&
                  SavedLocState.beq st.retState .inReg &&
                  arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                  arm64LocListEq calleeCc.retLocs cc.retLocs &&
                  checkLocsVars st.locMap calleeCc.argLocs argVars
          | none =>
              match hints.indCallees.find? fun c => (c.off == off) && (c.ccId == ccId) with
              | none =>
                  let pool := if hasLocalAllocaChunk hints.chunks then hints.tailAllocIndCallees else hints.indCalleesExt
                  match pool.find? fun c => (c.off == off) && (c.ccId == ccId) with
                  | none => false
                  | some desc =>
                      match ccTable.lookup ccId with
                      | none => false
                      | some calleeCc =>
                          (arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
                          !cc.callerReturnSlot &&
                          !calleeCc.callerReturnSlot &&
                          decide (calleeCc.stackAlign = 16) &&
                          decide (st.spOffset = 0) &&
                          (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
                          arm64TailFlavorOk cc desc.flavor &&
                          SavedLocState.beq st.retState .inReg &&
                          arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                          arm64LocListEq calleeCc.retLocs cc.retLocs &&
                          checkLocsVars st.locMap calleeCc.argLocs argVars
              | some desc =>
                  match ccTable.lookup ccId with
                  | none => false
                  | some calleeCc =>
                      (arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
                      !(hints.chunks.any fun | .localAlloca _ _ => true | _ => false) &&
                      !cc.callerReturnSlot &&
                      !calleeCc.callerReturnSlot &&
                      decide (calleeCc.stackAlign = 16) &&
                      decide (st.spOffset = 0) &&
                      decide (desc.stackNeed ≤ hints.frameSize + hints.maxCalleeStack) &&
                      (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                      arm64TailFlavorOk cc desc.flavor &&
                      SavedLocState.beq st.retState .inReg &&
                      arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                      arm64LocListEq calleeCc.retLocs cc.retLocs &&
                      checkLocsVars st.locMap calleeCc.argLocs argVars
  | _, _, _ => false

/-- Check a non-relocated jump-table `BR rn` terminator at `off` against `hints.jumpTables`,
    lowering via `checkArm64SwitchTerm` to `Term.switch` using a self-atom symbol bound in
    `hints.dataRefs`. -/
@[expose] def checkArm64AtomSwitch (atom : CodeAtom) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (insn : Instr) (st : Arm64StepState) (remOps : List Op) (term : Term) : Bool :=
  match insn, term with
  | .br _, .switch scrut _ defTgt =>
      match hints.jumpTables.find? fun jt => jt.off == off with
      | none => false
      | some jt =>
          hints.dataRefs.any (fun d =>
            (d.sym == jt.selfSym) && (d.target == .atom atom.id 0) && (d.addend == d.symAddend)) &&
          arm64SwitchAllSymsEq jt.selfSym remOps &&
          arm64SwitchIsRelocatable scrut defTgt.isSome remOps &&
          checkArm64SwitchTerm mcfg0 entryLocs blkSpOff blkSaved blkRetState
            0#64 insn st remOps term
  | _, _ => false

/-- Check a non-relocated intra-atom `ADR rd, #offset` at `off`, lowering to
    `[.pure (.symAddr sym symAddend) []]` where `hints.dataRefs` binds `sym` to `.atom atom.id`
    with `d.addend = d.symAddend` and `BitVec.ofInt 64 symAddend = BitVec.ofNat 64 off + offset`. -/
@[expose] def checkArm64AtomSelfAdr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (insn : Instr) (st : Arm64StepState) (op : Op) :
    Option Arm64StepState :=
  match insn, op with
  | .adr false rd offset, .pure (.symAddr sym symAddend) [] =>
      if BitVec.ofInt 64 symAddend == BitVec.ofNat 64 off + offset then
        if hints.dataRefs.any (fun d =>
            (d.sym == sym) && (d.target == .atom atom.id 0) && (d.addend == d.symAddend)) then
          match arm64GprLoc? rd with
          | none => none
          | some loc =>
              if canClobberLoc cc st loc then
                some { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc 0 }
              else none
        else none
      else none
  | _, _ => none

/-- Combined single-op checker for `BLR` or self-`ADR` at `curOff`. -/
@[expose] def checkArm64AtomBlrOrSelfAdr (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (curOff : Nat) (insn : Instr)
    (st : Arm64StepState) : List Op → Option (Arm64StepState × List Op)
  | op :: opsRest =>
      match checkArm64AtomBlr ccTable cc hints curOff insn st op with
      | some st' => some (st', opsRest)
      | none => (checkArm64AtomSelfAdr atom cc hints curOff insn st op).map fun st' => (st', opsRest)
  | [] => none

/-- Check a `D8..D15` prologue spill (`STP`/`STR Dt, [SP, ...]`) tracked in `d64Spills` (0 IR ops). -/
@[expose] def checkArm64AtomD64Prologue (insn : Instr) (st : Arm64StepState)
    (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) :
    Option (Arm64StepState × List Int × List (Arm64Loc × Int)) :=
  match checkArm64PrologueStpSimdD64Spill insn st with
  | some (l1, l2, eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeSlot? eaOff freeSlots with
        | some fs1 =>
            match removeSlot? (eaOff + 8) fs1 with
            | some fs2 => some (st', fs2, (l1, eaOff) :: (l2, eaOff + 8) :: d64Spills)
            | none => none
        | none => none
      else none
  | none =>
      match checkArm64PrologueStrSimdD64Spill insn st with
      | some (loc, eaOff, st') =>
          if decide (st.spOffset % 16 = 0) then
            match removeSlot? eaOff freeSlots with
            | some fs1 => some (st', fs1, (loc, eaOff) :: d64Spills)
            | none => none
          else none
      | none => none

/-- Check a `D8..D15` epilogue reload (`LDP`/`LDR Dt, [SP, ...]`) tracked in `d64Spills` (0 IR ops). -/
@[expose] def checkArm64AtomD64Epilogue (cc : CallConv Arm64Loc) (insn : Instr)
    (st : Arm64StepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) :
    Option (Arm64StepState × List Int × List (Arm64Loc × Int)) :=
  match checkArm64EpilogueLdpSimdD64Reload cc insn st with
  | some (l1, l2, eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeD64Spill? l1 eaOff d64Spills with
        | some d1 =>
            match removeD64Spill? l2 (eaOff + 8) d1 with
            | some d2 => some (st', eaOff :: (eaOff + 8) :: freeSlots, d2)
            | none => none
        | none => none
      else none
  | none =>
      match checkArm64EpilogueLdrSimdD64Reload cc insn st with
      | some (loc, eaOff, st') =>
          if decide (st.spOffset % 16 = 0) then
            match removeD64Spill? loc eaOff d64Spills with
            | some d1 => some (st', eaOff :: freeSlots, d1)
            | none => none
          else none
      | none => none

/-- Combined `D8..D15` spill/reload checker dispatched by `d64Spills` / `anyBlkD64`. -/
@[expose] def checkArm64AtomD64Step (cc : CallConv Arm64Loc) (anyBlkD64 : Bool)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) :
    Option (Arm64StepState × List Int × List (Arm64Loc × Int)) :=
  if !d64Spills.isEmpty || anyBlkD64 then
    match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
    | some res => some res
    | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills
  else
    match checkArm64AtomStpD64Spill insn st freeSlots with
    | some (st', fs') => some (st', fs', d64Spills)
    | none =>
        match checkArm64AtomLdpD64Reload insn st freeSlots with
        | some (st', fs') => some (st', fs', d64Spills)
        | none =>
            match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
            | some res => some res
            | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills

/-- True iff `insn` is not PC-dependent (`ADR`/`ADRP`), so `checkArm64Insn` is independent of `pc`. -/
@[expose] def insnPcIrrel : Instr → Bool
  | .adr _ _ _ => false
  | _ => true

/-- Prefix splitter for `checkArm64MemExtInsn`. -/
@[expose] def findArm64MemExtInsnSplitAux (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (revPref : List Op) :
    List Op → Option (Arm64StepState × List Op × List Op)
  | [] =>
      let pref := revPref.reverse
      match checkArm64MemExtInsn cc localBaseOff? insn st pref with
      | some st' => some (st', pref, [])
      | none => none
  | op :: more =>
      let pref := revPref.reverse
      match checkArm64MemExtInsn cc localBaseOff? insn st pref with
      | some st' => some (st', pref, op :: more)
      | none => findArm64MemExtInsnSplitAux cc localBaseOff? insn st (op :: revPref) more

/-- Top-level prefix splitter for `checkArm64MemExtInsn`. -/
@[expose] def findArm64MemExtInsnSplit (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  findArm64MemExtInsnSplitAux cc localBaseOff? insn st [] ops

/-- Prefix splitter for `checkArm64StxrInsn` (`STXR`/`STLXR` for `.W32`/`.X64`). -/
@[expose] def findArm64StxrInsnSplitAux (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (revPref : List Op) :
    List Op → Option (Arm64StepState × List Op × List Op)
  | [] =>
      let pref := revPref.reverse
      match checkArm64StxrInsn .erased cc insn st pref with
      | some st' => some (st', pref, [])
      | none => none
  | op :: more =>
      let pref := revPref.reverse
      match checkArm64StxrInsn .erased cc insn st pref with
      | some st' => some (st', pref, op :: more)
      | none => findArm64StxrInsnSplitAux cc insn st (op :: revPref) more

/-- Top-level prefix splitter for `checkArm64StxrInsn` (O(1) bypass on non-`.stxr` instructions). -/
@[expose] def findArm64StxrInsnSplit (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  match insn with
  | .stxr _ _ _ _ _ => findArm64StxrInsnSplitAux cc insn st [] ops
  | _ => none

/-- Check a `MOVK` instruction whose destination register `rd` is untracked (for example,
    LLVM KCFI's `movk w17, #lo16; movk w17, #hi16, lsl #16` at block start or immediately after a
    call clobber), consuming a leading inline `Op.undef` via `checkArm64AtomUndefLocs cc [l]`
    before delegating to `findArm64InsnSplit`. -/
@[expose] def checkArm64AtomMovkUndef (cc : CallConv Arm64Loc) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match insn with
  | .moveWide _ .MOVK rd _ _ =>
      match Arm64Loc.ofReg? rd with
      | some l =>
          match checkArm64AtomUndefLocs cc [l] st remOps with
          | some (st1, ops1) =>
              match findArm64InsnSplit .erased cc 0#64 insn st1 ops1 with
              | some (st', _, ops2) => some (st', ops2)
              | none => none
          | none => none
      | none => none
  | _ => none

/-- Prefix splitter for `checkArm64FlagsInsn`. -/
@[expose] def findArm64FlagsSplitAux (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (revPref : List Op) :
    List Op → Option (Arm64StepState × List Op × List Op)
  | [] =>
      let pref := revPref.reverse
      match checkArm64FlagsInsn lm cc insn st pref with
      | some st' => some (st', pref, [])
      | none => none
  | op :: more =>
      let pref := revPref.reverse
      match checkArm64FlagsInsn lm cc insn st pref with
      | some st' => some (st', pref, op :: more)
      | none => findArm64FlagsSplitAux lm cc insn st (op :: revPref) more

/-- Top-level prefix splitter for `checkArm64FlagsInsn`. -/
@[expose] def findArm64FlagsSplit (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  findArm64FlagsSplitAux lm cc insn st [] ops

/-- Check 64-bit flag-setting `SUBS`/`ADDS` (immediate or extended register) with `rn = .sp`
    (such as Go stack-split guard checks `subs x17, sp, #imm` and `cmp sp, x16`), materializing
    `sp` via a leading `Op.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) []` and delegating
    the remaining ops to `checkArm64FlagsInsn`. -/
@[expose] def checkArm64AtomSpFlagsStep (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : Instr) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  let isSpFlag := match insn with
    | .addSubImm .W64 op _ .sp _ _ => op.setsFlags
    | .addSubExt .W64 op _ .sp _ _ _ => op.setsFlags
    | _ => false
  if !isSpFlag then none
  else
    match remOps with
    | op0 :: rest =>
        let spRelOff : Int := st.spOffset - localBaseOff
        if arm64OpEq op0 (.pure (.allocaAddr 0 spRelOff) []) then
          let stWithSp : Arm64StepState :=
            { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) .sp 0 }
          match findArm64FlagsSplit .erased cc insn stWithSp rest with
          | some (st', _ops1, ops2) =>
              some ({ st' with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st'.locMap .sp }, ops2)
          | none => none
        else none
    | [] => none

/-- Check 0-op Go frame-pointer setup `SUB X29, SP, #imm` when `x29` is already saved
    (not `.inReg` in `st.savedMap`), killing `.x29` in `st.locMap`. -/
@[expose] def checkArm64AtomGoFramePtrSetup (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) : Option Arm64StepState :=
  match insn with
  | .addSubImm .W64 .SUB (.gpr 29#5) .sp _imm12 _shift12 =>
      if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x29 &&
          @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x29] then
        some { st with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29 }
      else none
  | _ => none

/-- Check 3-instruction Go medium-frame prologue (`sub x20, sp, #imm; stp x29, x30, [x20, #imm2]; mov sp, x20`)
    as a 0-IR-op step spilling `x29` and `x30` into two free slots and updating `spOffset`. -/
@[expose] def checkArm64AtomGoMedPrologue (cc : CallConv Arm64Loc)
    (insn0 insn1 insn2 : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (Arm64StepState × List Int) :=
  match insn0, insn1, insn2 with
  | .addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 shift12,
    .stp .W64 (.gpr 29#5) (.gpr 30#5) addr,
    .addSubImm .W64 .ADD .sp (.gpr 20#5) 0#12 false =>
      let immOpt? : Option (BitVec 64) :=
        match addr with
        | .Offset (.gpr 20#5) imm | .UnscaledOffset (.gpr 20#5) imm => some imm
        | _ => none
      match immOpt? with
      | none => none
      | some imm =>
          if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x20 &&
              !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp &&
              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x20] then
            let deltaBv : BitVec 64 :=
              if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
            let delta : Int := deltaBv.toNat
            let newSpOff : Int := st.spOffset - delta
            let eaOff : Int := newSpOff + imm.toInt
            match spillSingleReg cc (.gpr 29#5) eaOff st with
            | none => none
            | some st1 =>
                match spillSingleReg cc (.gpr 30#5) (eaOff + 8) st1 with
                | none => none
                | some st2 =>
                    match removeSlot? eaOff freeSlots with
                    | none => none
                    | some fs1 =>
                        match removeSlot? (eaOff + 8) fs1 with
                        | none => none
                        | some fs2 =>
                            let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .x20
                            let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp
                            some ({ st2 with locMap := lm2, spOffset := newSpOff }, fs2)
          else none
  | _, _, _ => none

/-- Shared 3-instruction tail of Go large-frame prologue (`sub x20, sp, x27; stp x29, x30, [x20, #imm]; mov sp, x20`)
    given the constant `deltaBv` materialized in `x27`. -/
@[expose] def checkArm64AtomGoLargePrologueTail (cc : CallConv Arm64Loc) (deltaBv : BitVec 64)
    (insnSub insnStp insnMov : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (Arm64StepState × List Int) :=
  match insnSub, insnStp, insnMov with
  | .addSubExt .W64 .SUB (.gpr 20#5) .sp (.gpr 27#5) .UXTX 0,
    .stp .W64 (.gpr 29#5) (.gpr 30#5) addr,
    .addSubImm .W64 .ADD .sp (.gpr 20#5) 0#12 false =>
      let immOpt? : Option (BitVec 64) :=
        match addr with
        | .Offset (.gpr 20#5) imm | .UnscaledOffset (.gpr 20#5) imm => some imm
        | _ => none
      match immOpt? with
      | none => none
      | some imm =>
          if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x27 &&
              !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x20 &&
              !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp &&
              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x27, .x20] then
            let delta : Int := deltaBv.toNat
            let newSpOff : Int := st.spOffset - delta
            let eaOff : Int := newSpOff + imm.toInt
            match spillSingleReg cc (.gpr 29#5) eaOff st with
            | none => none
            | some st1 =>
                match spillSingleReg cc (.gpr 30#5) (eaOff + 8) st1 with
                | none => none
                | some st2 =>
                    match removeSlot? eaOff freeSlots with
                    | none => none
                    | some fs1 =>
                        match removeSlot? (eaOff + 8) fs1 with
                        | none => none
                        | some fs2 =>
                            let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .x27
                            let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 .x20
                            let lm3 := @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp
                            some ({ st2 with locMap := lm3, spOffset := newSpOff }, fs2)
          else none
  | _, _, _ => none

/-- Check 4-instruction Go large-frame prologue (`movz x27, #N; sub x20, sp, x27; stp x29, x30, [x20, #imm]; mov sp, x20`)
    as a 0-IR-op step spilling `x29` and `x30` into two free slots and updating `spOffset`. -/
@[expose] def checkArm64AtomGoLargePrologue (cc : CallConv Arm64Loc)
    (insn0 insn1 insn2 insn3 : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (Arm64StepState × List Int) :=
  match insn0 with
  | .moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw =>
      checkArm64AtomGoLargePrologueTail cc ((imm16.zeroExtend 64) <<< hw) insn1 insn2 insn3 st freeSlots
  | _ => none

/-- Check 5-instruction Go large-frame prologue (`movz x27, #N; movk x27, #M; sub x20, sp, x27; stp x29, x30, [x20, #imm]; mov sp, x20`)
    for frames > 64 KiB as a 0-IR-op step. -/
@[expose] def checkArm64AtomGoLargePrologueMovk (cc : CallConv Arm64Loc)
    (insn0 insn1 insn2 insn3 insn4 : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (Arm64StepState × List Int) :=
  match insn0, insn1 with
  | .moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw,
    .moveWide .W64 .MOVK (.gpr 27#5) kImm kHw =>
      let d0 : BitVec 64 := (imm16.zeroExtend 64) <<< hw
      let deltaBv : BitVec 64 := (d0 &&& ~~~(0xffff#64 <<< kHw)) ||| ((kImm.zeroExtend 64) <<< kHw)
      checkArm64AtomGoLargePrologueTail cc deltaBv insn2 insn3 insn4 st freeSlots
  | _, _ => none

/-- Shared epilogue tail `add sp, sp, x27` given the constant `deltaBv` materialized in `x27`. -/
@[expose] def checkArm64AtomGoLargeEpilogueTail (cc : CallConv Arm64Loc) (deltaBv : BitVec 64)
    (insnAdd : Instr) (st : Arm64StepState) : Option Arm64StepState :=
  match insnAdd with
  | .addSubExt .W64 .ADD .sp .sp (.gpr 27#5) .UXTX 0 =>
      if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x27 &&
          !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp &&
          @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x27] then
        let delta : Int := deltaBv.toNat
        let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27
        let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp
        some { st with locMap := lm2, spOffset := st.spOffset + delta }
      else none
  | _ => none

/-- Check 2-instruction Go large-frame epilogue (`movz x27, #N; add sp, sp, x27`)
    as a 0-IR-op step updating `spOffset` by `+N`. -/
@[expose] def checkArm64AtomGoLargeEpilogue (cc : CallConv Arm64Loc)
    (insn0 insn1 : Instr) (st : Arm64StepState) : Option Arm64StepState :=
  match insn0 with
  | .moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw =>
      checkArm64AtomGoLargeEpilogueTail cc ((imm16.zeroExtend 64) <<< hw) insn1 st
  | _ => none

/-- Check 3-instruction Go large-frame epilogue (`movz x27, #N; movk x27, #M; add sp, sp, x27`)
    for frames > 64 KiB as a 0-IR-op step. -/
@[expose] def checkArm64AtomGoLargeEpilogueMovk (cc : CallConv Arm64Loc)
    (insn0 insn1 insn2 : Instr) (st : Arm64StepState) : Option Arm64StepState :=
  match insn0, insn1 with
  | .moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw,
    .moveWide .W64 .MOVK (.gpr 27#5) kImm kHw =>
      let d0 : BitVec 64 := (imm16.zeroExtend 64) <<< hw
      let deltaBv : BitVec 64 := (d0 &&& ~~~(0xffff#64 <<< kHw)) ||| ((kImm.zeroExtend 64) <<< kHw)
      checkArm64AtomGoLargeEpilogueTail cc deltaBv insn2 st
  | _, _ => none

/-- Decode one non-relocated instruction at `off` in `atom` (reference specification). -/
@[expose] def decodeNoRelocAt (atom : CodeAtom) (off : Nat) : Option Instr :=
  if (relocSiteAt atom.relocs off).isNone && decide (off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length) then
    _root_.Arm64.decode (word32OfBytesLE atom.bytes off)
  else none

/-- Reference multi-instruction Go prologue/epilogue checker at `curOff` with `n` remaining
    instructions after `insn0`. Returns `(extraInsns, st', freeSlots')` where `extraInsns ∈ {1, 2, 3, 4}`. -/
@[expose] def checkArm64AtomGoMultiInsn (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (curOff n : Nat) (insn0 : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (Nat × Arm64StepState × List Int) :=
  match insn0 with
  | .moveWide .W64 .MOVZ (.gpr 27#5) _ _ =>
      match n with
      | _ + 1 =>
          match decodeNoRelocAt atom (curOff + 4) with
          | none => none
          | some insn1 =>
              match checkArm64AtomGoLargeEpilogue cc insn0 insn1 st with
              | some st' => some (1, st', freeSlots)
              | none =>
                  if 2 ≤ n then
                    match decodeNoRelocAt atom (curOff + 8) with
                    | none => none
                    | some insn2 =>
                        match checkArm64AtomGoLargeEpilogueMovk cc insn0 insn1 insn2 st with
                        | some st' => some (2, st', freeSlots)
                        | none =>
                            if 3 ≤ n then
                              match decodeNoRelocAt atom (curOff + 12) with
                              | none => none
                              | some insn3 =>
                                  match checkArm64AtomGoLargePrologue cc insn0 insn1 insn2 insn3 st freeSlots with
                                  | some (st', fs') => some (3, st', fs')
                                  | none =>
                                      if 4 ≤ n then
                                        match decodeNoRelocAt atom (curOff + 16) with
                                        | some insn4 =>
                                            match checkArm64AtomGoLargePrologueMovk cc insn0 insn1 insn2 insn3 insn4 st freeSlots with
                                            | some (st', fs') => some (4, st', fs')
                                            | none => none
                                        | none => none
                                      else none
                            else none
                  else none
      | 0 => none
  | .addSubImm .W64 .SUB (.gpr 20#5) .sp _ _ =>
      match n with
      | _ + 2 =>
          match decodeNoRelocAt atom (curOff + 4), decodeNoRelocAt atom (curOff + 8) with
          | some insn1, some insn2 =>
              match checkArm64AtomGoMedPrologue cc insn0 insn1 insn2 st freeSlots with
              | some (st', fs') => some (2, st', fs')
              | none => none
          | _, _ => none
      | _ => none
  | _ => none

/-- Linear-time helper decoding one non-relocated instruction directly from `bs = atom.bytes.drop off`. -/
@[expose] def decodeNoRelocAtFast (atom : CodeAtom) (off : Nat) (bs : List (BitVec 8)) :
    Option (Instr × List (BitVec 8)) :=
  if (relocSiteAt atom.relocs off).isNone then
    match bs with
    | b0 :: b1 :: b2 :: b3 :: tail =>
        (_root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0)).map fun i => (i, tail)
    | _ => none
  else none

/-- Linear-time multi-instruction Go prologue/epilogue checker reading directly from
    `remRest = atom.bytes.drop (curOff + 4)`. -/
@[expose] def checkArm64AtomGoMultiInsnFast (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (curOff n : Nat) (remRest : List (BitVec 8)) (insn0 : Instr) (st : Arm64StepState)
    (freeSlots : List Int) : Option (Nat × Arm64StepState × List Int × List (BitVec 8)) :=
  match insn0 with
  | .moveWide .W64 .MOVZ (.gpr 27#5) _ _ =>
      match n with
      | _ + 1 =>
          match decodeNoRelocAtFast atom (curOff + 4) remRest with
          | none => none
          | some (insn1, tail1) =>
              match checkArm64AtomGoLargeEpilogue cc insn0 insn1 st with
              | some st' => some (1, st', freeSlots, tail1)
              | none =>
                  if 2 ≤ n then
                    match decodeNoRelocAtFast atom (curOff + 8) tail1 with
                    | none => none
                    | some (insn2, tail2) =>
                        match checkArm64AtomGoLargeEpilogueMovk cc insn0 insn1 insn2 st with
                        | some st' => some (2, st', freeSlots, tail2)
                        | none =>
                            if 3 ≤ n then
                              match decodeNoRelocAtFast atom (curOff + 12) tail2 with
                              | none => none
                              | some (insn3, tail3) =>
                                  match checkArm64AtomGoLargePrologue cc insn0 insn1 insn2 insn3 st freeSlots with
                                  | some (st', fs') => some (3, st', fs', tail3)
                                  | none =>
                                      if 4 ≤ n then
                                        match decodeNoRelocAtFast atom (curOff + 16) tail3 with
                                        | some (insn4, tail4) =>
                                            match checkArm64AtomGoLargePrologueMovk cc insn0 insn1 insn2 insn3 insn4 st freeSlots with
                                            | some (st', fs') => some (4, st', fs', tail4)
                                            | none => none
                                        | none => none
                                      else none
                            else none
                  else none
      | 0 => none
  | .addSubImm .W64 .SUB (.gpr 20#5) .sp _ _ =>
      match n with
      | _ + 2 =>
          match decodeNoRelocAtFast atom (curOff + 4) remRest with
          | some (insn1, tail1) =>
              match decodeNoRelocAtFast atom (curOff + 8) tail1 with
              | some (insn2, tail2) =>
                  match checkArm64AtomGoMedPrologue cc insn0 insn1 insn2 st freeSlots with
                  | some (st', fs') => some (2, st', fs', tail2)
                  | none => none
              | none => none
          | none => none
      | _ => none
  | _ => none

/-- Check one non-relocated instruction (prologue `STP`/`STR`, epilogue `LDP`/`LDR`,
    non-exiting `SVC #0`, standard `checkArm64Insn`, extended `checkArm64MemExtInsn`,
    store-exclusive `checkArm64StxrInsn`, untracked-destination `MOVK`, or SP-based
    flag-setting `SUBS`/`ADDS`). -/
@[expose] def checkArm64AtomNoRelocStep (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op)
    (reqCpu : _root_.Arm64.CpuProfile := .baseline) :
    Option (Arm64StepState × List Int × List Op) :=
  if !AtomSep.instrSupportedBy reqCpu insn then none else
  -- 1. Prologue 64-bit STP spill (0 IR ops)
  match checkArm64PrologueStpSpill cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeSlot? eaOff freeSlots with
        | some fs1 =>
            match removeSlot? (eaOff + 8) fs1 with
            | some fs2 => some (st', fs2, remOps)
            | none => none
        | none => none
      else none
  | none =>
  -- 1b. Prologue 64-bit STR spill (0 IR ops)
  match checkArm64PrologueStrSpill cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeSlot? eaOff freeSlots with
        | some fs1 => some (st', fs1, remOps)
        | none => none
      else none
  | none =>
  -- 2. Epilogue 64-bit LDP reload (0 IR ops)
  match checkArm64EpilogueLdpReload cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        some (st', eaOff :: (eaOff + 8) :: freeSlots, remOps)
      else none
  | none =>
  -- 2b. Epilogue 64-bit LDR reload (0 IR ops)
  match checkArm64EpilogueLdrReload cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        some (st', eaOff :: freeSlots, remOps)
      else none
  | none =>
  -- 2c. Non-exiting `SVC #0` (`Op.syscall`)
  match checkArm64AtomSvc cc insn st remOps with
  | some (st', opsRest) => some (st', freeSlots, opsRest)
  | none =>
  -- 3. Standard PC-irrelevant AArch64 instruction via `findArm64InsnSplit`,
  --    falling back to `findArm64MemExtInsnSplit` (64-bit LDP/STP & SP-relative alloca)
  if insnPcIrrel insn then
    match findArm64InsnSplit .erased cc 0#64 insn st remOps with
    | some (st', _ops1, ops2) => some (st', freeSlots, ops2)
    | none =>
        match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
        | some (st', _ops1, ops2) => some (st', freeSlots, ops2)
        | none =>
            match checkArm64AtomMovkUndef cc insn st remOps with
            | some (st', ops2) => some (st', freeSlots, ops2)
            | none =>
                match localBaseOff?.bind fun localBaseOff =>
                    checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps with
                | some (st', ops2) => some (st', freeSlots, ops2)
                | none => none
  else none

/-- Fast single-dispatch equivalent of `checkArm64AtomNoRelocStep` using `findArm64InsnSplitFast`.
    Dispatches once on `insn` so common instructions bypass all prologue/epilogue/SVC/mem-ext/
    STXR/MOVK matchers and `insnPcIrrel`, delegating directly to `findArm64InsnSplitFast`. -/
@[expose] def checkArm64AtomNoRelocStepFast (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op)
    (reqCpu : _root_.Arm64.CpuProfile := .baseline) :
    Option (Arm64StepState × List Int × List Op) :=
  match insn with
  | .adr _ _ _ => none
  | .stp w _ _ _ =>
      match w with
      | .W64 =>
          match checkArm64PrologueStpSpill cc insn st with
          | some (eaOff, st') =>
              if decide (st.spOffset % 16 = 0) then
                match removeSlot? eaOff freeSlots with
                | some fs1 =>
                    match removeSlot? (eaOff + 8) fs1 with
                    | some fs2 => some (st', fs2, remOps)
                    | none => none
                | none => none
              else none
          | none =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none =>
                  match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
                  | some (st', _, ops2) => some (st', freeSlots, ops2)
                  | none => none
      | .W32 =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none =>
              match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none => none
  | .ldp w signed _ _ _ =>
      match w, signed with
      | .W64, false =>
          match checkArm64EpilogueLdpReload cc insn st with
          | some (eaOff, st') =>
              if decide (st.spOffset % 16 = 0) then
                some (st', eaOff :: (eaOff + 8) :: freeSlots, remOps)
              else none
          | none =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none =>
                  match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
                  | some (st', _, ops2) => some (st', freeSlots, ops2)
                  | none => none
      | .W32, _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none =>
              match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none => none
      | .W64, true =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none => none
  | .str sz _ addr =>
      match addr with
      | .Offset .sp _ | .UnscaledOffset .sp _ =>
          match sz with
          | .X64 =>
              match checkArm64PrologueStrSpill cc insn st with
              | some (eaOff, st') =>
                  if decide (st.spOffset % 16 = 0) then
                    match removeSlot? eaOff freeSlots with
                    | some fs1 => some (st', fs1, remOps)
                    | none => none
                  else none
              | none =>
                  match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
                  | some (st', _, ops2) => some (st', freeSlots, ops2)
                  | none =>
                      match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
                      | some (st', _, ops2) => some (st', freeSlots, ops2)
                      | none => none
          | _ =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none =>
                  match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
                  | some (st', _, ops2) => some (st', freeSlots, ops2)
                  | none => none
      | .PreIndex .sp _ =>
          match sz with
          | .X64 =>
              match checkArm64PrologueStrSpill cc insn st with
              | some (eaOff, st') =>
                  if decide (st.spOffset % 16 = 0) then
                    match removeSlot? eaOff freeSlots with
                    | some fs1 => some (st', fs1, remOps)
                    | none => none
                  else none
              | none =>
                  match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
                  | some (st', _, ops2) => some (st', freeSlots, ops2)
                  | none => none
          | _ =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none => none
      | .PostIndex .sp _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none =>
              match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none => none
      | _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none => none
  | .ldr w sz signed _ addr =>
      match addr with
      | .Offset .sp _ | .UnscaledOffset .sp _ =>
          match w, sz, signed with
          | .W64, .X64, false =>
              match checkArm64EpilogueLdrReload cc insn st with
              | some (eaOff, st') =>
                  if decide (st.spOffset % 16 = 0) then
                    some (st', eaOff :: freeSlots, remOps)
                  else none
              | none =>
                  match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
                  | some (st', _, ops2) => some (st', freeSlots, ops2)
                  | none =>
                      match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
                      | some (st', _, ops2) => some (st', freeSlots, ops2)
                      | none => none
          | _, _, _ =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none =>
                  match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
                  | some (st', _, ops2) => some (st', freeSlots, ops2)
                  | none => none
      | .PostIndex .sp _ =>
          match w, sz, signed with
          | .W64, .X64, false =>
              match checkArm64EpilogueLdrReload cc insn st with
              | some (eaOff, st') =>
                  if decide (st.spOffset % 16 = 0) then
                    some (st', eaOff :: freeSlots, remOps)
                  else none
              | none =>
                  match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
                  | some (st', _, ops2) => some (st', freeSlots, ops2)
                  | none => none
          | _, _, _ =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none => none
      | _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none => none
  | .system _ _ =>
      match checkArm64AtomSvc cc insn st remOps with
      | some (st', opsRest) => some (st', freeSlots, opsRest)
      | none =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none => none
  | .addSubImm w _ _ rn _ _ =>
      match w, rn with
      | .W64, .sp =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none =>
              match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none =>
                  match localBaseOff?.bind fun localBaseOff =>
                      checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps with
                  | some (st', ops2) => some (st', freeSlots, ops2)
                  | none => none
      | _, _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none => none
  | .addSubExt w _ _ rn _ _ _ =>
      match w, rn with
      | .W64, .sp =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none =>
              match localBaseOff?.bind fun localBaseOff =>
                  checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps with
              | some (st', ops2) => some (st', freeSlots, ops2)
              | none => none
      | _, _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none => none
  | .ldrSimd _ _ addr | .strSimd _ _ addr | .ldpSimd _ _ _ addr | .stpSimd _ _ _ addr =>
      match addr with
      | .Offset .sp _ | .UnscaledOffset .sp _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none =>
              match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
              | some (st', _, ops2) => some (st', freeSlots, ops2)
              | none => none
      | _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none => none
  | .moveWide _ op rd _ _ =>
      match op with
      | .MOVK =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none =>
              match Arm64Loc.ofReg? rd with
              | some l =>
                  match checkArm64AtomUndefLocs cc [l] st remOps with
                  | some (st1, ops1) =>
                      match findArm64InsnSplitFast .erased cc 0#64 insn st1 ops1 with
                      | some (st', _, ops2) => some (st', freeSlots, ops2)
                      | none => none
                  | none => none
              | none => none
      | _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, ops2) => some (st', freeSlots, ops2)
          | none => none
  | _ =>
      if !AtomSep.instrSupportedBy reqCpu insn then none
      else
        match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
        | some (st', _, ops2) => some (st', freeSlots, ops2)
        | none => none

/-- Check a mixed 64-bit `(saved/x30, local)` / `(local, saved/x30)` `STP` spill or `LDP` reload
    instruction against `localBaseOff?`. -/
@[expose] def checkArm64AtomMixedStep (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) :
    Option (Arm64StepState × List Int × List Op) :=
  match localBaseOff?.bind fun localBaseOff =>
      checkArm64MixedStpSpill cc localBaseOff insn st remOps with
  | some (savedEaOff, st', opsRest) =>
      match removeSlot? savedEaOff freeSlots with
      | some fs1 => some (st', fs1, opsRest)
      | none => none
  | none =>
      match localBaseOff?.bind fun localBaseOff =>
          checkArm64MixedLdpReload cc localBaseOff insn st remOps with
      | some (savedEaOff, st', opsRest) =>
          some (st', savedEaOff :: freeSlots, opsRest)
      | none => none

/-- Check that every successor edge in `term` preserves `freeSlots` (up to permutation)
    and restores all `initFreeSlots` on `Term.ret` / tail calls. -/
@[expose] def checkTermFreeSlots (blocks : List Arm64AtomBlockHint) (initFreeSlots : List Int)
    (freeSlots : List Int) (term : Term) : Bool :=
  match term with
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ => permSlots freeSlots initFreeSlots
  | .br tgt _ =>
      match blocks[tgt]? with
      | some h => permSlots freeSlots h.freeSlots
      | none => false
  | .condBr _ tBlk _ eBlk _ =>
      match blocks[tBlk]?, blocks[eBlk]? with
      | some ht, some he => permSlots freeSlots ht.freeSlots && permSlots freeSlots he.freeSlots
      | _, _ => false
  | .switch _ arms defTgt =>
      arms.all (fun (tgt, _) =>
        match blocks[tgt]? with
        | some h => permSlots freeSlots h.freeSlots
        | none => false) &&
      match defTgt with
      | none => true
      | some (dBlk, _) =>
          match blocks[dBlk]? with
          | some hd => permSlots freeSlots hd.freeSlots
          | none => false
  | .unreachable => true

/-- Check that every successor edge in `term` preserves active `D8..D15` spill slots
    (up to permutation) and has emptied `d64Spills` on `Term.ret` / tail calls. -/
@[expose] def checkTermD64Spills (blocks : List Arm64AtomBlockHint)
    (d64Spills : List (Arm64Loc × Int)) (term : Term) : Bool :=
  match term with
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ => d64Spills.isEmpty
  | .br tgt _ =>
      match blocks[tgt]? with
      | some h => permD64Spills d64Spills h.d64Spills
      | none => false
  | .condBr _ tBlk _ eBlk _ =>
      match blocks[tBlk]?, blocks[eBlk]? with
      | some ht, some he =>
          permD64Spills d64Spills ht.d64Spills && permD64Spills d64Spills he.d64Spills
      | _, _ => false
  | .switch _ arms defTgt =>
      arms.all (fun (tgt, _) =>
        match blocks[tgt]? with
        | some h => permD64Spills d64Spills h.d64Spills
        | none => false) &&
      match defTgt with
      | none => true
      | some (dBlk, _) =>
          match blocks[dBlk]? with
          | some hd => permD64Spills d64Spills hd.d64Spills
          | none => false
  | .unreachable => true

/-- Extended free-slot terminator checker alias delegating to `checkTermFreeSlots`. -/
@[expose] def checkTermFreeSlotsExt (blocks : List Arm64AtomBlockHint) (initFreeSlots : List Int)
    (freeSlots : List Int) (term : Term) : Bool :=
  checkTermFreeSlots blocks initFreeSlots freeSlots term

/-- Kind of 16-bit table load supported by fused 6-instruction relative jump tables. -/
inductive JumpTableLoadKind where
  /-- `LDRH wOff, [xTbl, idx, UXTW/UXTX #1]` (zero-extends 16-bit entry to 64 bits). -/
  | ldrh32
  /-- `LDRSH xOff, [xTbl, idx, UXTW/UXTX #1]` (sign-extends 16-bit entry to 64 bits). -/
  | ldrsh64
  /-- `LDRSH wOff, [xTbl, idx, UXTW/UXTX #1]` (sign-extends 16-bit entry to 32 bits, then zero-extends to 64 bits). -/
  | ldrsh32
  deriving Repr

/-- Register write width of a `JumpTableLoadKind`. -/
@[expose] def JumpTableLoadKind.width : JumpTableLoadKind → Width
  | .ldrh32  => .W32
  | .ldrsh64 => .W64
  | .ldrsh32 => .W32

/-- Whether a `JumpTableLoadKind` sign-extends the loaded 16-bit entry. -/
@[expose] def JumpTableLoadKind.signed : JumpTableLoadKind → Bool
  | .ldrh32  => false
  | .ldrsh64 => true
  | .ldrsh32 => true

/-- Architectural 64-bit register value written to `rtOff` by a `JumpTableLoadKind` loading `e`. -/
@[expose] def JumpTableLoadKind.loadVal (k : JumpTableLoadKind) (e : BitVec 16) : BitVec 64 :=
  match k with
  | .ldrh32  => e.zeroExtend 64
  | .ldrsh64 => e.signExtend 64
  | .ldrsh32 => (e.signExtend 32).zeroExtend 64

/-- Decoded AArch64 load instruction corresponding to a `JumpTableLoadKind`. -/
@[expose] def JumpTableLoadKind.instr (k : JumpTableLoadKind) (rtOff baseTbl idxReg : Reg)
    (extIdx : ExtendType) : _root_.Arm64.Instr :=
  .ldr k.width .H16 k.signed rtOff (.RegOffset baseTbl idxReg extIdx 1)

/-- Byte displacement from the jump-table anchor for 16-bit entry `e`:
    sign-extended (`entrySigned = true`) or zero-extended (`entrySigned = false`) to 64 bits,
    then shifted left by `shiftAmt`. -/
@[expose] def jtEntryDisp (entrySigned : Bool) (e : BitVec 16) (shiftAmt : Nat) : BitVec 64 :=
  (if entrySigned then e.signExtend 64 else e.zeroExtend 64) <<< shiftAmt

/-- Match one of the three supported 16-bit jump-table load instructions
    (`LDRH wOff`, `LDRSH xOff`, `LDRSH wOff`) with scaled index `UXTW/UXTX #1`. -/
@[expose] def matchJumpTableLoad? (insn : _root_.Arm64.Instr) :
    Option (JumpTableLoadKind × Reg × Reg × Reg × ExtendType) :=
  match insn with
  | .ldr .W32 .H16 false rtOff (.RegOffset baseTbl idxReg extIdx 1) =>
      if extIdx == .UXTW || extIdx == .UXTX then
        some (.ldrh32, rtOff, baseTbl, idxReg, extIdx)
      else none
  | .ldr .W64 .H16 true rtOff (.RegOffset baseTbl idxReg extIdx 1) =>
      if extIdx == .UXTW || extIdx == .UXTX then
        some (.ldrsh64, rtOff, baseTbl, idxReg, extIdx)
      else none
  | .ldr .W32 .H16 true rtOff (.RegOffset baseTbl idxReg extIdx 1) =>
      if extIdx == .UXTW || extIdx == .UXTX then
        some (.ldrsh32, rtOff, baseTbl, idxReg, extIdx)
      else none
  | _ => none

/-- Match the middle two instructions (`+8`, `+12`) of a fused 6-instruction relative jump table
    in either order:
    - `adrFirst = false`: `+8` is 16-bit table load, `+12` is `ADR xAnchor, adrImm`
    - `adrFirst = true`:  `+8` is `ADR xAnchor, adrImm`, `+12` is 16-bit table load. -/
@[expose] def matchJumpTableMid? (i2 i3 : _root_.Arm64.Instr) :
    Option (Bool × JumpTableLoadKind × Reg × Reg × Reg × ExtendType × Reg × BitVec 64) :=
  match i2, i3 with
  | .adr false xAnchor adrImm, _ =>
      match matchJumpTableLoad? i3 with
      | some (loadKind, rtOff, baseTbl, idxReg, extIdx) =>
          some (true, loadKind, rtOff, baseTbl, idxReg, extIdx, xAnchor, adrImm)
      | none => none
  | _, .adr false xAnchor adrImm =>
      match matchJumpTableLoad? i2 with
      | some (loadKind, rtOff, baseTbl, idxReg, extIdx) =>
          some (false, loadKind, rtOff, baseTbl, idxReg, extIdx, xAnchor, adrImm)
      | none => none
  | _, _ => none

/-- Match the `+16` displacement `ADD` instruction of a fused 6-instruction relative jump table
    against `loadKind`, returning `(xTgt, rnAdd, rmAdd, shiftAmt, entrySigned)`. -/
@[expose] def matchJumpTableAdd? (loadKind : JumpTableLoadKind) (insn : _root_.Arm64.Instr) :
    Option (Reg × Reg × Reg × Nat × Bool) :=
  match loadKind, insn with
  | .ldrh32, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .SXTH shiftAmt =>
      if decide (shiftAmt < 64) then some (xTgt, rnAdd, rmAdd, shiftAmt, true) else none
  | .ldrh32, .addSubShift .W64 .ADD xTgt rnAdd rmAdd .LSL shiftAmt =>
      if decide (shiftAmt < 64) then some (xTgt, rnAdd, rmAdd, shiftAmt, false) else none
  | .ldrh32, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .UXTH shiftAmt
  | .ldrh32, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .UXTW shiftAmt
  | .ldrh32, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .UXTX shiftAmt =>
      if decide (shiftAmt < 64) then some (xTgt, rnAdd, rmAdd, shiftAmt, false) else none
  | .ldrsh64, .addSubShift .W64 .ADD xTgt rnAdd rmAdd .LSL shiftAmt =>
      if decide (shiftAmt < 64) then some (xTgt, rnAdd, rmAdd, shiftAmt, true) else none
  | .ldrsh64, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .SXTH shiftAmt
  | .ldrsh64, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .SXTW shiftAmt
  | .ldrsh64, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .SXTX shiftAmt =>
      if decide (shiftAmt < 64) then some (xTgt, rnAdd, rmAdd, shiftAmt, true) else none
  | .ldrsh32, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .SXTH shiftAmt
  | .ldrsh32, .addSubExt .W64 .ADD xTgt rnAdd rmAdd .SXTW shiftAmt =>
      if decide (shiftAmt < 64) then some (xTgt, rnAdd, rmAdd, shiftAmt, true) else none
  | _, _ => none

/-- Register non-aliasing check for the middle two instructions (`+8`, `+12`) of a fused
    6-instruction relative jump table. -/
@[expose] def jumpTableMidAliasOk (adrFirst : Bool) (xTbl baseTbl idxReg rtOff xAnchor : Reg) :
    Bool :=
  if adrFirst then
    (xAnchor != xTbl) && (xAnchor != idxReg) &&
    (baseTbl == xTbl) && (idxReg != xTbl) && (rtOff != xAnchor)
  else
    (baseTbl == xTbl) && (idxReg != xTbl) && (xAnchor != rtOff)

/-- Byte offset of the jump-table anchor computed by `ADR xAnchor, adrImm` at `+8`
    (`adrFirst = true`) or `+12` (`adrFirst = false`). -/
@[expose] def jumpTableAnchorOff (off : Nat) (adrFirst : Bool) (adrImm : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (if adrFirst then off + 8 else off + 12) + adrImm

/-- Check every arm of a fused 16-bit relative jump table against `mcfg0` and `postLocMap`. -/
@[expose] def checkJumpTableArms (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (postLocMap : LocMap Arm64Loc) (st : Arm64StepState)
    (anchorOff : BitVec 64) (shiftAmt : Nat) (entrySigned : Bool) :
    List (BitVec 16) → List BlockId → List (BlockId × List VarId) → Bool
  | [], [], [] => true
  | e :: es, b :: bs, (tgt, argVars) :: armsRest =>
      (tgt == b) &&
      checkBranchTarget mcfg0 entryLocs blkSpOff blkSaved blkRetState
        postLocMap st (anchorOff + jtEntryDisp entrySigned e shiftAmt) tgt argVars &&
      checkJumpTableArms mcfg0 entryLocs blkSpOff blkSaved blkRetState
        postLocMap st anchorOff shiftAmt entrySigned es bs armsRest
  | _, _, _ => false

/-- Shared 4-instruction suffix checker (`+8..+20`) for `checkArm64AtomJumpTable` and
    `checkArm64AtomJumpTableRem`. -/
@[expose] def checkArm64AtomJumpTableTail (cc : CallConv Arm64Loc) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (st : Arm64StepState) (scrut : VarId) (arms : List (BlockId × List VarId))
    (d : Arm64JumpTableDesc) (xTbl : Reg) (w2 w3 w4 w5 : BitVec 32) : Bool :=
  match _root_.Arm64.decode w2, _root_.Arm64.decode w3,
        _root_.Arm64.decode w4, _root_.Arm64.decode w5 with
  | some i2, some i3, some i4, some (.br brRn) =>
      match matchJumpTableMid? i2 i3 with
      | none => false
      | some (adrFirst, loadKind, rtOff, baseTbl, idxReg, _extIdx, xAnchor, adrImm) =>
          match matchJumpTableAdd? loadKind i4 with
          | none => false
          | some (xTgt, rnAdd, rmAdd, shiftAmt, entrySigned) =>
              match arm64GprLoc? xTbl, arm64GprLoc? idxReg, arm64GprLoc? rtOff,
                    arm64GprLoc? xAnchor, arm64GprLoc? xTgt with
              | some tblLoc, some idxLoc, some offLoc, some anchorLoc, some tgtLoc =>
                  let clobLocs := [tblLoc, offLoc, anchorLoc, tgtLoc]
                  let postLocMap := st.locMap.filter fun p =>
                    !(clobLocs.any fun cl => arm64LocEq p.1 cl)
                  let anchorOff := jumpTableAnchorOff off adrFirst adrImm
                  jumpTableMidAliasOk adrFirst xTbl baseTbl idxReg rtOff xAnchor &&
                  (rnAdd == xAnchor) &&
                  (rmAdd == rtOff) &&
                  (brRn == xTgt) &&
                  decide (d.entries.length < 2 ^ 30) &&
                  (arm64Lookup st.locMap idxLoc == some scrut) &&
                  canClobberLoc cc st tblLoc &&
                  canClobberLoc cc st offLoc &&
                  canClobberLoc cc st anchorLoc &&
                  canClobberLoc cc st tgtLoc &&
                  checkJumpTableArms mcfg0 entryLocs blkSpOff blkSaved blkRetState
                    postLocMap st anchorOff shiftAmt entrySigned d.entries d.arms arms
              | _, _, _, _, _ => false
  | _, _, _, _ => false

/-- Check a fused 6-instruction AArch64 relative jump table starting at `off`:
    `ADRP+ADD xTbl, tblSym` (`relaxableAdrpAddAt`), 16-bit table load (`LDRH`/`LDRSH` with
    `UXTW/UXTX #1`) and `ADR xAnchor, adrImm` in either order (`+8`, `+12`),
    signed or unsigned shifted/extended `ADD xTgt, xAnchor, offReg, ... #shiftAmt`, and `BR xTgt`,
    lowering to `Term.switch scrut arms none`. -/
@[expose] def checkArm64AtomJumpTable (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (off : Nat)
    (st : Arm64StepState) (term : Term) : Bool :=
  match term with
  | .switch scrut arms none =>
      let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
      let blkSpOff : BlockId → Int := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
      let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
      let blkRetState : BlockId → SavedLocState := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
      match hints.jumpTablesExt.find? fun jt => jt.off == off with
      | none => false
      | some d =>
          match relaxableAdrpAddAt atom off with
          | none => false
          | some (tblRdBits, r1) =>
              match hints.dataRefs.find? fun dr =>
                  (dr.sym == d.tblSym) && (dr.symAddend == d.tblAddend) &&
                  (dr.target == r1.target) && (dr.addend == r1.addend) with
              | none => false
              | some _ =>
                  if !(decide (off % 4 = 0 ∧ off + 24 ≤ atom.bytes.length)) then false
                  else if (relocSiteAt atom.relocs (off + 8)).isSome ||
                          (relocSiteAt atom.relocs (off + 12)).isSome ||
                          (relocSiteAt atom.relocs (off + 16)).isSome ||
                          (relocSiteAt atom.relocs (off + 20)).isSome then false
                  else
                    let xTbl := Reg.fromZRBits (tblRdBits.setWidth 5)
                    let w2 := word32OfBytesLE atom.bytes (off + 8)
                    let w3 := word32OfBytesLE atom.bytes (off + 12)
                    let w4 := word32OfBytesLE atom.bytes (off + 16)
                    let w5 := word32OfBytesLE atom.bytes (off + 20)
                    checkArm64AtomJumpTableTail cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                      off st scrut arms d xTbl w2 w3 w4 w5
  | _ => false

/-- Check a relocated `.jump26` tail-call `B` terminator at `off` against `hints.tailAllocCallees`
    (when the frame has `.localAlloca` chunks), `ccTable`, and `checkArm64TailCallTerm`. -/
@[expose] def checkArm64AtomTailJump26Alloc (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (initFreeSlots : List Int)
    (off : Nat) (r : RelocSite) (st : Arm64StepState) (freeSlots : List Int)
    (remOps : List Op) (term : Term) : Bool :=
  if hints.goFpRedZone then false
  else
  match remOps, term with
  | [], .tailCall sym ccId argVars =>
      hasLocalAllocaChunk hints.chunks &&
      match hints.tailAllocCallees.find? fun c =>
          (c.sym == sym) && (c.ccId == ccId) &&
          (c.target == r.target) && (c.addend == r.addend) with
      | none => false
      | some desc =>
          match ccTable.lookup ccId with
          | none => false
          | some calleeCc =>
              let w0 := word32OfBytesLE atom.bytes off
              (r.kind == .jump26) &&
              decide (r.offset = off) &&
              ((w0 &&& 0xfc000000#32) == 0x14000000#32) &&
              (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
              arm64TailFlavorOk cc desc.flavor &&
              arm64V8To15InRegFor desc.flavor st.savedMap &&
              checkArm64TailCallTerm ccTable cc (.b 0#64) st [] (.tailCall sym ccId argVars) &&
              checkTermFreeSlots hints.blocks initFreeSlots freeSlots (.tailCall sym ccId argVars)
  | _, _ => false

/-- Check a relocated `.jump26` tail-call `B` terminator at `off` against `hints.tailAllocCallees`
    (when `.localAlloca` chunks exist) or `hints.callees`, `ccTable`, and `checkArm64TailCallTerm`. -/
@[expose] def checkArm64AtomTailJump26 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (initFreeSlots : List Int)
    (off : Nat) (r : RelocSite) (st : Arm64StepState) (freeSlots : List Int)
    (remOps : List Op) (term : Term) : Bool :=
  if checkArm64AtomTailJump26Alloc atom ccTable cc hints initFreeSlots off r st freeSlots remOps term then
    true
  else if !hints.tailAllocCallees.isEmpty then
    false
  else
    match remOps, term with
    | [], .tailCall sym ccId argVars =>
        match hints.callees.find? fun c =>
            (c.sym == sym) && (c.ccId == ccId) &&
            (c.target == r.target) && (c.addend == r.addend) with
        | none => false
        | some desc =>
            match ccTable.lookup ccId with
            | none => false
            | some calleeCc =>
                let w0 := word32OfBytesLE atom.bytes off
                let tailSpecOk :=
                  if hints.goFpRedZone then
                    (desc.flavor == .goInternal) &&
                    !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30) &&
                    (frameChunksNoLocalAllocas hints.chunks || decide (desc.stackNeed = 0))
                  else
                    (frameChunksNoLocalAllocas hints.chunks ||
                      decide (desc.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks)) &&
                    (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome
                (r.kind == .jump26) &&
                decide (r.offset = off) &&
                ((w0 &&& 0xfc000000#32) == 0x14000000#32) &&
                decide (desc.stackNeed ≤ hints.frameSize + hints.maxCalleeStack) &&
                tailSpecOk &&
                arm64TailFlavorOk cc desc.flavor &&
                arm64V8To15InRegFor desc.flavor st.savedMap &&
                checkArm64TailCallTerm ccTable cc (.b 0#64) st [] (.tailCall sym ccId argVars) &&
                checkTermFreeSlots hints.blocks initFreeSlots freeSlots (.tailCall sym ccId argVars)
    | _, _ => false

/-- Pop one little-endian 32-bit word from a byte stream. -/
@[expose] def takeWord32LE? : List (BitVec 8) → Option (BitVec 32 × List (BitVec 8))
  | b0 :: b1 :: b2 :: b3 :: rest => some (b3 ++ b2 ++ b1 ++ b0, rest)
  | _ => none

/-- Check a 5-instruction inline stack-probe loop starting at `curOff` (`sub x_lim, sp, #K, lsl #12`
    followed by 4 non-relocated words). Guarded on `insn` for O(1) skip on normal insns. -/
@[expose] def checkArm64AtomStackProbeSlow (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (localBaseOff : Option Int) (curOff : Nat) (insn : _root_.Arm64.Instr)
    (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match insn, localBaseOff with
  | .addSubImm .W64 .SUB (.gpr _) .sp _ true, some lb =>
      if curOff + 20 ≤ atom.bytes.length &&
         (relocSiteAt atom.relocs (curOff + 4)).isNone &&
         (relocSiteAt atom.relocs (curOff + 8)).isNone &&
         (relocSiteAt atom.relocs (curOff + 12)).isNone &&
         (relocSiteAt atom.relocs (curOff + 16)).isNone then
        let w1 := word32OfBytesLE atom.bytes (curOff + 4)
        let w2 := word32OfBytesLE atom.bytes (curOff + 8)
        let w3 := word32OfBytesLE atom.bytes (curOff + 12)
        let w4 := word32OfBytesLE atom.bytes (curOff + 16)
        checkArm64StackProbeLoopWords cc lb insn w1 w2 w3 w4 st remOps
      else none
  | _, _ => none

/-- Linear-time byte-stream companion to `checkArm64AtomStackProbeSlow` threading
    `remRest = atom.bytes.drop (curOff + 4)`. -/
@[expose] def checkArm64AtomStackProbeFast (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (localBaseOff : Option Int) (curOff : Nat) (remRest : List (BitVec 8))
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (remOps : List Op) :
    Option (List (BitVec 8) × Arm64StepState × List Op) :=
  match insn, localBaseOff with
  | .addSubImm .W64 .SUB (.gpr _) .sp _ true, some lb =>
      match takeWord32LE? remRest with
      | some (w1, r8) =>
          match takeWord32LE? r8 with
          | some (w2, r12) =>
              match takeWord32LE? r12 with
              | some (w3, r16) =>
                  match takeWord32LE? r16 with
                  | some (w4, r20) =>
                      if (relocSiteAt atom.relocs (curOff + 4)).isNone &&
                         (relocSiteAt atom.relocs (curOff + 8)).isNone &&
                         (relocSiteAt atom.relocs (curOff + 12)).isNone &&
                         (relocSiteAt atom.relocs (curOff + 16)).isNone then
                        (checkArm64StackProbeLoopWords cc lb insn w1 w2 w3 w4 st remOps).map
                          fun (st', opsRest) => (r20, st', opsRest)
                      else none
                  | none => none
              | none => none
          | none => none
      | none => none
  | _, _ => none

/-- Reference recursive specification of a single block's instruction stream from `curOff` for
    `count` 4-byte instructions. `checkArm64AtomBlockInsns` runs `checkArm64AtomBlockInsnsFast`
    for linear-time kernel reduction and connects to this specification via
    `checkArm64AtomBlockInsns_eq_true_iff`. -/
@[expose] def checkArm64AtomBlockInsnsSlow (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (term : Term) :
    Nat → Nat → Arm64StepState → List Int → List (Arm64Loc × Int) → List Op → Bool
  | 0, curOff, st, freeSlots, d64Spills, remOps =>
      let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
      let blkSpOff : BlockId → Int := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
      let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
      let blkRetState : BlockId → SavedLocState := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
      checkArm64Fallthrough mcfg0 entryLocs blkSpOff blkSaved blkRetState
        (BitVec.ofNat 64 curOff) st remOps term &&
      checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
      checkTermD64Spills hints.blocks d64Spills term
  | n + 1, curOff, st, freeSlots, d64Spills, remOps =>
      let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
      let blkSpOff : BlockId → Int := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
      let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
      let blkRetState : BlockId → SavedLocState := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
      match relocSiteAt atom.relocs curOff with
      | some r =>
          if r.kind == .jump26 then
            -- Relocated `.jump26` tail-call `B` terminator
            (n == 0) &&
            d64Spills.isEmpty &&
            checkArm64AtomTailJump26 atom ccTable cc hints initFreeSlots
              curOff r st freeSlots remOps term
          else if r.kind == .adrpHi21 then
            if (n == 5) && remOps.isEmpty &&
               checkArm64AtomJumpTable atom cc hints mcfg0 curOff st term then
              checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
              checkTermD64Spills hints.blocks d64Spills term
            else
              match checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
              | some (st', opsRest) =>
                  checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                    n (curOff + 4) st' freeSlots d64Spills opsRest
              | none =>
                  -- Relocated 2-instruction `ADRP + ADD` symbol-address pair
                  -- (both relaxable `ADRP Xd + ADD Xd, Xd` and distinct-dest `ADRP Xtmp + ADD Xd, Xtmp`)
                  match n, remOps with
                  | n' + 1, op :: opsRest =>
                      match checkArm64AtomAdrpAdd atom cc hints curOff r st op with
                      | some st' =>
                          checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                            n' (curOff + 8) st' freeSlots d64Spills opsRest
                      | none => false
                  | _, _ => false
          else if r.kind == .addLo12 then
            match checkArm64AtomSingleAddLo12 atom cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                      n (curOff + 4) st' freeSlots d64Spills opsRest
                | none => false
          else if (lo12RelocScale? r.kind).isSome then
            match checkArm64AtomLdstLo12 atom cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                      n (curOff + 4) st' freeSlots d64Spills opsRest
                | none =>
                    match checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
                    | some (st', opsRest) =>
                        checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                          n (curOff + 4) st' freeSlots d64Spills opsRest
                    | none => false
          else if r.kind == .adrGotPage then
            match checkArm64AtomAdrpGot atom cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                      n (curOff + 4) st' freeSlots d64Spills opsRest
                | none =>
                    match n with
                    | n' + 1 =>
                        match checkArm64AtomGotPair atom cc hints curOff st remOps with
                        | some (st', opsRest) =>
                            checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                              n' (curOff + 8) st' freeSlots d64Spills opsRest
                        | none => false
                    | 0 => false
          else if r.kind == .ld64GotLo12Nc then
            match checkArm64AtomGotLdr atom cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                      n (curOff + 4) st' freeSlots d64Spills opsRest
                | none => false
          else if r.kind == .tlsdescAdrPage21 then
            match n, remOps with
            | n' + 3, op :: opsRest =>
                match checkArm64AtomTlsDesc atom cc hints curOff st op with
                | some st' =>
                    checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                      n' (curOff + 16) st' freeSlots d64Spills opsRest
                | none => false
            | _, _ => false
          else
            -- Relocated `.call26` BL instruction (plus optional trailing `preserveLow64` ops)
            match checkArm64AtomCall26Ops atom ccTable cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots d64Spills opsRest
            | none => false
      | none =>
          if !(decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length)) then false
          else
            let w := word32OfBytesLE atom.bytes curOff
            match _root_.Arm64.decode w with
            | none => false
            | some insn =>
                if (insn == .system false 0#16) && (w != AtomSep.svc0InstrWord) then false
                else if n == 0 &&
                    checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term then
                  permSlots freeSlots initFreeSlots && d64Spills.isEmpty
                else if n == 0 &&
                    checkArm64AtomSwitch atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                      curOff insn st remOps term then
                  checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
                  checkTermD64Spills hints.blocks d64Spills term
                else if n == 0 &&
                    checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                      (BitVec.ofNat 64 curOff) insn st remOps term then
                  checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
                  checkTermD64Spills hints.blocks d64Spills term
                else
                  match checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps with
                  | some (st', opsRest) =>
                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                        n (curOff + 4) st' freeSlots d64Spills opsRest
                  | none =>
                      match checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps with
                      | some (st', opsRest) =>
                          checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                            n (curOff + 4) st' freeSlots d64Spills opsRest
                      | none =>
                         match checkArm64AtomStackProbeSlow atom cc
                             (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                             curOff insn st remOps with
                         | some (st', opsRest) =>
                             match n with
                             | n' + 4 =>
                                 checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                   n' (curOff + 20) st' freeSlots d64Spills opsRest
                             | _ => false
                         | none =>
                          match checkArm64AtomD64Step cc
                              (hints.blocks.any fun b => !b.d64Spills.isEmpty)
                              insn st freeSlots d64Spills with
                          | some (st', fs', d64') =>
                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                n (curOff + 4) st' fs' d64' remOps
                          | none =>
                              match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                              | some (extra, st', fs') =>
                                  match extra, n with
                                  | 1, n' + 1 =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                        n' (curOff + 8) st' fs' d64Spills remOps
                                  | 2, n' + 2 =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                        n' (curOff + 12) st' fs' d64Spills remOps
                                  | 3, n' + 3 =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                        n' (curOff + 16) st' fs' d64Spills remOps
                                  | 4, n' + 4 =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                        n' (curOff + 20) st' fs' d64Spills remOps
                                  | _, _ => false
                              | none =>
                                  match checkArm64AtomNoRelocStep cc
                                      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                      insn st freeSlots remOps hints.reqCpu with
                                  | some (st', fs', opsRest) =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                        n (curOff + 4) st' fs' d64Spills opsRest
                                  | none =>
                                      match checkArm64AtomMixedStep cc
                                          (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                          insn st freeSlots remOps with
                                      | some (st', fs', opsRest) =>
                                          checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                            n (curOff + 4) st' fs' d64Spills opsRest
                                      | none =>
                                          match checkArm64FramePtrSetup cc insn st [] with
                                          | some st' =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                n (curOff + 4) st' freeSlots d64Spills remOps
                                          | none =>
                                              match checkArm64AtomGoFramePtrSetup cc insn st with
                                              | some st' =>
                                                  checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                    n (curOff + 4) st' freeSlots d64Spills remOps
                                              | none => false

/-- O(1) prefix-guarded wrapper around `checkArm64AtomSingleAdrp`, skipping `atom.bytes` and
    `isStandaloneRelocOffset` scans on non-matching ops (e.g., fused `ADRP+ADD` or GOT pairs). -/
@[expose] def checkArm64AtomSingleAdrpFast (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match matchSingleAdrpOps? remOps with
  | some _ => checkArm64AtomSingleAdrp atom cc hints off st remOps
  | none => none

/-- O(1) guard around `checkArm64AtomAdrpGot`, skipping `atom.bytes` and
    `isStandaloneRelocOffset` scans when `hints.gotRefs` is empty or `remOps` does not match. -/
@[expose] def checkArm64AtomAdrpGotFast (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match hints.gotRefs, remOps with
  | _ :: _, .pure (.symAddr _ 0) [] :: _ =>
      checkArm64AtomAdrpGot atom cc hints off st remOps
  | _, _ => none

/-- O(1) guard around `checkArm64AtomGotLdr`, skipping `atom.bytes` and
    `isStandaloneRelocOffset` scans when `hints.gotRefs` is empty or `remOps` does not match. -/
@[expose] def checkArm64AtomGotLdrFast (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match hints.gotRefs, matchGotLdrOps? remOps with
  | _ :: _, some _ => checkArm64AtomGotLdr atom cc hints off st remOps
  | _, _ => none

/-- O(1) little-endian 32-bit word read from the head of a pre-dropped byte slice
    `rem = atom.bytes.drop off`, matching `word32OfBytesLE atom.bytes off` even when
    `rem.length < 4`. -/
@[expose] def word32OfRem : List (BitVec 8) → BitVec 32
  | b0 :: b1 :: b2 :: b3 :: _ => b3 ++ b2 ++ b1 ++ b0
  | bs => word32OfBytesLE bs 0

/-- O(k) length lower-bound check `k ≤ rem.length` without traversing the tail of `rem`. -/
@[expose] def hasAtLeastBytes : Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, _ :: xs => hasAtLeastBytes k xs

/-- Fast predecessor-word lookup for `relaxableAdrpAddAt atom (off - 4)` using an already-read
    `prevW?` when available, falling back to `relaxableAdrpAddAt` only if `prevW? = none`. -/
@[expose] def relaxableAdrpAddPrev (atom : CodeAtom) (off : Nat) (prevW? : Option (BitVec 32))
    (w0 : BitVec 32) : Option (BitVec 32 × RelocSite) :=
  match prevW? with
  | some prevW => relaxableAdrpAddWords atom.relocs (off - 4) prevW w0
  | none => relaxableAdrpAddAt atom (off - 4)

/-- Fast predecessor-word lookup for `relaxableGotPairAt atom (off - 4)` using `prevW?`. -/
@[expose] def relaxableGotPairPrev (atom : CodeAtom) (off : Nat) (prevW? : Option (BitVec 32))
    (w0 : BitVec 32) : Option (BitVec 32 × RelocSite) :=
  match prevW? with
  | some prevW => relaxableGotPairWords atom.relocs (off - 4) prevW w0
  | none => relaxableGotPairAt atom (off - 4)

/-- Fast predecessor-word lookup for `relaxableTlsIePairAt atom (off - 4)` using `prevW?`. -/
@[expose] def relaxableTlsIePairPrev (atom : CodeAtom) (off : Nat) (prevW? : Option (BitVec 32))
    (w0 : BitVec 32) : Option (BitVec 32 × RelocSite) :=
  match prevW? with
  | some prevW => relaxableTlsIePairWords atom.relocs (off - 4) prevW w0
  | none => relaxableTlsIePairAt atom (off - 4)

/-- O(1)-in-bytes equivalent of `isStandaloneRelocOffset atom off` given
    `relocSiteAt atom.relocs off = some r`, `(w0, w1)` decoded from `remBytes`, and optional
    previous word `prevW?` at `off - 4`. For `.ldst*Lo12` relocs, returns `true` in O(1) without
    re-scanning `atom.relocs` or `atom.bytes`. -/
@[expose] def isStandaloneRelocOffsetRem (atom : CodeAtom) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32) : Bool :=
  match r.kind with
  | .adrpHi21 =>
      (relaxableAdrpAddWords atom.relocs off w0 w1).isNone
  | .adrGotPage =>
      (relaxableGotPairWords atom.relocs off w0 w1).isNone
  | .tlsieAdrGottprelPage21 =>
      (relaxableTlsIePairWords atom.relocs off w0 w1).isNone
  | .addLo12 =>
      !decide (4 ≤ off) || (relaxableAdrpAddPrev atom off prevW? w0).isNone
  | .ld64GotLo12Nc =>
      !decide (4 ≤ off) || (relaxableGotPairPrev atom off prevW? w0).isNone
  | .tlsieLd64GottprelLo12Nc =>
      !decide (4 ≤ off) || (relaxableTlsIePairPrev atom off prevW? w0).isNone
  | _ => true

/-- `remBytes`-backed equivalent of `standaloneRelocOps?` avoiding O(N) `atom.bytes` indexing. -/
@[expose] def standaloneRelocOpsRem? (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (off : Nat) (r : RelocSite) (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (sym : SymId) (symAddend : Int) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  if !(isStandaloneRelocOffsetRem atom off r prevW? w0 w1) then
    if r.kind == .addLo12 && decide (4 ≤ off) then
      match relaxableAdrpAddPrev atom off prevW? w0 with
      | some (rdBits, r1) =>
          if (r1.target == r.target) && (r1.addend == r.addend) then
            let rd := Reg.fromZRBits (rdBits.setWidth 5)
            match arm64GprLoc? rd with
            | none => none
            | some rdLoc =>
                match arm64Lookup st.locMap rdLoc with
                | none => none
                | some rnVar =>
                    let ops : List Op :=
                      [ .pure (.symAddr sym symAddend) [],
                        .pure (.const .w64 (~~~0xfff#64)) [],
                        .pure (.bin .and .w64) [1, 0],
                        .pure (.cmp .eq .w64) [rnVar + 3, 0],
                        .assert 0 ]
                    match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 4) 3 with
                    | none => none
                    | some lm' => some (ops, { st with locMap := lm' })
          else none
      | none => none
    else none
  else
    match r.kind with
    | .adrpHi21 =>
        if (w0 &&& 0x9f000000#32) == 0x90000000#32 then
          let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
          let ops : List Op :=
            [ .pure (.symAddr sym symAddend) [],
              .pure (.const .w64 (~~~0xfff#64)) [],
              .pure (.bin .and .w64) [1, 0] ]
          match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 0 with
          | none => none
          | some lm' => some (ops, { st with locMap := lm' })
        else none
    | .addLo12 =>
        if (w0 &&& 0xffc00000#32) == 0x91000000#32 then
          let rd := Reg.fromSPBits (w0.extractLsb' 0 5)
          let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
          match arm64GprLoc? rn with
          | none => none
          | some rnLoc =>
              match arm64Lookup st.locMap rnLoc with
              | none => none
              | some rnVar =>
                  let ops : List Op :=
                    [ .pure (.symAddr sym symAddend) [],
                      .pure (.const .w64 0xfff#64) [],
                      .pure (.bin .and .w64) [1, 0],
                      .pure (.bin .add .w64) [rnVar + 3, 0] ]
                  match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 4) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
        else none
    | .ldst64Lo12 =>
        let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rn with
        | none => none
        | some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                let eaOps : List Op :=
                  [ .pure (.symAddr sym symAddend) [],
                    .pure (.const .w64 0xfff#64) [],
                    .pure (.bin .and .w64) [1, 0],
                    .pure (.bin .add .w64) [rnVar + 3, 0] ]
                let hdr := w0 &&& 0xffc00000#32
                if hdr == 0xf9400000#32 then
                  let ops := eaOps ++ [.load .w64 0]
                  match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 5) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
                else if hdr == 0xf9000000#32 then
                  match lookupRegOps (LocMap.shift st.locMap 4) rt with
                  | none => none
                  | some (vOps, kv, vVar) =>
                      let ops := eaOps ++ vOps ++ [.store .w64 kv vVar]
                      some (ops, { st with locMap := LocMap.shift st.locMap (4 + kv) })
                else if hdr == 0xfd400000#32 then
                  let vt : VReg := w0.extractLsb' 0 5
                  let ops := eaOps ++ [.load .w64 0, .isaRaw 0x103 [0]]
                  match checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap 6) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
                else if hdr == 0xfd000000#32 then
                  let vt : VReg := w0.extractLsb' 0 5
                  match @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) (Arm64Loc.ofVReg vt) with
                  | none => none
                  | some vVar =>
                      let ops := eaOps ++ [.isaRaw 0x107 [vVar], .store .w64 1 0]
                      some (ops, { st with locMap := LocMap.shift st.locMap 5 })
                else none
    | .ldst128Lo12 =>
        let vt : VReg := w0.extractLsb' 0 5
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rn with
        | none => none
        | some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                let eaOps : List Op :=
                  [ .pure (.symAddr sym symAddend) [],
                    .pure (.const .w64 0xfff#64) [],
                    .pure (.bin .and .w64) [1, 0],
                    .pure (.bin .add .w64) [rnVar + 3, 0] ]
                let hdr := w0 &&& 0xffc00000#32
                if hdr == 0x3dc00000#32 then
                  let ops := eaOps ++ [.load .w128 0]
                  match checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap 5) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
                else if hdr == 0x3d800000#32 then
                  match @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) (Arm64Loc.ofVReg vt) with
                  | none => none
                  | some vVar =>
                      let ops := eaOps ++ [.store .w128 0 vVar]
                      some (ops, { st with locMap := LocMap.shift st.locMap 4 })
                else none
    | .ldst32Lo12 =>
        let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rn with
        | none => none
        | some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                let eaOps : List Op :=
                  [ .pure (.symAddr sym symAddend) [],
                    .pure (.const .w64 0xfff#64) [],
                    .pure (.bin .and .w64) [1, 0],
                    .pure (.bin .add .w64) [rnVar + 3, 0] ]
                let hdr := w0 &&& 0xffc00000#32
                if hdr == 0xb9400000#32 then
                  let ops := eaOps ++ [.load .w32 0, .pure (.zext .w32 .w64) [0]]
                  match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 6) 0 with
                  | none => none
                  | some lm' => some (ops, { st with locMap := lm' })
                else if hdr == 0xb9000000#32 then
                  match lookupRegOps (LocMap.shift st.locMap 4) rt with
                  | none => none
                  | some (vOps, kv, vVar) =>
                      let ops := eaOps ++ vOps ++ [.pure (.trunc .w64 .w32) [vVar], .store .w32 (kv + 1) 0]
                      some (ops, { st with locMap := LocMap.shift st.locMap (4 + kv + 1) })
                else none
    | _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomStandaloneReloc`. -/
@[expose] def checkArm64AtomStandaloneRelocRem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] :: _ =>
      match hints.dataRefs.find? fun d =>
          (d.sym == sym) && (d.symAddend == symAddend) &&
          (d.target == r.target) && (d.addend == r.addend) with
      | none => none
      | some _ =>
          match standaloneRelocOpsRem? atom cc off r prevW? w0 w1 sym symAddend st with
          | none => none
          | some (expected, st') =>
              match stripArm64OpsPrefix expected remOps with
              | none => none
              | some opsRest => some (st', opsRest)
  | _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomSingleAdrp` with O(1) `remOps` prefix guard. -/
@[expose] def checkArm64AtomSingleAdrpRem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match matchSingleAdrpOps? remOps with
  | some (sym, symAddend, opsRest) =>
      if ((w0 &&& 0x9f000000#32) == 0x90000000#32) &&
         isStandaloneRelocOffsetRem atom off r prevW? w0 w1 then
        let matched : Bool :=
          if r.kind == .adrpHi21 then
            matchAtomDataOrSymRef hints sym symAddend r.target r.addend
          else if r.kind == .adrGotPage then
            hints.gotPairs.any fun g =>
              (g.sym == sym) && (g.symAddend == symAddend) &&
              (g.target == r.target) && (g.addend == r.addend)
          else false
        if matched then
          let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
          match arm64GprLoc? rd with
          | none => none
          | some loc =>
              if canClobberLoc cc st loc then
                some ({ st with
                  locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) loc 0 },
                  opsRest)
              else none
        else none
      else none
  | none => none

/-- `remBytes`-backed equivalent of `checkArm64AtomSingleAddLo12` with O(1) `remOps` prefix guard. -/
@[expose] def checkArm64AtomSingleAddLo12Rem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match matchLo12AddOps? remOps with
  | some (sym, symAddend, lhsV, opsRest) =>
      if (r.kind == .addLo12) &&
         ((w0 &&& 0xffc00000#32) == 0x91000000#32) &&
         isStandaloneRelocOffsetRem atom off r prevW? w0 w1 then
        let rd := Reg.fromSPBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rd, arm64GprLoc? rn with
        | some rdLoc, some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                if (lhsV == rnVar + 3) && canClobberLoc cc st rdLoc &&
                   matchAtomDataOrSymRef hints sym symAddend r.target r.addend then
                  some ({ st with
                    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) rdLoc 0 },
                    opsRest)
                else none
        | _, _ => none
      else none
  | none => none

/-- `remBytes`-backed equivalent of `checkArm64AtomLdstLo12`. -/
@[expose] def checkArm64AtomLdstLo12Rem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match lo12RelocScale? r.kind with
  | none => none
  | some scale =>
      if !(decide (scale ≤ 3)) || !isStandaloneRelocOffsetRem atom off r prevW? w0 w1 then none
      else
        match decodeLo12MemWord? scale w0 0#64 with
        | some (.ldr rw sz signed rt (.Offset rn _)) =>
            match arm64GprLoc? rn with
            | none => none
            | some rnLoc =>
                match arm64Lookup st.locMap rnLoc with
                | none => none
                | some rnVar =>
                    match matchLo12LoadOps? remOps with
                    | some (sym, symAddend, lhsV, mw, tailOps) =>
                        if (lhsV == rnVar + 3) && arm64MemWEq mw (arm64MemWidthToMemW sz) &&
                           matchAtomDataOrSymRef hints sym symAddend r.target r.addend then
                          let extOps := loadExtOps rw sz signed
                          match matchArm64OpPrefix extOps tailOps with
                          | none => none
                          | some opsRest =>
                              let totalShift := 5 + extOps.length
                              match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
                              | none => none
                              | some lm' => some ({ st with locMap := lm' }, opsRest)
                        else none
                    | none => none
        | some (.str sz rt (.Offset rn _)) =>
            match arm64GprLoc? rn with
            | none => none
            | some rnLoc =>
                match arm64Lookup st.locMap rnLoc with
                | none => none
                | some rnVar =>
                    match matchLo12AddOps? remOps with
                    | some (sym, symAddend, lhsV, tailOps) =>
                        if (lhsV == rnVar + 3) &&
                           matchAtomDataOrSymRef hints sym symAddend r.target r.addend then
                          let mw := arm64MemWidthToMemW sz
                          let iw := arm64MemWidthToW sz
                          match rt with
                          | .xzr =>
                              match matchArm64OpPrefix [.pure (.const iw 0) [], .store mw 1 0] tailOps with
                              | none => none
                              | some opsRest =>
                                  some ({ st with locMap := LocMap.shift st.locMap 5 }, opsRest)
                          | .gpr _ =>
                              match arm64GprLoc? rt with
                              | none => none
                              | some rtLoc =>
                                  match arm64Lookup st.locMap rtLoc with
                                  | none => none
                                  | some rtVar =>
                                      match sz with
                                      | .X64 =>
                                          match matchArm64OpPrefix [.store .w64 0 (rtVar + 4)] tailOps with
                                          | none => none
                                          | some opsRest =>
                                              some ({ st with locMap := LocMap.shift st.locMap 4 }, opsRest)
                                      | .B8 | .H16 | .W32 =>
                                          match matchArm64OpPrefix [.pure (.trunc .w64 iw) [rtVar + 4], .store mw 1 0] tailOps with
                                          | none => none
                                          | some opsRest =>
                                              some ({ st with locMap := LocMap.shift st.locMap 5 }, opsRest)
                          | .sp => none
                        else none
                    | none => none
        | _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomLdstLo12Ext`. -/
@[expose] def checkArm64AtomLdstLo12ExtRem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] :: rest =>
      if isLdstLo12RelocKind r.kind && isStandaloneRelocOffsetRem atom off r prevW? w0 w1 then
        let matched : Bool :=
          if r.kind == .ld64GotLo12Nc then
            hints.gotPairs.any fun g =>
              (g.sym == sym) && (g.symAddend == symAddend) &&
              (g.target == r.target) && (g.addend == r.addend)
          else
            matchAtomDataOrSymRef hints sym symAddend r.target r.addend
        if matched then
          match ldstLo12DecodeTemplate r.kind w0 0#64 with
          | none => none
          | some tmpl =>
              let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
              match arm64GprLoc? rn with
              | none => none
              | some rnLoc =>
                  match arm64Lookup st.locMap rnLoc with
                  | none => none
                  | some rnVar =>
                      match ldstLo12TailCheck cc st tmpl with
                      | none => none
                      | some (tailOps, st') =>
                          let expected : List Op :=
                            [ .pure (.const .w64 0xfff#64) [],
                              .pure (.bin .and .w64) [1, 0],
                              .pure (.bin .add .w64) [rnVar + 3, 0] ] ++ tailOps
                          (atomMatchOpsPrefix expected rest).map fun opsRest => (st', opsRest)
        else none
      else none
  | _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomAdrpGot` with O(1) `gotRefs`/`remOps` guard. -/
@[expose] def checkArm64AtomAdrpGotRem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match hints.gotRefs, remOps with
  | _ :: _, .pure (.symAddr pageSym 0) [] :: opsRest =>
      if (r.kind == .adrGotPage) &&
         ((w0 &&& 0x9f000000#32) == 0x90000000#32) &&
         isStandaloneRelocOffsetRem atom off r prevW? w0 w1 then
        match hints.gotRefs.find? fun d =>
            (d.pageSym == pageSym) && (d.target == r.target) with
        | none => none
        | some _ =>
            let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
            match arm64GprLoc? rd with
            | none => none
            | some loc =>
                if canClobberLoc cc st loc then
                  some ({ st with
                    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc 0 },
                    opsRest)
                else none
      else none
  | _, _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomGotLdr` with O(1) `gotRefs`/`remOps` guard. -/
@[expose] def checkArm64AtomGotLdrRem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match hints.gotRefs, matchGotLdrOps? remOps with
  | _ :: _, some (pageSym, lhsV, targetSym, opsRest) =>
      if (r.kind == .ld64GotLo12Nc) &&
         ((w0 &&& 0xffc00000#32) == 0xf9400000#32) &&
         isStandaloneRelocOffsetRem atom off r prevW? w0 w1 then
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
        match arm64GprLoc? rn, arm64GprLoc? rt with
        | some rnLoc, some rtLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                if (lhsV == rnVar + 1) && canClobberLoc cc st rtLoc then
                  match hints.gotRefs.find? fun d =>
                      (d.pageSym == pageSym) && (d.targetSym == targetSym) &&
                      (d.target == r.target) with
                  | none => none
                  | some _ =>
                      some ({ st with
                        locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) rtLoc 0 },
                        opsRest)
                else none
        | _, _ => none
      else none
  | _, _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomAdrpAdd`. -/
@[expose] def checkArm64AtomAdrpAddRem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r1 : RelocSite)
    (remBytes : List (BitVec 8)) (w0 w1 : BitVec 32) (st : Arm64StepState)
    (op : Op) : Option Arm64StepState :=
  if !(decide (off % 4 = 0) && hasAtLeastBytes 8 remBytes) then none
  else
    match relocSiteAt atom.relocs (off + 4) with
    | none => none
    | some r2 =>
        if (r1.kind == .adrpHi21) &&
           (r2.kind == .addLo12) &&
           (r1.target == r2.target) &&
           (r1.addend == r2.addend) &&
           isAdrpWord w0 &&
           isAddImm64Word w1 then
          let insn1 : Instr := .adr true (Reg.fromZRBits (w0.extractLsb' 0 5)) 0#64
          let insn2 : Instr := .addSubImm .W64 .ADD
            (Reg.fromSPBits (w1.extractLsb' 0 5))
            (Reg.fromSPBits (w1.extractLsb' 5 5)) 0#12 false
          match checkArm64AdrpAddPairReloc cc insn1 insn2 st [op] with
          | some (sym, opAddend, st') =>
              if (hints.dataRefs.any fun d =>
                    (d.sym == sym) && (d.symAddend == opAddend) &&
                    (d.target == r1.target) && (d.addend == r1.addend)) ||
                 (hints.syms.any fun d =>
                    (d.sym == sym) && (d.target == r1.target) &&
                    (d.addend + opAddend == r1.addend)) then
                some st'
              else none
          | none => none
        else none

/-- `remBytes`-backed equivalent of `checkArm64AtomGotPair`. -/
@[expose] def checkArm64AtomGotPairRem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] :: .load .w64 0 :: opsRest =>
      match relaxableGotPairWords atom.relocs off w0 w1 with
      | none => none
      | some (rdBits, r1) =>
          match hints.gotPairs.find? fun g =>
              (g.sym == sym) && (g.symAddend == symAddend) &&
              (g.target == r1.target) && (g.addend == r1.addend) with
          | none => none
          | some _ =>
              let rd := Reg.fromZRBits (rdBits.setWidth 5)
              match arm64GprLoc? rd with
              | none => none
              | some loc =>
                  if canClobberLoc cc st loc then
                    some ({ st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 2) loc 0 },
                          opsRest)
                  else none
  | _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomCall26D64`. -/
@[expose] def checkArm64AtomCall26D64Rem (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st : Arm64StepState) (op : Op) : Option Arm64StepState :=
  match op with
  | .call sym ccId argVars =>
      match hints.callees.find? fun c =>
          (c.sym == sym) && (c.ccId == ccId) &&
          (c.target == r.target) && (c.addend == r.addend) with
      | none => none
      | some desc =>
          match ccTable.lookup ccId with
          | none => none
          | some calleeCc =>
              let callSpecOk :=
                if hints.goFpRedZone then
                  (desc.flavor == .goInternal) &&
                  !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30)
                else
                  (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                  !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30)
              if (r.kind == .call26) &&
                 decide (r.offset = off) &&
                 ((w0 &&& 0xfc000000#32) == 0x94000000#32) &&
                 !calleeCc.callerReturnSlot &&
                 decide (calleeCc.stackAlign = 16) &&
                 decide (st.spOffset = -(hints.frameSize : Int)) &&
                 decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
                 callSpecOk &&
                 (desc.flavor != .goInternal || desc.preserveDRegs.isEmpty) &&
                 checkLocsVars st.locMap calleeCc.argLocs argVars &&
                 @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                   st.retState [Arm64Loc.x30] &&
                 arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap then
                some { st with locMap := arm64AtomCallNextLocMapFor desc.flavor st.locMap calleeCc }
              else none
  | _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomCall26Ops`. -/
@[expose] def checkArm64AtomCall26OpsRem (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match remOps with
  | .call sym ccId argVars :: opsRest =>
      match checkArm64AtomCall26D64Rem ccTable cc hints off r w0 st (.call sym ccId argVars) with
      | none => none
      | some stMid =>
          match hints.callees.find? fun c =>
              (c.sym == sym) && (c.ccId == ccId) &&
              (c.target == r.target) && (c.addend == r.addend) with
          | none => none
          | some desc =>
              match ccTable.lookup ccId with
              | none => none
              | some calleeCc =>
                  match checkPreserveLow64Ops st.locMap calleeCc.retLocs.length stMid.locMap
                      desc.preserveDRegs opsRest with
                  | none => none
                  | some (locMap', opsAfter) =>
                      some ({ stMid with locMap := locMap' }, opsAfter)
  | _ => none

/-- `remBytes`-backed equivalent of `checkArm64AtomTailJump26Alloc`. -/
@[expose] def checkArm64AtomTailJump26AllocRem (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (initFreeSlots : List Int)
    (off : Nat) (r : RelocSite) (w0 : BitVec 32) (st : Arm64StepState) (freeSlots : List Int)
    (remOps : List Op) (term : Term) : Bool :=
  if hints.goFpRedZone then false
  else
  match remOps, term with
  | [], .tailCall sym ccId argVars =>
      hasLocalAllocaChunk hints.chunks &&
      match hints.tailAllocCallees.find? fun c =>
          (c.sym == sym) && (c.ccId == ccId) &&
          (c.target == r.target) && (c.addend == r.addend) with
      | none => false
      | some desc =>
          match ccTable.lookup ccId with
          | none => false
          | some calleeCc =>
              (r.kind == .jump26) &&
              decide (r.offset = off) &&
              ((w0 &&& 0xfc000000#32) == 0x14000000#32) &&
              (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
              arm64TailFlavorOk cc desc.flavor &&
              arm64V8To15InRegFor desc.flavor st.savedMap &&
              checkArm64TailCallTerm ccTable cc (.b 0#64) st [] (.tailCall sym ccId argVars) &&
              checkTermFreeSlots hints.blocks initFreeSlots freeSlots (.tailCall sym ccId argVars)
  | _, _ => false

/-- `remBytes`-backed equivalent of `checkArm64AtomTailJump26`. -/
@[expose] def checkArm64AtomTailJump26Rem (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (initFreeSlots : List Int)
    (off : Nat) (r : RelocSite) (w0 : BitVec 32) (st : Arm64StepState) (freeSlots : List Int)
    (remOps : List Op) (term : Term) : Bool :=
  if checkArm64AtomTailJump26AllocRem ccTable cc hints initFreeSlots off r w0 st freeSlots remOps term then
    true
  else if !hints.tailAllocCallees.isEmpty then
    false
  else
    match remOps, term with
    | [], .tailCall sym ccId argVars =>
        match hints.callees.find? fun c =>
            (c.sym == sym) && (c.ccId == ccId) &&
            (c.target == r.target) && (c.addend == r.addend) with
        | none => false
        | some desc =>
            match ccTable.lookup ccId with
            | none => false
            | some calleeCc =>
                let tailSpecOk :=
                  if hints.goFpRedZone then
                    (desc.flavor == .goInternal) &&
                    !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30) &&
                    (frameChunksNoLocalAllocas hints.chunks || decide (desc.stackNeed = 0))
                  else
                    (frameChunksNoLocalAllocas hints.chunks ||
                      decide (desc.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks)) &&
                    (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome
                (r.kind == .jump26) &&
                decide (r.offset = off) &&
                ((w0 &&& 0xfc000000#32) == 0x14000000#32) &&
                decide (desc.stackNeed ≤ hints.frameSize + hints.maxCalleeStack) &&
                tailSpecOk &&
                arm64TailFlavorOk cc desc.flavor &&
                arm64V8To15InRegFor desc.flavor st.savedMap &&
                checkArm64TailCallTerm ccTable cc (.b 0#64) st [] (.tailCall sym ccId argVars) &&
                checkTermFreeSlots hints.blocks initFreeSlots freeSlots (.tailCall sym ccId argVars)
    | _, _ => false

/-- `remBytes`-backed equivalent of `checkArm64AtomJumpTable` avoiding O(N) `atom.bytes` indexing
    and `atom.bytes.length` traversal. -/
@[expose] def checkArm64AtomJumpTableRem (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (remBytes : List (BitVec 8)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (term : Term) : Bool :=
  match term with
  | .switch scrut arms none =>
      match hints.jumpTablesExt.find? fun jt => jt.off == off with
      | none => false
      | some d =>
          match relaxableAdrpAddWords atom.relocs off w0 w1 with
          | none => false
          | some (tblRdBits, r1) =>
              match hints.dataRefs.find? fun dr =>
                  (dr.sym == d.tblSym) && (dr.symAddend == d.tblAddend) &&
                  (dr.target == r1.target) && (dr.addend == r1.addend) with
              | none => false
              | some _ =>
                  if !(decide (off % 4 = 0) && hasAtLeastBytes 24 remBytes) then false
                  else if (relocSiteAt atom.relocs (off + 8)).isSome ||
                          (relocSiteAt atom.relocs (off + 12)).isSome ||
                          (relocSiteAt atom.relocs (off + 16)).isSome ||
                          (relocSiteAt atom.relocs (off + 20)).isSome then false
                  else
                    let xTbl := Reg.fromZRBits (tblRdBits.setWidth 5)
                    let rem8 := remBytes.drop 8
                    let w2 := word32OfRem rem8
                    let rem12 := rem8.drop 4
                    let w3 := word32OfRem rem12
                    let rem16 := rem12.drop 4
                    let w4 := word32OfRem rem16
                    let w5 := word32OfRem (rem16.drop 4)
                    checkArm64AtomJumpTableTail cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                      off st scrut arms d xTbl w2 w3 w4 w5
  | _ => false

/-- Result of checking one non-relocated, non-terminator instruction in
    `checkArm64AtomBlockInsnsFastLoop`: either a 1-instruction advance (`step1`), a
    5-instruction inline stack-probe loop (`probe5`), a multi-instruction Go prologue/epilogue
    (`goMulti`), or failure (`fail`). -/
inductive NonRelocStepRes where
  | step1 (st' : Arm64StepState) (freeSlots' : List Int)
      (d64Spills' : List (Arm64Loc × Int)) (opsRest : List Op)
  | probe5 (remRest20 : List (BitVec 8)) (st' : Arm64StepState) (opsRest : List Op)
  | goMulti (extra : Nat) (remAfter : List (BitVec 8)) (st' : Arm64StepState) (freeSlots' : List Int)
  | fail

/-- Fast O(1) check rejecting malformed `SVC #0` encodings and, when `forbidTpidr = true`,
    any `SVC #0` or `MRS _, TPIDR_EL0` instruction without invoking `BEq Instr`. -/
@[expose] def checkArm64AtomBadInsn (forbidTpidr : Bool) (w : BitVec 32) : Instr → Bool
  | .system isBrk imm16 =>
      if !isBrk && imm16 == 0#16 then forbidTpidr || (w != AtomSep.svc0InstrWord) else false
  | .sysReg isRead sysreg _ =>
      if isRead && sysreg == 0x5e82#15 then forbidTpidr else false
  | _ => false

/-- O(1)-guarded wrapper around `checkArm64AtomTailBr` that only invokes it on `.br`. -/
@[expose] def checkArm64AtomTailBrFast (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (insn : Instr) (st : Arm64StepState)
    (remOps : List Op) (term : Term) : Bool :=
  match insn with
  | .br _ => checkArm64AtomTailBr ccTable cc hints off insn st remOps term
  | _ => false

/-- O(1)-guarded wrapper around `checkArm64AtomSwitch` that only invokes it on `.br`. -/
@[expose] def checkArm64AtomSwitchFast (atom : CodeAtom) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (insn : Instr) (st : Arm64StepState) (remOps : List Op) (term : Term) : Bool :=
  match insn with
  | .br _ =>
      checkArm64AtomSwitch atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
        off insn st remOps term
  | _ => false

/-- Fast single-dispatch checker for a non-relocated, non-terminator instruction.
    Dispatches once on `insn` so common instructions bypass `SelfCallOpt`, `Blr`, `SelfAdr`,
    `StackProbeFast`, all `D64` handlers, `MixedStep`, `FramePtrSetup`, and rare `NoRelocStep`
    matchers, going straight to `findArm64InsnSplitFast`. -/
@[expose] def checkArm64AtomNonRelocStepFast
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 : Bool)
    (forbidTpidr : Bool) (n curOff : Nat) (w : BitVec 32) (remRest : List (BitVec 8))
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) : NonRelocStepRes :=
  match insn with
  | .system isBrk imm16 =>
      if !isBrk && imm16 == 0#16 && (forbidTpidr || (w != AtomSep.svc0InstrWord)) then .fail
      else
        match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
        | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
        | none => .fail
  | .sysReg isRead sysreg _ =>
      if (forbidTpidr && isRead && sysreg == 0x5e82#15) || !AtomSep.instrSupportedBy hints.reqCpu insn then .fail
      else
        match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
        | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
        | none => .fail
  | .bl disp =>
      match remOps with
      | op :: opsRest =>
          match checkArm64AtomSelfCall atom ccTable cc hints curOff disp st op with
          | some st' => .step1 st' freeSlots d64Spills opsRest
          | none =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, opsRest') => .step1 st' freeSlots d64Spills opsRest'
              | none => .fail
      | [] =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, opsRest') => .step1 st' freeSlots d64Spills opsRest'
          | none => .fail
  | .blr _ =>
      match remOps with
      | op :: opsRest =>
          match checkArm64AtomBlr ccTable cc hints curOff insn st op with
          | some st' => .step1 st' freeSlots d64Spills opsRest
          | none =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, opsRest') => .step1 st' freeSlots d64Spills opsRest'
              | none => .fail
      | [] =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, opsRest') => .step1 st' freeSlots d64Spills opsRest'
          | none => .fail
  | .adr page _ _ =>
      if !page then
        match remOps with
        | op :: opsRest =>
            match checkArm64AtomSelfAdr atom cc hints curOff insn st op with
            | some st' => .step1 st' freeSlots d64Spills opsRest
            | none => .fail
        | [] => .fail
      else .fail
  | .addSubImm w op rd rn _ shift12 =>
      match w, rn with
      | .W64, .sp =>
          match op, rd, shift12 with
          | .SUB, .gpr r, true =>
              match checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest insn st remOps with
              | some (remRest20, st', opsRest) => .probe5 remRest20 st' opsRest
              | none =>
                  let goMulti? :=
                    if r == 20#5 then
                      checkArm64AtomGoMultiInsnFast atom cc curOff n remRest insn st freeSlots
                    else none
                  match goMulti? with
                  | some (extra, st', fs', remAfter) => .goMulti extra remAfter st' fs'
                  | none =>
                      match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
                      | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
                      | none =>
                          match checkArm64AtomGoFramePtrSetup cc insn st with
                          | some st' => .step1 st' freeSlots d64Spills remOps
                          | none => .fail
          | .SUB, .gpr r, false =>
              let goMulti? :=
                if r == 20#5 then
                  checkArm64AtomGoMultiInsnFast atom cc curOff n remRest insn st freeSlots
                else none
              match goMulti? with
              | some (extra, st', fs', remAfter) => .goMulti extra remAfter st' fs'
              | none =>
                  match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
                  | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
                  | none =>
                      match checkArm64AtomGoFramePtrSetup cc insn st with
                      | some st' => .step1 st' freeSlots d64Spills remOps
                      | none => .fail
          | .ADD, .gpr _, _ =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none =>
                  match checkArm64FramePtrSetup cc insn st [] with
                  | some st' => .step1 st' freeSlots d64Spills remOps
                  | none => .fail
          | _, _, _ =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
      | _, _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
          | none => .fail
  | .addSubExt w _ _ rn _ _ _ =>
      match w, rn with
      | .W64, .sp =>
          match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
          | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
          | none => .fail
      | _, _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
          | none => .fail
  | .stpSimd sz _ _ addr =>
      match sz with
      | .D64 =>
          let d64Step? :=
            if !d64Spills.isEmpty || anyBlkD64 then
              checkArm64AtomD64Prologue insn st freeSlots d64Spills
            else
              match checkArm64AtomStpD64Spill insn st freeSlots with
              | some (st', fs') => some (st', fs', d64Spills)
              | none => checkArm64AtomD64Prologue insn st freeSlots d64Spills
          match d64Step? with
          | some (st', fs', d64') => .step1 st' fs' d64' remOps
          | none =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
      | _ =>
          match addr with
          | .Offset .sp _ | .UnscaledOffset .sp _ =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
          | _ =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
              | none => .fail
  | .ldpSimd sz _ _ addr =>
      match sz with
      | .D64 =>
          let d64Step? :=
            if !d64Spills.isEmpty || anyBlkD64 then
              checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills
            else
              match checkArm64AtomLdpD64Reload insn st freeSlots with
              | some (st', fs') => some (st', fs', d64Spills)
              | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills
          match d64Step? with
          | some (st', fs', d64') => .step1 st' fs' d64' remOps
          | none =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
      | _ =>
          match addr with
          | .Offset .sp _ | .UnscaledOffset .sp _ =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
          | _ =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
              | none => .fail
  | .strSimd sz _ addr =>
      match sz with
      | .D64 =>
          match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
          | some (st', fs', d64') => .step1 st' fs' d64' remOps
          | none =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
      | _ =>
          match addr with
          | .Offset .sp _ | .UnscaledOffset .sp _ =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
          | _ =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
              | none => .fail
  | .ldrSimd sz _ addr =>
      match sz with
      | .D64 =>
          match checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills with
          | some (st', fs', d64') => .step1 st' fs' d64' remOps
          | none =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
      | _ =>
          match addr with
          | .Offset .sp _ | .UnscaledOffset .sp _ =>
              match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
          | _ =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
              | none => .fail
  | .stp w _ _ _ =>
      match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
      | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
      | none =>
          match w with
          | .W64 =>
              match checkArm64AtomMixedStep cc localBaseOff insn st freeSlots remOps with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
          | .W32 => .fail
  | .ldp w signed _ _ _ =>
      match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
      | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
      | none =>
          match w, signed with
          | .W64, false =>
              match checkArm64AtomMixedStep cc localBaseOff insn st freeSlots remOps with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail
          | _, _ => .fail
  | .str _ _ addr =>
      match addr with
      | .Offset .sp _ | .UnscaledOffset .sp _ | .PreIndex .sp _ | .PostIndex .sp _ =>
          match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
          | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
          | none => .fail
      | _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
          | none => .fail
  | .ldr _ _ _ _ addr =>
      match addr with
      | .Offset .sp _ | .UnscaledOffset .sp _ | .PostIndex .sp _ =>
          match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
          | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
          | none => .fail
      | _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
          | none => .fail
  | .stxr _ _ _ _ _ =>
      match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
      | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
      | none => .fail
  | .moveWide w op rd _ _ =>
      match w, op, rd with
      | .W64, .MOVZ, .gpr r =>
          let goMulti? :=
            if r == 27#5 then
              checkArm64AtomGoMultiInsnFast atom cc curOff n remRest insn st freeSlots
            else none
          match goMulti? with
          | some (extra, st', fs', remAfter) => .goMulti extra remAfter st' fs'
          | none =>
              match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
              | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
              | none => .fail
      | _, .MOVK, _ =>
          match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
          | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
          | none => .fail
      | _, _, _ =>
          match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
          | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
          | none => .fail
  | _ =>
      if !AtomSep.instrSupportedBy hints.reqCpu insn then .fail
      else
        match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
        | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
        | none => .fail

/-- Inner linear-time checker for a single block's instruction stream from `curOff` for `count`
    4-byte instructions, threading `prevW?`, `remBytes = atom.bytes.drop curOff`, hoisted per-atom
    tables, and `forbidTpidr` (when `true`, simultaneously certifies `checkAtomNoTpidrBlockInsnsSlow`
    in a single pass with zero extra decoding). -/
@[expose] def checkArm64AtomBlockInsnsFastLoop (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool) (term : Term) :
    Nat → Nat → Option (BitVec 32) → List (BitVec 8) → Arm64StepState → List Int →
      List (Arm64Loc × Int) → List Op → Bool
  | 0, curOff, _, _, st, freeSlots, d64Spills, remOps =>
      checkArm64Fallthrough mcfg0 entryLocs blkSpOff blkSaved blkRetState
        (BitVec.ofNat 64 curOff) st remOps term &&
      checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
      checkTermD64Spills hints.blocks d64Spills term
  | n + 1, curOff, prevW?, remBytes, st, freeSlots, d64Spills, remOps =>
      match relocSiteAt atom.relocs curOff with
      | some r =>
          let w0 := word32OfRem remBytes
          let rem4 := remBytes.drop 4
          let w1 := word32OfRem rem4
          if r.kind == .jump26 then
            (n == 0) &&
            d64Spills.isEmpty &&
            checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots
              curOff r w0 st freeSlots remOps term
          else if r.kind == .adrpHi21 then
            if (n == 5) && remOps.isEmpty &&
               checkArm64AtomJumpTableRem atom cc hints mcfg0
                 entryLocs blkSpOff blkSaved blkRetState curOff remBytes w0 w1 st term then
              checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
              checkTermD64Spills hints.blocks d64Spills term
            else
              match checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW? w0 w1 st remOps with
              | some (st', opsRest) =>
                  checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                    entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                    n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
              | none =>
                  match n, remOps with
                  | n' + 1, op :: opsRest =>
                      match checkArm64AtomAdrpAddRem atom cc hints curOff r remBytes w0 w1 st op with
                      | some st' =>
                          checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                            entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                            n' (curOff + 8) (some w1) (rem4.drop 4) st' freeSlots d64Spills opsRest
                      | none => false
                  | _, _ => false
          else if r.kind == .addLo12 then
            match checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW? w0 w1 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                  entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW? w0 w1 st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                      n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
                | none => false
          else if (lo12RelocScale? r.kind).isSome then
            match checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW? w0 w1 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                  entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW? w0 w1 st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                      n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
                | none =>
                    match checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW? w0 w1 st remOps with
                    | some (st', opsRest) =>
                        checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                          entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                          n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
                    | none => false
          else if r.kind == .adrGotPage then
            match checkArm64AtomAdrpGotRem atom cc hints curOff r prevW? w0 w1 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                  entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW? w0 w1 st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                      n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
                | none =>
                    match n with
                    | n' + 1 =>
                        match checkArm64AtomGotPairRem atom cc hints curOff w0 w1 st remOps with
                        | some (st', opsRest) =>
                            checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                              entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                              n' (curOff + 8) (some w1) (rem4.drop 4) st' freeSlots d64Spills opsRest
                        | none => false
                    | 0 => false
          else if r.kind == .ld64GotLo12Nc then
            match checkArm64AtomGotLdrRem atom cc hints curOff r prevW? w0 w1 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                  entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW? w0 w1 st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                      n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
                | none => false
          else if r.kind == .tlsdescAdrPage21 then
            match n, remOps with
            | n' + 3, op :: opsRest =>
                match checkArm64AtomTlsDesc atom cc hints curOff st op with
                | some st' =>
                    let rem12 := remBytes.drop 12
                    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                      n' (curOff + 16) (some (word32OfRem rem12)) (rem12.drop 4)
                      st' freeSlots d64Spills opsRest
                | none => false
            | _, _ => false
          else
            match checkArm64AtomCall26OpsRem ccTable cc hints curOff r w0 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                  entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some w0) rem4 st' freeSlots d64Spills opsRest
            | none => false
      | none =>
          match remBytes with
          | b0 :: b1 :: b2 :: b3 :: remRest =>
              let w : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
              match _root_.Arm64.decode w with
              | none => false
              | some insn =>
                  match n with
                  | 0 =>
                      if checkArm64AtomBadInsn forbidTpidr w insn then false
                      else if checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term then
                        permSlots freeSlots initFreeSlots && d64Spills.isEmpty
                      else if checkArm64AtomSwitchFast atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                          curOff insn st remOps term then
                        checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
                        checkTermD64Spills hints.blocks d64Spills term
                      else if checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                          (BitVec.ofNat 64 curOff) insn st remOps term then
                        checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
                        checkTermD64Spills hints.blocks d64Spills term
                      else
                        match checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
                            forbidTpidr 0 curOff w remRest insn st freeSlots d64Spills remOps with
                        | .step1 st' fs' d64' opsRest =>
                            checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                              entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                              0 (curOff + 4) (some w) remRest st' fs' d64' opsRest
                        | .probe5 _ _ _ => false
                        | .goMulti _ _ _ _ => false
                        | .fail => false
                  | m + 1 =>
                      match checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
                          forbidTpidr (m + 1) curOff w remRest insn st freeSlots d64Spills remOps with
                      | .step1 st' fs' d64' opsRest =>
                          checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                            entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                            (m + 1) (curOff + 4) (some w) remRest st' fs' d64' opsRest
                      | .probe5 remRest20 st' opsRest =>
                          match m with
                          | n' + 3 =>
                              checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                                entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                                n' (curOff + 20) none remRest20 st' freeSlots d64Spills opsRest
                          | _ => false
                      | .goMulti extra remAfter st' fs' =>
                          match extra, m with
                          | 1, n' =>
                              checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                                entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                                n' (curOff + 8) none remAfter st' fs' d64Spills remOps
                          | 2, n' + 1 =>
                              checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                                entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                                n' (curOff + 12) none remAfter st' fs' d64Spills remOps
                          | 3, n' + 2 =>
                              checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                                entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                                n' (curOff + 16) none remAfter st' fs' d64Spills remOps
                          | 4, n' + 3 =>
                              checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
                                entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
                                n' (curOff + 20) none remAfter st' fs' d64Spills remOps
                          | _, _ => false
                      | .fail => false
          | _ => false

/-- Linear-time checker for a single block's instruction stream from `curOff` for `count` 4-byte
    instructions, threading `remBytes = atom.bytes.drop curOff` and hoisted block-lookup /
    local-frame-base parameters to avoid quadratic `List` indexing in kernel reduction. -/
@[expose] def checkArm64AtomBlockInsnsFast (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (term : Term)
    (count curOff : Nat) (remBytes : List (BitVec 8)) (st : Arm64StepState)
    (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) : Bool :=
  checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
    entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 false term
    count curOff none remBytes st freeSlots d64Spills remOps

/-- Check a single block's instruction stream with hoisted per-atom block tables and configurable
    `forbidTpidr` enforcement. -/
@[expose] def checkArm64AtomBlockInsnsWith (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool) (term : Term)
    (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) : Bool :=
  if count == 0 then
    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr
      term 0 curOff none [] st freeSlots d64Spills remOps
  else if !decide (curOff % 4 = 0) then false
  else if 4 ≤ curOff then
    let prevRem := atom.bytes.drop (curOff - 4)
    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr
      term count curOff (some (word32OfRem prevRem)) (prevRem.drop 4) st freeSlots d64Spills remOps
  else
    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr
      term count curOff none (atom.bytes.drop curOff) st freeSlots d64Spills remOps

/-- Check a single block's instruction stream from `curOff` for `count` 4-byte instructions. -/
@[expose] def checkArm64AtomBlockInsns (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (term : Term)
    (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) : Bool :=
  if count == 0 then
    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
      (hints.blocks.any fun b => !b.d64Spills.isEmpty)
      false term 0 curOff none [] st freeSlots d64Spills remOps
  else if !decide (curOff % 4 = 0) then false
  else if 4 ≤ curOff then
    let prevRem := atom.bytes.drop (curOff - 4)
    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
      (hints.blocks.any fun b => !b.d64Spills.isEmpty)
      false term count curOff (some (word32OfRem prevRem)) (prevRem.drop 4) st freeSlots d64Spills remOps
  else
    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
      (hints.blocks.any fun b => !b.d64Spills.isEmpty)
      false term count curOff none (atom.bytes.drop curOff) st freeSlots d64Spills remOps

/-- Check one block `(blkHint, blk)` against `atom` (rejecting segment `stop` blocks). -/
@[expose] def checkArm64AtomBlock (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (h : Arm64AtomBlockHint) (blk : V4Block) : Bool :=
  if h.dead then
    !h.stop && blk.ops.isEmpty && (match blk.term with | .unreachable => true | _ => false)
  else if h.stop then
    false
  else
    let st0 : Arm64StepState :=
      { locMap := h.entryLocs
        spOffset := h.spOff
        savedMap := h.saved
        retState := h.retState
        spills := hints.spills }
    match checkArm64AtomUndefLocs cc h.undefLocs st0 blk.ops with
    | none => false
    | some (st1, ops1) =>
        checkArm64AtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots blk.term
          h.insnsLen h.off st1 h.freeSlots h.d64Spills ops1

/-- Check one segment block `(blkHint, blk)` against `atom`, allowing `stop = true` boundary blocks. -/
@[expose] def checkArm64AtomSegmentBlock (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (h : Arm64AtomBlockHint) (blk : V4Block) : Bool :=
  if h.dead then
    !h.stop && blk.ops.isEmpty && (match blk.term with | .unreachable => true | _ => false)
  else if h.stop then
    (h.insnsLen == 0) && blk.ops.isEmpty && h.d64Spills.isEmpty &&
      (match blk.term with
       | .ret retVars => retVars.all (fun v => decide (v < blk.params.length))
       | _ => false)
  else
    let st0 : Arm64StepState :=
      { locMap := h.entryLocs
        spOffset := h.spOff
        savedMap := h.saved
        retState := h.retState
        spills := hints.spills }
    match checkArm64AtomUndefLocs cc h.undefLocs st0 blk.ops with
    | none => false
    | some (st1, ops1) =>
        checkArm64AtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots blk.term
          h.insnsLen h.off st1 h.freeSlots h.d64Spills ops1

/-- Zip-check all blocks `(hints.blocks[i], fn.blocks[i])`. -/
@[expose] def checkArm64AtomBlocksAux (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) : List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
      checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots h b &&
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs
  | _, _ => false

/-- Whole-atom header check for a resolved entry calling convention `cc` at `entryOff`,
    allowing non-baseline `hints.reqCpu` optional ISA extensions. -/
@[expose] def checkArm64AtomHeaderForAtCpu (entryOff : Nat) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  !hints.goFpRedZone &&
  decide (Nat.max atom.align 4 % 4 = 0) &&
  decide (hints.frameSize % 16 = 0) &&
  decide (hints.frameSize = frameChunksBytes hints.chunks) &&
  decide (hints.frameSize ≤ 2 ^ 64) &&
  checkFrameChunksAllocasAux 0 hints.chunks fn.allocas &&
  checkSpillDescs hints.frameSize hints.chunks hints.spills &&
  !cc.callerReturnSlot &&
  decide (cc.stackAlign = 16) &&
  arm64LocsNodup cc.argLocs &&
  (hints.blocks.length == fn.blocks.length) &&
  (match hints.blocks[fn.entry]?, fn.blocks[fn.entry]? with
   | some eh, some eb =>
       !eh.dead &&
       (eh.off == entryOff) &&
       (eb.params.length == cc.argLocs.length) &&
       arm64LocMapEq eh.entryLocs (@LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs) &&
       decide (eh.spOff = 0) &&
       arm64SavedMapEq eh.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
       SavedLocState.beq eh.retState .inReg &&
       permSlots eh.freeSlots initFreeSlots &&
       eh.d64Spills.isEmpty
   | _, _ => false)

/-- Whole-atom header check for a resolved entry calling convention `cc` at `entryOff`
    (baseline ARMv8.0-A: enforces `hints.reqCpu == .baseline` while preserving the 12-conjunct
    structure expected by structural header proofs). -/
@[expose] def checkArm64AtomHeaderForAt (entryOff : Nat) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  !hints.goFpRedZone &&
  decide (Nat.max atom.align 4 % 4 = 0) &&
  decide (hints.frameSize % 16 = 0) &&
  decide (hints.frameSize = frameChunksBytes hints.chunks) &&
  decide (hints.frameSize ≤ 2 ^ 64 ∧ (hints.reqCpu == .baseline) = true) &&
  checkFrameChunksAllocasAux 0 hints.chunks fn.allocas &&
  checkSpillDescs hints.frameSize hints.chunks hints.spills &&
  !cc.callerReturnSlot &&
  decide (cc.stackAlign = 16) &&
  arm64LocsNodup cc.argLocs &&
  (hints.blocks.length == fn.blocks.length) &&
  (match hints.blocks[fn.entry]?, fn.blocks[fn.entry]? with
   | some eh, some eb =>
       !eh.dead &&
       (eh.off == entryOff) &&
       (eb.params.length == cc.argLocs.length) &&
       arm64LocMapEq eh.entryLocs (@LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs) &&
       decide (eh.spOff = 0) &&
       arm64SavedMapEq eh.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
       SavedLocState.beq eh.retState .inReg &&
       permSlots eh.freeSlots initFreeSlots &&
       eh.d64Spills.isEmpty
   | _, _ => false)

/-- Whole-atom header check for a resolved entry calling convention `cc` at offset `+0`,
    allowing non-baseline `hints.reqCpu` optional ISA extensions. -/
@[expose] def checkArm64AtomHeaderForCpu (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  !hints.goFpRedZone &&
  decide (Nat.max atom.align 4 % 4 = 0) &&
  decide (hints.frameSize % 16 = 0) &&
  decide (hints.frameSize = frameChunksBytes hints.chunks) &&
  decide (hints.frameSize ≤ 2 ^ 64) &&
  checkFrameChunksAllocasAux 0 hints.chunks fn.allocas &&
  checkSpillDescs hints.frameSize hints.chunks hints.spills &&
  !cc.callerReturnSlot &&
  decide (cc.stackAlign = 16) &&
  arm64LocsNodup cc.argLocs &&
  (hints.blocks.length == fn.blocks.length) &&
  (match hints.blocks[fn.entry]?, fn.blocks[fn.entry]? with
   | some eh, some eb =>
       !eh.dead &&
       (eh.off == 0) &&
       (eb.params.length == cc.argLocs.length) &&
       arm64LocMapEq eh.entryLocs (@LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs) &&
       decide (eh.spOff = 0) &&
       arm64SavedMapEq eh.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
       SavedLocState.beq eh.retState .inReg &&
       permSlots eh.freeSlots initFreeSlots &&
       eh.d64Spills.isEmpty
   | _, _ => false)

/-- Whole-atom header check for a resolved entry calling convention `cc` at offset `+0`
    (baseline ARMv8.0-A: enforces `hints.reqCpu == .baseline` while preserving the 12-conjunct
    structure expected by structural header proofs). -/
@[expose] def checkArm64AtomHeaderFor (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  !hints.goFpRedZone &&
  decide (Nat.max atom.align 4 % 4 = 0) &&
  decide (hints.frameSize % 16 = 0) &&
  decide (hints.frameSize = frameChunksBytes hints.chunks) &&
  decide (hints.frameSize ≤ 2 ^ 64 ∧ (hints.reqCpu == .baseline) = true) &&
  checkFrameChunksAllocasAux 0 hints.chunks fn.allocas &&
  checkSpillDescs hints.frameSize hints.chunks hints.spills &&
  !cc.callerReturnSlot &&
  decide (cc.stackAlign = 16) &&
  arm64LocsNodup cc.argLocs &&
  (hints.blocks.length == fn.blocks.length) &&
  (match hints.blocks[fn.entry]?, fn.blocks[fn.entry]? with
   | some eh, some eb =>
       !eh.dead &&
       (eh.off == 0) &&
       (eb.params.length == cc.argLocs.length) &&
       arm64LocMapEq eh.entryLocs (@LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs) &&
       decide (eh.spOff = 0) &&
       arm64SavedMapEq eh.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
       SavedLocState.beq eh.retState .inReg &&
       permSlots eh.freeSlots initFreeSlots &&
       eh.d64Spills.isEmpty
   | _, _ => false)

theorem checkArm64AtomHeaderForAt_iff_cpu (entryOff : Nat) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) :
    checkArm64AtomHeaderForAt entryOff atom cc hints fn = true ↔
      (hints.reqCpu == .baseline) = true ∧ checkArm64AtomHeaderForAtCpu entryOff atom cc hints fn = true := by
  unfold checkArm64AtomHeaderForAt checkArm64AtomHeaderForAtCpu
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, hCpu⟩⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨hCpu, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩⟩
  · rintro ⟨hCpu, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, hCpu⟩⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩

theorem checkArm64AtomHeaderFor_iff_cpu (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) :
    checkArm64AtomHeaderFor atom cc hints fn = true ↔
      (hints.reqCpu == .baseline) = true ∧ checkArm64AtomHeaderForCpu atom cc hints fn = true := by
  unfold checkArm64AtomHeaderFor checkArm64AtomHeaderForCpu
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, hCpu⟩⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨hCpu, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩⟩
  · rintro ⟨hCpu, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, hCpu⟩⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩

theorem checkArm64AtomNoRelocStep_eq_baseline
    (cc : CallConv Arm64Loc) (localBaseOff? : Option Int) (insn : _root_.Arm64.Instr)
    (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op)
    (reqCpu : _root_.Arm64.CpuProfile)
    (hBase : AtomSep.instrSupportedBy .baseline insn = true) :
    checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps reqCpu =
      checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps .baseline := by
  unfold checkArm64AtomNoRelocStep
  rw [hBase, AtomSep.instrSupportedBy_of_baseline hBase reqCpu]

/-- Whole-atom header check for Go `ABIInternal` functions using Go's `-8(sp)` frame-pointer
    red zone (`hints.goFpRedZone = true`). -/
@[expose] def checkArm64AtomGoHeaderFor (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  let initFreeSlots := frameChunksInitSlots hints.frameBaseOff hints.chunks
  (hints.reqCpu == .baseline) &&
  hints.goFpRedZone &&
  decide (Nat.max atom.align 4 % 4 = 0) &&
  decide (hints.frameSize % 16 = 0) &&
  decide (hints.frameSize = frameChunksBytes hints.chunks) &&
  decide (hints.frameSize + hints.redZoneBytes ≤ 2 ^ 64) &&
  checkFrameChunksAllocasAux 0 hints.chunks fn.allocas &&
  checkSpillDescsAt hints.frameBaseOff hints.chunks hints.spills &&
  !cc.callerReturnSlot &&
  decide (cc.stackAlign = 16) &&
  arm64LocsNodup cc.argLocs &&
  (hints.blocks.length == fn.blocks.length) &&
  (match hints.blocks[fn.entry]?, fn.blocks[fn.entry]? with
   | some eh, some eb =>
       !eh.dead &&
       (eh.off == 0) &&
       (eb.params.length == cc.argLocs.length) &&
       arm64LocMapEq eh.entryLocs (@LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs) &&
       decide (eh.spOff = 0) &&
       arm64SavedMapEq eh.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
       SavedLocState.beq eh.retState .inReg &&
       permSlots eh.freeSlots initFreeSlots &&
       eh.d64Spills.isEmpty
   | _, _ => false)

/-- Sharded header check for Go `ABIInternal` `-8(sp)` red-zone atoms. -/
@[expose] def checkArm64AtomGoHeader (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc => checkArm64AtomGoHeaderFor atom cc hints fn

/-- Sharded block-range checker for Go `-8(sp)` red-zone atoms over `[start, start + count)`. -/
@[expose] def checkArm64AtomGoBlocksSlice (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (start count : Nat) : Bool :=
  checkArm64AtomBlocksAux atom ccTable cc hints
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots hints.frameBaseOff hints.chunks)
    ((hints.blocks.drop start).take count)
    ((fn.blocks.drop start).take count)

/-- Whole-atom header check at `hints.entryOff` for sharded `decide +kernel` checking
    (allowing non-baseline `hints.reqCpu`). -/
@[expose] def checkArm64AtomHeaderAtCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc => checkArm64AtomHeaderForAtCpu hints.entryOff atom cc hints fn

/-- Whole-atom header check at `hints.entryOff` for sharded `decide +kernel` checking. -/
@[expose] def checkArm64AtomHeaderAt (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc => checkArm64AtomHeaderForAt hints.entryOff atom cc hints fn

/-- Whole-atom header check for sharded `decide +kernel` checking (allowing non-baseline `hints.reqCpu`). -/
@[expose] def checkArm64AtomHeaderCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc => checkArm64AtomHeaderForCpu atom cc hints fn

/-- Whole-atom header check (alignment, frame layout, allocas, spills, entry ABI & entry block)
    for sharded `decide +kernel` checking of large atoms. -/
@[expose] def checkArm64AtomHeader (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc => checkArm64AtomHeaderFor atom cc hints fn

/-- Sharded block-range checker for `[start, start + count)` of `(hints.blocks, fn.blocks)`. -/
@[expose] def checkArm64AtomBlocksSlice (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (start count : Nat) : Bool :=
  checkArm64AtomBlocksAux atom ccTable cc hints
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    ((hints.blocks.drop start).take count)
    ((fn.blocks.drop start).take count)

/-- Zip-check all segment blocks `(hints.blocks[i], fn.blocks[i])`. -/
@[expose] def checkArm64AtomSegmentBlocksAux (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) : List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
      checkArm64AtomSegmentBlock atom ccTable cc hints mcfg0 initFreeSlots h b &&
      checkArm64AtomSegmentBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs
  | _, _ => false

/-- Decidable check that every non-dead, non-stop block in a segment ends in a jump, switch, or
    `unreachable` (never executing a function-level `RET` or tail-call). -/
@[expose] def checkArm64SegmentNoNonStopExitAux : List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
      (if h.dead || h.stop then true
       else match b.term with
         | .br _ _ | .condBr _ _ _ _ _ | .switch _ _ _ | .unreachable => true
         | _ => false) &&
      checkArm64SegmentNoNonStopExitAux hs bs
  | _, _ => false

/-- Decidable check that a segment has no `stop` blocks. -/
@[expose] def checkArm64SegmentNoStop (hints : Arm64AtomHints) : Bool :=
  hints.blocks.all fun h => !h.stop

/-- Mid-atom segment `decide +kernel`-reducible Cert 1 checker for placement-generic `CodeAtom`s.
    Allows `fn.entry` to begin at any offset/frame state and allows `stop = true` boundary blocks. -/
@[expose] def checkArm64AtomSegment (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      (hints.reqCpu == .baseline) &&
      !hints.goFpRedZone &&
      decide (Nat.max atom.align 4 % 4 = 0) &&
      decide (hints.frameSize % 16 = 0) &&
      decide (hints.frameSize = frameChunksBytes hints.chunks) &&
      decide (hints.frameSize ≤ 2 ^ 64) &&
      checkFrameChunksAllocasAux 0 hints.chunks fn.allocas &&
      checkSpillDescs hints.frameSize hints.chunks hints.spills &&
      !cc.callerReturnSlot &&
      decide (cc.stackAlign = 16) &&
      (hints.blocks.length == fn.blocks.length) &&
      hints.tailAllocCallees.isEmpty &&
      hints.indCalleesExt.isEmpty &&
      hints.tailAllocIndCallees.isEmpty &&
      hints.jumpTablesExt.isEmpty &&
      (match hints.blocks[fn.entry]?, fn.blocks[fn.entry]? with
       | some eh, some _ => !eh.dead && !eh.stop
       | _, _ => false) &&
      checkArm64AtomSegmentBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hints.blocks fn.blocks

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for placement-generic `CodeAtom`s
    entering at an explicit byte offset `entryOff`, allowing non-baseline `hints.reqCpu`. -/
@[expose] def checkArm64AtomAtOffCpu (entryOff : Nat) (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      checkArm64AtomHeaderForAtCpu entryOff atom cc hints fn &&
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hints.blocks fn.blocks

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for placement-generic `CodeAtom`s
    entering at `hints.entryOff`, allowing non-baseline `hints.reqCpu`. -/
@[expose] def checkArm64AtomAtCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  checkArm64AtomAtOffCpu hints.entryOff atom ccTable hints fn

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for placement-generic `CodeAtom`s,
    allowing non-baseline `hints.reqCpu`. -/
@[expose] def checkArm64AtomCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      checkArm64AtomHeaderForCpu atom cc hints fn &&
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hints.blocks fn.blocks

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for placement-generic `CodeAtom`s
    entering at an explicit byte offset `entryOff`. -/
@[expose] def checkArm64AtomAtOff (entryOff : Nat) (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      checkArm64AtomHeaderForAt entryOff atom cc hints fn &&
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hints.blocks fn.blocks

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for placement-generic `CodeAtom`s
    entering at `hints.entryOff` (e.g. `+4` behind a 4-byte KCFI type-hash word). -/
@[expose] def checkArm64AtomAt (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  checkArm64AtomAtOff hints.entryOff atom ccTable hints fn

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for placement-generic `CodeAtom`s. -/
@[expose] def checkArm64Atom (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      checkArm64AtomHeaderFor atom cc hints fn &&
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hints.blocks fn.blocks

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for Go `ABIInternal` atoms using
    Go's `-8(sp)` frame-pointer red zone (`hints.goFpRedZone = true`). -/
@[expose] def checkArm64AtomGo (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots hints.frameBaseOff hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      checkArm64AtomGoHeaderFor atom cc hints fn &&
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hints.blocks fn.blocks

/-- If `checkArm64AtomBlocksAux` succeeds on `(hs, bs)`, the two lists have equal length. -/
theorem checkArm64AtomBlocksAux_length_eq (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      hs.length = bs.length
  | [], [], _ => rfl
  | _ :: hs, _ :: bs, h => by
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at h
      simpa using congrArg Nat.succ
        (checkArm64AtomBlocksAux_length_eq atom ccTable cc hints mcfg0 initFreeSlots hs bs h.2)
  | [], _ :: _, h => by simp [checkArm64AtomBlocksAux] at h
  | _ :: _, [], h => by simp [checkArm64AtomBlocksAux] at h

/-- Split `checkArm64AtomBlocksAux` across list concatenation when the prefixes have equal length. -/
theorem checkArm64AtomBlocksAux_append (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) :
    ∀ (hs1 hs2 : List Arm64AtomBlockHint) (bs1 bs2 : List V4Block),
      hs1.length = bs1.length →
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots (hs1 ++ hs2) (bs1 ++ bs2) =
        (checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs1 bs1 &&
         checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs2 bs2)
  | [], hs2, [], bs2, _ => by simp [checkArm64AtomBlocksAux]
  | h :: hs1, hs2, b :: bs1, bs2, hLen => by
      simp only [List.cons_append, checkArm64AtomBlocksAux, Bool.and_assoc]
      congr 1
      exact checkArm64AtomBlocksAux_append atom ccTable cc hints mcfg0 initFreeSlots hs1 hs2 bs1 bs2
        (Nat.succ.inj hLen)
  | [], _, _ :: _, _, hLen => by simp at hLen
  | _ :: _, _, [], _, hLen => by simp at hLen

/-- Combine two verified block-slice checks into a single `checkArm64AtomBlocksAux` proof. -/
theorem checkArm64AtomBlocksAux_of_append (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    (hs1 hs2 : List Arm64AtomBlockHint) (bs1 bs2 : List V4Block)
    (h1 : checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs1 bs1 = true)
    (h2 : checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs2 bs2 = true) :
    checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots (hs1 ++ hs2) (bs1 ++ bs2) = true := by
  have hLen := checkArm64AtomBlocksAux_length_eq atom ccTable cc hints mcfg0 initFreeSlots hs1 bs1 h1
  rw [checkArm64AtomBlocksAux_append atom ccTable cc hints mcfg0 initFreeSlots hs1 hs2 bs1 bs2 hLen,
    h1, h2]
  rfl

/-- Assemble a whole-atom `checkArm64Atom` certificate from `checkArm64AtomHeader` and a
    (potentially sharded) `checkArm64AtomBlocksAux` proof. -/
theorem checkArm64Atom_of_header_and_blocksAux (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeader atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksAux atom ccTable cc hints
      (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
      hints.blocks fn.blocks = true) :
    checkArm64Atom atom ccTable hints fn = true := by
  unfold checkArm64Atom
  unfold checkArm64AtomHeader at hHdr
  simp only [hcc] at hHdr ⊢
  exact (Bool.and_eq_true _ _).mpr ⟨hHdr, hBlks⟩

/-- Combine two adjacent checked block slices `[start, start + m)` and `[start + m, start + m + n)`
    into `[start, start + m + n)`. -/
theorem checkArm64AtomBlocksSlice_append (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn) (start m n : Nat)
    (h1 : checkArm64AtomBlocksSlice atom ccTable cc hints fn start m = true)
    (h2 : checkArm64AtomBlocksSlice atom ccTable cc hints fn (start + m) n = true) :
    checkArm64AtomBlocksSlice atom ccTable cc hints fn start (m + n) = true := by
  have hAuxAppend : ∀ (hs1 hs2 : List Arm64AtomBlockHint) (bs1 bs2 : List V4Block),
      checkArm64AtomBlocksAux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) hs1 bs1 = true →
      checkArm64AtomBlocksAux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) hs2 bs2 = true →
      checkArm64AtomBlocksAux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) (hs1 ++ hs2) (bs1 ++ bs2) = true := by
    intro hs1 hs2 bs1 bs2
    induction hs1 generalizing bs1 with
    | nil =>
        cases bs1 with
        | nil => intro _ hb2; exact hb2
        | cons _ _ => intro hb1; simp [checkArm64AtomBlocksAux] at hb1
    | cons h hs ih =>
        cases bs1 with
        | nil => intro hb1; simp [checkArm64AtomBlocksAux] at hb1
        | cons b bs =>
            intro hb1 hb2
            simp only [checkArm64AtomBlocksAux, List.cons_append, Bool.and_eq_true] at hb1 ⊢
            exact ⟨hb1.1, ih bs hb1.2 hb2⟩
  have hTakeDrop : ∀ {α : Type} (xs : List α),
      (xs.drop start).take (m + n) = (xs.drop start).take m ++ (xs.drop (start + m)).take n := by
    intro α xs
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  unfold checkArm64AtomBlocksSlice at h1 h2 ⊢
  rw [hTakeDrop hints.blocks, hTakeDrop fn.blocks]
  exact hAuxAppend _ _ _ _ h1 h2

/-- A full slice `[0, hints.blocks.length)` coincides with `checkArm64AtomBlocksAux` when
    `hints.blocks.length = fn.blocks.length`. -/
theorem checkArm64AtomBlocksSlice_full (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (hLen : hints.blocks.length = fn.blocks.length) :
    checkArm64AtomBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length =
      checkArm64AtomBlocksAux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        hints.blocks fn.blocks := by
  unfold checkArm64AtomBlocksSlice
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length]

/-- Reassemble `checkArm64AtomAt` from `checkArm64AtomHeaderAt` and a full `checkArm64AtomBlocksSlice`. -/
theorem checkArm64AtomAt_of_header_and_blocks (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderAt atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomAt atom ccTable hints fn = true := by
  unfold checkArm64AtomHeaderAt at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderForAt at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomAt checkArm64AtomAtOff
  rw [hcc, Bool.and_eq_true]
  refine ⟨hHdr, ?_⟩
  rwa [← checkArm64AtomBlocksSlice_full atom ccTable cc hints fn hLen]

/-- Reassemble `checkArm64AtomAtCpu` from `checkArm64AtomHeaderAtCpu` and a full `checkArm64AtomBlocksSlice`. -/
theorem checkArm64AtomAtCpu_of_header_and_blocks (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderAtCpu atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomAtCpu atom ccTable hints fn = true := by
  unfold checkArm64AtomHeaderAtCpu at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderForAtCpu at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomAtCpu checkArm64AtomAtOffCpu
  rw [hcc, Bool.and_eq_true]
  refine ⟨hHdr, ?_⟩
  rwa [← checkArm64AtomBlocksSlice_full atom ccTable cc hints fn hLen]

/-- Reassemble `checkArm64Atom` from `checkArm64AtomHeader` and a full `checkArm64AtomBlocksSlice`. -/
theorem checkArm64Atom_of_header_and_blocks (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeader atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64Atom atom ccTable hints fn = true := by
  unfold checkArm64AtomHeader at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderFor at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64Atom
  rw [hcc, Bool.and_eq_true]
  refine ⟨hHdr, ?_⟩
  rwa [← checkArm64AtomBlocksSlice_full atom ccTable cc hints fn hLen]

/-- Reassemble `checkArm64AtomCpu` from `checkArm64AtomHeaderCpu` and a full `checkArm64AtomBlocksSlice`. -/
theorem checkArm64AtomCpu_of_header_and_blocks (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderCpu atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomCpu atom ccTable hints fn = true := by
  unfold checkArm64AtomHeaderCpu at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderForCpu at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomCpu
  rw [hcc, Bool.and_eq_true]
  refine ⟨hHdr, ?_⟩
  rwa [← checkArm64AtomBlocksSlice_full atom ccTable cc hints fn hLen]

/-- Combine two adjacent checked Go block slices `[start, start + m)` and
    `[start + m, start + m + n)` into `[start, start + m + n)`. -/
theorem checkArm64AtomGoBlocksSlice_append (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn) (start m n : Nat)
    (h1 : checkArm64AtomGoBlocksSlice atom ccTable cc hints fn start m = true)
    (h2 : checkArm64AtomGoBlocksSlice atom ccTable cc hints fn (start + m) n = true) :
    checkArm64AtomGoBlocksSlice atom ccTable cc hints fn start (m + n) = true := by
  have hTakeDrop : ∀ {α : Type} (xs : List α),
      (xs.drop start).take (m + n) = (xs.drop start).take m ++ (xs.drop (start + m)).take n := by
    intro α xs
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  unfold checkArm64AtomGoBlocksSlice at h1 h2 ⊢
  rw [hTakeDrop hints.blocks, hTakeDrop fn.blocks]
  exact checkArm64AtomBlocksAux_of_append atom ccTable cc hints
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots hints.frameBaseOff hints.chunks) _ _ _ _ h1 h2

/-- A full Go block slice `[0, hints.blocks.length)` coincides with `checkArm64AtomBlocksAux`
    when `hints.blocks.length = fn.blocks.length`. -/
theorem checkArm64AtomGoBlocksSlice_full (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (hLen : hints.blocks.length = fn.blocks.length) :
    checkArm64AtomGoBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length =
      checkArm64AtomBlocksAux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots hints.frameBaseOff hints.chunks)
        hints.blocks fn.blocks := by
  unfold checkArm64AtomGoBlocksSlice
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length]

/-- Reassemble `checkArm64AtomGo` from `checkArm64AtomGoHeaderFor` and a full
    `checkArm64AtomGoBlocksSlice`. -/
theorem checkArm64AtomGo_of_headerFor_and_blocksAux (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomGoHeaderFor atom cc hints fn = true)
    (hBlks : checkArm64AtomGoBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomGo atom ccTable hints fn = true := by
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomGoHeaderFor at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomGo
  rw [hcc, Bool.and_eq_true]
  refine ⟨hHdr, ?_⟩
  rwa [← checkArm64AtomGoBlocksSlice_full atom ccTable cc hints fn hLen]

/-- Reassemble `checkArm64AtomGo` from `checkArm64AtomGoHeader` and a full
    `checkArm64AtomGoBlocksSlice`. -/
theorem checkArm64AtomGo_of_header_and_blocks (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomGoHeader atom ccTable hints fn = true)
    (hBlks : checkArm64AtomGoBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomGo atom ccTable hints fn = true := by
  unfold checkArm64AtomGoHeader at hHdr
  rw [hcc] at hHdr
  exact checkArm64AtomGo_of_headerFor_and_blocksAux atom ccTable cc hints fn hcc hHdr hBlks

/-- `checkArm64AtomBlocksAux` distributes over list append for equal-length block slices,
    allowing large atoms to check disjoint block shards in parallel modules. -/
theorem checkArm64AtomBlocksAux_append_true (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    {hs1 hs2 : List Arm64AtomBlockHint} {bs1 bs2 : List V4Block}
    (h1 : checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs1 bs1 = true)
    (h2 : checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs2 bs2 = true) :
    checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots (hs1 ++ hs2) (bs1 ++ bs2) = true := by
  induction hs1 generalizing bs1 with
  | nil =>
      cases bs1 with
      | nil => exact h2
      | cons _ _ => simp [checkArm64AtomBlocksAux] at h1
  | cons h hs ih =>
      cases bs1 with
      | nil => simp [checkArm64AtomBlocksAux] at h1
      | cons b bs =>
          simp only [List.cons_append, checkArm64AtomBlocksAux, Bool.and_eq_true] at h1 ⊢
          exact ⟨h1.1, ih h1.2⟩

/-- Assemble a whole-atom `checkArm64Atom` certificate from a checked header
    (`checkArm64AtomHeaderFor`) and a checked block list (`checkArm64AtomBlocksAux`). -/
theorem checkArm64Atom_of_headerFor_and_blocksAux (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (fn : V4Fn) (hCc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderFor atom cc hints fn = true)
    (hBlks : checkArm64AtomBlocksAux atom ccTable cc hints
      (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
      hints.blocks fn.blocks = true) :
    checkArm64Atom atom ccTable hints fn = true := by
  unfold checkArm64Atom
  rw [hCc]
  simp only [Bool.and_eq_true]
  exact ⟨hHdr, hBlks⟩

/-- Reference recursive specification that all live non-relocated instructions in a single block are
    `MRS TPIDR_EL0`-free and `SVC #0`-free (`insnUsesTpidr insn = false`). -/
@[expose] def checkAtomNoTpidrBlockInsnsSlow (atom : CodeAtom) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, curOff =>
      match relocSiteAt atom.relocs curOff with
      | some r =>
          if r.kind == .jump26 then
            n == 0
          else if r.kind == .adrpHi21 then
            match relaxableAdrpAddAt atom curOff with
            | some _ =>
                match n with
                | n' + 1 => checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 8)
                | 0 => false
            | none => checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4)
          else
            checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4)
      | none =>
          if !(decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length)) then false
          else
            match _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => false
            | some insn =>
                !insnUsesTpidr insn && checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4)

/-- Linear-time decidable check that all live non-relocated instructions in a single block are
    `MRS TPIDR_EL0`-free and `SVC #0`-free, threading `remBytes = atom.bytes.drop curOff`. -/
@[expose] def checkAtomNoTpidrBlockInsnsFast (atom : CodeAtom) :
    Nat → Nat → List (BitVec 8) → Bool
  | 0, _, _ => true
  | n + 1, curOff, remBytes =>
      match relocSiteAt atom.relocs curOff with
      | some r =>
          if r.kind == .jump26 then
            n == 0
          else if r.kind == .adrpHi21 then
            match relaxableAdrpAddWords atom.relocs curOff
                (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) with
            | some _ =>
                match n with
                | n' + 1 => checkAtomNoTpidrBlockInsnsFast atom n' (curOff + 8) (remBytes.drop 8)
                | 0 => false
            | none => checkAtomNoTpidrBlockInsnsFast atom n (curOff + 4) (remBytes.drop 4)
          else
            checkAtomNoTpidrBlockInsnsFast atom n (curOff + 4) (remBytes.drop 4)
      | none =>
          match remBytes with
          | b0 :: b1 :: b2 :: b3 :: remRest =>
              match _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
              | none => false
              | some insn =>
                  !insnUsesTpidr insn && checkAtomNoTpidrBlockInsnsFast atom n (curOff + 4) remRest
          | _ => false

/-- Decidable check that all live non-relocated instructions in a single block are
    `MRS TPIDR_EL0`-free and `SVC #0`-free (`insnUsesTpidr insn = false`). -/
@[expose] def checkAtomNoTpidrBlockInsns (atom : CodeAtom) (count curOff : Nat) : Bool :=
  (count == 0 || decide (curOff % 4 = 0)) &&
  checkAtomNoTpidrBlockInsnsFast atom count curOff (atom.bytes.drop curOff)

/-- Decidable check that every live block in `hints` is free of `MRS TPIDR_EL0` and `SVC #0`
    and uses no extended `tailAllocCallees`/`indCalleesExt`/`tailAllocIndCallees`/`jumpTablesExt`. -/
@[expose] def checkAtomNoTpidr (atom : CodeAtom) (hints : Arm64AtomHints) : Bool :=
  hints.blocks.all fun bh =>
    if bh.dead then true else checkAtomNoTpidrBlockInsns atom bh.insnsLen bh.off

/-- Combined `checkArm64AtomAtCpu` + `checkAtomNoTpidr` Cert 1 checker for `NoTpidr` lowering
    entering at `hints.entryOff`, allowing non-baseline `hints.reqCpu`. -/
@[expose] def checkArm64AtomNoTpidrAtCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  checkArm64AtomAtCpu atom ccTable hints fn && checkAtomNoTpidr atom hints

/-- Combined `checkArm64AtomCpu` + `checkAtomNoTpidr` Cert 1 checker for `NoTpidr` lowering,
    allowing non-baseline `hints.reqCpu`. -/
@[expose] def checkArm64AtomNoTpidrCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  checkArm64AtomCpu atom ccTable hints fn && checkAtomNoTpidr atom hints

/-- Combined `checkArm64AtomAt` + `checkAtomNoTpidr` Cert 1 checker for `NoTpidr` lowering
    entering at `hints.entryOff`. -/
@[expose] def checkArm64AtomNoTpidrAt (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  checkArm64AtomAt atom ccTable hints fn && checkAtomNoTpidr atom hints

/-- Combined `checkArm64Atom` + `checkAtomNoTpidr` Cert 1 checker for `NoTpidr` lowering. -/
@[expose] def checkArm64AtomNoTpidr (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  checkArm64Atom atom ccTable hints fn && checkAtomNoTpidr atom hints

/-- Check one block `(blkHint, blk)` with hoisted per-atom block tables and configurable
    `forbidTpidr` enforcement. -/
@[expose] def checkArm64AtomBlockWith (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool)
    (h : Arm64AtomBlockHint) (blk : V4Block) : Bool :=
  if h.dead then
    !h.stop && blk.ops.isEmpty && (match blk.term with | .unreachable => true | _ => false)
  else if h.stop then
    false
  else
    let st0 : Arm64StepState :=
      { locMap := h.entryLocs
        spOffset := h.spOff
        savedMap := h.saved
        retState := h.retState
        spills := hints.spills }
    match checkArm64AtomUndefLocs cc h.undefLocs st0 blk.ops with
    | none => false
    | some (st1, ops1) =>
        checkArm64AtomBlockInsnsWith atom ccTable cc hints mcfg0 initFreeSlots
          entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr
          blk.term h.insnsLen h.off st1 h.freeSlots h.d64Spills ops1

/-- Zip-check blocks `(hints.blocks[i], fn.blocks[i])` with hoisted per-atom tables and
    single-pass `NoTpidr` enforcement. -/
@[expose] def checkArm64AtomBlocksAuxNoTpidr (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) :
    List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
      checkArm64AtomBlockWith atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 true h b &&
      checkArm64AtomBlocksAuxNoTpidr atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 hs bs
  | _, _ => false

/-- Raw 4-byte little-endian word avoiding eager `BitVec.append` arithmetic on non-reloc insns. -/
abbrev Bytes4 := BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8

/-- Assemble a 32-bit little-endian word from 4 raw bytes (evaluated lazily on reloc/SVC only). -/
@[expose] def word32Of4Bytes (b : Bytes4) : BitVec 32 :=
  b.2.2.2 ++ b.2.2.1 ++ b.2.1 ++ b.1

/-- Extract the leading 4 bytes of `rem` (zero-padded on EOF, matching `word32OfRem`). -/
@[expose] def bytes4OfRem : List (BitVec 8) → Bytes4
  | b0 :: b1 :: b2 :: b3 :: _ => (b0, b1, b2, b3)
  | b0 :: b1 :: b2 :: [] => (b0, b1, b2, 0#8)
  | b0 :: b1 :: [] => (b0, b1, 0#8, 0#8)
  | b0 :: [] => (b0, 0#8, 0#8, 0#8)
  | [] => (0#8, 0#8, 0#8, 0#8)

/-- Incremental byte cursor `(curOff, prevBytes?, remBytes)` threaded across consecutive blocks so
    contiguous blocks perform zero `List.drop` walks over `atom.bytes`. -/
abbrev BytesCursor := Nat × Option Bytes4 × List (BitVec 8)

/-- Advance or seek a `BytesCursor` to `targetOff`, returning `(prevBytes?, bytes.drop targetOff)`. -/
@[expose] def seekBytes (bytes : List (BitVec 8)) (targetOff : Nat) (cur : BytesCursor) :
    Option Bytes4 × List (BitVec 8) :=
  if Nat.beq cur.1 targetOff then
    match cur.2.1 with
    | some _ => cur.2
    | none =>
        if Nat.ble 4 targetOff then
          (some (bytes4OfRem (v4DropFast (targetOff - 4) bytes)), cur.2.2)
        else cur.2
  else if Nat.ble (cur.1 + 4) targetOff then
    let prevRem := v4DropFast (targetOff - cur.1 - 4) cur.2.2
    (some (bytes4OfRem prevRem), v4DropFast 4 prevRem)
  else if Nat.ble 4 targetOff then
    let prevRem := v4DropFast (targetOff - 4) bytes
    (some (bytes4OfRem prevRem), v4DropFast 4 prevRem)
  else
    (none, v4DropFast targetOff bytes)

/-- Fast bad-instruction guard avoiding `word32Of4Bytes` except on `SVC #0`. -/
@[expose] def checkArm64AtomBadInsnFast (forbidTpidr : Bool) (b : Bytes4) : Instr → Bool
  | .system isBrk imm16 =>
      if !isBrk && imm16 == 0#16 then forbidTpidr || (word32Of4Bytes b != AtomSep.svc0InstrWord) else false
  | .sysReg isRead sysreg _ =>
      if isRead && sysreg == 0x5e82#15 then forbidTpidr else false
  | _ => false

/-- Fast-state leading `Op.undef` binder at block entry (zero `LocMap.shift`/`PreservedMap.hasInReg`). -/
@[expose] def checkArm64AtomUndefLocsFast (cc : CallConv Arm64Loc) :
    List Arm64Loc → FastStepState → List Op → Option (FastStepState × List Op)
  | [], fst, ops => some (fst, ops)
  | l :: ls, fst, .undef ty :: rest =>
      if arm64TyEq ty (Arm64Loc.ty l) &&
          !maskHasInReg fst.inRegMask l &&
          retAddrDisjointLocFast cc fst.retState l then
        let fst' := { fst with flm := (fst.flm.shift 1).set l 0 }
        checkArm64AtomUndefLocsFast cc ls fst' rest
      else none
  | _ :: _, _, _ => none

/-- O(log B) `IdxTree`-backed `checkTermFreeSlots`. -/
@[expose] def checkTermFreeSlotsFast (blkTree : IdxTree Arm64AtomBlockHint)
    (initFreeSlots freeSlots : List Int) (term : Term) : Bool :=
  match term with
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ => permSlots freeSlots initFreeSlots
  | .br tgt _ =>
      match blkTree.get? tgt with
      | some h => permSlots freeSlots h.freeSlots
      | none => false
  | .condBr _ tBlk _ eBlk _ =>
      match blkTree.get? tBlk, blkTree.get? eBlk with
      | some ht, some he => permSlots freeSlots ht.freeSlots && permSlots freeSlots he.freeSlots
      | _, _ => false
  | .switch _ arms defTgt =>
      arms.all (fun (tgt, _) =>
        match blkTree.get? tgt with
        | some h => permSlots freeSlots h.freeSlots
        | none => false) &&
      match defTgt with
      | none => true
      | some (dBlk, _) =>
          match blkTree.get? dBlk with
          | some hd => permSlots freeSlots hd.freeSlots
          | none => false
  | .unreachable => true

/-- O(log B) `IdxTree`-backed `checkTermD64Spills`. -/
@[expose] def checkTermD64SpillsFast (blkTree : IdxTree Arm64AtomBlockHint)
    (d64Spills : List (Arm64Loc × Int)) (term : Term) : Bool :=
  match term with
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ => d64Spills.isEmpty
  | .br tgt _ =>
      match blkTree.get? tgt with
      | some h => permD64Spills d64Spills h.d64Spills
      | none => false
  | .condBr _ tBlk _ eBlk _ =>
      match blkTree.get? tBlk, blkTree.get? eBlk with
      | some ht, some he =>
          permD64Spills d64Spills ht.d64Spills && permD64Spills d64Spills he.d64Spills
      | _, _ => false
  | .switch _ arms defTgt =>
      arms.all (fun (tgt, _) =>
        match blkTree.get? tgt with
        | some h => permD64Spills d64Spills h.d64Spills
        | none => false) &&
      match defTgt with
      | none => true
      | some (dBlk, _) =>
          match blkTree.get? dBlk with
          | some hd => permD64Spills d64Spills hd.d64Spills
          | none => false
  | .unreachable => true

/-- O(1) over-approximation of whether `spillSingleReg` can accept `rt` (false for all caller-saved
    and already-spilled registers). -/
@[expose] def canBePrologueSpillReg (fst : FastStepState) : Reg → Bool
  | .gpr idx =>
      maskHasGprIdx fst.inRegMask idx.toNat ||
      (Nat.beq idx.toNat 30 && SavedLocState.beq fst.retState .inReg)
  | _ => false

/-- Fast over-approximation of whether `reloadSingleReg` can accept `rt` at `eaOff`. -/
@[expose] def canBeEpilogueReloadReg (fst : FastStepState) (eaOff : Int) : Reg → Bool
  | .gpr idx =>
      (Nat.beq idx.toNat 30 && match fst.retState with | .spilled off _ => intEqFast off eaOff | _ => false) ||
      (!maskHasGprIdx fst.inRegMask idx.toNat &&
        fst.savedMap.any fun (l, s) =>
          match l, s with
          | .x g, .spilled off _ => Nat.beq g.val idx.toNat && intEqFast off eaOff
          | _, _ => false)
  | _ => false

/-- Result of a single non-relocation step in `checkArm64AtomBlockInsnsSuperFast`. -/
inductive SuperFastStepRes where
  | step1 (fst' : FastStepState) (freeSlots' : List Int)
      (d64Spills' : List (Arm64Loc × Int)) (opsRest : List Op)
  | probe5 (remRest20 : List (BitVec 8)) (fst' : FastStepState) (opsRest : List Op)
  | goMulti (extra : Nat) (remAfter : List (BitVec 8)) (fst' : FastStepState) (freeSlots' : List Int)
  | fail

/-- Fallback bridge from `FastStepState` to `checkArm64AtomNonRelocStepFast` for rare instructions
    (prologues/epilogues, D64 spills, `BL`/`BLR`/`ADR`/`SVC`/atomics/Go/probes). -/
@[expose] def fallbackNonRelocStep
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 : Bool)
    (forbidTpidr : Bool) (n curOff : Nat) (b : Bytes4) (remRest : List (BitVec 8))
    (insn : Instr) (fst : FastStepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) : SuperFastStepRes :=
  match checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
      forbidTpidr n curOff (word32Of4Bytes b) remRest insn fst.toStepState
      freeSlots d64Spills remOps with
  | .step1 st' fs' d64' opsRest => .step1 (FastStepState.ofStepState st') fs' d64' opsRest
  | .probe5 remRest20 st' opsRest => .probe5 remRest20 (FastStepState.ofStepState st') opsRest
  | .goMulti extra remAfter st' fs' => .goMulti extra remAfter (FastStepState.ofStepState st') fs'
  | .fail => .fail

/-- Fast-state non-relocation instruction dispatcher covering >98% of AArch64 instructions directly
    on `FastStepState` without converting to `LocMap` or constructing `BitVec 32` words. -/
@[expose] def checkArm64AtomNonRelocStepSuperFast
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 : Bool)
    (forbidTpidr : Bool) (n curOff : Nat) (b : Bytes4) (remRest : List (BitVec 8))
    (insn : Instr) (fst : FastStepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) : SuperFastStepRes :=
  let fb := fun (_ : Unit) =>
    fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64
      forbidTpidr n curOff b remRest insn fst freeSlots d64Spills remOps
  match insn with
  | .nop | .hint _ | .prfm _ _ | .prfmLit _ _ | .barrier _ _
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .bitfield .. | .extr .. | .simdImmShift ..
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpDataProc3 .. | .fpImm ..
  | .fpCompare .. | .fpCondCompare .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes .. | .simdPermute ..
  | .simdExt .. | .simdAddpScalar .. | .simdTbl .. | .simdDupScalar ..
  | .simdThreeDiff .. =>
      match checkArm64AluInsnFast .erased cc insn fst remOps with
      | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
      | none => .fail
  | .addSubImm w op rd rn _ _ =>
      match w, rn with
      | .W64, .sp =>
          match op, rd with
          | .ADD, .gpr idx =>
              if !Nat.beq idx.toNat 31 && isAllocaOpHead remOps then
                match checkArm64MemExtInsnFast cc localBaseOff insn fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => fb ()
              else fb ()
          | _, _ => fb ()
      | _, _ =>
          let r := match op with
            | .ADDS | .SUBS => checkArm64FlagsInsnFast .erased cc insn fst remOps
            | .ADD | .SUB => checkArm64AluInsnFast .erased cc insn fst remOps
          match r with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => .fail
  | .addSubExt w op _ rn _ _ _ =>
      match w, rn with
      | .W64, .sp => fb ()
      | _, _ =>
          let r := match op with
            | .ADDS | .SUBS => checkArm64FlagsInsnFast .erased cc insn fst remOps
            | .ADD | .SUB => checkArm64AluInsnFast .erased cc insn fst remOps
          match r with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => .fail
  | .addSubShift _ op _ _ _ _ _ =>
      let r := match op with
        | .ADDS | .SUBS => checkArm64FlagsInsnFast .erased cc insn fst remOps
        | .ADD | .SUB => checkArm64AluInsnFast .erased cc insn fst remOps
      match r with
      | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
      | none => .fail
  | .logicalImm _ op _ _ _ | .logicalShift _ op _ _ _ _ _ =>
      let r := match op with
        | .ANDS | .BICS => checkArm64FlagsInsnFast .erased cc insn fst remOps
        | _ => checkArm64AluInsnFast .erased cc insn fst remOps
      match r with
      | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
      | none => .fail
  | .addSubCarry .. | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .fpCondSelect .. =>
      match checkArm64FlagsInsnFast .erased cc insn fst remOps with
      | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
      | none => .fail
  | .moveWide w op rd _ _ =>
      match w, op, rd with
      | .W64, .MOVZ, .gpr r =>
          if r == 27#5 then fb ()
          else
            match checkArm64AluInsnFast .erased cc insn fst remOps with
            | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
            | none => .fail
      | _, .MOVK, _ =>
          match checkArm64AluInsnFast .erased cc insn fst remOps with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => fb ()
      | _, _, _ =>
          match checkArm64AluInsnFast .erased cc insn fst remOps with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => .fail
  | .str sz rt addr =>
      match addr with
      | .Offset .sp _ | .UnscaledOffset .sp _ =>
          let isX64 := match sz with | .X64 => true | _ => false
          if isX64 && canBePrologueSpillReg fst rt then fb ()
          else if isDirectAllocaMemHead remOps then
            match checkArm64MemExtInsnFast cc localBaseOff insn fst remOps with
            | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
            | none => .fail
          else
            match checkArm64MemOrSimdFast cc insn fst remOps with
            | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
            | none => fb ()
      | .PreIndex .sp _ | .PostIndex .sp _ => fb ()
      | _ =>
          match checkArm64MemOrSimdFast cc insn fst remOps with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => .fail
  | .ldr w sz signed rt addr =>
      match addr with
      | .Offset .sp imm | .UnscaledOffset .sp imm =>
          let isW64X64 := match w, sz, signed with | .W64, .X64, false => true | _, _, _ => false
          if isW64X64 && canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt) rt then fb ()
          else if isDirectAllocaMemHead remOps then
            match checkArm64MemExtInsnFast cc localBaseOff insn fst remOps with
            | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
            | none => .fail
          else
            match checkArm64MemOrSimdFast cc insn fst remOps with
            | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
            | none => fb ()
      | .PostIndex .sp _ => fb ()
      | _ =>
          match checkArm64MemOrSimdFast cc insn fst remOps with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => .fail
  | .stp w rt1 rt2 addr =>
      match w with
      | .W64 =>
          let mayPrologue :=
            match addr with
            | .PreIndex .sp _ | .Offset .sp _ | .UnscaledOffset .sp _ =>
                canBePrologueSpillReg fst rt1 && canBePrologueSpillReg fst rt2
            | _ => false
          if mayPrologue then fb ()
          else
            match checkArm64MemExtInsnFast cc localBaseOff insn fst remOps with
            | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
            | none => fb ()
      | .W32 =>
          match checkArm64MemOrSimdFast cc insn fst remOps with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => fb ()
  | .ldp w signed rt1 rt2 addr =>
      match w, signed with
      | .W64, false =>
          let mayEpilogue :=
            match addr with
            | .PostIndex .sp _ => true
            | .Offset .sp imm | .UnscaledOffset .sp imm =>
                let ea := fst.spOffset + imm.toInt
                canBeEpilogueReloadReg fst ea rt1 && canBeEpilogueReloadReg fst (ea + 8) rt2
            | _ => false
          if mayEpilogue then fb ()
          else
            match checkArm64MemExtInsnFast cc localBaseOff insn fst remOps with
            | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
            | none => fb ()
      | .W32, _ =>
          match checkArm64MemOrSimdFast cc insn fst remOps with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => fb ()
      | .W64, true =>
          match checkArm64MemOrSimdFast cc insn fst remOps with
          | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
          | none => .fail
  | .ldrSimd sz _ addr | .strSimd sz _ addr | .ldpSimd sz _ _ addr | .stpSimd sz _ _ addr =>
      match sz with
      | .D64 => fb ()
      | _ =>
          match addr with
          | .Offset .sp _ | .UnscaledOffset .sp _ =>
              if isDirectAllocaMemHead remOps then
                match checkArm64MemExtInsnFast cc localBaseOff insn fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => .fail
              else
                match checkArm64MemOrSimdFast cc insn fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => fb ()
          | _ =>
              match checkArm64MemOrSimdFast cc insn fst remOps with
              | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
              | none => .fail
  | _ => fb ()

/-- Super-fast single-block instruction stream checker threading `FastStepState`, `Bytes4`
    predecessor bytes, `RelocIndex`, `IdxTree`, and `decodeFastBytes4`, returning the ending
    `BytesCursor` so contiguous blocks perform zero `List.drop` walks. -/
@[expose] def checkArm64AtomBlockInsnsSuperFast
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (blkTree : IdxTree Arm64AtomBlockHint) (relocIdx : RelocIndex)
    (allInRegSaved : PreservedMap Arm64Loc)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool) (term : Term) :
    Nat → Nat → Option Bytes4 → List (BitVec 8) → FastStepState → List Int →
      List (Arm64Loc × Int) → List Op → Option BytesCursor
  | 0, curOff, prevB?, remBytes, fst, freeSlots, d64Spills, remOps =>
      if checkArm64FallthroughFast blkTree (BitVec.ofNat 64 curOff) fst remOps term &&
          checkTermFreeSlotsFast blkTree initFreeSlots freeSlots term &&
          checkTermD64SpillsFast blkTree d64Spills term then
        some (curOff, prevB?, remBytes)
      else none
  | n + 1, curOff, prevB?, remBytes, fst, freeSlots, d64Spills, remOps =>
      match relocIdx.lookup curOff with
      | some r =>
          let st := fst.toStepState
          let prevW? := prevB?.map word32Of4Bytes
          let b04 := bytes4OfRem remBytes
          let w0 := word32Of4Bytes b04
          let rem4 := v4DropFast 4 remBytes
          let b14 := bytes4OfRem rem4
          let w1 := word32Of4Bytes b14
          if r.kind == .jump26 then
            if (n == 0) && d64Spills.isEmpty &&
                checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots
                  curOff r w0 st freeSlots remOps term then
              some (curOff + 4, some b04, rem4)
            else none
          else if r.kind == .adrpHi21 then
            let mcfg0 := mcfgOfBase 0#64 entry hints.blocks
            let entryLocs := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
            let blkSpOff := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
            let blkSaved := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
            let blkRetState := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
            if (n == 5) && remOps.isEmpty &&
                checkArm64AtomJumpTableRem atom cc hints mcfg0
                  entryLocs blkSpOff blkSaved blkRetState curOff remBytes w0 w1 st term then
              if checkTermFreeSlotsFast blkTree initFreeSlots freeSlots term &&
                  checkTermD64SpillsFast blkTree d64Spills term then
                some (curOff, prevB?, remBytes)
              else none
            else
              match checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW? w0 w1 st remOps with
              | some (st', opsRest) =>
                  checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                    blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                    n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                    freeSlots d64Spills opsRest
              | none =>
                  match n, remOps with
                  | n' + 1, op :: opsRest =>
                      match checkArm64AtomAdrpAddRem atom cc hints curOff r remBytes w0 w1 st op with
                      | some st' =>
                          checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                            blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                            n' (curOff + 8) (some b14) (v4DropFast 4 rem4) (FastStepState.ofStepState st')
                            freeSlots d64Spills opsRest
                      | none => none
                  | _, _ => none
          else if r.kind == .addLo12 then
            match checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW? w0 w1 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                  freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW? w0 w1 st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                      blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                      n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                      freeSlots d64Spills opsRest
                | none => none
          else if (lo12RelocScale? r.kind).isSome then
            match checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW? w0 w1 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                  freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW? w0 w1 st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                      blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                      n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                      freeSlots d64Spills opsRest
                | none =>
                    match checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW? w0 w1 st remOps with
                    | some (st', opsRest) =>
                        checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                          blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                          n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                          freeSlots d64Spills opsRest
                    | none => none
          else if r.kind == .adrGotPage then
            match checkArm64AtomAdrpGotRem atom cc hints curOff r prevW? w0 w1 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                  freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW? w0 w1 st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                      blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                      n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                      freeSlots d64Spills opsRest
                | none =>
                    match n with
                    | n' + 1 =>
                        match checkArm64AtomGotPairRem atom cc hints curOff w0 w1 st remOps with
                        | some (st', opsRest) =>
                            checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                              blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                              n' (curOff + 8) (some b14) (v4DropFast 4 rem4) (FastStepState.ofStepState st')
                              freeSlots d64Spills opsRest
                        | none => none
                    | 0 => none
          else if r.kind == .ld64GotLo12Nc then
            match checkArm64AtomGotLdrRem atom cc hints curOff r prevW? w0 w1 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                  freeSlots d64Spills opsRest
            | none =>
                match checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW? w0 w1 st remOps with
                | some (st', opsRest) =>
                    checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                      blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                      n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                      freeSlots d64Spills opsRest
                | none => none
          else if r.kind == .tlsdescAdrPage21 then
            match n, remOps with
            | n' + 3, op :: opsRest =>
                match checkArm64AtomTlsDesc atom cc hints curOff st op with
                | some st' =>
                    let rem12 := v4DropFast 12 remBytes
                    checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                      blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                      n' (curOff + 16) (some (bytes4OfRem rem12)) (v4DropFast 4 rem12)
                      (FastStepState.ofStepState st') freeSlots d64Spills opsRest
                | none => none
            | _, _ => none
          else
            match checkArm64AtomCall26OpsRem ccTable cc hints curOff r w0 st remOps with
            | some (st', opsRest) =>
                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                  n (curOff + 4) (some b04) rem4 (FastStepState.ofStepState st')
                  freeSlots d64Spills opsRest
            | none => none
      | none =>
          match remBytes with
          | b0 :: b1 :: b2 :: b3 :: remRest =>
              let b4 : Bytes4 := (b0, b1, b2, b3)
              match AtomSep.FastDecode.decodeFastBytes4 b0 b1 b2 b3 with
              | none => none
              | some insn =>
                  match n with
                  | 0 =>
                      if checkArm64AtomBadInsnFast forbidTpidr b4 insn then none
                      else if checkArm64TermFast cc blkTree allInRegSaved
                          (BitVec.ofNat 64 curOff) insn fst remOps term then
                        if checkTermFreeSlotsFast blkTree initFreeSlots freeSlots term &&
                            checkTermD64SpillsFast blkTree d64Spills term then
                          some (curOff + 4, some b4, remRest)
                        else none
                      else
                        let fallbackTerm : Bool :=
                          match insn with
                          | .br _ =>
                              let st := fst.toStepState
                              if checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term then
                                permSlots freeSlots initFreeSlots && d64Spills.isEmpty
                              else
                                let mcfg0 := mcfgOfBase 0#64 entry hints.blocks
                                let entryLocs := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
                                let blkSpOff := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
                                let blkSaved := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
                                let blkRetState := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
                                checkArm64AtomSwitchFast atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                  curOff insn st remOps term &&
                                checkTermFreeSlotsFast blkTree initFreeSlots freeSlots term &&
                                checkTermD64SpillsFast blkTree d64Spills term
                          | .system _ _ =>
                              let st := fst.toStepState
                              let mcfg0 := mcfgOfBase 0#64 entry hints.blocks
                              let entryLocs := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
                              let blkSpOff := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
                              let blkSaved := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
                              let blkRetState := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
                              checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                (BitVec.ofNat 64 curOff) insn st remOps term &&
                              checkTermFreeSlotsFast blkTree initFreeSlots freeSlots term &&
                              checkTermD64SpillsFast blkTree d64Spills term
                          | _ => false
                        if fallbackTerm then
                          some (curOff + 4, some b4, remRest)
                        else
                          match checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64
                              forbidTpidr 0 curOff b4 remRest insn fst freeSlots d64Spills remOps with
                          | .step1 fst' fs' d64' opsRest =>
                              checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                                blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                                0 (curOff + 4) (some b4) remRest fst' fs' d64' opsRest
                          | _ => none
                  | m + 1 =>
                      match checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64
                          forbidTpidr (m + 1) curOff b4 remRest insn fst freeSlots d64Spills remOps with
                      | .step1 fst' fs' d64' opsRest =>
                          checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                            blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                            (m + 1) (curOff + 4) (some b4) remRest fst' fs' d64' opsRest
                      | .probe5 remRest20 fst' opsRest =>
                          match m with
                          | n' + 3 =>
                              (checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                                blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                                n' (curOff + 20) none remRest20 fst' freeSlots d64Spills opsRest).map
                                fun _ => (0, none, atom.bytes)
                          | _ => none
                      | .goMulti extra remAfter fst' fs' =>
                          let goRes := match extra, m with
                            | 1, n' =>
                                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                                  n' (curOff + 8) none remAfter fst' fs' d64Spills remOps
                            | 2, n' + 1 =>
                                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                                  n' (curOff + 12) none remAfter fst' fs' d64Spills remOps
                            | 3, n' + 2 =>
                                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                                  n' (curOff + 16) none remAfter fst' fs' d64Spills remOps
                            | 4, n' + 3 =>
                                checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
                                  blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
                                  n' (curOff + 20) none remAfter fst' fs' d64Spills remOps
                            | _, _ => none
                          goRes.map fun _ => (0, none, atom.bytes)
                      | .fail => none
          | _ => none

/-- Check one block `(h, blk)` on `FastStepState` using incremental `BytesCursor`. -/
@[expose] def checkArm64AtomBlockSuperFast
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (blkTree : IdxTree Arm64AtomBlockHint) (relocIdx : RelocIndex)
    (allInRegSaved : PreservedMap Arm64Loc)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool)
    (cur : BytesCursor) (h : Arm64AtomBlockHint) (blk : V4Block) : Option BytesCursor :=
  if h.dead then
    if !h.stop && blk.ops.isEmpty && (match blk.term with | .unreachable => true | _ => false) then
      some cur
    else none
  else if h.stop then
    none
  else
    let fst0 : FastStepState :=
      { flm := FastLocMap.ofList h.entryLocs
        spOffset := h.spOff
        savedMap := h.saved
        inRegMask := savedInRegMask h.saved
        retState := h.retState
        spills := hints.spills }
    match checkArm64AtomUndefLocsFast cc h.undefLocs fst0 blk.ops with
    | none => none
    | some (fst1, ops1) =>
        if Nat.beq h.insnsLen 0 then
          if checkArm64FallthroughFast blkTree (BitVec.ofNat 64 h.off) fst1 ops1 blk.term &&
              checkTermFreeSlotsFast blkTree initFreeSlots h.freeSlots blk.term &&
              checkTermD64SpillsFast blkTree h.d64Spills blk.term then
            some cur
          else none
        else if !Nat.beq (h.off % 4) 0 then none
        else
          let (prevB?, remBytes) := seekBytes atom.bytes h.off cur
          checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
            blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr
            blk.term h.insnsLen h.off prevB? remBytes fst1 h.freeSlots h.d64Spills ops1

/-- Zip-check blocks `(hs, bs)` threading an incremental `BytesCursor` and prebuilt `IdxTree` /
    `RelocIndex` / `allInRegSaved` tables. -/
@[expose] def checkArm64AtomBlocksAuxSuperFast
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (blkTree : IdxTree Arm64AtomBlockHint) (relocIdx : RelocIndex)
    (allInRegSaved : PreservedMap Arm64Loc)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool) :
    BytesCursor → List Arm64AtomBlockHint → List V4Block → Bool
  | _, [], [] => true
  | cur, h :: hs, b :: bs =>
      match checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
          blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr cur h b with
      | some cur' =>
          checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints entry initFreeSlots
            blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr cur' hs bs
      | none => false
  | _, _, _ => false

/-- Sharded single-pass Cert 1 + `NoTpidr` block-range checker for `[start, start + count)` of
    `(hints.blocks, fn.blocks)` using `FastStepState`, `IdxTree`, `RelocIndex`, `BytesCursor`,
    and `decodeFastBytes4`. -/
@[expose] def checkArm64AtomBlocksSliceNoTpidr (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (start count : Nat) : Bool :=
  let blkTree := IdxTree.ofList hints.blocks
  let relocIdx := RelocIndex.ofList atom.relocs
  let allInRegSaved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc
  let localBaseOff := some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
  let anyBlkD64 := hints.blocks.any fun b => !b.d64Spills.isEmpty
  checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints fn.entry
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 true
    (0, none, atom.bytes)
    ((hints.blocks.drop start).take count)
    ((fn.blocks.drop start).take count)

/-- Single-pass whole-atom Cert 1 + `NoTpidr` checker entering at `hints.entryOff`. -/
@[expose] def checkArm64AtomNoTpidrAtFast (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let blkTree := IdxTree.ofList hints.blocks
      let relocIdx := RelocIndex.ofList atom.relocs
      let allInRegSaved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc
      let localBaseOff := some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
      let anyBlkD64 := hints.blocks.any fun b => !b.d64Spills.isEmpty
      checkArm64AtomHeaderForAt hints.entryOff atom cc hints fn &&
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints fn.entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 true
        (0, none, atom.bytes) hints.blocks fn.blocks

/-- Single-pass whole-atom Cert 1 + `NoTpidr` checker entering at offset `+0`. -/
@[expose] def checkArm64AtomNoTpidrFast (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let blkTree := IdxTree.ofList hints.blocks
      let relocIdx := RelocIndex.ofList atom.relocs
      let allInRegSaved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc
      let localBaseOff := some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
      let anyBlkD64 := hints.blocks.any fun b => !b.d64Spills.isEmpty
      checkArm64AtomHeaderFor atom cc hints fn &&
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints fn.entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 true
        (0, none, atom.bytes) hints.blocks fn.blocks

/-- Single-pass whole-atom Cert 1 + `NoTpidr` checker entering at `hints.entryOff`,
    allowing non-baseline `hints.reqCpu`. -/
@[expose] def checkArm64AtomNoTpidrAtFastCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let blkTree := IdxTree.ofList hints.blocks
      let relocIdx := RelocIndex.ofList atom.relocs
      let allInRegSaved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc
      let localBaseOff := some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
      let anyBlkD64 := hints.blocks.any fun b => !b.d64Spills.isEmpty
      checkArm64AtomHeaderForAtCpu hints.entryOff atom cc hints fn &&
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints fn.entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 true
        (0, none, atom.bytes) hints.blocks fn.blocks

/-- Single-pass whole-atom Cert 1 + `NoTpidr` checker entering at offset `+0`,
    allowing non-baseline `hints.reqCpu`. -/
@[expose] def checkArm64AtomNoTpidrFastCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let blkTree := IdxTree.ofList hints.blocks
      let relocIdx := RelocIndex.ofList atom.relocs
      let allInRegSaved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc
      let localBaseOff := some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
      let anyBlkD64 := hints.blocks.any fun b => !b.d64Spills.isEmpty
      checkArm64AtomHeaderForCpu atom cc hints fn &&
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints fn.entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 true
        (0, none, atom.bytes) hints.blocks fn.blocks

/-- Reference recursive specification that all live non-relocated instructions in a single block are
    `MRS TPIDR_EL0`-free (`insnReadsTpidr insn = false`), while allowing `SVC #0`. -/
@[expose] def checkAtomNoMrsTpidrBlockInsnsSlow (atom : CodeAtom) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, curOff =>
      match relocSiteAt atom.relocs curOff with
      | some r =>
          if r.kind == .jump26 then
            n == 0
          else if r.kind == .adrpHi21 then
            match relaxableAdrpAddAt atom curOff with
            | some _ =>
                match n with
                | n' + 1 => checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 8)
                | 0 => false
            | none => checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4)
          else
            checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4)
      | none =>
          if !(decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length)) then false
          else
            match _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => false
            | some insn =>
                !insnReadsTpidr insn && checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4)

/-- Linear-time decidable check that all live non-relocated instructions in a single block are
    `MRS TPIDR_EL0`-free (allowing `SVC #0`), threading `remBytes = atom.bytes.drop curOff`. -/
@[expose] def checkAtomNoMrsTpidrBlockInsnsFast (atom : CodeAtom) :
    Nat → Nat → List (BitVec 8) → Bool
  | 0, _, _ => true
  | n + 1, curOff, remBytes =>
      match relocSiteAt atom.relocs curOff with
      | some r =>
          if r.kind == .jump26 then
            n == 0
          else if r.kind == .adrpHi21 then
            match relaxableAdrpAddWords atom.relocs curOff
                (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) with
            | some _ =>
                match n with
                | n' + 1 => checkAtomNoMrsTpidrBlockInsnsFast atom n' (curOff + 8) (remBytes.drop 8)
                | 0 => false
            | none => checkAtomNoMrsTpidrBlockInsnsFast atom n (curOff + 4) (remBytes.drop 4)
          else
            checkAtomNoMrsTpidrBlockInsnsFast atom n (curOff + 4) (remBytes.drop 4)
      | none =>
          match remBytes with
          | b0 :: b1 :: b2 :: b3 :: remRest =>
              match _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
              | none => false
              | some insn =>
                  !insnReadsTpidr insn && checkAtomNoMrsTpidrBlockInsnsFast atom n (curOff + 4) remRest
          | _ => false

/-- Decidable check that all live non-relocated instructions in a single block are
    `MRS TPIDR_EL0`-free (`insnReadsTpidr insn = false`), allowing `SVC #0`. -/
@[expose] def checkAtomNoMrsTpidrBlockInsns (atom : CodeAtom) (count curOff : Nat) : Bool :=
  (count == 0 || decide (curOff % 4 = 0)) &&
  checkAtomNoMrsTpidrBlockInsnsFast atom count curOff (atom.bytes.drop curOff)

/-- Decidable check that every live block in `hints` is free of `MRS Xt, TPIDR_EL0` while
    allowing `SVC #0`. -/
@[expose] def checkAtomNoMrsTpidr (atom : CodeAtom) (hints : Arm64AtomHints) : Bool :=
  hints.blocks.all fun bh =>
    if bh.dead then true else checkAtomNoMrsTpidrBlockInsns atom bh.insnsLen bh.off

/-- Combined `checkArm64Atom` + `checkAtomNoMrsTpidr` Cert 1 checker for `NoTpidrSvc` lowering. -/
@[expose] def checkArm64AtomNoMrsTpidr (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  checkArm64Atom atom ccTable hints fn && checkAtomNoMrsTpidr atom hints

theorem word32OfBytesLE_of_drop_cons4 {bs rem : List (BitVec 8)} {off : Nat}
    {b0 b1 b2 b3 : BitVec 8}
    (h : bs.drop off = b0 :: b1 :: b2 :: b3 :: rem) :
    word32OfBytesLE bs off = b3 ++ b2 ++ b1 ++ b0 := by
  have hget : ∀ k, bs.getD (off + k) 0#8 = (bs.drop off).getD k 0#8 := by
    intro k
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  unfold word32OfBytesLE
  have h0 : bs.getD off 0#8 = b0 := by simpa [h] using hget 0
  have h1 : bs.getD (off + 1) 0#8 = b1 := by simpa [h] using hget 1
  have h2 : bs.getD (off + 2) 0#8 = b2 := by simpa [h] using hget 2
  have h3 : bs.getD (off + 3) 0#8 = b3 := by simpa [h] using hget 3
  rw [h0, h1, h2, h3]

end -- public section

end ProofLib.Arm64.V4
