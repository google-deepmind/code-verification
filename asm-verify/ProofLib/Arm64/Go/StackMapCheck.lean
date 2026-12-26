/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Go.Pcln
public import ProofLib.Arm64.Go.IsaFacts

/-!
# Go Stack-Map & Async-Preemption Reflective Checkers (`ProofLib.Arm64.Go.StackMapCheck`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib`, `Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - Abstract pointer-typing schema and lattice: `GoWordTy`, `CalleeKind`, `CalleeAbi`, `WbRegion`,
    `AbsState`, `BlockInv`, `GoVerifyHint`, plus `GoWordTy.le`, `GoWordTy.join`, `AbsState.le`,
    `AbsState.join`.
  - Go 1.28 ARM64 frame-geometry helpers (`varpOff`, `argpOff`, `localsSize`, `localsActive`,
    `localsBitOff`, `argsBitOff`, `stkObjFpOff`, `stkObjAllocated`, `stackMapIndexAt`,
    `slotCoveredByBitmaps`).
  - Kernel-reducible, fail-closed checkers: `checkPcSp`, `checkUnsafePoints`, `checkMorestack`,
    `checkCallSiteBitmapBounds`, `checkCallSiteBitmaps`, `checkAsyncConservativeSafe`,
    `stepAbsInstr`, `checkAbstractTyping`, and the untrusted forward-propagation helper
    `inferBlockInvs`.
  - Top-level entry points and soundness theorems live in `ProofLib.Arm64.Go.StackMapTV`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Go

open _root_.Arm64

public section

/-! ## Abstract Pointer-Typing Schema -/

/-- Abstract GC word classification for Go 1.28 ARM64 registers and 8-byte stack slots. -/
inductive GoWordTy where
  /-- Unknown / uninitialized word (lattice top; never valid for a `1`-bit pointer slot). -/
  | uninit
  /-- Pointer invalidated across a GC safepoint where it was not covered by a stack map. -/
  | dead
  /-- Non-pointer scalar value (never valid for a `1`-bit pointer slot). -/
  | scalar
  /-- GC-tracked pointer (heap, or weakened from `zero` / `globalPtr` / `stackPtr`). -/
  | ptr
  /-- Pointer into the current frame at `fp`-relative byte offset `off`. -/
  | stackPtr (off : Int)
  /-- Derived / interior pointer whose live base pointer resides in GP register `base` (`0..30`). -/
  | derivedPtr (base : Nat)
  /-- Static global / rodata / type-descriptor address (valid pointer, never moved by GC). -/
  | globalPtr
  /-- Literal zero / `nil` (valid as both `scalar` and `ptr`). -/
  | zero
  deriving Repr

/-- Calling-convention GC discipline for a call site. -/
inductive CalleeKind where
  /-- Standard Go safepoint call (may trigger GC and stack copying). -/
  | normal
  /-- Stack-growth prologue call (`runtime.morestack*`). -/
  | morestack
  /-- Non-GC runtime helper executed inside an `UnsafePointUnsafe` region using the standard
      caller-saved register ABI (e.g. `runtime.wbZero`, `runtime.wbMove`, `runtime.duff*`, or
      other `nosplit` calls without a stack map). -/
  | noGc
  /-- `runtime.gcWriteBarrier1..8` helper executed inside an `UnsafePointUnsafe` region, using the
      bespoke register-preserving ABI from `runtime/asm_arm64.s`. -/
  | gcWriteBarrier
  deriving Repr

/-- Per-call-site ABI summary supplied in `GoVerifyHint`. -/
structure CalleeAbi where
  pcOff   : Nat
  target  : Option Nat
  kind    : CalleeKind
  inRegs  : List (Nat × GoWordTy)
  outRegs : List (Nat × GoWordTy)
  deriving Repr

/-- Write-barrier diamond region: `loadOff` loads `runtime.writeBarrier`, and every reachable PC in
    `[unsafeStart, unsafeEnd)` must be marked `UnsafePointUnsafe` (`-2`). -/
structure WbRegion where
  loadOff     : Nat
  unsafeStart : Nat
  unsafeEnd   : Nat
  deriving Repr

/-- Abstract register and `fp`-relative stack-slot typing state (absent keys default to `uninit`). -/
structure AbsState where
  regs    : List (Nat × GoWordTy)
  slots   : List (Int × GoWordTy)
  lrSaved : Bool := false
  deriving Repr

/-- Per-PC abstract state invariant entry. -/
structure BlockInv where
  pcOff : Nat
  state : AbsState
  deriving Repr

/-- Untrusted verification hint witness for a single Go function. Non-SP 64-bit loads in `memLoads`
    are explicitly surfaced as an external heap-typing assumption in the soundness theorem. -/
structure GoVerifyHint where
  reachable       : List Nat
  entryState      : AbsState
  retRegs         : List (Nat × GoWordTy) := []
  blockInvs       : List BlockInv
  callees         : List CalleeAbi
  wbRegions       : List WbRegion := []
  morestackStarts : List Nat := []
  stkObjs         : List StackObjectRecord := []
  memLoads        : List (Nat × GoWordTy) := []
  deriving Repr

@[expose] section
deriving instance DecidableEq, BEq for
  GoWordTy, CalleeKind, CalleeAbi, WbRegion, AbsState, BlockInv, GoVerifyHint
end

/-! ## Small Kernel-Friendly List & Range Helpers -/

/-- Membership test on `List Nat` using `Nat.beq`. -/
@[expose] def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

/-- Universal check `∀ i < n, f i = true` via structural recursion. -/
@[expose] def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

/-- Existential check `∃ i < n, f i = true` via structural recursion. -/
@[expose] def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyBelow n f

/-- Lookup in a `Nat`-keyed association list. -/
@[expose] def lookupNat {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, x => if Nat.beq k x then some v else lookupNat rest x

/-- Lookup in an `Int`-keyed association list. -/
@[expose] def lookupInt {α : Type} : List (Int × α) → Int → Option α
  | [], _ => none
  | (k, v) :: rest, x => if decide (k = x) then some v else lookupInt rest x

/-- Remove all entries with key `x` from a `Nat`-keyed association list. -/
@[expose] def removeNat {α : Type} (x : Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | (k, v) :: rest => if Nat.beq k x then removeNat x rest else (k, v) :: removeNat x rest

/-- Remove all entries with key `x` from an `Int`-keyed association list. -/
@[expose] def removeInt {α : Type} (x : Int) : List (Int × α) → List (Int × α)
  | [] => []
  | (k, v) :: rest => if decide (k = x) then removeInt x rest else (k, v) :: removeInt x rest

/-- Lookup a `CalleeAbi` by `pcOff`. -/
@[expose] def lookupCallee : List CalleeAbi → Nat → Option CalleeAbi
  | [], _ => none
  | c :: cs, pc => if Nat.beq c.pcOff pc then some c else lookupCallee cs pc

/-- Lookup a `BlockInv` state by `pcOff`. -/
@[expose] def lookupBlockInv : List BlockInv → Nat → Option AbsState
  | [], _ => none
  | b :: bs, pc => if Nat.beq b.pcOff pc then some b.state else lookupBlockInv bs pc

/-! ## `GoWordTy` & `AbsState` Lattice -/

/-- True when `ty` is `uninit`. -/
@[expose] def GoWordTy.isUninit : GoWordTy → Bool
  | .uninit => true
  | _ => false

/-- True when `ty` is safe to reside in a `1`-bit GC/stack-copy pointer slot. -/
@[expose] def GoWordTy.isValidPtr : GoWordTy → Bool
  | .zero | .ptr | .globalPtr | .stackPtr _ => true
  | _ => false

/-- True when `ty` is a valid non-nil base pointer keeping a `derivedPtr` alive during
    conservative async-preemption scanning. -/
@[expose] def GoWordTy.isBasePtr : GoWordTy → Bool
  | .ptr | .globalPtr | .stackPtr _ => true
  | _ => false

/-- True when `ty` must be invalidated to `dead` across a GC safepoint if not covered by any
    active pointer bitmap or allocated stack object. -/
@[expose] def GoWordTy.isGcTrackedPtr : GoWordTy → Bool
  | .ptr | .stackPtr _ | .derivedPtr _ => true
  | _ => false

/-- True when `ty` is definitely scalar (or `zero`). -/
@[expose] def GoWordTy.isScalarLike : GoWordTy → Bool
  | .zero | .scalar => true
  | _ => false

/-- Subtyping order `a ⊑ b` (`a` is at least as precise as `b`; `uninit` is top). -/
@[expose] def GoWordTy.le : GoWordTy → GoWordTy → Bool
  | _, .uninit => true
  | .zero, .zero | .zero, .scalar | .zero, .globalPtr | .zero, .ptr => true
  | .scalar, .scalar => true
  | .globalPtr, .globalPtr | .globalPtr, .ptr => true
  | .ptr, .ptr => true
  | .stackPtr o1, .stackPtr o2 => decide (o1 = o2)
  | .stackPtr _, .ptr => true
  | .derivedPtr b1, .derivedPtr b2 => Nat.beq b1 b2
  | .dead, .dead => true
  | _, _ => false

/-- Least upper bound in the `GoWordTy` lattice. -/
@[expose] def GoWordTy.join (a b : GoWordTy) : GoWordTy :=
  if GoWordTy.le a b then b
  else if GoWordTy.le b a then a
  else if a.isValidPtr && b.isValidPtr then .ptr
  else .uninit

/-- Read GP register `r` (`0..30`) from `st`, defaulting to `uninit`. -/
@[expose] def AbsState.getReg (st : AbsState) (r : Nat) : GoWordTy :=
  (lookupNat st.regs r).getD .uninit

/-- Update GP register `r` in `st`, omitting `uninit` entries to keep states compact. -/
@[expose] def AbsState.setReg (st : AbsState) (r : Nat) (ty : GoWordTy) : AbsState :=
  let cleaned := removeNat r st.regs
  { st with regs := if ty.isUninit then cleaned else (r, ty) :: cleaned }

/-- Read `fp`-relative 8-byte stack slot `off` from `st`, defaulting to `uninit`. -/
@[expose] def AbsState.getSlot (st : AbsState) (off : Int) : GoWordTy :=
  (lookupInt st.slots off).getD .uninit

/-- Update `fp`-relative 8-byte stack slot `off` in `st`, omitting `uninit` entries. -/
@[expose] def AbsState.setSlot (st : AbsState) (off : Int) (ty : GoWordTy) : AbsState :=
  let cleaned := removeInt off st.slots
  { st with slots := if ty.isUninit then cleaned else (off, ty) :: cleaned }

/-- Extract GP register index `0..30` from an AArch64 `Reg`. -/
@[expose] def regIdx? : Reg → Option Nat
  | .gpr idx => if Nat.blt idx.toFin.val 31 then some idx.toFin.val else none
  | _ => none

/-- Read the abstract type of an AArch64 `Reg` at frame depth `pcsp`. -/
@[expose] def AbsState.getRegOf (st : AbsState) (r : Reg) (pcsp : Int) : GoWordTy :=
  match r with
  | .xzr => .zero
  | .sp => .stackPtr (-pcsp)
  | .gpr idx => if Nat.blt idx.toFin.val 31 then st.getReg idx.toFin.val else .zero

/-- Write an abstract type to an AArch64 `Reg` (writes to `SP` and `XZR` are ignored). -/
@[expose] def AbsState.setRegOf (st : AbsState) (r : Reg) (ty : GoWordTy) : AbsState :=
  (regIdx? r).elim st (fun i => st.setReg i ty)

/-- Pointwise abstract-state subtyping `s1 ⊑ s2`. -/
@[expose] def AbsState.le (s1 s2 : AbsState) : Bool :=
  (!s2.lrSaved || s1.lrSaved) &&
  s2.regs.all (fun p => GoWordTy.le (s1.getReg p.1) (s2.getReg p.1)) &&
  s2.slots.all (fun p => GoWordTy.le (s1.getSlot p.1) (s2.getSlot p.1))

/-- Join helper over a `Nat`-keyed register list. -/
@[expose] def joinRegsAux (s1 s2 : AbsState) : List (Nat × GoWordTy) → List (Nat × GoWordTy)
  | [] => []
  | (r, _) :: rest =>
    let j := GoWordTy.join (s1.getReg r) (s2.getReg r)
    let tl := removeNat r (joinRegsAux s1 s2 rest)
    if j.isUninit then tl else (r, j) :: tl

/-- Join helper over an `Int`-keyed slot list. -/
@[expose] def joinSlotsAux (s1 s2 : AbsState) : List (Int × GoWordTy) → List (Int × GoWordTy)
  | [] => []
  | (o, _) :: rest =>
    let j := GoWordTy.join (s1.getSlot o) (s2.getSlot o)
    let tl := removeInt o (joinSlotsAux s1 s2 rest)
    if j.isUninit then tl else (o, j) :: tl

/-- Pointwise join of two `AbsState`s. -/
@[expose] def AbsState.join (s1 s2 : AbsState) : AbsState :=
  { regs := joinRegsAux s1 s2 s1.regs
    slots := joinSlotsAux s1 s2 s1.slots
    lrSaved := s1.lrSaved && s2.lrSaved }

/-! ## Go 1.28 ARM64 Frame Geometry & Bitmap Helpers -/

/-- `fp`-relative offset of `frame.varp` on ARM64 (`fp - 8` when `pcsp > 0`, else `fp`). -/
@[expose] def varpOff (pcsp : Int) : Int :=
  if decide (0 < pcsp) then -8 else 0

/-- `fp`-relative offset of `frame.argp` on ARM64 (`fp + sys.MinFrameSize = fp + 8`). -/
@[expose] def argpOff : Int := 8

/-- `frame.varp - frame.sp` on ARM64 (for `pcsp ≥ 0`). -/
@[expose] def localsSize (pcsp : Int) : Int :=
  if decide (0 < pcsp) then pcsp - 8 else 0

/-- True when `stkframe.getStackMap` inspects `FUNCDATA_LocalsPointerMaps` (`size > 16`). -/
@[expose] def localsActive (pcsp : Int) : Bool :=
  decide ((stackAlign : Int) < localsSize pcsp)

/-- `fp`-relative byte offset of `locals` bitmap bit `i` (when `pcsp > 0`, so `varp = fp - 8`). -/
@[expose] def localsBitOff (nbit i : Nat) : Int :=
  (-8) - (nbit : Int) * 8 + (i : Int) * 8

/-- `fp`-relative byte offset of `args` bitmap bit `i`. -/
@[expose] def argsBitOff (i : Nat) : Int :=
  argpOff + (i : Int) * 8

/-- `fp`-relative base offset of a `StackObjectRecord` (`varp` if `off < 0`, else `argp`). -/
@[expose] def stkObjBase (pcsp : Int) (off : Int) : Int :=
  if decide (off < 0) then varpOff pcsp else argpOff

/-- `fp`-relative start byte offset of a `StackObjectRecord`. -/
@[expose] def stkObjFpOff (pcsp : Int) (obj : StackObjectRecord) : Int :=
  stkObjBase pcsp obj.off + obj.off

/-- True when `obj` is already allocated in the current frame (`p ≥ frame.sp`). -/
@[expose] def stkObjAllocated (pcsp : Int) (obj : StackObjectRecord) : Bool :=
  decide (-pcsp ≤ stkObjFpOff pcsp obj)

/-- `fp`-relative byte offset of pointer word `i` inside `obj`. -/
@[expose] def stkObjWordOff (pcsp : Int) (obj : StackObjectRecord) (i : Nat) : Int :=
  stkObjFpOff pcsp obj + (i : Int) * 8

/-- Effective stack-map row index `k` at a call instruction at `pcOff`, matching
    `stkframe.getStackMap` (`targetpc = continpc - 1 = pcOff + 3`; `-1` maps to `0`). -/
@[expose] def stackMapIndexAt (m : DecodedGoFuncMeta) (pcOff : Nat) : Option Nat :=
  (lookupPcData m.stackMapIdx (pcOff + 3)).bind (fun v =>
    if decide (v = -1) then some 0
    else if decide (0 ≤ v) then some v.toNat
    else none)

/-- True when `pcOff` is marked `UnsafePointUnsafe` (`-2`). -/
@[expose] def isUnsafeAt (m : DecodedGoFuncMeta) (pcOff : Nat) : Bool :=
  (lookupPcData m.unsafePoint pcOff).elim false (fun v => decide (v = unsafePointUnsafe))

/-- True when `up` is `UnsafePointRestart1` (`-3`) or `UnsafePointRestart2` (`-4`). -/
@[expose] def isRestartVal (up : Int) : Bool :=
  decide (up = unsafePointRestart1) || decide (up = unsafePointRestart2)

/-- True when `fpOff` is covered by a `1`-bit in active `locals[k]`, active `args[k]`, or an
    allocated `StackObjectRecord`'s `gcbits`. -/
@[expose] def slotCoveredByBitmaps (m : DecodedGoFuncMeta) (pcsp : Int) (k : Nat)
    (fpOff : Int) : Bool :=
  let inLocals :=
    localsActive pcsp &&
      m.localsMap.elim false (fun lm =>
        anyBelow lm.nbit (fun i => lm.getBit k i && decide (localsBitOff lm.nbit i = fpOff)))
  let inArgs :=
    decide (0 < m.argsSize) &&
      m.argsMap.elim false (fun am =>
        anyBelow am.nbit (fun i => am.getBit k i && decide (argsBitOff i = fpOff)))
  let inStkObj :=
    m.stackObjects.any (fun obj =>
      stkObjAllocated pcsp obj &&
        anyBelow obj.ptrWords (fun i =>
          obj.getBit i && decide (stkObjWordOff pcsp obj i = fpOff)))
  inLocals || inArgs || inStkObj

/-! ## Binary-Only Checkers: `pcsp`, `unsafePoint`, `morestack`, Bitmap Bounds -/

/-- Check `pcsp` consistency and CFG closure at a single reachable PC offset. -/
@[expose] def checkPcSpAt (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) (pc : Nat) : Bool :=
  Nat.beq (pc % 4) 0 &&
  Nat.blt pc (m.endAddr - m.entryAddr) &&
  (lookupInstr instrs pc).elim false (fun inst =>
    (lookupPcVal m.pcsp pc).elim false (fun spCur =>
      decide (0 ≤ spCur) &&
      (spDelta inst).elim false (fun d =>
        (cfgSuccs pc inst).elim false (fun ns =>
          (!isRet inst || decide (spCur = 0)) &&
          ns.all (fun t =>
            memNat t reachable &&
            (lookupPcVal m.pcsp t).elim false (fun spNext => decide (spNext = spCur + d)))))))

/-- Check that `reachable` is a closed 4-byte-aligned CFG starting at `0` and that `m.pcsp` matches
    every instruction's `spDelta` (starting at `0`, non-negative, and `0` at every `RET`). -/
@[expose] def checkPcSp (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) : Bool :=
  Nat.ble m.entryAddr m.endAddr &&
  Nat.beq (m.flags &&& funcFlagSPWrite) 0 &&
  memNat 0 reachable &&
  (lookupPcVal m.pcsp 0).elim false (fun v => decide (v = 0)) &&
  reachable.all (checkPcSpAt m instrs reachable)

/-- Check that `startOff + 4*i` is decoded and `isRestartPrefixSafe` for every `i < count`. -/
@[expose] def checkRestartPrefix (instrs : List (Nat × Instr)) (startOff count : Nat) : Bool :=
  allBelow count (fun i =>
    (lookupInstr instrs (startOff + i * 4)).elim false isRestartPrefixSafe)

/-- Check async-preemption safety for a single reachable PC and its outgoing edges. -/
@[expose] def checkUnsafePointAt (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) (pc : Nat) : Bool :=
  (lookupInstr instrs pc).elim false (fun inst =>
    (lookupPcDataWithStart m.unsafePoint pc).elim false (fun p =>
      let up := p.1
      let startOff := p.2
      let selfOk :=
        if decide (up = unsafePointSafe) then
          !readsR27 inst && !writesR27 inst && !isLlSc inst
        else if decide (up = unsafePointUnsafe) then
          true
        else if isRestartVal up then
          !isLlSc inst &&
          Nat.blt 0 m.entryAddr &&
          Nat.ble startOff pc &&
          Nat.ble (pc - startOff) maxRestartDelta &&
          Nat.beq (startOff % 4) 0 &&
          memNat startOff reachable &&
          (lookupInstr instrs startOff).elim false (fun i0 => !readsR27 i0) &&
          checkRestartPrefix instrs startOff ((pc - startOff) / 4)
        else false
      let edgesOk :=
        (cfgSuccs pc inst).elim false (fun ns =>
          ns.all (fun t =>
            (lookupPcDataWithStart m.unsafePoint t).elim false (fun pt =>
              if isRestartVal pt.1 && Nat.blt pt.2 t then
                !isCall inst && Nat.beq (pc + 4) t
              else true)))
      selfOk && edgesOk))

/-- Check that every reachable PC inside `[wb.unsafeStart, wb.unsafeEnd)` is marked `-2`.
    `wb.unsafeStart` may precede `wb.loadOff` when a write-barrier join block is laid out earlier. -/
@[expose] def checkWbRegion (m : DecodedGoFuncMeta) (reachable : List Nat) (wb : WbRegion) : Bool :=
  Nat.ble wb.unsafeStart wb.unsafeEnd &&
  memNat wb.loadOff reachable &&
  reachable.all (fun pc =>
    if Nat.ble wb.unsafeStart pc && Nat.blt pc wb.unsafeEnd then isUnsafeAt m pc else true)

/-- Check `PCDATA_UnsafePoint` across all reachable PCs and declared write-barrier regions. -/
@[expose] def checkUnsafePoints (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) (wbRegions : List WbRegion) : Bool :=
  reachable.all (checkUnsafePointAt m instrs reachable) &&
  wbRegions.all (checkWbRegion m reachable)

/-- Check the call-site invariant required of a `BL morestack*` instruction at `pc`. -/
@[expose] def checkMorestackCallAt (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (pc : Nat) : Bool :=
  (lookupPcVal m.pcsp pc).elim false (fun sp => decide (sp = 0)) &&
  isUnsafeAt m pc &&
  (lookupPcData m.stackMapIdx (pc + 3)).elim false (fun smi =>
    decide (smi = -1) || decide (smi = 0)) &&
  Nat.ble 4 pc &&
  (lookupInstr instrs (pc - 4)).elim false isMovX3X30

/-- Walk straight-line instructions from a `morestack` slow-path start `pc` up to its `BL`/`BLR`,
    checking `pc ∈ reachable`, `pcsp = 0`, and `unsafePoint = -2` at every step. -/
@[expose] def checkMorestackWalk (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pc =>
    memNat pc reachable &&
    (lookupPcVal m.pcsp pc).elim false (fun sp => decide (sp = 0)) &&
    isUnsafeAt m pc &&
    (lookupInstr instrs pc).elim false (fun inst =>
      if isCall inst then
        checkMorestackCallAt m instrs pc
      else
        (succs pc inst).elim false (fun ns =>
          match ns with
          | [t] => Nat.beq t (pc + 4) && checkMorestackWalk m instrs reachable fuel (pc + 4)
          | _ => false))

/-- Check a single reachable `CMP SP, X16; BLS target` prologue stack-guard pair. -/
@[expose] def checkStackGuardAt (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable morestackStarts : List Nat) (pc : Nat) : Bool :=
  (lookupInstr instrs pc).elim false (fun inst =>
    if isCmpSpX16 inst then
      (lookupInstr instrs (pc + 4)).elim true (fun next =>
        (isBlsTarget (pc + 4) next).elim true (fun target =>
          isUnsafeAt m pc &&
          isUnsafeAt m (pc + 4) &&
          (morestackStarts.isEmpty || memNat target morestackStarts) &&
          checkMorestackWalk m instrs reachable (reachable.length + 1) target))
    else true)

/-- Check `morestack` slow paths, prologue `CMP SP, X16; BLS` pairs, and `CalleeKind.morestack`
    call sites. -/
@[expose] def checkMorestack (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable morestackStarts : List Nat) (callees : List CalleeAbi := []) : Bool :=
  morestackStarts.all (checkMorestackWalk m instrs reachable (reachable.length + 1)) &&
  reachable.all (checkStackGuardAt m instrs reachable morestackStarts) &&
  callees.all (fun c =>
    match c.kind with
    | .morestack => checkMorestackCallAt m instrs c.pcOff
    | _ => true)

/-- Check `locals` stack-map bounds at a GC safepoint with frame depth `pcsp` and row `k`. -/
@[expose] def checkLocalsBounds (m : DecodedGoFuncMeta) (pcsp : Int) (k : Nat) : Bool :=
  if localsActive pcsp then
    m.localsMap.elim false (fun lm =>
      lm.wf && Nat.blt 0 lm.n &&
      (if Nat.blt 0 lm.nbit then
        Nat.blt k lm.n && decide (-pcsp ≤ localsBitOff lm.nbit 0)
      else true))
  else true

/-- Check `args` stack-map bounds at a GC safepoint with row `k`. -/
@[expose] def checkArgsBounds (m : DecodedGoFuncMeta) (k : Nat) : Bool :=
  if decide (0 < m.argsSize) then
    m.argsMap.elim false (fun am => am.wf && Nat.blt 0 am.n && Nat.blt k am.n)
  else true

/-- Check `stkframe.getStackMap` bounds and `stackObjects` well-formedness at call site `pcOff`. -/
@[expose] def checkCallSiteBitmapBounds (m : DecodedGoFuncMeta) (pcOff : Nat) (pcsp : Int) : Bool :=
  decide (0 ≤ m.argsSize) &&
  m.stackObjects.all StackObjectRecord.wf &&
  (stackMapIndexAt m pcOff).elim false (fun k =>
    checkLocalsBounds m pcsp k && checkArgsBounds m k)

/-- Check call-site bitmap bounds and that every `1`-bit in active `locals[k]`, active `args[k]`,
    and every allocated `StackObjectRecord` holds a `GoWordTy.isValidPtr` word in `st`. -/
@[expose] def checkCallSiteBitmaps (m : DecodedGoFuncMeta) (pcOff : Nat) (pcsp : Int)
    (st : AbsState) : Bool :=
  checkCallSiteBitmapBounds m pcOff pcsp &&
  (stackMapIndexAt m pcOff).elim false (fun k =>
    let localsOk :=
      if localsActive pcsp then
        m.localsMap.elim false (fun lm =>
          allBelow lm.nbit (fun i =>
            !lm.getBit k i || (st.getSlot (localsBitOff lm.nbit i)).isValidPtr))
      else true
    let argsOk :=
      if decide (0 < m.argsSize) then
        m.argsMap.elim false (fun am =>
          allBelow am.nbit (fun i =>
            !am.getBit k i || (st.getSlot (argsBitOff i)).isValidPtr))
      else true
    let stkObjsOk :=
      m.stackObjects.all (fun obj =>
        if stkObjAllocated pcsp obj then
          allBelow obj.ptrWords (fun i =>
            !obj.getBit i || (st.getSlot (stkObjWordOff pcsp obj i)).isValidPtr)
        else true)
    localsOk && argsOk && stkObjsOk)

/-- Check that a `GoWordTy` holding `derivedPtr base` has its base in a register spilled by
    `asyncPreempt` (`R0..R26`, excluding `R27`/`REGTMP`) holding a live base pointer. -/
@[expose] def checkDerivedBase (st : AbsState) : GoWordTy → Bool
  | .derivedPtr base => Nat.ble base 26 && (st.getReg base).isBasePtr
  | _ => true

/-- Check conservative async-preemption safety of `st`: every active `derivedPtr base` in a register
    or stack slot has a live base pointer (`ptr`, `globalPtr`, or `stackPtr`) in `base`. -/
@[expose] def checkAsyncConservativeSafe (st : AbsState) : Bool :=
  st.regs.all (fun p => checkDerivedBase st (st.getReg p.1)) &&
  st.slots.all (fun p => checkDerivedBase st (st.getSlot p.1))

/-! ## Abstract Transfer Function & Typing Checker -/

/-- Round an `fp`-relative byte offset down to an 8-byte boundary. -/
@[expose] def alignDown8 (off : Int) : Int :=
  off - (off % 8)

/-- Mark `count` consecutive 8-byte slots starting at `start` as `scalar`. -/
@[expose] def clobberSlotsScalar (st : AbsState) (start : Int) : Nat → AbsState
  | 0 => st
  | n + 1 => clobberSlotsScalar (st.setSlot start .scalar) (start + 8) n

/-- Update `st` for a store of `nbytes` bytes of scalar/sub-word data at `fpOff`. -/
@[expose] def storeScalarRange (st : AbsState) (fpOff : Int) (nbytes : Nat) : AbsState :=
  if Nat.beq nbytes 0 then st
  else
    let lo := alignDown8 fpOff
    let hi := alignDown8 (fpOff + (nbytes : Int) - 1)
    let count := ((hi - lo) / 8).toNat + 1
    clobberSlotsScalar st lo count

/-- Update `st` for a GP store of width `sz` and abstract value `ty` at `fpOff`. -/
@[expose] def storeSlot (st : AbsState) (fpOff : Int) (sz : MemWidth) (ty : GoWordTy) : AbsState :=
  match sz with
  | .X64 =>
    if decide (fpOff % 8 = 0) then st.setSlot fpOff ty
    else storeScalarRange st fpOff 8
  | _ => storeScalarRange st fpOff sz.bytes

/-- Read an 8-byte aligned stack slot, returning `uninit` on unaligned accesses. -/
@[expose] def loadSlot64 (st : AbsState) (fpOff : Int) : GoWordTy :=
  if decide (fpOff % 8 = 0) then st.getSlot fpOff else .uninit

/-- Abstract type of `base + delta` for a constant signed offset `delta`. -/
@[expose] def addOffsetTy (baseTy : GoWordTy) (baseReg : Option Nat) (delta : Int) : GoWordTy :=
  if decide (delta = 0) then baseTy
  else
    match baseTy with
    | .zero | .scalar => .scalar
    | .globalPtr => .globalPtr
    | .stackPtr o => .stackPtr (o + delta)
    | .ptr => baseReg.elim .uninit .derivedPtr
    | .derivedPtr b => .derivedPtr b
    | .dead => .dead
    | .uninit => .uninit

/-- Abstract type of the false-branch result of a 64-bit `condSelect` (`CSEL`/`CSINC`/`CSINV`/`CSNEG`). -/
@[expose] def condSelectFalseTy (tm : GoWordTy) (rm : Option Nat) : CondSelectOp → GoWordTy
  | .CSEL => tm
  | .CSINC => addOffsetTy tm rm 1
  | .CSINV | .CSNEG => if tm.isScalarLike then .scalar else .uninit

/-- Abstract type of 64-bit register addition `rn + rm`. -/
@[expose] def addRegTy (tn : GoWordTy) (rn : Option Nat) (tm : GoWordTy) (rm : Option Nat) :
    GoWordTy :=
  if tn.isScalarLike && tm.isScalarLike then .scalar
  else if tm.isScalarLike then
    match tn with
    | .globalPtr => .globalPtr
    | .ptr | .stackPtr _ => rn.elim .uninit .derivedPtr
    | .derivedPtr b => .derivedPtr b
    | _ => .uninit
  else if tn.isScalarLike then
    match tm with
    | .globalPtr => .globalPtr
    | .ptr | .stackPtr _ => rm.elim .uninit .derivedPtr
    | .derivedPtr b => .derivedPtr b
    | _ => .uninit
  else .uninit

/-- Abstract type of 64-bit register subtraction `rn - rm`. -/
@[expose] def subRegTy (tn : GoWordTy) (rn : Option Nat) (tm : GoWordTy) : GoWordTy :=
  if tn.isScalarLike && tm.isScalarLike then .scalar
  else if tn.isValidPtr && tm.isValidPtr then .scalar
  else if tm.isScalarLike then
    match tn with
    | .globalPtr => .globalPtr
    | .ptr | .stackPtr _ => rn.elim .uninit .derivedPtr
    | .derivedPtr b => .derivedPtr b
    | _ => .uninit
  else .uninit

/-- Resolve `addr` to an `fp`-relative byte offset when its base is `SP` or a `stackPtr`. -/
@[expose] def addrFpOff (st : AbsState) (pcsp : Int) : AddrMode → Option Int
  | .Offset b off | .UnscaledOffset b off | .PreIndex b off =>
    match st.getRegOf b pcsp with
    | .stackPtr o => some (o + off.toInt)
    | _ => none
  | .PostIndex b _ =>
    match st.getRegOf b pcsp with
    | .stackPtr o => some o
    | _ => none
  | .RegOffset .. => none

/-- Apply `AddrMode` writeback to a non-`SP` base register. -/
@[expose] def applyAddrWb (st : AbsState) (pcsp : Int) : AddrMode → AbsState
  | .PreIndex b off | .PostIndex b off =>
    st.setRegOf b (addOffsetTy (st.getRegOf b pcsp) (regIdx? b) off.toInt)
  | _ => st

/-- Look up the external heap-load typing hint at `pcOff` (defaults to `uninit`). -/
@[expose] def lookupMemLoad (memLoads : List (Nat × GoWordTy)) (pcOff : Nat) : GoWordTy :=
  (lookupNat memLoads pcOff).getD .uninit

/-- Single-instruction abstract transfer for non-call, non-ret, non-trap instructions. -/
@[expose] def stepAbsInstr (pcOff : Nat) (pcsp : Int) (memLoads : List (Nat × GoWordTy))
    (st : AbsState) : Instr → Option AbsState
  | .adr _ rd _ => some (st.setRegOf rd .globalPtr)
  | .addSubImm .W64 op rd rn imm12 sh =>
    let v : Int := (addSubImmVal imm12 sh : Nat)
    let delta := match op with | .ADD | .ADDS => v | .SUB | .SUBS => -v
    some (st.setRegOf rd (addOffsetTy (st.getRegOf rn pcsp) (regIdx? rn) delta))
  | .addSubImm .W32 _ rd _ _ _ => some (st.setRegOf rd .scalar)
  | .logicalImm .W64 .ORR rd .xzr mask =>
    some (st.setRegOf rd (if Nat.beq mask.toFin.val 0 then .zero else .scalar))
  | .logicalImm _ _ rd _ _ => some (st.setRegOf rd .scalar)
  | .logicalShift .W64 .ORR rd .xzr rm _ 0 => some (st.setRegOf rd (st.getRegOf rm pcsp))
  | .logicalShift .W64 .ORR rd rn .xzr _ _ => some (st.setRegOf rd (st.getRegOf rn pcsp))
  | .logicalShift _ _ rd _ _ _ _ => some (st.setRegOf rd .scalar)
  | .moveWide _ .MOVZ rd imm16 _ =>
    some (st.setRegOf rd (if Nat.beq imm16.toFin.val 0 then .zero else .scalar))
  | .moveWide _ _ rd _ _ => some (st.setRegOf rd .scalar)
  | .addSubShift .W64 op rd rn rm _ amt =>
    let tn := st.getRegOf rn pcsp
    let tm := if Nat.beq amt 0 then st.getRegOf rm pcsp else .scalar
    let res := match op with
      | .ADD | .ADDS => addRegTy tn (regIdx? rn) tm (if Nat.beq amt 0 then regIdx? rm else none)
      | .SUB | .SUBS => subRegTy tn (regIdx? rn) tm
    some (st.setRegOf rd res)
  | .addSubShift .W32 _ rd _ _ _ _ => some (st.setRegOf rd .scalar)
  | .addSubExt .W64 op rd rn rm ext amt =>
    let tn := st.getRegOf rn pcsp
    let isFull := Nat.beq amt 0 && (match ext with | .UXTX | .SXTX => true | _ => false)
    let tm := if isFull then st.getRegOf rm pcsp else .scalar
    let res := match op with
      | .ADD | .ADDS => addRegTy tn (regIdx? rn) tm (if isFull then regIdx? rm else none)
      | .SUB | .SUBS => subRegTy tn (regIdx? rn) tm
    some (st.setRegOf rd res)
  | .addSubExt .W32 _ rd _ _ _ _ => some (st.setRegOf rd .scalar)
  | .condSelect .W64 op rd rn rm _ =>
    let falseTy := condSelectFalseTy (st.getRegOf rm pcsp) (regIdx? rm) op
    some (st.setRegOf rd (GoWordTy.join (st.getRegOf rn pcsp) falseTy))
  | .condSelect .W32 _ rd _ _ _ => some (st.setRegOf rd .scalar)
  | .bitfield _ _ rd _ _ _ | .extr _ rd _ _ _ | .addSubCarry _ _ rd _ _
  | .dataProc1 _ _ rd _ | .dataProc2 _ _ rd _ _ | .dataProc3 _ _ rd _ _ _
  | .crc32 _ _ rd _ _ => some (st.setRegOf rd .scalar)
  | .ldr w sz sg rt addr =>
    let valTy :=
      match w, sz, sg with
      | .W64, .X64, false =>
        (addrFpOff st pcsp addr).elim (lookupMemLoad memLoads pcOff) (loadSlot64 st)
      | _, _, _ => .scalar
    some ((applyAddrWb st pcsp addr).setRegOf rt valTy)
  | .ldrLit w sg rt _ =>
    let valTy := match w, sg with | .W64, false => lookupMemLoad memLoads pcOff | _, _ => .scalar
    some (st.setRegOf rt valTy)
  | .str sz rt addr =>
    let valTy := st.getRegOf rt pcsp
    let st1 := (addrFpOff st pcsp addr).elim st (fun o => storeSlot st o sz valTy)
    some (applyAddrWb st1 pcsp addr)
  | .ldp w sg rt1 rt2 addr =>
    let (t1, t2) :=
      match w, sg with
      | .W64, false =>
        (addrFpOff st pcsp addr).elim
          (lookupMemLoad memLoads pcOff, lookupMemLoad memLoads pcOff)
          (fun o => (loadSlot64 st o, loadSlot64 st (o + 8)))
      | _, _ => (.scalar, .scalar)
    some (((applyAddrWb st pcsp addr).setRegOf rt1 t1).setRegOf rt2 t2)
  | .stp w rt1 rt2 addr =>
    let t1 := st.getRegOf rt1 pcsp
    let t2 := st.getRegOf rt2 pcsp
    let st1 := (addrFpOff st pcsp addr).elim st (fun o =>
      match w with
      | .W64 => storeSlot (storeSlot st o .X64 t1) (o + 8) .X64 t2
      | .W32 => storeSlot (storeSlot st o .W32 .scalar) (o + 4) .W32 .scalar)
    some (applyAddrWb st1 pcsp addr)
  | .ldnp sz rn rt1 rt2 off =>
    let (t1, t2) :=
      match sz with
      | .X64 =>
        (addrFpOff st pcsp (.Offset rn off)).elim
          (lookupMemLoad memLoads pcOff, lookupMemLoad memLoads pcOff)
          (fun o => (loadSlot64 st o, loadSlot64 st (o + 8)))
      | _ => (.scalar, .scalar)
    some ((st.setRegOf rt1 t1).setRegOf rt2 t2)
  | .stnp sz rn rt1 rt2 off =>
    let t1 := st.getRegOf rt1 pcsp
    let t2 := st.getRegOf rt2 pcsp
    some ((addrFpOff st pcsp (.Offset rn off)).elim st (fun o =>
      match sz with
      | .X64 => storeSlot (storeSlot st o .X64 t1) (o + 8) .X64 t2
      | _ => storeSlot (storeSlot st o .W32 .scalar) (o + 4) .W32 .scalar))
  | .ldarStlr sz isLoad rn rt =>
    if isLoad then
      let ty := match sz with
        | .X64 => (addrFpOff st pcsp (.Offset rn 0#64)).elim
            (lookupMemLoad memLoads pcOff) (loadSlot64 st)
        | _ => .scalar
      some (st.setRegOf rt ty)
    else
      some ((addrFpOff st pcsp (.Offset rn 0#64)).elim st
        (fun o => storeSlot st o sz (st.getRegOf rt pcsp)))
  | .ldxr sz _ rn rt | .ldapr sz rn rt =>
    let ty := match sz with
      | .X64 => (addrFpOff st pcsp (.Offset rn 0#64)).elim
          (lookupMemLoad memLoads pcOff) (loadSlot64 st)
      | _ => .scalar
    some (st.setRegOf rt ty)
  | .stxr sz _ rs rn rt =>
    let st1 := (addrFpOff st pcsp (.Offset rn 0#64)).elim st
      (fun o => storeSlot st o sz (GoWordTy.join (st.getSlot o) (st.getRegOf rt pcsp)))
    some (st1.setRegOf rs .scalar)
  | .ldxp sz _ rn rt1 rt2 =>
    let (t1, t2) := match sz with
      | .X64 => (addrFpOff st pcsp (.Offset rn 0#64)).elim
          (lookupMemLoad memLoads pcOff, lookupMemLoad memLoads pcOff)
          (fun o => (loadSlot64 st o, loadSlot64 st (o + 8)))
      | _ => (.scalar, .scalar)
    some ((st.setRegOf rt1 t1).setRegOf rt2 t2)
  | .stxp sz _ rs rn rt1 rt2 =>
    let st1 := (addrFpOff st pcsp (.Offset rn 0#64)).elim st (fun o =>
      let s' := storeSlot st o sz (GoWordTy.join (st.getSlot o) (st.getRegOf rt1 pcsp))
      storeSlot s' (o + (sz.bytes : Int)) sz
        (GoWordTy.join (st.getSlot (o + (sz.bytes : Int))) (st.getRegOf rt2 pcsp)))
    some (st1.setRegOf rs .scalar)
  | .cas sz _ _ rs rn rt =>
    let oldTy := match sz with
      | .X64 => (addrFpOff st pcsp (.Offset rn 0#64)).elim
          (lookupMemLoad memLoads pcOff) (loadSlot64 st)
      | _ => .scalar
    let st1 := (addrFpOff st pcsp (.Offset rn 0#64)).elim st
      (fun o => storeSlot st o sz (GoWordTy.join (st.getSlot o) (st.getRegOf rt pcsp)))
    some (st1.setRegOf rs oldTy)
  | .casp sz _ _ rs rs2 rn rt1 rt2 =>
    let (t1, t2) := match sz with
      | .X64 => (addrFpOff st pcsp (.Offset rn 0#64)).elim
          (lookupMemLoad memLoads pcOff, lookupMemLoad memLoads pcOff)
          (fun o => (loadSlot64 st o, loadSlot64 st (o + 8)))
      | _ => (.scalar, .scalar)
    let st1 := (addrFpOff st pcsp (.Offset rn 0#64)).elim st (fun o =>
      let s' := storeSlot st o sz (GoWordTy.join (st.getSlot o) (st.getRegOf rt1 pcsp))
      storeSlot s' (o + (sz.bytes : Int)) sz
        (GoWordTy.join (st.getSlot (o + (sz.bytes : Int))) (st.getRegOf rt2 pcsp)))
    some ((st1.setRegOf rs t1).setRegOf rs2 t2)
  | .atomicRmw _ sz _ _ _ rn rt =>
    let oldTy := match sz with | .X64 => lookupMemLoad memLoads pcOff | _ => .scalar
    let st1 := (addrFpOff st pcsp (.Offset rn 0#64)).elim st
      (fun o => storeScalarRange st o sz.bytes)
    some (st1.setRegOf rt oldTy)
  | .ldapurStlur sz opc rn rt off =>
    if Nat.beq opc.toFin.val 0 then
      some ((addrFpOff st pcsp (.Offset rn off)).elim st
        (fun o => storeSlot st o sz (st.getRegOf rt pcsp)))
    else
      let ty := if Nat.beq opc.toFin.val 1 then
        match sz with
        | .X64 => (addrFpOff st pcsp (.Offset rn off)).elim
            (lookupMemLoad memLoads pcOff) (loadSlot64 st)
        | _ => .scalar
      else .scalar
      some (st.setRegOf rt ty)
  | .ldrSimd _ _ addr | .ldpSimd _ _ _ addr => some (applyAddrWb st pcsp addr)
  | .strSimd sz _ addr =>
    let st1 := (addrFpOff st pcsp addr).elim st (fun o => storeScalarRange st o sz.bytes)
    some (applyAddrWb st1 pcsp addr)
  | .stpSimd sz _ _ addr =>
    let st1 := (addrFpOff st pcsp addr).elim st (fun o => storeScalarRange st o (2 * sz.bytes))
    some (applyAddrWb st1 pcsp addr)
  | .stnpSimd sz _ _ rn off =>
    some ((addrFpOff st pcsp (.Offset rn off)).elim st
      (fun o => storeScalarRange st o (2 * sz.bytes)))
  | .sysReg isRead _ rt => some (if isRead then st.setRegOf rt .uninit else st)
  | .dcZva rt =>
    match st.getRegOf rt pcsp with
    | .stackPtr _ => none
    | _ => some st
  | .condCompareReg .. | .condCompareImm .. | .b _ | .bCond _ _ | .cbz .. | .tbz ..
  | .nop | .hint _ | .barrier _ _ | .msrDitImm _ | .prfm .. | .prfmLit ..
  | .ldrSimdLit .. | .ldnpSimd .. | .aes .. | .simdPmull .. => some st
  | _ => none

/-- Apply a list of `(reg, ty)` output bindings to `st`. -/
@[expose] def applyOutRegs (st : AbsState) : List (Nat × GoWordTy) → AbsState
  | [] => st
  | (r, ty) :: rest => applyOutRegs (st.setReg r ty) rest

/-- Kill all GC-tracked stack slots not covered by `slotCoveredByBitmaps` to `dead`. -/
@[expose] def killUncoveredSlots (m : DecodedGoFuncMeta) (pcsp : Int) (k : Nat) :
    List (Int × GoWordTy) → List (Int × GoWordTy)
  | [] => []
  | (off, ty) :: rest =>
    let ty' :=
      if ty.isGcTrackedPtr && !slotCoveredByBitmaps m pcsp k off then .dead else ty
    (off, ty') :: killUncoveredSlots m pcsp k rest

/-- Post-call abstract state for a GC safepoint call (`normal` or `morestack`). Preserves `R28`
    (`g`) and `R29` (`fp`), kills `R0..R27` and `R30` except `callee.outRegs`, and kills uncovered
    GC-tracked stack slots to `dead`. -/
@[expose] def postGcCallState (m : DecodedGoFuncMeta) (pcsp : Int) (k : Nat)
    (callee : CalleeAbi) (st : AbsState) : AbsState :=
  let base : AbsState :=
    { regs := [], slots := killUncoveredSlots m pcsp k st.slots, lrSaved := false }
  let kept := (base.setReg 28 (st.getReg 28)).setReg 29 (st.getReg 29)
  applyOutRegs kept callee.outRegs

/-- Post-call abstract state for a general `noGc` helper (e.g. `runtime.wbZero`, `runtime.wbMove`,
    `runtime.duff*`, or a `nosplit` call without a stack map): preserves all stack slots plus
    `R28` (`g`) and `R29` (`fp`), resets caller-saved registers `R0..R27` and `R30` to `uninit`,
    and applies `callee.outRegs`. -/
@[expose] def postNoGcCallState (callee : CalleeAbi) (st : AbsState) : AbsState :=
  let base : AbsState := { regs := [], slots := st.slots, lrSaved := false }
  let kept := (base.setReg 28 (st.getReg 28)).setReg 29 (st.getReg 29)
  applyOutRegs kept callee.outRegs

/-- Post-call abstract state for `runtime.gcWriteBarrier1..8` (`runtime/asm_arm64.s`): preserves all
    stack slots and `R0..R15, R19..R24, R26, R28, R29`, clobbers `R16, R17` (linker trampoline /
    flush), `R18` (platform/unused), `R25` (buffer-pointer return), `R27` (`REGTMP`), and `R30`
    (`LR`), and applies `callee.outRegs`. -/
@[expose] def postGcWriteBarrierCallState (callee : CalleeAbi) (st : AbsState) : AbsState :=
  let kept :=
    ((((((st.setReg 16 .uninit).setReg 17 .uninit).setReg 18 .uninit).setReg 25 .uninit).setReg
      27 .uninit).setReg 30 .uninit)
  applyOutRegs kept callee.outRegs

/-- Check that `callee.target` (when provided) matches a direct `BL`'s target address. -/
@[expose] def checkCalleeTarget (entryAddr pcOff : Nat) (inst : Instr) (callee : CalleeAbi) : Bool :=
  callee.target.elim true (fun want =>
    (blTargetAddr entryAddr pcOff inst).elim false (fun got => Nat.beq got want))

/-- Check that `st` satisfies every required `(reg, reqTy)` constraint. -/
@[expose] def checkRegReqs (st : AbsState) (reqs : List (Nat × GoWordTy)) : Bool :=
  reqs.all (fun p => GoWordTy.le (st.getReg p.1) p.2)

/-- Validate a call site and return its post-call `AbsState`. -/
@[expose] def stepAbsCall (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (pcOff : Nat) (pcsp : Int) (inst : Instr) (callee : CalleeAbi) (st : AbsState) :
    Option AbsState :=
  if !(checkCalleeTarget m.entryAddr pcOff inst callee && checkRegReqs st callee.inRegs) then
    none
  else
    match callee.kind with
    | .noGc =>
      if isUnsafeAt m pcOff then some (postNoGcCallState callee st) else none
    | .gcWriteBarrier =>
      if isUnsafeAt m pcOff then some (postGcWriteBarrierCallState callee st) else none
    | .normal =>
      if checkCallSiteBitmaps m pcOff pcsp st then
        (stackMapIndexAt m pcOff).map (fun k => postGcCallState m pcsp k callee st)
      else none
    | .morestack =>
      if checkMorestackCallAt m instrs pcOff && checkCallSiteBitmaps m pcOff pcsp st then
        (stackMapIndexAt m pcOff).map (fun k => postGcCallState m pcsp k callee st)
      else none

/-- Check local 1-step abstract typing, call-site bitmaps, return typing, and async-preemption
    derived-pointer safety at a single reachable PC. -/
@[expose] def checkAbstractTypingAt (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) (pc : Nat) : Bool :=
  (lookupInstr instrs pc).elim false (fun inst =>
    (lookupPcVal m.pcsp pc).elim false (fun pcsp =>
      (lookupBlockInv hint.blockInvs pc).elim false (fun st =>
        let asyncOk :=
          (lookupPcData m.unsafePoint pc).elim false (fun up =>
            if decide (up = unsafePointUnsafe) then true
            else checkAsyncConservativeSafe st)
        let stepOk :=
          if isCall inst then
            (lookupCallee hint.callees pc).elim false (fun callee =>
              (stepAbsCall m instrs pc pcsp inst callee st).elim false (fun st' =>
                (lookupBlockInv hint.blockInvs (pc + 4)).elim false (AbsState.le st')))
          else if isRet inst then
            checkRegReqs st hint.retRegs
          else if isTrap inst then
            true
          else
            (stepAbsInstr pc pcsp hint.memLoads st inst).elim false (fun st' =>
              (succs pc inst).elim false (fun ns =>
                ns.all (fun t =>
                  (lookupBlockInv hint.blockInvs t).elim false (AbsState.le st'))))
        asyncOk && stepOk)))

/-- Match a compiler-emitted `StackObjectRecord` hint against a linked record: compares `off`,
    `size`, `ptrBytes`, and `gcbits` strictly, and allows `hint.gcdataOff = 0` (pre-link) or an
    exact `gcdataOff` match. -/
@[expose] def matchStackObjHint (h m : StackObjectRecord) : Bool :=
  decide (h.off = m.off) && Nat.beq h.size m.size && Nat.beq h.ptrBytes m.ptrBytes &&
  (Nat.beq h.gcdataOff 0 || Nat.beq h.gcdataOff m.gcdataOff) &&
  beqBytes h.gcbits m.gcbits

/-- Elementwise `matchStackObjHint` on `List StackObjectRecord`. -/
@[expose] def matchStackObjHints : List StackObjectRecord → List StackObjectRecord → Bool
  | [], [] => true
  | h :: hs, m :: ms => matchStackObjHint h m && matchStackObjHints hs ms
  | _, _ => false

/-- Check abstract typing across all reachable PCs against `hint.blockInvs`. -/
@[expose] def checkAbstractTyping (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) : Bool :=
  (hint.stkObjs.isEmpty || matchStackObjHints hint.stkObjs m.stackObjects) &&
  (lookupBlockInv hint.blockInvs 0).elim false (AbsState.le hint.entryState) &&
  hint.reachable.all (checkAbstractTypingAt m instrs hint)

/-! ## Untrusted Forward Invariant Inference Helper -/

/-- Insert or join `(pc, st)` into a `List BlockInv`. -/
@[expose] def upsertBlockInv (pc : Nat) (st : AbsState) : List BlockInv → List BlockInv
  | [] => [{ pcOff := pc, state := st }]
  | b :: bs =>
    if Nat.beq b.pcOff pc then { pcOff := pc, state := AbsState.join b.state st } :: bs
    else b :: upsertBlockInv pc st bs

/-- Propagate one sweep over `pcs` using `stepAbsInstr` / `stepAbsCall`. -/
@[expose] def inferSweep (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) (invs : List BlockInv) : List Nat → List BlockInv
  | [] => invs
  | pc :: rest =>
    let invs' :=
      (lookupBlockInv invs pc).elim invs (fun st =>
        (lookupInstr instrs pc).elim invs (fun inst =>
          (lookupPcVal m.pcsp pc).elim invs (fun pcsp =>
            if isCall inst then
              (lookupCallee hint.callees pc).elim invs (fun callee =>
                (stepAbsCall m instrs pc pcsp inst callee st).elim invs (fun st' =>
                  upsertBlockInv (pc + 4) st' invs))
            else if isRet inst || isTrap inst then invs
            else
              (stepAbsInstr pc pcsp hint.memLoads st inst).elim invs (fun st' =>
                (succs pc inst).elim invs (fun ns =>
                  ns.foldl (fun acc t => upsertBlockInv t st' acc) invs)))))
    inferSweep m instrs hint invs' rest

/-- Fuel-bounded forward propagation computing a candidate `blockInvs` list from `hint.entryState`
    and any seed entries in `hint.blockInvs`. Output is always re-checked by `checkAbstractTyping`. -/
@[expose] def inferBlockInvsAux (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) : Nat → List BlockInv → List BlockInv
  | 0, invs => invs
  | fuel + 1, invs =>
    inferBlockInvsAux m instrs hint fuel (inferSweep m instrs hint invs hint.reachable)

/-- Convenience wrapper running `rounds` forward-propagation sweeps (default `2`) starting from
    `hint.entryState` at PC `0` (plus any seed `hint.blockInvs`). -/
@[expose] def inferBlockInvs (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) (rounds : Nat := 2) : List BlockInv :=
  inferBlockInvsAux m instrs hint rounds (upsertBlockInv 0 hint.entryState hint.blockInvs)

end

end ProofLib.Arm64.Go
