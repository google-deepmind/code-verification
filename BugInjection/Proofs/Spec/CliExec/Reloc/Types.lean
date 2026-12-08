/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState

/-!
# Region-Relocatable Byte-Provenance Execution State (`Reloc.Types`)

Defines the byte-level provenance metadata (`ByteTag`, `RegTag`, `VRegTag`, `RegionInfo`,
`RelocMeta`, `RelocState`) layered over `FastState` so that non-fixed `SYS_mmap` allocations placed
at arbitrary `ValidMmapAddr` bases are simulated universally under demonic `ProcessRunsTo`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.Types

public section

set_option autoImplicit false

open Arm64 (ExecStatus LinuxVmMeta Mem Memory PState Perm Reg SigAltStack State TraceEvent)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree Cell btGet btGet_btSet_ne btGet_btSet_same btGet_empty btSet
  withForcedBV withForcedBinTree withForcedBinTree_eq withForcedBV_eq withForcedNat
  withForcedNat_eq
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)

/-- Canonical base address for the first non-fixed `SYS_mmap` region (`2 ^ 47`).
Strictly above `cliProcessInputs`'s `stackTop = 0x7fff_ffff_0000` and below `USER_VA_LIMIT = 2 ^ 48`,
so canonical non-fixed regions are automatically disjoint from ELF segments, `brk`, and stack. -/
@[expose] def CANON_MMAP_BASE : BitVec 64 := 0x800000000000#64

/-- Upper bound on the base (non-region) virtual address space (`2 ^ 47`). -/
@[expose] def BASE_VA_LIMIT : Nat := 140737488355328

/-- Minimum canonical stride between consecutive non-fixed `SYS_mmap` regions (`16 MiB`). -/
@[expose] def CANON_MMAP_STRIDE : Nat := 0x01000000

/-- Maximum size of a single non-fixed `SYS_mmap` region handled by the VA-gap lemma (`256 MiB`). -/
@[expose] def MAX_REGION_SIZE : Nat := 268435456

/-- Maximum number of non-fixed `SYS_mmap` regions handled by the VA-gap lemma. -/
@[expose] def MAX_REGIONS : Nat := 512

@[expose] section

/-- Byte-level provenance tag for a single byte in a register or memory cell. -/
inductive ByteTag where
  | concrete
  | ptrByte (r : Nat) (off : BitVec 64) (lane : Fin 8)
  | masked (mask : BitVec 8)
  deriving DecidableEq, Repr, Inhabited

/-- 64-bit register provenance tag with fast paths for all-concrete and whole-pointer values. -/
inductive RegTag where
  | concrete
  | ptr (r : Nat) (off : BitVec 64)
  | bytes (b0 b1 b2 b3 b4 b5 b6 b7 : ByteTag)
  deriving DecidableEq, Repr, Inhabited

/-- 128-bit SIMD register provenance tag with a fast path for all-concrete vectors. -/
inductive VRegTag where
  | concrete
  | lanes (lo hi : RegTag)
  deriving DecidableEq, Repr, Inhabited

/-- Metadata for one canonical non-fixed `SYS_mmap` region. -/
structure RegionInfo where
  canonBase : BitVec 64
  size      : Nat
  live      : Bool
  deriving DecidableEq, Repr, Inhabited

end

/-- Sparse 64-byte cache line of `ByteTag`s (depth-6 `BinTree`, absent = `.concrete`). -/
abbrev TagLine64 := BinTree ByteTag

/-- Sparse depth-58 tree of 64-byte `ByteTag` cache lines (absent = all `.concrete`). -/
abbrev MemTags := BinTree TagLine64

/-- Provenance metadata accompanying a canonical `FastState`. -/
structure RelocMeta where
  gprTags       : BinTree RegTag := .empty
  vregTags      : BinTree VRegTag := .empty
  memTags       : MemTags := .empty
  regions       : List RegionInfo := []
  nextCanonBase : BitVec 64 := CANON_MMAP_BASE
  deriving Repr

/-- Region-relocatable execution state pairing a canonical `FastState` with provenance metadata. -/
structure RelocState where
  fs : FastState
  rm : RelocMeta := {}

/-- Initial `RelocState` from a concrete `FastState` (no regions, all tags `.concrete`). -/
@[expose] def RelocState.ofFast (fs : FastState) : RelocState :=
  { fs := fs, rm := {} }

/-! ## Byte Extraction & Tag Normalization Helpers -/

/-- Extract byte `j` (`0..7`) of a 64-bit value. -/
@[expose] def bv64Byte (v : BitVec 64) (j : Nat) : BitVec 8 :=
  (v >>> (8 * j)).truncate 8

/-- Extract byte `j` (`0..15`) of a 128-bit value. -/
@[expose] def bv128Byte (v : BitVec 128) (j : Nat) : BitVec 8 :=
  (v >>> (8 * j)).truncate 8

/-- Read byte tag `j` (`0..7`) of a `RegTag`. -/
@[expose] def RegTag.getByte (t : RegTag) (j : Nat) : ByteTag :=
  match t with
  | .concrete => .concrete
  | .ptr r off =>
    if h : j < 8 then .ptrByte r off ⟨j, h⟩ else .concrete
  | .bytes b0 b1 b2 b3 b4 b5 b6 b7 =>
    match j with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
    | _ => .concrete

/-- Collapse 8 `ByteTag`s into the canonical `RegTag` form (`.concrete`, `.ptr r off`, or `.bytes`). -/
@[expose] def RegTag.ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 : ByteTag) : RegTag :=
  match b0, b1, b2, b3, b4, b5, b6, b7 with
  | .concrete, .concrete, .concrete, .concrete,
    .concrete, .concrete, .concrete, .concrete => .concrete
  | .ptrByte r0 o0 ⟨0, _⟩, .ptrByte r1 o1 ⟨1, _⟩,
    .ptrByte r2 o2 ⟨2, _⟩, .ptrByte r3 o3 ⟨3, _⟩,
    .ptrByte r4 o4 ⟨4, _⟩, .ptrByte r5 o5 ⟨5, _⟩,
    .ptrByte r6 o6 ⟨6, _⟩, .ptrByte r7 o7 ⟨7, _⟩ =>
    if r0 == r1 && r0 == r2 && r0 == r3 && r0 == r4 && r0 == r5 && r0 == r6 && r0 == r7 &&
       o0 == o1 && o0 == o2 && o0 == o3 && o0 == o4 && o0 == o5 && o0 == o6 && o0 == o7 then
      .ptr r0 o0
    else
      .bytes b0 b1 b2 b3 b4 b5 b6 b7
  | _, _, _, _, _, _, _, _ =>
    .bytes b0 b1 b2 b3 b4 b5 b6 b7

/-- Normalize a `RegTag` (collapsing all-concrete or full-pointer `.bytes`). -/
@[expose] def RegTag.normalize : RegTag → RegTag
  | .concrete => .concrete
  | .ptr r off => .ptr r off
  | .bytes b0 b1 b2 b3 b4 b5 b6 b7 => RegTag.ofBytes b0 b1 b2 b3 b4 b5 b6 b7

/-- Also reconstruct `.ptr r off` when bytes `0..5` match `ptrByte r off 0..5` and bytes `6..7` are
`.concrete` (from 48-bit pointer splitting) with canonical `off.toNat < reg.size` and zero upper bytes. -/
@[expose] def RegTag.asWholePtr (regions : List RegionInfo) (canon : BitVec 64) (t : RegTag) :
    Option (Nat × BitVec 64) :=
  match t with
  | .ptr r off => some (r, off)
  | .bytes (.ptrByte r0 o0 ⟨0, _⟩) (.ptrByte r1 o1 ⟨1, _⟩)
           (.ptrByte r2 o2 ⟨2, _⟩) (.ptrByte r3 o3 ⟨3, _⟩)
           (.ptrByte r4 o4 ⟨4, _⟩) (.ptrByte r5 o5 ⟨5, _⟩)
           .concrete .concrete =>
    if r0 == r1 && r0 == r2 && r0 == r3 && r0 == r4 && r0 == r5 &&
       o0 == o1 && o0 == o2 && o0 == o3 && o0 == o4 && o0 == o5 &&
       bv64Byte canon 6 == 0#8 && bv64Byte canon 7 == 0#8 then
      match regions[r0]? with
      | some reg => if decide (o0.toNat < reg.size) then some (r0, o0) else none
      | none => none
    else none
  | _ => none

@[expose] def VRegTag.lo : VRegTag → RegTag
  | .concrete => .concrete
  | .lanes lo _ => lo

@[expose] def VRegTag.hi : VRegTag → RegTag
  | .concrete => .concrete
  | .lanes _ hi => hi

@[expose] def VRegTag.mkNorm (lo hi : RegTag) : VRegTag :=
  match lo, hi with
  | .concrete, .concrete => .concrete
  | _, _ => .lanes lo hi

/-! ## Strict WHNF Forcing & Sparse Tree Accessors -/

@[inline, expose] def withForcedByteTag {α : Type} (t : ByteTag) (k : ByteTag → α) : α :=
  match t with
  | .concrete => k .concrete
  | .ptrByte r off lane =>
    withForcedNat r fun r' =>
    withForcedBV off fun off' =>
      k (.ptrByte r' off' lane)
  | .masked m =>
    withForcedBV m fun m' =>
      k (.masked m')

@[simp] theorem withForcedByteTag_eq {α : Type} (t : ByteTag) (k : ByteTag → α) :
    withForcedByteTag t k = k t := by
  cases t with
  | concrete => rfl
  | ptrByte r off lane => simp [withForcedByteTag]
  | masked m => simp [withForcedByteTag]

@[inline, expose] def withForcedRegTag {α : Type} (t : RegTag) (k : RegTag → α) : α :=
  match t with
  | .concrete => k .concrete
  | .ptr r off =>
    withForcedNat r fun r' =>
    withForcedBV off fun off' =>
      k (.ptr r' off')
  | .bytes b0 b1 b2 b3 b4 b5 b6 b7 =>
    withForcedByteTag b0 fun b0' =>
    withForcedByteTag b1 fun b1' =>
    withForcedByteTag b2 fun b2' =>
    withForcedByteTag b3 fun b3' =>
    withForcedByteTag b4 fun b4' =>
    withForcedByteTag b5 fun b5' =>
    withForcedByteTag b6 fun b6' =>
    withForcedByteTag b7 fun b7' =>
      k (.bytes b0' b1' b2' b3' b4' b5' b6' b7')

@[simp] theorem withForcedRegTag_eq {α : Type} (t : RegTag) (k : RegTag → α) :
    withForcedRegTag t k = k t := by
  cases t <;> simp [withForcedRegTag]

@[inline, expose] def withForcedVRegTag {α : Type} (t : VRegTag) (k : VRegTag → α) : α :=
  match t with
  | .concrete => k .concrete
  | .lanes lo hi =>
    withForcedRegTag lo fun lo' =>
    withForcedRegTag hi fun hi' =>
      k (.lanes lo' hi')

@[simp] theorem withForcedVRegTag_eq {α : Type} (t : VRegTag) (k : VRegTag → α) :
    withForcedVRegTag t k = k t := by
  cases t <;> simp [withForcedVRegTag]

@[expose] def getGprTag (rm : RelocMeta) (r : Reg) : RegTag :=
  match r with
  | .gpr idx =>
    if idx == 31#5 then .concrete
    else (btGet 5 rm.gprTags idx.toNat).getD .concrete
  | .sp => .concrete
  | .xzr => .concrete

@[expose] def setGprTag (rm : RelocMeta) (r : Reg) (t : RegTag) : RelocMeta :=
  match r with
  | .gpr idx =>
    if idx == 31#5 then rm
    else
      match t, btGet 5 rm.gprTags idx.toNat with
      | .concrete, none => rm
      | .concrete, some .concrete => rm
      | _, _ =>
        withForcedRegTag t fun t' =>
        withForcedBinTree (btSet 5 rm.gprTags idx.toNat t') fun g' =>
          { rm with gprTags := g' }
  | _ => rm

@[expose] def getVRegTag (rm : RelocMeta) (idx : BitVec 5) : VRegTag :=
  (btGet 5 rm.vregTags idx.toNat).getD .concrete

@[expose] def setVRegTag (rm : RelocMeta) (idx : BitVec 5) (t : VRegTag) : RelocMeta :=
  match t, btGet 5 rm.vregTags idx.toNat with
  | .concrete, none => rm
  | .concrete, some .concrete => rm
  | _, _ =>
    withForcedVRegTag t fun t' =>
    withForcedBinTree (btSet 5 rm.vregTags idx.toNat t') fun v' =>
      { rm with vregTags := v' }

/-- Look up the `ByteTag` at canonical byte address `a`. -/
@[expose] def getMemByteTag (mt : MemTags) (a : BitVec 64) : ByteTag :=
  match btGet 58 mt (a.toNat / 64) with
  | none => .concrete
  | some line => (btGet 6 line (a.toNat % 64)).getD .concrete

/-- Update the `ByteTag` at canonical byte address `a`, avoiding allocation when writing `.concrete`
to an empty cache line. -/
@[expose] def setMemByteTag (mt : MemTags) (a : BitVec 64) (t : ByteTag) : MemTags :=
  let hi := a.toNat / 64
  let lo := a.toNat % 64
  match btGet 58 mt hi with
  | none =>
    match t with
    | .concrete => mt
    | _ =>
      withForcedByteTag t fun t' =>
      withForcedBinTree (btSet 6 .empty lo t') fun line' =>
      withForcedBinTree (btSet 58 mt hi line') fun mt' => mt'
  | some line =>
    match t, btGet 6 line lo with
    | .concrete, none => mt
    | .concrete, some .concrete => mt
    | _, _ =>
      withForcedByteTag t fun t' =>
      withForcedBinTree (btSet 6 line lo t') fun line' =>
      withForcedBinTree (btSet 58 mt hi line') fun mt' => mt'

/-- Clear `n` bytes of `memTags` starting at `ea` (sets each byte to `.concrete`). -/
@[expose] def clearMemTagsLoop (mt : MemTags) (ea : BitVec 64) : Nat → MemTags
  | 0 => mt
  | n + 1 => clearMemTagsLoop (setMemByteTag mt ea .concrete) (ea + 1#64) n

/-- Clear a 64-byte aligned cache line of `memTags` in one O(1) tree update. -/
@[expose] def clearMemTagLine64 (mt : MemTags) (lineIdx : Nat) : MemTags :=
  match btGet 58 mt lineIdx with
  | none => mt
  | some _ => withForcedBinTree (btSet 58 mt lineIdx .empty) fun mt' => mt'

/-- Clear `nLines` consecutive 64-byte cache lines starting at `lineIdx`. -/
@[expose] def clearMemTagLines (mt : MemTags) (lineIdx : Nat) : Nat → MemTags
  | 0 => mt
  | n + 1 => clearMemTagLines (clearMemTagLine64 mt lineIdx) (lineIdx + 1) n

/-- True iff every byte in `[ea, ea + n)` has tag `.concrete`. -/
@[expose] def allConcreteMemTags (mt : MemTags) (ea : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => (getMemByteTag mt ea == .concrete) && allConcreteMemTags mt (ea + 1#64) n

/-- Read a single byte tag for a sub-64-bit load (`n < 8`), collapsing provably-zero upper bytes
(`lane ≥ 6` of an in-bounds pointer `off < reg.size`) to `.concrete`. -/
@[expose] def readSub64ByteTag (regions : List RegionInfo) (mt : MemTags) (a : BitVec 64) : ByteTag :=
  match getMemByteTag mt a with
  | .ptrByte r off lane =>
    if lane.val ≥ 6 then
      match regions[r]? with
      | some reg => if decide (off.toNat < reg.size) then .concrete else .ptrByte r off lane
      | none => .ptrByte r off lane
    else .ptrByte r off lane
  | t => t

/-- Read `n` bytes (`1, 2, 4, 8`) of memory tags into a normalized `RegTag`. -/
@[expose] def readMemRegTag (regions : List RegionInfo) (mt : MemTags) (ea : BitVec 64) (n : Nat) :
    RegTag :=
  match n with
  | 1 =>
    let b0 := readSub64ByteTag regions mt ea
    match b0 with
    | .concrete => .concrete
    | _ => .bytes b0 .concrete .concrete .concrete .concrete .concrete .concrete .concrete
  | 2 =>
    let b0 := readSub64ByteTag regions mt ea
    let b1 := readSub64ByteTag regions mt (ea + 1#64)
    RegTag.ofBytes b0 b1 .concrete .concrete .concrete .concrete .concrete .concrete
  | 4 =>
    let b0 := readSub64ByteTag regions mt ea
    let b1 := readSub64ByteTag regions mt (ea + 1#64)
    let b2 := readSub64ByteTag regions mt (ea + 2#64)
    let b3 := readSub64ByteTag regions mt (ea + 3#64)
    RegTag.ofBytes b0 b1 b2 b3 .concrete .concrete .concrete .concrete
  | 8 =>
    RegTag.ofBytes
      (getMemByteTag mt ea)
      (getMemByteTag mt (ea + 1#64))
      (getMemByteTag mt (ea + 2#64))
      (getMemByteTag mt (ea + 3#64))
      (getMemByteTag mt (ea + 4#64))
      (getMemByteTag mt (ea + 5#64))
      (getMemByteTag mt (ea + 6#64))
      (getMemByteTag mt (ea + 7#64))
  | _ => .concrete

/-- Write the low `n` bytes (`1, 2, 4, 8`) of `rt` into `memTags` starting at `ea`. -/
@[expose] def writeMemRegTag (mt : MemTags) (ea : BitVec 64) (n : Nat) (rt : RegTag) : MemTags :=
  match rt with
  | .concrete =>
    if Nat.ble (ea.toNat % 64 + n) 64 then
      match btGet 58 mt (ea.toNat / 64) with
      | none => mt
      | some _ => clearMemTagsLoop mt ea n
    else clearMemTagsLoop mt ea n
  | _ =>
    match n with
    | 1 => setMemByteTag mt ea (rt.getByte 0)
    | 2 =>
      let mt1 := setMemByteTag mt ea (rt.getByte 0)
      setMemByteTag mt1 (ea + 1#64) (rt.getByte 1)
    | 4 =>
      let mt1 := setMemByteTag mt ea (rt.getByte 0)
      let mt2 := setMemByteTag mt1 (ea + 1#64) (rt.getByte 1)
      let mt3 := setMemByteTag mt2 (ea + 2#64) (rt.getByte 2)
      setMemByteTag mt3 (ea + 3#64) (rt.getByte 3)
    | 8 =>
      let mt1 := setMemByteTag mt ea (rt.getByte 0)
      let mt2 := setMemByteTag mt1 (ea + 1#64) (rt.getByte 1)
      let mt3 := setMemByteTag mt2 (ea + 2#64) (rt.getByte 2)
      let mt4 := setMemByteTag mt3 (ea + 3#64) (rt.getByte 3)
      let mt5 := setMemByteTag mt4 (ea + 4#64) (rt.getByte 4)
      let mt6 := setMemByteTag mt5 (ea + 5#64) (rt.getByte 5)
      let mt7 := setMemByteTag mt6 (ea + 6#64) (rt.getByte 6)
      setMemByteTag mt7 (ea + 7#64) (rt.getByte 7)
    | _ => clearMemTagsLoop mt ea n

/-! ## Semantic Invariants (`RelocAgrees`) -/

/-- Agreement of one real byte against a canonical byte and its `ByteTag` under region-base
assignment `env`. -/
@[expose] def ByteTag.Agrees (env : Nat → BitVec 64) (canon real : BitVec 8) : ByteTag → Prop
  | .concrete => real = canon
  | .ptrByte r off lane => real = bv64Byte (env r + off) lane.val
  | .masked m => (real &&& m) = (canon &&& m)

/-- Agreement of a 64-bit register value against canonical `canon` and its `RegTag`. -/
@[expose] def RegTag.Agrees (env : Nat → BitVec 64) (canon real : BitVec 64) (t : RegTag) : Prop :=
  ∀ j : Nat, j < 8 → ByteTag.Agrees env (bv64Byte canon j) (bv64Byte real j) (t.getByte j)

/-- Agreement of a 128-bit SIMD register against canonical `canon` and its `VRegTag`. -/
@[expose] def VRegTag.Agrees (env : Nat → BitVec 64) (canon real : BitVec 128) (t : VRegTag) : Prop :=
  RegTag.Agrees env (canon.truncate 64) (real.truncate 64) t.lo ∧
  RegTag.Agrees env ((canon >>> 64).truncate 64) ((real >>> 64).truncate 64) t.hi

/-- Agreement of one memory cell `(perm, vmMeta, byte)` under `ByteTag`. -/
@[expose] def CellAgrees (env : Nat → BitVec 64) (c_canon c_real : Option Cell) (t : ByteTag) : Prop :=
  match c_canon, c_real with
  | none, none => True
  | some (pm1, b1), some (pm2, b2) => pm1 = pm2 ∧ ByteTag.Agrees env b1 b2 t
  | _, _ => False

/-- Canonical well-formedness of the `regions` table in `[2 ^ 47, 2 ^ 48)`. -/
structure RegionsCanonValid (regions : List RegionInfo) (nextBase : BitVec 64) : Prop where
  count_le : regions.length ≤ MAX_REGIONS
  next_ge : BASE_VA_LIMIT ≤ nextBase.toNat
  next_mod : nextBase.toNat % Arm64.PAGE_SIZE = 0
  next_le : nextBase.toNat ≤ Arm64.USER_VA_LIMIT
  entries : ∀ (r : Nat) (hr : r < regions.length),
    let reg := regions[r]
    0 < reg.size ∧
    reg.size % Arm64.PAGE_SIZE = 0 ∧
    reg.size ≤ MAX_REGION_SIZE ∧
    BASE_VA_LIMIT ≤ reg.canonBase.toNat ∧
    reg.canonBase.toNat % Arm64.PAGE_SIZE = 0 ∧
    reg.canonBase.toNat + reg.size ≤ nextBase.toNat
  disjoint : ∀ (r1 r2 : Nat) (h1 : r1 < regions.length) (h2 : r2 < regions.length),
    r1 ≠ r2 →
    regions[r1].canonBase.toNat + regions[r1].size ≤ regions[r2].canonBase.toNat ∨
    regions[r2].canonBase.toNat + regions[r2].size ≤ regions[r1].canonBase.toNat

/-- Validity of a concrete region-base assignment `env` relative to `regions` and canonical `fm`. -/
structure EnvValid (regions : List RegionInfo) (fm : FastMem) (env : Nat → BitVec 64) : Prop where
  bounds : ∀ (r : Nat) (hr : r < regions.length),
    let reg := regions[r]
    Arm64.MMAP_MIN_ADDR ≤ (env r).toNat ∧
    (env r).toNat % Arm64.PAGE_SIZE = 0 ∧
    (env r).toNat + reg.size ≤ Arm64.USER_VA_LIMIT
  live_disjoint : ∀ (r1 r2 : Nat) (h1 : r1 < regions.length) (h2 : r2 < regions.length),
    r1 ≠ r2 →
    regions[r1].live = true →
    regions[r2].live = true →
    (env r1).toNat + regions[r1].size ≤ (env r2).toNat ∨
    (env r2).toNat + regions[r2].size ≤ (env r1).toNat
  disjoint_base : ∀ (r : Nat) (hr : r < regions.length),
    regions[r].live = true →
    ∀ off < regions[r].size,
      let a := env r + BitVec.ofNat 64 off
      a.toNat < BASE_VA_LIMIT → fm.cellAt a = none

/-- Canonical memory domain invariant: base memory lies strictly below `BASE_VA_LIMIT` (`2 ^ 47`),
live regions are mapped `Perm.rw` (non-frozen) at their canonical intervals, and everything else at
`≥ 2 ^ 47` is unmapped. -/
structure CanonMemValid (regions : List RegionInfo) (fm : FastMem) : Prop where
  live_mapped_rw : ∀ (r : Nat) (hr : r < regions.length),
    regions[r].live = true →
    ∀ off < regions[r].size,
      ∃ vm b, fm.cellAt (regions[r].canonBase + BitVec.ofNat 64 off) =
        some (some (Perm.rw, vm), b)
  upper_only_live : ∀ a : BitVec 64,
    BASE_VA_LIMIT ≤ a.toNat →
    fm.cellAt a ≠ none →
    ∃ (r : Nat) (hr : r < regions.length),
      regions[r].live = true ∧
      regions[r].canonBase.toNat ≤ a.toNat ∧
      a.toNat < regions[r].canonBase.toNat + regions[r].size

/-- Address `a` lies inside live real region `r` at offset `off`. -/
@[expose] def InRealRegion (regions : List RegionInfo) (env : Nat → BitVec 64)
    (a : BitVec 64) (r : Nat) (hr : r < regions.length) : Prop :=
  regions[r].live = true ∧
  (env r).toNat ≤ a.toNat ∧
  a.toNat < (env r).toNat + regions[r].size

/-- Bijective cell-level memory agreement between canonical `(fm, rm.memTags)` and real `m`. -/
structure RelocMemAgrees (rm : RelocMeta) (fm : FastMem) (env : Nat → BitVec 64) (m : Memory) : Prop where
  live_region : ∀ (r : Nat) (hr : r < rm.regions.length),
    rm.regions[r].live = true →
    ∀ off < rm.regions[r].size,
      CellAgrees env
        (fm.cellAt (rm.regions[r].canonBase + BitVec.ofNat 64 off))
        (m.cells (env r + BitVec.ofNat 64 off))
        (getMemByteTag rm.memTags (rm.regions[r].canonBase + BitVec.ofNat 64 off))
  non_region_base : ∀ a : BitVec 64,
    (∀ (r : Nat) (hr : r < rm.regions.length), ¬ InRealRegion rm.regions env a r hr) →
    a.toNat < BASE_VA_LIMIT →
    CellAgrees env (fm.cellAt a) (m.cells a) (getMemByteTag rm.memTags a)
  non_region_upper : ∀ a : BitVec 64,
    (∀ (r : Nat) (hr : r < rm.regions.length), ¬ InRealRegion rm.regions env a r hr) →
    BASE_VA_LIMIT ≤ a.toNat →
    m.cells a = none

/-- Full state agreement between `st : RelocState` and real `s : State` under region assignment `env`. -/
structure RelocAgrees (st : RelocState) (env : Nat → BitVec 64) (s : State) : Prop where
  regionsValid : RegionsCanonValid st.rm.regions st.rm.nextCanonBase
  envValid     : EnvValid st.rm.regions st.fs.mem env
  canonValid   : CanonMemValid st.rm.regions st.fs.mem
  memAgrees    : RelocMemAgrees st.rm st.fs.mem env s.mem
  gprAgrees    : ∀ idx : BitVec 5, idx ≠ 31#5 →
    RegTag.Agrees env (st.fs.regs.readGpr idx) (s.readReg64 (.gpr idx)) (getGprTag st.rm (.gpr idx))
  vregAgrees   : ∀ idx : BitVec 5,
    VRegTag.Agrees env (st.fs.regs.readVReg idx) (s.readVReg128 idx) (getVRegTag st.rm idx)
  sp           : st.fs.sp = s.sp
  pc           : st.fs.pc = s.pc
  pstate       : st.fs.pstate = s.pstate
  tpidrEl0     : st.fs.tpidrEl0 = s.tpidrEl0
  fpsr         : st.fs.fpsr = s.fpsr
  brkStart     : st.fs.brkStart = s.brkStart
  brk          : st.fs.brk = s.brk
  physMemAvail : st.fs.physMemAvail = s.physMemAvail
  fs           : st.fs.fs.Agrees s.fs
  exclFails    : st.fs.exclFails = s.exclFails
  trace        : st.fs.trace = s.trace
  status       : st.fs.status = s.status
  sigAltStack  : st.fs.sigAltStack = s.sigAltStack

/-! ## Core Bitvector & Tag Agreement Lemmas -/

theorem bv64_eq_of_bytes_eq {a b : BitVec 64}
    (h : ∀ j : Nat, j < 8 → bv64Byte a j = bv64Byte b j) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 8 := by omega
  have hbyte := h (i / 8) hj
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hbyte
  simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] at hbit
  have hmod : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hadd : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hmod, hadd] using hbit

theorem bv128_eq_of_halves {a b : BitVec 128}
    (hlo : a.truncate 64 = b.truncate 64)
    (hhi : (a >>> 64).truncate 64 = (b >>> 64).truncate 64) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : i < 64
  · have hb := congrArg (fun x : BitVec 64 => x.getLsbD i) hlo
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hlt] using hb
  · have hge : i - 64 < 64 := by omega
    have hb := congrArg (fun x : BitVec 64 => x.getLsbD (i - 64)) hhi
    have hadd : 64 + (i - 64) = i := by omega
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hge, hadd] using hb

theorem regTag_agrees_concrete_iff {env : Nat → BitVec 64} {canon real : BitVec 64} :
    RegTag.Agrees env canon real .concrete ↔ real = canon := by
  constructor
  · intro h
    exact bv64_eq_of_bytes_eq fun j hj => h j hj
  · intro heq j _
    subst heq
    rfl

theorem regTag_agrees_ptr_iff {env : Nat → BitVec 64} {canon real : BitVec 64}
    {r : Nat} {off : BitVec 64} :
    RegTag.Agrees env canon real (.ptr r off) ↔ real = env r + off := by
  constructor
  · intro h
    refine bv64_eq_of_bytes_eq fun j hj => ?_
    have h1 := h j hj
    simpa [RegTag.getByte, hj, ByteTag.Agrees] using h1
  · intro heq j hj
    subst heq
    simp [RegTag.getByte, hj, ByteTag.Agrees]

theorem vregTag_agrees_concrete_iff {env : Nat → BitVec 64} {canon real : BitVec 128} :
    VRegTag.Agrees env canon real .concrete ↔ real = canon := by
  constructor
  · intro ⟨hlo, hhi⟩
    exact bv128_eq_of_halves
      (regTag_agrees_concrete_iff.mp hlo)
      (regTag_agrees_concrete_iff.mp hhi)
  · intro heq
    subst heq
    exact ⟨regTag_agrees_concrete_iff.mpr rfl, regTag_agrees_concrete_iff.mpr rfl⟩

theorem bv64Byte_zero_hi_of_lt_2_48 {v : BitVec 64} (hlt : v.toNat < 2 ^ 48) {j : Nat}
    (hj : j = 6 ∨ j = 7) : bv64Byte v j = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [bv64Byte, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat]
  rcases hj with rfl | rfl <;> omega

theorem asWholePtr_sound {regions : List RegionInfo} {fm : FastMem} {env : Nat → BitVec 64}
    {canon real : BitVec 64} {t : RegTag} {r : Nat} {off : BitVec 64}
    (henv : EnvValid regions fm env)
    (hag : RegTag.Agrees env canon real t)
    (hptr : RegTag.asWholePtr regions canon t = some (r, off)) :
    real = env r + off := by
  unfold RegTag.asWholePtr at hptr
  split at hptr
  · injection hptr with hp; injection hp with h1 h2; subst h1 h2
    exact regTag_agrees_ptr_iff.mp hag
  · rename_i r0 o0 _ r1 o1 _ r2 o2 _ r3 o3 _ r4 o4 _ r5 o5 _
    split at hptr
    · rename_i hcond
      cases hreg : regions[r0]? with
      | none => rw [hreg] at hptr; nomatch hptr
      | some reg =>
        rw [hreg] at hptr
        dsimp only at hptr
        split at hptr
        · rename_i hoff
          injection hptr with hp
          injection hp with hr ho; subst hr ho
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r01, r02⟩, r03⟩, r04⟩, r05⟩, o01⟩, o02⟩, o03⟩, o04⟩, o05⟩, hc6⟩, hc7⟩
          subst r01 r02 r03 r04 r05 o01 o02 o03 o04 o05
          have hr_lt : r0 < regions.length := by
            if hlt : r0 < regions.length then exact hlt
            else
              have hnone : regions[r0]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
              rw [hnone] at hreg
              cases hreg
          have hreg_eq : regions[r0] = reg := by
            rw [List.getElem?_eq_getElem hr_lt] at hreg
            exact Option.some.inj hreg
          have hoff_lt : o0.toNat < regions[r0].size := hreg_eq ▸ of_decide_eq_true hoff
          have hbnd := henv.bounds r0 hr_lt
          have hlim : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
          have hsum_lt : (env r0 + o0).toNat < 2 ^ 48 := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt] <;> omega
          refine bv64_eq_of_bytes_eq fun j hj => ?_
          have hjb := hag j hj
          match j with
          | 0 => exact hjb
          | 1 => exact hjb
          | 2 => exact hjb
          | 3 => exact hjb
          | 4 => exact hjb
          | 5 => exact hjb
          | 6 =>
            have h6 : bv64Byte real 6 = bv64Byte canon 6 := hjb
            rw [h6, hc6, bv64Byte_zero_hi_of_lt_2_48 hsum_lt (Or.inl rfl)]
          | 7 =>
            have h7 : bv64Byte real 7 = bv64Byte canon 7 := hjb
            rw [h7, hc7, bv64Byte_zero_hi_of_lt_2_48 hsum_lt (Or.inr rfl)]
        · nomatch hptr
    · nomatch hptr
  · nomatch hptr

theorem cellAgrees_concrete_iff {env : Nat → BitVec 64} {c1 c2 : Option Cell} :
    CellAgrees env c1 c2 .concrete ↔ c2 = c1 := by
  cases c1 with
  | none => cases c2 <;> simp [CellAgrees]
  | some p1 =>
    rcases p1 with ⟨pm1, b1⟩
    cases c2 with
    | none => simp [CellAgrees]
    | some p2 =>
      rcases p2 with ⟨pm2, b2⟩
      simp [CellAgrees, ByteTag.Agrees, eq_comm]

theorem regTag_ofBytes_getByte (b0 b1 b2 b3 b4 b5 b6 b7 : ByteTag) {j : Nat} (hj : j < 8) :
    (RegTag.ofBytes b0 b1 b2 b3 b4 b5 b6 b7).getByte j =
      match j with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
      | _ => .concrete := by
  unfold RegTag.ofBytes
  split
  · match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r01, r02⟩, r03⟩, r04⟩, r05⟩, r06⟩, r07⟩, o01⟩, o02⟩, o03⟩, o04⟩, o05⟩, o06⟩, o07⟩
      subst r01 r02 r03 r04 r05 r06 r07 o01 o02 o03 o04 o05 o06 o07
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [RegTag.getByte]
    · match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  · match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem setGprTag_getGprTag_same (rm : RelocMeta) (r : Reg) (t : RegTag) :
    getGprTag (setGprTag rm r t) r = match r with | .gpr idx => if idx == 31#5 then .concrete else t | _ => .concrete := by
  cases r with
  | sp => rfl
  | xzr => rfl
  | gpr idx =>
    dsimp only [setGprTag, getGprTag]
    by_cases h31 : (idx == 31#5) = true
    · simp [h31]
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hlt : idx.toNat < 2 ^ 5 := idx.isLt
      cases t with
      | concrete =>
        cases hget : btGet 5 rm.gprTags idx.toNat with
        | none => simp [hget]
        | some x =>
          cases x <;> simp [hget, btGet_btSet_same 5 _ rm.gprTags _ hlt]
      | ptr _ _ => simp [btGet_btSet_same 5 _ rm.gprTags _ hlt]
      | bytes _ _ _ _ _ _ _ _ => simp [btGet_btSet_same 5 _ rm.gprTags _ hlt]

theorem setGprTag_getGprTag_ne (rm : RelocMeta) {r1 r2 : Reg} (hne : r1 ≠ r2) (t : RegTag) :
    getGprTag (setGprTag rm r1 t) r2 = getGprTag rm r2 := by
  cases r1 with
  | sp => rfl
  | xzr => rfl
  | gpr i1 =>
    cases r2 with
    | sp => rfl
    | xzr => rfl
    | gpr i2 =>
      dsimp only [setGprTag, getGprTag]
      by_cases h31 : (i1 == 31#5) = true
      · simp [h31]
      · simp only [h31, Bool.false_eq_true, ↓reduceIte]
        have hne_nat : i1.toNat ≠ i2.toNat := fun heq => hne (congrArg Reg.gpr (BitVec.eq_of_toNat_eq heq))
        cases t with
        | concrete =>
          cases hget : btGet 5 rm.gprTags i1.toNat with
          | none => rfl
          | some x =>
            cases x
            · rfl
            · simp [btGet_btSet_ne 5 i1.toNat i2.toNat rm.gprTags _ i1.isLt i2.isLt hne_nat]
            · simp [btGet_btSet_ne 5 i1.toNat i2.toNat rm.gprTags _ i1.isLt i2.isLt hne_nat]
        | ptr _ _ => simp [btGet_btSet_ne 5 i1.toNat i2.toNat rm.gprTags _ i1.isLt i2.isLt hne_nat]
        | bytes _ _ _ _ _ _ _ _ => simp [btGet_btSet_ne 5 i1.toNat i2.toNat rm.gprTags _ i1.isLt i2.isLt hne_nat]

theorem setVRegTag_getVRegTag_same (rm : RelocMeta) (idx : BitVec 5) (t : VRegTag) :
    getVRegTag (setVRegTag rm idx t) idx = t := by
  dsimp only [setVRegTag, getVRegTag]
  cases t with
  | concrete =>
    cases hget : btGet 5 rm.vregTags idx.toNat with
    | none => simp [hget]
    | some x => cases x <;> simp [hget, btGet_btSet_same 5 _ rm.vregTags _ idx.isLt]
  | lanes _ _ => simp [btGet_btSet_same 5 _ rm.vregTags _ idx.isLt]

theorem setVRegTag_getVRegTag_ne (rm : RelocMeta) {i1 i2 : BitVec 5} (hne : i1 ≠ i2) (t : VRegTag) :
    getVRegTag (setVRegTag rm i1 t) i2 = getVRegTag rm i2 := by
  dsimp only [setVRegTag, getVRegTag]
  have hne_nat : i1.toNat ≠ i2.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq)
  cases t with
  | concrete =>
    cases hget : btGet 5 rm.vregTags i1.toNat with
    | none => rfl
    | some x =>
      cases x
      · rfl
      · simp [btGet_btSet_ne 5 i1.toNat i2.toNat rm.vregTags _ i1.isLt i2.isLt hne_nat]
  | lanes _ _ => simp [btGet_btSet_ne 5 i1.toNat i2.toNat rm.vregTags _ i1.isLt i2.isLt hne_nat]

theorem getMemByteTag_empty (a : BitVec 64) : getMemByteTag .empty a = .concrete := by
  simp [getMemByteTag, btGet_empty]

theorem clearMemTagsLoop_of_line_none {mt : MemTags} {ea : BitVec 64} :
    ∀ {n : Nat}, ea.toNat % 64 + n ≤ 64 → btGet 58 mt (ea.toNat / 64) = none →
      clearMemTagsLoop mt ea n = mt
  | 0, _, _ => rfl
  | n + 1, hle, hnone => by
    unfold clearMemTagsLoop
    have hset : setMemByteTag mt ea .concrete = mt := by
      simp [setMemByteTag, hnone]
    rw [hset]
    cases n with
    | zero => rfl
    | succ m =>
      have hea_lt : ea.toNat + 1 < 2 ^ 64 := by have := ea.isLt; omega
      have h1 : (ea + 1#64).toNat = ea.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [Nat.mod_eq_of_lt hea_lt]
      have hdiv : (ea + 1#64).toNat / 64 = ea.toNat / 64 := by omega
      have hmod : (ea + 1#64).toNat % 64 = ea.toNat % 64 + 1 := by omega
      exact clearMemTagsLoop_of_line_none (by omega) (by rw [hdiv]; exact hnone)

theorem writeMemRegTag_concrete_eq (mt : MemTags) (ea : BitVec 64) (n : Nat) :
    writeMemRegTag mt ea n .concrete = clearMemTagsLoop mt ea n := by
  unfold writeMemRegTag; dsimp only
  cases hble : Nat.ble (ea.toNat % 64 + n) 64
  · rfl
  · simp only [↓reduceIte]
    cases hget : btGet 58 mt (ea.toNat / 64) with
    | none => exact (clearMemTagsLoop_of_line_none (Nat.le_of_ble_eq_true hble) hget).symm
    | some _ => rfl

theorem getMemByteTag_setMemByteTag_same (mt : MemTags) (a : BitVec 64) (t : ByteTag) :
    getMemByteTag (setMemByteTag mt a t) a = t := by
  have hhi : a.toNat / 64 < 2 ^ 58 := by have := a.isLt; omega
  have hlo : a.toNat % 64 < 2 ^ 6 := by omega
  unfold setMemByteTag getMemByteTag
  dsimp only
  cases hget : btGet 58 mt (a.toNat / 64) with
  | none =>
    cases t with
    | concrete => simp [hget]
    | ptrByte _ _ _ => simp [btGet_btSet_same 58 _ mt _ hhi, btGet_btSet_same 6 _ .empty _ hlo]
    | masked _ => simp [btGet_btSet_same 58 _ mt _ hhi, btGet_btSet_same 6 _ .empty _ hlo]
  | some line =>
    cases t with
    | concrete =>
      cases hgl : btGet 6 line (a.toNat % 64) with
      | none => simp [hget, hgl]
      | some x =>
        cases x <;> simp [hget, hgl, btGet_btSet_same 58 _ mt _ hhi, btGet_btSet_same 6 _ line _ hlo]
    | ptrByte _ _ _ =>
      simp [btGet_btSet_same 58 _ mt _ hhi, btGet_btSet_same 6 _ line _ hlo]
    | masked _ =>
      simp [btGet_btSet_same 58 _ mt _ hhi, btGet_btSet_same 6 _ line _ hlo]

theorem getMemByteTag_setMemByteTag_ne (mt : MemTags) {a b : BitVec 64} (hne : a ≠ b) (t : ByteTag) :
    getMemByteTag (setMemByteTag mt a t) b = getMemByteTag mt b := by
  have hha : a.toNat / 64 < 2 ^ 58 := by have := a.isLt; omega
  have hhb : b.toNat / 64 < 2 ^ 58 := by have := b.isLt; omega
  have hla : a.toNat % 64 < 2 ^ 6 := by omega
  have hlb : b.toNat % 64 < 2 ^ 6 := by omega
  have hne_nat : a.toNat ≠ b.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  unfold setMemByteTag getMemByteTag
  dsimp only
  by_cases hhi_eq : a.toNat / 64 = b.toNat / 64
  · have hlo_ne : a.toNat % 64 ≠ b.toNat % 64 := by omega
    cases hget : btGet 58 mt (a.toNat / 64) with
    | none =>
      cases t with
      | concrete => rfl
      | ptrByte _ _ _ =>
        simp [← hhi_eq, hget, btGet_btSet_same 58 _ mt _ hha,
          btGet_btSet_ne 6 _ _ .empty _ hla hlb hlo_ne, btGet_empty]
      | masked _ =>
        simp [← hhi_eq, hget, btGet_btSet_same 58 _ mt _ hha,
          btGet_btSet_ne 6 _ _ .empty _ hla hlb hlo_ne, btGet_empty]
    | some line =>
      cases t with
      | concrete =>
        cases hgl : btGet 6 line (a.toNat % 64) with
        | none => simp [hgl]
        | some x =>
          cases x
          · simp [hgl]
          · simp [← hhi_eq, hget, hgl, btGet_btSet_same 58 _ mt _ hha,
              btGet_btSet_ne 6 _ _ line _ hla hlb hlo_ne]
          · simp [← hhi_eq, hget, hgl, btGet_btSet_same 58 _ mt _ hha,
              btGet_btSet_ne 6 _ _ line _ hla hlb hlo_ne]
      | ptrByte _ _ _ =>
        simp [← hhi_eq, hget, btGet_btSet_same 58 _ mt _ hha,
          btGet_btSet_ne 6 _ _ line _ hla hlb hlo_ne]
      | masked _ =>
        simp [← hhi_eq, hget, btGet_btSet_same 58 _ mt _ hha,
          btGet_btSet_ne 6 _ _ line _ hla hlb hlo_ne]
  · cases hget : btGet 58 mt (a.toNat / 64) with
    | none =>
      cases t with
      | concrete => rfl
      | ptrByte _ _ _ => simp [btGet_btSet_ne 58 _ _ mt _ hha hhb hhi_eq]
      | masked _ => simp [btGet_btSet_ne 58 _ _ mt _ hha hhb hhi_eq]
    | some line =>
      cases t with
      | concrete =>
        cases hgl : btGet 6 line (a.toNat % 64) with
        | none => simp [hgl]
        | some x =>
          cases x
          · simp [hgl]
          · simp [hgl, btGet_btSet_ne 58 _ _ mt _ hha hhb hhi_eq]
          · simp [hgl, btGet_btSet_ne 58 _ _ mt _ hha hhb hhi_eq]
      | ptrByte _ _ _ => simp [btGet_btSet_ne 58 _ _ mt _ hha hhb hhi_eq]
      | masked _ => simp [btGet_btSet_ne 58 _ _ mt _ hha hhb hhi_eq]

/-- Initial `RelocAgrees` from `fs0.Agrees s0` whenever `s0.mem` has no mapped cells at `≥ 2 ^ 47`. -/
theorem relocAgrees_of_init {fs0 : FastState} {s0 : State}
    (hag : fs0.Agrees s0)
    (hupper : ∀ a : BitVec 64, BASE_VA_LIMIT ≤ a.toNat → s0.mem.cells a = none) :
    RelocAgrees (RelocState.ofFast fs0) (fun _ => 0#64) s0 where
  regionsValid := {
    count_le := Nat.zero_le _
    next_ge := by change BASE_VA_LIMIT ≤ CANON_MMAP_BASE.toNat; decide
    next_mod := by change CANON_MMAP_BASE.toNat % Arm64.PAGE_SIZE = 0; decide
    next_le := by change CANON_MMAP_BASE.toNat ≤ Arm64.USER_VA_LIMIT; decide
    entries := fun _ hr => nomatch hr
    disjoint := fun _ _ h1 => nomatch h1
  }
  envValid := {
    bounds := fun _ hr => nomatch hr
    live_disjoint := fun _ _ h1 => nomatch h1
    disjoint_base := fun _ hr => nomatch hr
  }
  canonValid := {
    live_mapped_rw := fun _ hr => nomatch hr
    upper_only_live := fun a ha hne => by
      have h1 := hag.mem a
      rw [hupper a ha] at h1
      exact absurd h1 hne
  }
  memAgrees := {
    live_region := fun _ hr => nomatch hr
    non_region_base := fun a _ _ => by
      dsimp only [RelocState.ofFast]
      rw [getMemByteTag_empty, cellAgrees_concrete_iff]
      exact (hag.mem a).symm
    non_region_upper := fun a _ ha => hupper a ha
  }
  gprAgrees := fun idx hne => by
    simp only [RelocState.ofFast, getGprTag, btGet_empty, Option.getD_none]
    have h31 : (idx == 31#5) = false := beq_false_of_ne hne
    have hread : s0.readReg64 (.gpr idx) = fs0.regs.readGpr idx := by
      rw [← FastState.readReg64_eq hag (.gpr idx)]
      simp [FastState.readReg64, h31]
    simp only [h31, Bool.false_eq_true, ↓reduceIte]
    exact regTag_agrees_concrete_iff.mpr hread
  vregAgrees := fun idx => by
    simp only [RelocState.ofFast, getVRegTag, btGet_empty, Option.getD_none]
    exact vregTag_agrees_concrete_iff.mpr (FastState.readVReg128_eq hag idx).symm
  sp := hag.sp
  pc := hag.pc
  pstate := hag.pstate
  tpidrEl0 := hag.tpidrEl0
  fpsr := hag.fpsr
  brkStart := hag.brkStart
  brk := hag.brk
  physMemAvail := hag.physMemAvail
  fs := hag.fs
  exclFails := hag.exclFails
  trace := hag.trace
  status := hag.status
  sigAltStack := hag.sigAltStack

end

end BugInjection.Proofs.Spec.CliExec.Reloc.Types
