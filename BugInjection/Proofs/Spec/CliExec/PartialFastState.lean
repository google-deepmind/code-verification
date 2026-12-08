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
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatched
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore

/-!
# Spec-Free Byte-Granular Partial & Relocatable-`mmap` Machine State (`PartialFastState`)

Defines `PartialFastState`, pairing an unchanged concrete shadow `FastState` with:
1. **Sparse byte-granular provenance overlays** (`gprTags`, `vregTags`, `memTags`, `pstatePoison`,
   `fpsrPoison`) supporting both AAPCS64 unknown/poison bytes from Hoare hook returns and
   byte-granular relocatable `mmap` pointer fragments (`ByteTag.relByte`). Missing `BinTree`
   entries mean all-concrete, preserving an $O(1)$ fast path on concrete registers and cache lines.
2. **Relocatable non-fixed `SYS_mmap` region table** (`mmaps : List MmapRegion`) backed by
   disjoint deterministic shadow virtual addresses above `USER_VA_LIMIT` (`SHADOW_MMAP_BASE = 2^49`),
   together with static gap bounds `(staticLoEnd, staticHiStart)` for pigeonhole existence of
   `ValidMmapAddr`.
3. **Extensional relational invariant** `PartialFastState.Agrees ρ ps s` (including
   `PartialUserVaMappedMem s.mem`, `PartialSigStateInv s`, `noLazyFree`, active `mmap`
   disjointness, and byte-wise shadow/real agreement), plus `applyHookReturn` and basic
   accessor/updater preservation lemmas.

This module is 100% spec-free: it imports only `Arm64` and spec-free `CliExec` modules.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.PartialFastState

@[expose] public section

set_option autoImplicit false
set_option linter.dupNamespace false

open Arm64 Arm64.Mem Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree Cell FastRegs Line64 btGet btGet_btSet_ne btGet_btSet_same btGet_btSet_same'
  btGet_empty btSet div64_lt_2pow58 mod64_lt_2pow6 withForcedBV withForcedBV_eq
  withForcedBinTree withForcedBinTree_eq withForcedBool withForcedBool_eq
  withForcedNat withForcedNat_eq
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm (btDel btGet_btDel_ne btGet_btDel_same)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (FastFs)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  PrebuiltElfPlaced initFastStateFromBasePlacedProcess
)

/-! ## 1. Shadow Virtual Address Layout for Relocatable `mmap` Regions -/

/-- Base virtual address in `FastState.mem` for relocatable `mmap` shadow storage (`2 ^ 49`,
strictly above `USER_VA_LIMIT = 2 ^ 48`). -/
def SHADOW_MMAP_BASE : Nat := 2 ^ 49

/-- Per-region stride (`2 ^ 29 = 512 MiB`) in shadow VA space; guarantees pairwise disjointness
for all regions with `size ≤ MAX_MMAP_SIZE = 2 ^ 28`. -/
def SHADOW_MMAP_STRIDE : Nat := 2 ^ 29

/-- Maximum supported single relocatable `mmap` region size (`2 ^ 28 = 256 MiB`). -/
def MAX_MMAP_SIZE : Nat := 2 ^ 28

/-- Maximum number of relocatable `mmap` allocations per execution (`1024`). -/
def MAX_MMAP_COUNT : Nat := 1024

/-- Deterministic page-aligned shadow VA base for relocatable `mmap` region `id`. -/
def shadowBaseOfId (id : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE)

theorem shadowBaseOfId_toNat {id : Nat} (hid : id < MAX_MMAP_COUNT) :
    (shadowBaseOfId id).toNat = SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE := by
  unfold shadowBaseOfId SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_COUNT at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

theorem shadowBaseOfId_ge_userVaLimit {id : Nat} (hid : id < MAX_MMAP_COUNT) :
    USER_VA_LIMIT ≤ (shadowBaseOfId id).toNat := by
  rw [shadowBaseOfId_toNat hid]
  unfold USER_VA_LIMIT SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE
  omega

theorem shadowBaseOfId_mod_page {id : Nat} (hid : id < MAX_MMAP_COUNT) :
    (shadowBaseOfId id).toNat % PAGE_SIZE = 0 := by
  rw [shadowBaseOfId_toNat hid]
  unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE PAGE_SIZE
  omega

theorem shadowBaseOfId_disjoint {id1 id2 off1 off2 : Nat}
    (h1 : id1 < MAX_MMAP_COUNT) (h2 : id2 < MAX_MMAP_COUNT)
    (ho1 : off1 ≤ MAX_MMAP_SIZE) (ho2 : off2 ≤ MAX_MMAP_SIZE) (hne : id1 ≠ id2) :
    (shadowBaseOfId id1).toNat + off1 ≠ (shadowBaseOfId id2).toNat + off2 := by
  rw [shadowBaseOfId_toNat h1, shadowBaseOfId_toNat h2]
  unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_SIZE MAX_MMAP_COUNT at *
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (id1 + 1) * 2 ^ 29 ≤ id2 * 2 ^ 29 := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  · have hstep : (id2 + 1) * 2 ^ 29 ≤ id1 * 2 ^ 29 := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega

theorem shadowBaseOfId_add_toNat {id off : Nat} (hid : id < MAX_MMAP_COUNT)
    (hoff : off ≤ MAX_MMAP_SIZE) :
    (shadowBaseOfId id + BitVec.ofNat 64 off).toNat =
      (shadowBaseOfId id).toNat + off := by
  rw [BitVec.toNat_add, shadowBaseOfId_toNat hid, BitVec.toNat_ofNat]
  unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_SIZE MAX_MMAP_COUNT at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Byte, Register, SIMD, Cache-Line, and `mmap` Metadata Types -/

/-- Per-byte provenance tag in `PartialFastState`.
Absence from a sparse overlay denotes `.conc` (equal to the concrete shadow byte in `fs`). -/
inductive ByteTag where
  | conc
  | unknown
  | relByte (id : Nat) (idx : Nat) (off : BitVec 64)
  deriving DecidableEq, Repr, Inhabited

/-- Flat 8-byte provenance tuple used for GPRs and 64-bit SIMD halves. -/
structure ByteTag8 where
  b0 : ByteTag := .conc
  b1 : ByteTag := .conc
  b2 : ByteTag := .conc
  b3 : ByteTag := .conc
  b4 : ByteTag := .conc
  b5 : ByteTag := .conc
  b6 : ByteTag := .conc
  b7 : ByteTag := .conc
  deriving DecidableEq, Repr, Inhabited

namespace ByteTag8

def allConc : ByteTag8 := {}

def allUnknown : ByteTag8 :=
  ⟨.unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown⟩

def ofRelPtr (id : Nat) (off : BitVec 64) : ByteTag8 :=
  ⟨.relByte id 0 off, .relByte id 1 off, .relByte id 2 off, .relByte id 3 off,
   .relByte id 4 off, .relByte id 5 off, .relByte id 6 off, .relByte id 7 off⟩

def get (bs : ByteTag8) : Nat → ByteTag
  | 0 => bs.b0 | 1 => bs.b1 | 2 => bs.b2 | 3 => bs.b3
  | 4 => bs.b4 | 5 => bs.b5 | 6 => bs.b6 | _ => bs.b7

def set (bs : ByteTag8) (j : Nat) (t : ByteTag) : ByteTag8 :=
  match j with
  | 0 => { bs with b0 := t } | 1 => { bs with b1 := t }
  | 2 => { bs with b2 := t } | 3 => { bs with b3 := t }
  | 4 => { bs with b4 := t } | 5 => { bs with b5 := t }
  | 6 => { bs with b6 := t } | _ => { bs with b7 := t }

def isAllConc (bs : ByteTag8) : Bool :=
  bs.b0 == .conc && bs.b1 == .conc && bs.b2 == .conc && bs.b3 == .conc &&
  bs.b4 == .conc && bs.b5 == .conc && bs.b6 == .conc && bs.b7 == .conc

def isAllUnknown (bs : ByteTag8) : Bool :=
  bs.b0 == .unknown && bs.b1 == .unknown && bs.b2 == .unknown && bs.b3 == .unknown &&
  bs.b4 == .unknown && bs.b5 == .unknown && bs.b6 == .unknown && bs.b7 == .unknown

theorem get_set_same (bs : ByteTag8) {j : Nat} (hj : j < 8) (t : ByteTag) :
    (bs.set j t).get j = t := by
  rcases bs with ⟨_, _, _, _, _, _, _, _⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | j + 8 => omega

theorem get_set_ne (bs : ByteTag8) {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j)
    (t : ByteTag) : (bs.set j t).get i = bs.get i := by
  rcases bs with ⟨_, _, _, _, _, _, _, _⟩
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => rfl
  | i + 8, _ => omega
  | _, j + 8 => omega

end ByteTag8

/-- Provenance tag for a 64-bit general-purpose register (`X0..X30`). -/
inductive RegTag where
  | conc
  | unknown
  | relPtr (id : Nat) (off : BitVec 64)
  | bytes (bs : ByteTag8)
  deriving DecidableEq, Repr, Inhabited

namespace RegTag

def isConc : RegTag → Bool
  | .conc => true
  | _ => false

def toByteTag8 : RegTag → ByteTag8
  | .conc => ByteTag8.allConc
  | .unknown => ByteTag8.allUnknown
  | .relPtr id off => ByteTag8.ofRelPtr id off
  | .bytes bs => bs

def byteTag (t : RegTag) (j : Nat) : ByteTag :=
  (t.toByteTag8).get j

/-- Normalize 8 byte tags into the most compact `RegTag` (collapsing all-concrete, all-unknown,
and aligned 8-byte relocatable pointers). -/
def ofByteTag8 (bs : ByteTag8) : RegTag :=
  if bs.isAllConc then .conc
  else if bs.isAllUnknown then .unknown
  else
    match bs.b0, bs.b1, bs.b2, bs.b3, bs.b4, bs.b5, bs.b6, bs.b7 with
    | .relByte id0 0 off0, .relByte id1 1 off1, .relByte id2 2 off2, .relByte id3 3 off3,
      .relByte id4 4 off4, .relByte id5 5 off5, .relByte id6 6 off6, .relByte id7 7 off7 =>
      if id1 == id0 && id2 == id0 && id3 == id0 && id4 == id0 && id5 == id0 && id6 == id0 && id7 == id0 &&
         off1 == off0 && off2 == off0 && off3 == off0 && off4 == off0 && off5 == off0 && off6 == off0 && off7 == off0 then
        .relPtr id0 off0
      else
        .bytes bs
    | _, _, _, _, _, _, _, _ => .bytes bs

/-- Truncate a `RegTag` to low 32 bits with concrete zero-extended high 32 bits (`W32` ops). -/
def trunc32 (t : RegTag) : RegTag :=
  match t with
  | .conc => .conc
  | _ =>
    let bs := t.toByteTag8
    ofByteTag8 ⟨bs.b0, bs.b1, bs.b2, bs.b3, .conc, .conc, .conc, .conc⟩

end RegTag

/-- Provenance tag for a 128-bit SIMD/FP register (`V0..V31`). -/
inductive VRegTag where
  | conc
  | unknown
  /-- Low 64 bits concrete (`D8..D15` preserved across AAPCS64 call), high 64 bits unknown. -/
  | hiUnknown
  | bytes (lo hi : ByteTag8)
  deriving DecidableEq, Repr, Inhabited

namespace VRegTag

def isConc : VRegTag → Bool
  | .conc => true
  | _ => false

def isLo64Conc : VRegTag → Bool
  | .conc | .hiUnknown => true
  | .unknown => false
  | .bytes lo _ => lo.isAllConc

def lo8 : VRegTag → ByteTag8
  | .conc | .hiUnknown => ByteTag8.allConc
  | .unknown => ByteTag8.allUnknown
  | .bytes lo _ => lo

def hi8 : VRegTag → ByteTag8
  | .conc => ByteTag8.allConc
  | .unknown | .hiUnknown => ByteTag8.allUnknown
  | .bytes _ hi => hi

def byteTag (t : VRegTag) (j : Nat) : ByteTag :=
  if j < 8 then t.lo8.get j else t.hi8.get (j - 8)

def ofByteTag8s (lo hi : ByteTag8) : VRegTag :=
  if hi.isAllConc then
    if lo.isAllConc then .conc else .bytes lo hi
  else if hi.isAllUnknown then
    if lo.isAllConc then .hiUnknown
    else if lo.isAllUnknown then .unknown
    else .bytes lo hi
  else
    .bytes lo hi

def setByte (t : VRegTag) (j : Nat) (b : ByteTag) : VRegTag :=
  if j < 8 then ofByteTag8s (t.lo8.set j b) t.hi8
  else ofByteTag8s t.lo8 (t.hi8.set (j - 8) b)

/-- Poison the high 64 bits while preserving low 64-bit tags (`V8..V15` after AAPCS64 call). -/
def poisonHi64 : VRegTag → VRegTag
  | .conc | .hiUnknown => .hiUnknown
  | .unknown => .unknown
  | .bytes lo _ => ofByteTag8s lo ByteTag8.allUnknown

end VRegTag

/-- Provenance tags for a 64-byte cache line (`hi = addr / 64`).
Absence from `memTags` means all 64 bytes are `.conc`. -/
inductive LineTag where
  | allUnknown
  | sparse (bytes : BinTree ByteTag)
  deriving DecidableEq, Repr, Inhabited

/-- Uniform depth-6 `BinTree` mapping every byte offset `0..63` to `v` (DAG size 6). -/
def mkUniformTree6 (v : ByteTag) : BinTree ByteTag :=
  let t1 := BinTree.branch (.twig 0 v) (.twig 0 v)
  let t2 := BinTree.branch t1 t1
  let t3 := BinTree.branch t2 t2
  let t4 := BinTree.branch t3 t3
  let t5 := BinTree.branch t4 t4
  BinTree.branch t5 t5

private theorem btGet_branch_dup {α : Type} (d : Nat) (t : BinTree α) (k : Nat) :
    btGet (d + 1) (.branch t t) k = btGet d t (Nat.div k 2) := by
  simp only [btGet, ite_self]

theorem btGet_mkUniformTree6 (v : ByteTag) {k : Nat} (hk : k < 64) :
    btGet 6 (mkUniformTree6 v) k = some v := by
  unfold mkUniformTree6
  rw [btGet_branch_dup, btGet_branch_dup, btGet_branch_dup,
      btGet_branch_dup, btGet_branch_dup, btGet_branch_dup]
  have h6 : Nat.div (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div k 2) 2) 2) 2) 2) 2 = 0 := by
    change k / 2 / 2 / 2 / 2 / 2 / 2 = 0; omega
  rw [h6]
  rfl

/-- Active or previously unmapped non-fixed relocatable `SYS_mmap` region. -/
structure MmapRegion where
  id     : Nat
  size   : Nat
  protRw : Bool := true
  active : Bool := true
  deriving DecidableEq, Repr, Inhabited

def MmapRegion.shadowBase (r : MmapRegion) : BitVec 64 :=
  shadowBaseOfId r.id

/-- Byte-granular partial & relocatable-`mmap` machine state.
`fs` holds the unboxed concrete shadow `FastState`; absent entries in `gprTags`/`vregTags`/`memTags`
represent all-concrete values matching `fs`. -/
structure PartialFastState where
  fs            : FastState
  gprTags       : BinTree RegTag := .empty
  vregTags      : BinTree VRegTag := .empty
  memTags       : BinTree LineTag := .empty
  pstatePoison  : Bool := false
  fpsrPoison    : Bool := false
  mmaps         : List MmapRegion := []
  staticLoEnd   : Nat := 0
  staticHiStart : Nat := 0
  guardedStatic : List (BitVec 64 × Nat) := []

/-! ## 3. Closure-Free Accessors, Updaters, and Batch Tag Operations -/

namespace PartialFastState

def getGprTag (ps : PartialFastState) (r : Reg) : RegTag :=
  match r with
  | .gpr idx =>
    if idx == 31#5 then .conc
    else
      match ps.gprTags with
      | .empty => .conc
      | t => (btGet 5 t idx.toNat).getD .conc
  | .sp | .xzr => .conc

def setGprTag (ps : PartialFastState) (r : Reg) (tag : RegTag) : PartialFastState :=
  match r with
  | .gpr idx =>
    if idx == 31#5 then ps
    else
      let g' := match tag with
        | .conc =>
          match ps.gprTags with
          | .empty => .empty
          | t => btDel 5 t idx.toNat
        | .unknown => btSet 5 ps.gprTags idx.toNat .unknown
        | .relPtr id off =>
          withForcedNat id fun id' =>
          withForcedBV off fun off' =>
            btSet 5 ps.gprTags idx.toNat (.relPtr id' off')
        | .bytes bs => btSet 5 ps.gprTags idx.toNat (.bytes bs)
      withForcedBinTree g' fun g'' => { ps with gprTags := g'' }
  | .sp | .xzr => ps

def getVRegTag (ps : PartialFastState) (idx : BitVec 5) : VRegTag :=
  match ps.vregTags with
  | .empty => .conc
  | t => (btGet 5 t idx.toNat).getD .conc

def setVRegTag (ps : PartialFastState) (idx : BitVec 5) (tag : VRegTag) :
    PartialFastState :=
  let v' := match tag with
    | .conc =>
      match ps.vregTags with
      | .empty => .empty
      | t => btDel 5 t idx.toNat
    | .unknown => btSet 5 ps.vregTags idx.toNat .unknown
    | .hiUnknown => btSet 5 ps.vregTags idx.toNat .hiUnknown
    | .bytes lo hi => btSet 5 ps.vregTags idx.toNat (.bytes lo hi)
  withForcedBinTree v' fun v'' => { ps with vregTags := v'' }

def getMemTagAt (mt : BinTree LineTag) (addr : Nat) : ByteTag :=
  match mt with
  | .empty => .conc
  | _ =>
    match btGet 58 mt (Nat.div addr 64) with
    | none => .conc
    | some .allUnknown => .unknown
    | some (.sparse ln) => (btGet 6 ln (Nat.mod addr 64)).getD .conc

def getMemTag (ps : PartialFastState) (a : BitVec 64) : ByteTag :=
  getMemTagAt ps.memTags a.toNat

def setLineTagByte (lnOpt : Option LineTag) (lo : Nat) (tag : ByteTag) :
    Option LineTag :=
  match tag with
  | .conc =>
    match lnOpt with
    | none => none
    | some .allUnknown =>
      some (.sparse (btDel 6 (mkUniformTree6 .unknown) lo))
    | some (.sparse t) =>
      match btDel 6 t lo with
      | .empty => none
      | t' => some (.sparse t')
  | .unknown =>
    match lnOpt with
    | some .allUnknown => some .allUnknown
    | none => some (.sparse (btSet 6 .empty lo .unknown))
    | some (.sparse t) => some (.sparse (btSet 6 t lo .unknown))
  | .relByte id idx off =>
    withForcedNat id fun id' =>
    withForcedNat idx fun idx' =>
    withForcedBV off fun off' =>
      let t0 := match lnOpt with
        | none => .empty
        | some .allUnknown => mkUniformTree6 .unknown
        | some (.sparse t) => t
      some (.sparse (btSet 6 t0 lo (.relByte id' idx' off')))

def setMemTagAt (mt : BinTree LineTag) (addr : Nat) (tag : ByteTag) : BinTree LineTag :=
  match tag, mt with
  | .conc, .empty => .empty
  | _, _ =>
    let hi := Nat.div addr 64
    let lo := Nat.mod addr 64
    let old := btGet 58 mt hi
    match setLineTagByte old lo tag with
    | none =>
      match old with
      | none => mt
      | some _ => btDel 58 mt hi
    | some .allUnknown => btSet 58 mt hi .allUnknown
    | some (.sparse t) => withForcedBinTree t fun t' => btSet 58 mt hi (.sparse t')

def setMemTag (ps : PartialFastState) (a : BitVec 64) (tag : ByteTag) :
    PartialFastState :=
  withForcedBinTree (setMemTagAt ps.memTags a.toNat tag) fun mt' => { ps with memTags := mt' }

/-- Check if all `len` bytes starting at `a` (wrapping mod `2^64`) have `.conc` tag. -/
def memRangeAllConc (mt : BinTree LineTag) (a : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 =>
    match mt with
    | .empty => true
    | _ => (getMemTagAt mt a.toNat == .conc) && memRangeAllConc mt (a + 1#64) n

/-- Read `ByteTag8` for `len ≤ 8` bytes at `a` (high bytes `len..7` are `.conc`). -/
def readMemByteTag8 (mt : BinTree LineTag) (a : BitVec 64) (len : Nat) : ByteTag8 :=
  match mt with
  | .empty => ByteTag8.allConc
  | _ =>
    let g (k : Nat) : ByteTag :=
      if k < len then getMemTagAt mt (a + BitVec.ofNat 64 k).toNat else .conc
    ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7⟩

/-- Write `len ≤ 8` bytes from `bs : ByteTag8` into `mt` starting at `a`. -/
def writeMemByteTag8Loop (mt : BinTree LineTag) (a : BitVec 64) (bs : ByteTag8)
    (k : Nat) : Nat → BinTree LineTag
  | 0 => mt
  | rem + 1 =>
    let mt1 := setMemTagAt mt (a + BitVec.ofNat 64 k).toNat (bs.get k)
    withForcedBinTree mt1 fun mt2 => writeMemByteTag8Loop mt2 a bs (k + 1) rem

def writeMemByteTag8 (mt : BinTree LineTag) (a : BitVec 64) (len : Nat)
    (bs : ByteTag8) : BinTree LineTag :=
  match mt with
  | .empty => if bs.isAllConc then .empty else writeMemByteTag8Loop mt a bs 0 len
  | _ => writeMemByteTag8Loop mt a bs 0 len

/-- Write `nb` bytes (`nb ≤ 16`) of a `VRegTag` into `mt` starting at `a`. -/
def writeMemVRegTag (mt : BinTree LineTag) (a : BitVec 64) (nb : Nat)
    (vt : VRegTag) : BinTree LineTag :=
  if nb ≤ 8 then
    writeMemByteTag8 mt a nb vt.lo8
  else
    let mt1 := writeMemByteTag8 mt a 8 vt.lo8
    writeMemByteTag8 mt1 (a + 8#64) (nb - 8) vt.hi8

/-- Read `nb` bytes (`nb ≤ 16`) from `mt` starting at `a` into a `VRegTag` (zero-extended high
bytes are `.conc`). -/
def readMemVRegTag (mt : BinTree LineTag) (a : BitVec 64) (nb : Nat) : VRegTag :=
  match mt with
  | .empty => .conc
  | _ =>
    if nb ≤ 8 then
      VRegTag.ofByteTag8s (readMemByteTag8 mt a nb) ByteTag8.allConc
    else
      VRegTag.ofByteTag8s (readMemByteTag8 mt a 8) (readMemByteTag8 mt (a + 8#64) (nb - 8))

/-- Set `n` consecutive bytes starting at `addr` to `tag`. -/
def setMemTagBytesLoop (mt : BinTree LineTag) (addr : Nat) (tag : ByteTag) :
    Nat → BinTree LineTag
  | 0 => mt
  | n + 1 =>
    withForcedBinTree (setMemTagAt mt addr tag) fun mt' =>
      withForcedNat (addr + 1) fun addr' =>
        setMemTagBytesLoop mt' addr' tag n

/-- Set `n` consecutive 64-byte cache lines starting at line index `hi` to `.allUnknown`. -/
def setAllUnknownLines (mt : BinTree LineTag) (hi : Nat) : Nat → BinTree LineTag
  | 0 => mt
  | n + 1 =>
    withForcedBinTree (btSet 58 mt hi .allUnknown) fun mt' =>
      withForcedNat (hi + 1) fun hi' =>
        setAllUnknownLines mt' hi' n

/-- Delete `n` consecutive 64-byte cache lines starting at line index `hi` (resetting to `.conc`). -/
def clearLinesLoop (mt : BinTree LineTag) (hi : Nat) : Nat → BinTree LineTag
  | 0 => mt
  | n + 1 =>
    match mt with
    | .empty => .empty
    | _ =>
      withForcedBinTree (btDel 58 mt hi) fun mt' =>
        withForcedNat (hi + 1) fun hi' =>
          clearLinesLoop mt' hi' n

/-- Batch-poison `[base, base + len)` in `O(len / 64)` cache-line operations (requires no wrap:
`base + len ≤ 2 ^ 64`). -/
def poisonMemTagRange (mt : BinTree LineTag) (base len : Nat) : BinTree LineTag :=
  if len == 0 then mt
  else
    let remMod := base % 64
    let pre := if remMod == 0 then 0 else min len (64 - remMod)
    let mt1 := setMemTagBytesLoop mt base .unknown pre
    let afterPre := base + pre
    let remAfterPre := len - pre
    let fullLines := remAfterPre / 64
    let mt2 := setAllUnknownLines mt1 (afterPre / 64) fullLines
    let postBase := afterPre + fullLines * 64
    let post := remAfterPre % 64
    setMemTagBytesLoop mt2 postBase .unknown post

/-- Batch-clear `[base, base + len)` to `.conc` in `O(len / 64)` cache-line operations (requires no
wrap: `base + len ≤ 2 ^ 64`). -/
def clearMemTagRange (mt : BinTree LineTag) (base len : Nat) : BinTree LineTag :=
  match mt with
  | .empty => .empty
  | _ =>
    if len == 0 then mt
    else
      let remMod := base % 64
      let pre := if remMod == 0 then 0 else min len (64 - remMod)
      let mt1 := setMemTagBytesLoop mt base .conc pre
      let afterPre := base + pre
      let remAfterPre := len - pre
      let fullLines := remAfterPre / 64
      let mt2 := clearLinesLoop mt1 (afterPre / 64) fullLines
      let postBase := afterPre + fullLines * 64
      let post := remAfterPre % 64
      setMemTagBytesLoop mt2 postBase .conc post

/-- Look up a relocatable `mmap` region by `id`. -/
def findMmap (mmaps : List MmapRegion) (id : Nat) : Option MmapRegion :=
  mmaps.find? fun r => r.id == id

/-- Mark region `id` inactive in `mmaps`. -/
def deactivateMmap (mmaps : List MmapRegion) (id : Nat) : List MmapRegion :=
  mmaps.map fun r => if r.id == id then { r with active := false } else r

/-- True when no relocatable `mmap` region is currently active. -/
def noActiveMmaps (ps : PartialFastState) : Bool :=
  ps.mmaps.all fun r => !r.active

/-! ## 4. Resolved Effective Addresses (Static vs Active Relocatable `mmap`) -/

/-- Effective address resolved against `PartialFastState`, unifying static VAs (`< USER_VA_LIMIT`)
and active relocatable `mmap` regions (`shadowBase + off` ↔ `ρ id + off`). -/
inductive ResolvedAddr where
  | static (addr : BitVec 64)
  | rel    (id : Nat) (size : Nat) (off : BitVec 64)
  deriving DecidableEq, Repr, Inhabited

namespace ResolvedAddr

def shadowEa : ResolvedAddr → BitVec 64
  | .static a => a
  | .rel id _ off => shadowBaseOfId id + off

def realEa (ρ : Nat → BitVec 64) : ResolvedAddr → BitVec 64
  | .static a => a
  | .rel id _ off => ρ id + off

def inBounds (len : Nat) : ResolvedAddr → Bool
  | .static a => decide (a.toNat + len ≤ USER_VA_LIMIT)
  | .rel _ sz off => decide (off.toNat + len ≤ sz)

end ResolvedAddr

/-- Resolve `(val, tag)` as a memory pointer for an access of `len` bytes. -/
def resolvePtrVal (ps : PartialFastState) (val : BitVec 64) (tag : RegTag) (len : Nat) :
    Option ResolvedAddr :=
  match tag with
  | .conc =>
    if decide (val.toNat + len ≤ USER_VA_LIMIT) then some (.static val) else none
  | .relPtr id off =>
    match findMmap ps.mmaps id with
    | some r =>
      if r.active && decide (off.toNat + len ≤ r.size) then
        some (.rel id r.size off)
      else none
    | none => none
  | _ => none

/-- Resolve a GPR as a memory pointer for an access of `len` bytes. -/
def resolvePtr (ps : PartialFastState) (r : Reg) (len : Nat) : Option ResolvedAddr :=
  resolvePtrVal ps (ps.fs.readReg64 r) (ps.getGprTag r) len

/-- Resolve a GPR pointer to its shadow address in `ps.fs.mem` (useful for Hoare hook outputs). -/
def resolvePtrShadow (ps : PartialFastState) (r : Reg) (len : Nat) : Option (BitVec 64) :=
  (ps.resolvePtr r len).map ResolvedAddr.shadowEa

/-- Writeback descriptor `(reg, shadowVal, regTag)`. -/
abbrev PartialWriteback := Option (Reg × BitVec 64 × RegTag)

/-- Evaluate an `AddrMode` into `(ResolvedAddr, PartialWriteback)` for an access of `len` bytes. -/
def resolveAddrMode (ps : PartialFastState) (addr : AddrMode) (len : Nat) :
    Option (ResolvedAddr × PartialWriteback) :=
  match addr with
  | .Offset base off | .UnscaledOffset base off =>
    let bv := ps.fs.readReg64 base
    match ps.getGprTag base with
    | .conc =>
      let ea := bv + off
      if decide (ea.toNat + len ≤ USER_VA_LIMIT) then some (.static ea, none) else none
    | .relPtr id boff =>
      let off' := boff + off
      match resolvePtrVal ps (shadowBaseOfId id + off') (.relPtr id off') len with
      | some ra => some (ra, none)
      | none => none
    | _ => none
  | .PreIndex base off =>
    let bv := ps.fs.readReg64 base
    match ps.getGprTag base with
    | .conc =>
      let ea := bv + off
      if decide (ea.toNat + len ≤ USER_VA_LIMIT) then
        some (.static ea, some (base, ea, .conc))
      else none
    | .relPtr id boff =>
      if base == .sp then none
      else
        let off' := boff + off
        let sh' := shadowBaseOfId id + off'
        match resolvePtrVal ps sh' (.relPtr id off') len with
        | some ra => some (ra, some (base, sh', .relPtr id off'))
        | none => none
    | _ => none
  | .PostIndex base off =>
    let bv := ps.fs.readReg64 base
    match ps.getGprTag base with
    | .conc =>
      if decide (bv.toNat + len ≤ USER_VA_LIMIT) then
        some (.static bv, some (base, bv + off, .conc))
      else none
    | .relPtr id boff =>
      if base == .sp then none
      else
        let off' := boff + off
        let sh' := shadowBaseOfId id + off'
        match resolvePtrVal ps bv (.relPtr id boff) len with
        | some ra => some (ra, some (base, sh', .relPtr id off'))
        | none => none
    | _ => none
  | .RegOffset base index ext amount =>
    let bv := ps.fs.readReg64 base
    let iv := extendVal .W64 (ps.fs.readReg64 index) ext amount
    match ps.getGprTag base, ps.getGprTag index with
    | .conc, .conc =>
      let ea := bv + iv
      if decide (ea.toNat + len ≤ USER_VA_LIMIT) then some (.static ea, none) else none
    | .relPtr id boff, .conc =>
      let off' := boff + iv
      match resolvePtrVal ps (shadowBaseOfId id + off') (.relPtr id off') len with
      | some ra => some (ra, none)
      | none => none
    | .conc, .relPtr id ioff =>
      if (ext == .UXTX || ext == .SXTX) && amount == 0 then
        let off' := ioff + bv
        match resolvePtrVal ps (shadowBaseOfId id + off') (.relPtr id off') len with
        | some ra => some (ra, none)
        | none => none
      else none
    | _, _ => none

def applyPartialWriteback (ps : PartialFastState) (wb : PartialWriteback) :
    PartialFastState :=
  match wb with
  | none => ps
  | some (r, v, tag) => ({ ps with fs := ps.fs.writeReg64 r v }).setGprTag r tag

/-! ## 5. Initialization & Hoare Hook Return Transformer (`applyHookReturn`) -/

/-- Lift a concrete initial `FastState` (from `initFastStateFromBasePlacedProcess`) to an empty-overlay
`PartialFastState`, verifying `stackTop ≤ USER_VA_LIMIT` and `brkStart ≤ stackBase`. -/
def initPartialState (fs0 : FastState) : Option PartialFastState :=
  if decide (fs0.brkStart.toNat ≤ fs0.mem.stackBase) &&
     decide (fs0.mem.stackBase ≤ fs0.mem.stackTop) &&
     decide (fs0.mem.stackTop ≤ USER_VA_LIMIT) then
    some {
      fs := fs0
      gprTags := .empty
      vregTags := .empty
      memTags := .empty
      pstatePoison := false
      fpsrPoison := false
      mmaps := []
      staticLoEnd := fs0.brkStart.toNat
      staticHiStart := fs0.mem.stackBase
    }
  else none

/-- Initialize a `PartialFastState` directly from ELF + `PrebuiltElfPlaced` + `ProcessInputs`. -/
def initPartialStateFromBasePlacedProcess (elf : ElfImage) (pb : PrebuiltElfPlaced)
    (pinputs : ProcessInputs) : Option PartialFastState :=
  match initFastStateFromBasePlacedProcess elf pb pinputs with
  | none => none
  | some fs0 => initPartialState fs0

/-- A concrete byte buffer written by a Hoare hook postcondition at shadow address `shadowAddr`. -/
structure HookMemWrite where
  shadowAddr : BitVec 64
  bytes      : List (BitVec 8)
  deriving DecidableEq, Repr, Inhabited

/-- Poison all AAPCS64 caller-saved GPRs (`x0..x18`, `x30`) in `gprTags`. -/
def poisonCallerSavedGprs (g : BinTree RegTag) : BinTree RegTag :=
  let g := btSet 5 g 0 .unknown
  let g := btSet 5 g 1 .unknown
  let g := btSet 5 g 2 .unknown
  let g := btSet 5 g 3 .unknown
  let g := btSet 5 g 4 .unknown
  let g := btSet 5 g 5 .unknown
  let g := btSet 5 g 6 .unknown
  let g := btSet 5 g 7 .unknown
  let g := btSet 5 g 8 .unknown
  let g := btSet 5 g 9 .unknown
  let g := btSet 5 g 10 .unknown
  let g := btSet 5 g 11 .unknown
  let g := btSet 5 g 12 .unknown
  let g := btSet 5 g 13 .unknown
  let g := btSet 5 g 14 .unknown
  let g := btSet 5 g 15 .unknown
  let g := btSet 5 g 16 .unknown
  let g := btSet 5 g 17 .unknown
  let g := btSet 5 g 18 .unknown
  btSet 5 g 30 .unknown

/-- Poison all AAPCS64 caller-saved SIMD registers (`v0..v7`, `v16..v31`) and high 64 bits of
`v8..v15`. -/
def poisonCallerSavedVRegs (v : BinTree VRegTag) : BinTree VRegTag :=
  let pHi (t : BinTree VRegTag) (i : Nat) : BinTree VRegTag :=
    btSet 5 t i ((btGet 5 t i).getD .conc).poisonHi64
  let v := btSet 5 v 0 .unknown
  let v := btSet 5 v 1 .unknown
  let v := btSet 5 v 2 .unknown
  let v := btSet 5 v 3 .unknown
  let v := btSet 5 v 4 .unknown
  let v := btSet 5 v 5 .unknown
  let v := btSet 5 v 6 .unknown
  let v := btSet 5 v 7 .unknown
  let v := pHi v 8
  let v := pHi v 9
  let v := pHi v 10
  let v := pHi v 11
  let v := pHi v 12
  let v := pHi v 13
  let v := pHi v 14
  let v := pHi v 15
  let v := btSet 5 v 16 .unknown
  let v := btSet 5 v 17 .unknown
  let v := btSet 5 v 18 .unknown
  let v := btSet 5 v 19 .unknown
  let v := btSet 5 v 20 .unknown
  let v := btSet 5 v 21 .unknown
  let v := btSet 5 v 22 .unknown
  let v := btSet 5 v 23 .unknown
  let v := btSet 5 v 24 .unknown
  let v := btSet 5 v 25 .unknown
  let v := btSet 5 v 26 .unknown
  let v := btSet 5 v 27 .unknown
  let v := btSet 5 v 28 .unknown
  let v := btSet 5 v 29 .unknown
  let v := btSet 5 v 30 .unknown
  btSet 5 v 31 .unknown

/-- Apply a list of concrete memory output writes (`fs.mem.writeBytes` + `clearMemTagRange`). -/
def applyHookMemWrites (ps : PartialFastState) : List HookMemWrite → PartialFastState
  | [] => ps
  | w :: rest =>
    let fm' := ps.fs.mem.writeBytes w.shadowAddr w.bytes
    let mt' := clearMemTagRange ps.memTags w.shadowAddr.toNat w.bytes.length
    applyHookMemWrites { ps with fs := ps.fs.setMem fm', memTags := mt' } rest

/-- Apply a list of concrete return register writes (`fs.writeReg64` + `.conc` tag). -/
def applyHookRegWrites (ps : PartialFastState) : List (Reg × BitVec 64) → PartialFastState
  | [] => ps
  | (r, v) :: rest =>
    applyHookRegWrites ({ ps with fs := ps.fs.writeReg64 r v }.setGprTag r .conc) rest

/-- Update the list of guarded static address ranges `[base, base + len)` that normal execution
steps must not overwrite (e.g., `STORAGE.0` across chained `verify_signature` calls). -/
def withGuardedStatic (ps : PartialFastState) (gs : List (BitVec 64 × Nat)) :
    PartialFastState :=
  { ps with guardedStatic := gs }

/-- Returns `true` iff `[base, base + len)` overlaps any guarded static range in `gs`.
O(1) (`false`) when `gs = []`. -/
def overlapsGuarded (gs : List (BitVec 64 × Nat)) (base : BitVec 64) (len : Nat) :
    Bool :=
  match gs with
  | [] => false
  | _ =>
    gs.any fun (gb, gl) =>
      decide (base.toNat < gb.toNat + gl ∧ gb.toNat < base.toNat + len)

/-- Proposition asserting that every byte in every guarded static range in `gs` has identical
memory cells in `m1` and `m2`. -/
def GuardedPreserved (gs : List (BitVec 64 × Nat)) (m1 m2 : Memory) : Prop :=
  ∀ p ∈ gs, ∀ a : BitVec 64, p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2 →
    m2.cells a = m1.cells a

theorem guardedPreserved_refl (gs : List (BitVec 64 × Nat)) (m : Memory) :
    GuardedPreserved gs m m :=
  fun _ _ _ _ => rfl

theorem guardedPreserved_trans {gs : List (BitVec 64 × Nat)} {m1 m2 m3 : Memory}
    (h12 : GuardedPreserved gs m1 m2) (h23 : GuardedPreserved gs m2 m3) :
    GuardedPreserved gs m1 m3 :=
  fun p hp a ha => (h23 p hp a ha).trans (h12 p hp a ha)

theorem guardedPreserved_nil (m1 m2 : Memory) : GuardedPreserved [] m1 m2 :=
  fun _ hp => nomatch hp

theorem overlapsGuarded_false_disjoint {gs : List (BitVec 64 × Nat)} {base : BitVec 64}
    {len : Nat} (h : overlapsGuarded gs base len = false) :
    ∀ p ∈ gs, ∀ a : BitVec 64,
      p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2 →
      ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len) := by
  intro p hp a ha hba
  cases gs with
  | nil => cases hp
  | cons hd tl =>
    unfold overlapsGuarded at h
    have hnone := List.any_eq_false.mp h p hp
    simp only [decide_eq_true_eq] at hnone
    omega

/-- Poison a list of additional shadow address ranges `(base, len)` in `mt`. -/
def poisonExtraMemRanges (mt : BinTree LineTag) : List (BitVec 64 × Nat) → BinTree LineTag
  | [] => mt
  | (base, len) :: rest =>
    poisonExtraMemRanges (poisonMemTagRange mt base.toNat len) rest

/-- Apply an AAPCS64 Hoare-hook postcondition to `ps`:
1. Batch-poisons stack scratch `[sp - stackNeed, sp)` in `O(stackNeed / 64)` line ops and any
   `extraPoisonRanges` (e.g., `STORAGE.0` and `errno` for `verify_signature`);
2. Poisons caller-saved GPRs (`x0..x18`, `x30`), SIMD (`v0..v7`, `v16..v31`, `v8..v15.hi`),
   `pstate`, and `fpsr`;
3. Applies concrete memory output writes (`memWrites`) with `.conc` tags;
4. Applies concrete return register writes (`regWrites`) with `.conc` tags;
5. Sets `pc := lr` (`ps.fs.readReg64 Reg.x30`). -/
def applyHookReturn (ps : PartialFastState) (stackNeed : Nat)
    (memWrites : List HookMemWrite) (regWrites : List (Reg × BitVec 64))
    (extraPoisonRanges : List (BitVec 64 × Nat) := []) : PartialFastState :=
  let retPc := ps.fs.readReg64 Reg.x30
  let spLo := ps.fs.sp.toNat - stackNeed
  let mt1 := poisonMemTagRange ps.memTags spLo stackNeed
  let mt2 := poisonExtraMemRanges mt1 extraPoisonRanges
  let g1 := poisonCallerSavedGprs ps.gprTags
  let v1 := poisonCallerSavedVRegs ps.vregTags
  let ps1 : PartialFastState := {
    ps with
    fs := ps.fs.setPC retPc
    gprTags := g1
    vregTags := v1
    memTags := mt2
    pstatePoison := true
    fpsrPoison := true
  }
  let ps2 := applyHookMemWrites ps1 memWrites
  applyHookRegWrites ps2 regWrites

/-! ## 6. Extensional Semantic Agreement Invariant (`PartialFastState.Agrees`) -/

/-- Spec-free canonical 48-bit user VA invariant (definitionally equal to
`AtomSep.UserVaMappedMem`). -/
def PartialUserVaMappedMem (m : Memory) : Prop :=
  ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < USER_VA_LIMIT

/-- Spec-free signal invariant (definitionally equal to `AtomSep.SigStateInvState`). -/
def PartialSigStateInv (s : State) : Prop :=
  (s.sigPending &&& ~~~s.sigMask) = 0#64 ∧ (s.sigPending &&& ~~~SIGABRT_MASK) = 0#64

/-- Per-byte semantic agreement between shadow byte `shadow`, provenance tag `tag`, and real byte
`real` under relocation map `ρ` and allocation count `numMmaps`. -/
def ByteTag.Agrees (ρ : Nat → BitVec 64) (numMmaps : Nat) (shadow real : BitVec 8) :
    ByteTag → Prop
  | .conc => real = shadow
  | .unknown => True
  | .relByte id idx off =>
      id < numMmaps ∧
      idx < 8 ∧
      shadow = (shadowBaseOfId id + off).extractLsb' (8 * idx) 8 ∧
      real = (ρ id + off).extractLsb' (8 * idx) 8

theorem ByteTag.Agrees.mono {ρ : Nat → BitVec 64} {n1 n2 : Nat} {sh re : BitVec 8} {t : ByteTag}
    (hle : n1 ≤ n2) (h : ByteTag.Agrees ρ n1 sh re t) : ByteTag.Agrees ρ n2 sh re t := by
  cases t with
  | conc => exact h
  | unknown => trivial
  | relByte id idx off => exact ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩

/-- 64-bit register agreement between shadow `shadow`, `RegTag`, and real `real`. -/
def RegTag.Agrees (ρ : Nat → BitVec 64) (numMmaps : Nat) (shadow real : BitVec 64) :
    RegTag → Prop
  | .conc => real = shadow
  | .unknown => True
  | .relPtr id off =>
      id < numMmaps ∧ shadow = shadowBaseOfId id + off ∧ real = ρ id + off
  | .bytes bs =>
      ∀ j < 8, ByteTag.Agrees ρ numMmaps (shadow.extractLsb' (8 * j) 8) (real.extractLsb' (8 * j) 8)
        (bs.get j)

theorem RegTag.Agrees.mono {ρ : Nat → BitVec 64} {n1 n2 : Nat} {sh re : BitVec 64} {t : RegTag}
    (hle : n1 ≤ n2) (h : RegTag.Agrees ρ n1 sh re t) : RegTag.Agrees ρ n2 sh re t := by
  cases t with
  | conc => exact h
  | unknown => trivial
  | relPtr id off => exact ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩
  | bytes bs => exact fun j hj => (h j hj).mono hle

/-- 128-bit SIMD register agreement between shadow `shadow`, `VRegTag`, and real `real`. -/
def VRegTag.Agrees (ρ : Nat → BitVec 64) (numMmaps : Nat) (shadow real : BitVec 128) :
    VRegTag → Prop
  | .conc => real = shadow
  | .unknown => True
  | .hiUnknown => real.truncate 64 = shadow.truncate 64
  | .bytes lo hi =>
      (∀ j < 8, ByteTag.Agrees ρ numMmaps (shadow.extractLsb' (8 * j) 8)
        (real.extractLsb' (8 * j) 8) (lo.get j)) ∧
      (∀ j < 8, ByteTag.Agrees ρ numMmaps (shadow.extractLsb' (8 * (j + 8)) 8)
        (real.extractLsb' (8 * (j + 8)) 8) (hi.get j))

theorem VRegTag.Agrees.mono {ρ : Nat → BitVec 64} {n1 n2 : Nat} {sh re : BitVec 128} {t : VRegTag}
    (hle : n1 ≤ n2) (h : VRegTag.Agrees ρ n1 sh re t) : VRegTag.Agrees ρ n2 sh re t := by
  cases t with
  | conc => exact h
  | unknown => trivial
  | hiUnknown => exact h
  | bytes lo hi => exact ⟨fun j hj => (h.1 j hj).mono hle, fun j hj => (h.2 j hj).mono hle⟩

/-- Structural well-formedness of `mmaps`: unique IDs `< mmaps.length ≤ MAX_MMAP_COUNT`,
positive page-aligned sizes `≤ MAX_MMAP_SIZE`. -/
def MmapsWellFormed (mmaps : List MmapRegion) : Prop :=
  mmaps.length ≤ MAX_MMAP_COUNT ∧
  (∀ r ∈ mmaps, r.id < mmaps.length ∧ 0 < r.size ∧ r.size % PAGE_SIZE = 0 ∧
    r.size ≤ MAX_MMAP_SIZE) ∧
  (∀ id < mmaps.length, ∃ r ∈ mmaps, r.id = id) ∧
  (∀ r1 ∈ mmaps, ∀ r2 ∈ mmaps, r1.id = r2.id → r1 = r2)

/-- Predicate stating that concrete address `a` falls inside active relocatable `mmap` region `r`
under relocation map `ρ`. -/
def InActiveMmap (ρ : Nat → BitVec 64) (r : MmapRegion) (a : BitVec 64) : Prop :=
  r.active = true ∧ (ρ r.id).toNat ≤ a.toNat ∧ a.toNat < (ρ r.id).toNat + r.size

/-- Memory bijection and relocation invariants between `ps` and `s.mem` under `ρ`. -/
structure MemAgrees (ρ : Nat → BitVec 64) (ps : PartialFastState) (m : Memory) : Prop where
  mmapsWf : MmapsWellFormed ps.mmaps
  relBounds : ∀ r ∈ ps.mmaps,
    MMAP_MIN_ADDR ≤ (ρ r.id).toNat ∧
    (ρ r.id).toNat % PAGE_SIZE = 0 ∧
    (ρ r.id).toNat + r.size ≤ USER_VA_LIMIT
  relDisjoint : ∀ r1 ∈ ps.mmaps, ∀ r2 ∈ ps.mmaps,
    r1.active = true → r2.active = true → r1.id ≠ r2.id →
    (ρ r1.id).toNat + r1.size ≤ (ρ r2.id).toNat ∨
    (ρ r2.id).toNat + r2.size ≤ (ρ r1.id).toNat
  relDisjointStatic : ∀ r ∈ ps.mmaps, r.active = true →
    ∀ off < r.size, (ps.fs.mem.perm (ρ r.id + BitVec.ofNat 64 off)).mapped = false
  staticGapBounds : ps.staticLoEnd ≤ ps.staticHiStart ∧ ps.staticHiStart ≤ USER_VA_LIMIT
  staticGapUnmapped : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT →
    (ps.fs.mem.perm a).mapped = true →
    a.toNat < ps.staticLoEnd ∨ ps.staticHiStart ≤ a.toNat
  shadowFresh : ∀ a : BitVec 64,
    SHADOW_MMAP_BASE + ps.mmaps.length * SHADOW_MMAP_STRIDE ≤ a.toNat →
    ps.fs.mem.perm a = none
  shadowPerm : ∀ r ∈ ps.mmaps, r.active = true →
    ∀ off < r.size,
      ps.fs.mem.perm (r.shadowBase + BitVec.ofNat 64 off) =
        some (if r.protRw then Perm.rw else Perm.protNone) ∧
      ps.fs.mem.isLazyFree (r.shadowBase + BitVec.ofNat 64 off) = false ∧
      ps.fs.mem.isAnon (r.shadowBase + BitVec.ofNat 64 off) = true
  userVa : PartialUserVaMappedMem m
  noLazyFree : ∀ a : BitVec 64, m.isLazyFree a = false
  shadowNoLazyFree : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT → ps.fs.mem.isLazyFree a = false
  staticCells : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT →
    (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a) →
    m.perm a = ps.fs.mem.perm a ∧
    m.isAnon a = ps.fs.mem.isAnon a ∧
    ((ps.fs.mem.perm a).mapped = true →
      ByteTag.Agrees ρ ps.mmaps.length (ps.fs.mem.read8 a) (m.read8 a) (ps.getMemTag a))
  mmapCells : ∀ r ∈ ps.mmaps, r.active = true →
    ∀ off < r.size,
      let a_sh := r.shadowBase + BitVec.ofNat 64 off
      let a_re := ρ r.id + BitVec.ofNat 64 off
      m.perm a_re = ps.fs.mem.perm a_sh ∧
      m.isAnon a_re = ps.fs.mem.isAnon a_sh ∧
      ByteTag.Agrees ρ ps.mmaps.length (ps.fs.mem.read8 a_sh) (m.read8 a_re) (ps.getMemTag a_sh)

/-- Full agreement relation between `ps : PartialFastState` and `s : Arm64.State` under relocation
map `ρ : Nat → BitVec 64`. -/
structure Agrees (ρ : Nat → BitVec 64) (ps : PartialFastState) (s : State) : Prop where
  gprs         : ∀ idx : BitVec 5, idx ≠ 31#5 →
                   RegTag.Agrees ρ ps.mmaps.length (ps.fs.readReg64 (.gpr idx)) (s.readReg64 (.gpr idx))
                     (ps.getGprTag (.gpr idx))
  vregs        : ∀ idx : BitVec 5,
                   VRegTag.Agrees ρ ps.mmaps.length (ps.fs.readVReg128 idx) (s.readVReg128 idx)
                     (ps.getVRegTag idx)
  sp           : ps.fs.sp = s.sp
  pc           : ps.fs.pc = s.pc
  pstate       : ps.pstatePoison = false → ps.fs.pstate = s.pstate
  fpsr         : ps.fpsrPoison = false → ps.fs.fpsr = s.fpsr
  mem          : MemAgrees ρ ps s.mem
  tpidrEl0     : ps.fs.tpidrEl0 = s.tpidrEl0
  brkStart     : ps.fs.brkStart = s.brkStart
  brk          : ps.fs.brk = s.brk
  physMemAvail : ps.fs.physMemAvail = s.physMemAvail
  fs           : ps.fs.fs.Agrees s.fs
  exclFails    : ps.fs.exclFails = s.exclFails
  trace        : ps.fs.trace = s.trace
  status       : ps.fs.status = s.status
  sigAltStack  : ps.fs.sigAltStack = s.sigAltStack
  sigInv       : PartialSigStateInv s

/-! ## 7. Fundamental Tag Lookup / Update Lemmas -/

theorem getGprTag_eq_btGet (ps : PartialFastState) {idx : BitVec 5} (hne : idx ≠ 31#5) :
    ps.getGprTag (.gpr idx) = (btGet 5 ps.gprTags idx.toNat).getD .conc := by
  unfold getGprTag
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  cases ps.gprTags <;> rfl

theorem getGprTag_setGprTag_same (ps : PartialFastState) (r : Reg) (tag : RegTag) :
    match r with
    | .gpr idx => idx ≠ 31#5 → (ps.setGprTag r tag).getGprTag r = tag
    | .sp | .xzr => (ps.setGprTag r tag).getGprTag r = .conc := by
  cases r with
  | sp | xzr => rfl
  | gpr idx =>
    intro hne
    rw [getGprTag_eq_btGet _ hne]
    unfold setGprTag
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    cases tag with
    | conc =>
      cases ps.gprTags with
      | empty => rfl
      | twig _ _ | branch _ _ =>
        simp only [withForcedBinTree_eq, btGet_btDel_same]; rfl
    | unknown =>
      simp only [withForcedBinTree_eq, btGet_btSet_same' 5 idx.toNat ps.gprTags RegTag.unknown]; rfl
    | relPtr id off =>
      simp only [withForcedNat_eq, withForcedBV_eq, withForcedBinTree_eq,
        btGet_btSet_same' 5 idx.toNat ps.gprTags (RegTag.relPtr id off)]; rfl
    | bytes bs =>
      simp only [withForcedBinTree_eq, btGet_btSet_same' 5 idx.toNat ps.gprTags (RegTag.bytes bs)]; rfl

theorem getGprTag_setGprTag_ne (ps : PartialFastState) {r1 r2 : Reg} (hne : r1 ≠ r2)
    (tag : RegTag) : (ps.setGprTag r1 tag).getGprTag r2 = ps.getGprTag r2 := by
  cases r1 with
  | sp | xzr => rfl
  | gpr idx1 =>
    cases r2 with
    | sp | xzr => rfl
    | gpr idx2 =>
      have hidx_ne : idx1 ≠ idx2 := fun h => hne (congrArg Reg.gpr h)
      have hnat_ne : idx2.toNat ≠ idx1.toNat := fun h => hidx_ne (BitVec.eq_of_toNat_eq h.symm)
      by_cases h1 : idx1 = 31#5
      · subst h1; simp [setGprTag]
      · by_cases h2 : idx2 = 31#5
        · subst h2; simp [getGprTag]
        · rw [getGprTag_eq_btGet _ h2, getGprTag_eq_btGet _ h2]
          unfold setGprTag
          simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
          have hlt1 : idx1.toNat < 2 ^ 5 := idx1.isLt
          have hlt2 : idx2.toNat < 2 ^ 5 := idx2.isLt
          cases tag with
          | conc =>
            cases ps.gprTags with
            | empty => rfl
            | twig _ _ | branch _ _ =>
              simp only [withForcedBinTree_eq, btGet_btDel_ne 5 _ idx1.toNat idx2.toNat hlt1 hlt2 hnat_ne]
          | unknown =>
            simp only [withForcedBinTree_eq,
              btGet_btSet_ne 5 idx1.toNat idx2.toNat ps.gprTags RegTag.unknown hlt1 hlt2 (Ne.symm hnat_ne)]
          | relPtr id off =>
            simp only [withForcedNat_eq, withForcedBV_eq, withForcedBinTree_eq,
              btGet_btSet_ne 5 idx1.toNat idx2.toNat ps.gprTags (RegTag.relPtr id off) hlt1 hlt2 (Ne.symm hnat_ne)]
          | bytes bs =>
            simp only [withForcedBinTree_eq,
              btGet_btSet_ne 5 idx1.toNat idx2.toNat ps.gprTags (RegTag.bytes bs) hlt1 hlt2 (Ne.symm hnat_ne)]

theorem getVRegTag_eq_btGet (ps : PartialFastState) (idx : BitVec 5) :
    ps.getVRegTag idx = (btGet 5 ps.vregTags idx.toNat).getD .conc := by
  unfold getVRegTag; cases ps.vregTags <;> rfl

theorem getVRegTag_setVRegTag_same (ps : PartialFastState) (idx : BitVec 5) (tag : VRegTag) :
    (ps.setVRegTag idx tag).getVRegTag idx = tag := by
  rw [getVRegTag_eq_btGet]
  unfold setVRegTag
  cases tag with
  | conc =>
    cases ps.vregTags with
    | empty => rfl
    | twig _ _ | branch _ _ =>
      simp only [withForcedBinTree_eq, btGet_btDel_same]; rfl
  | unknown =>
    simp only [withForcedBinTree_eq, btGet_btSet_same' 5 idx.toNat ps.vregTags VRegTag.unknown]; rfl
  | hiUnknown =>
    simp only [withForcedBinTree_eq, btGet_btSet_same' 5 idx.toNat ps.vregTags VRegTag.hiUnknown]; rfl
  | bytes lo hi =>
    simp only [withForcedBinTree_eq, btGet_btSet_same' 5 idx.toNat ps.vregTags (VRegTag.bytes lo hi)]; rfl

theorem getVRegTag_setVRegTag_ne (ps : PartialFastState) {i1 i2 : BitVec 5} (hne : i1 ≠ i2)
    (tag : VRegTag) : (ps.setVRegTag i1 tag).getVRegTag i2 = ps.getVRegTag i2 := by
  rw [getVRegTag_eq_btGet, getVRegTag_eq_btGet]
  unfold setVRegTag
  have hnat_ne : i2.toNat ≠ i1.toNat := fun h => hne (BitVec.eq_of_toNat_eq h.symm)
  have hlt1 : i1.toNat < 2 ^ 5 := i1.isLt
  have hlt2 : i2.toNat < 2 ^ 5 := i2.isLt
  cases tag with
  | conc =>
    cases ps.vregTags with
    | empty => rfl
    | twig _ _ | branch _ _ =>
      simp only [withForcedBinTree_eq, btGet_btDel_ne 5 _ i1.toNat i2.toNat hlt1 hlt2 hnat_ne]
  | unknown =>
    simp only [withForcedBinTree_eq,
      btGet_btSet_ne 5 i1.toNat i2.toNat ps.vregTags VRegTag.unknown hlt1 hlt2 (Ne.symm hnat_ne)]
  | hiUnknown =>
    simp only [withForcedBinTree_eq,
      btGet_btSet_ne 5 i1.toNat i2.toNat ps.vregTags VRegTag.hiUnknown hlt1 hlt2 (Ne.symm hnat_ne)]
  | bytes lo hi =>
    simp only [withForcedBinTree_eq,
      btGet_btSet_ne 5 i1.toNat i2.toNat ps.vregTags (VRegTag.bytes lo hi) hlt1 hlt2 (Ne.symm hnat_ne)]

theorem getMemTagAt_eq (mt : BinTree LineTag) (addr : Nat) :
    getMemTagAt mt addr =
      match btGet 58 mt (addr / 64) with
      | none => .conc
      | some .allUnknown => .unknown
      | some (.sparse ln) => (btGet 6 ln (addr % 64)).getD .conc := by
  unfold getMemTagAt
  have hd : Nat.div addr 64 = addr / 64 := rfl
  have hm : Nat.mod addr 64 = addr % 64 := rfl
  rw [hd, hm]
  cases mt with
  | empty => simp [btGet_empty]
  | twig _ _ | branch _ _ => rfl

private theorem lineTagEval_setLineTagByte_same (lnOpt : Option LineTag) {lo : Nat} (_hlo : lo < 64)
    (tag : ByteTag) :
    (match setLineTagByte lnOpt lo tag with
     | none => ByteTag.conc
     | some .allUnknown => ByteTag.unknown
     | some (.sparse ln) => (btGet 6 ln lo).getD ByteTag.conc) = tag := by
  unfold setLineTagByte
  cases tag with
  | conc =>
    cases lnOpt with
    | none => rfl
    | some lt =>
      cases lt with
      | allUnknown => dsimp only; rw [btGet_btDel_same]; rfl
      | sparse t =>
        dsimp only
        have h := btGet_btDel_same 6 t lo
        cases hd : btDel 6 t lo with
        | empty => rfl
        | twig _ _ | branch _ _ =>
          rw [hd] at h; dsimp only; rw [h]; rfl
  | unknown =>
    cases lnOpt with
    | none => dsimp only; rw [btGet_btSet_same' 6 lo BinTree.empty ByteTag.unknown]; rfl
    | some lt =>
      cases lt with
      | allUnknown => rfl
      | sparse t => dsimp only; rw [btGet_btSet_same' 6 lo t ByteTag.unknown]; rfl
  | relByte id idx off =>
    simp only [withForcedNat_eq, withForcedBV_eq]
    rw [btGet_btSet_same' 6 lo _ (ByteTag.relByte id idx off)]; rfl

private theorem lineTagEval_setLineTagByte_ne (lnOpt : Option LineTag) {lo lo' : Nat}
    (hlo : lo < 64) (hlo' : lo' < 64) (hne : lo' ≠ lo) (tag : ByteTag) :
    (match setLineTagByte lnOpt lo tag with
     | none => ByteTag.conc
     | some .allUnknown => ByteTag.unknown
     | some (.sparse ln) => (btGet 6 ln lo').getD ByteTag.conc) =
    (match lnOpt with
     | none => ByteTag.conc
     | some .allUnknown => ByteTag.unknown
     | some (.sparse ln) => (btGet 6 ln lo').getD ByteTag.conc) := by
  unfold setLineTagByte
  cases tag with
  | conc =>
    cases lnOpt with
    | none => rfl
    | some lt =>
      cases lt with
      | allUnknown =>
        dsimp only
        rw [btGet_btDel_ne 6 (mkUniformTree6 ByteTag.unknown) lo lo' hlo hlo' hne,
          btGet_mkUniformTree6 ByteTag.unknown hlo']; rfl
      | sparse t =>
        dsimp only
        have h := btGet_btDel_ne 6 t lo lo' hlo hlo' hne
        cases hd : btDel 6 t lo with
        | empty => rw [hd, btGet_empty] at h; rw [← h]; rfl
        | twig _ _ | branch _ _ => rw [hd] at h; dsimp only; rw [h]
  | unknown =>
    cases lnOpt with
    | none =>
      dsimp only
      rw [btGet_btSet_ne 6 lo lo' BinTree.empty ByteTag.unknown hlo hlo' (Ne.symm hne), btGet_empty]; rfl
    | some lt =>
      cases lt with
      | allUnknown => rfl
      | sparse t =>
        dsimp only
        rw [btGet_btSet_ne 6 lo lo' t ByteTag.unknown hlo hlo' (Ne.symm hne)]
  | relByte id idx off =>
    simp only [withForcedNat_eq, withForcedBV_eq]
    rw [btGet_btSet_ne 6 lo lo' _ (ByteTag.relByte id idx off) hlo hlo' (Ne.symm hne)]
    cases lnOpt with
    | none => simp [btGet_empty]
    | some lt =>
      cases lt with
      | allUnknown => rw [btGet_mkUniformTree6 ByteTag.unknown hlo']; rfl
      | sparse t => rfl

private theorem evalLineTag_setMemTagAt_core (mt : BinTree LineTag) {addr : Nat} (_ha : addr < 2 ^ 64)
    (tag : ByteTag) :
    (match btGet 58
        (let hi := Nat.div addr 64
         let lo := Nat.mod addr 64
         let old := btGet 58 mt hi
         match setLineTagByte old lo tag with
         | none => match old with | none => mt | some _ => btDel 58 mt hi
         | some .allUnknown => btSet 58 mt hi .allUnknown
         | some (.sparse t) => withForcedBinTree t fun t' => btSet 58 mt hi (.sparse t'))
        (addr / 64) with
     | none => ByteTag.conc
     | some .allUnknown => ByteTag.unknown
     | some (.sparse ln) => (btGet 6 ln (addr % 64)).getD ByteTag.conc) = tag := by
  have hlo : addr % 64 < 64 := mod64_lt_2pow6 addr
  have hdiv : Nat.div addr 64 = addr / 64 := rfl
  have hmod : Nat.mod addr 64 = addr % 64 := rfl
  have hbase := lineTagEval_setLineTagByte_same (btGet 58 mt (addr / 64)) hlo tag
  dsimp only
  rw [hdiv, hmod]
  cases hset : setLineTagByte (btGet 58 mt (addr / 64)) (addr % 64) tag with
  | none =>
    rw [hset] at hbase
    cases hold : btGet 58 mt (addr / 64) with
    | none => rw [hold]; exact hbase
    | some _ => rw [btGet_btDel_same]; exact hbase
  | some lt =>
    rw [hset] at hbase
    cases lt with
    | allUnknown =>
      rw [btGet_btSet_same' 58 (addr / 64) mt LineTag.allUnknown]; exact hbase
    | sparse t =>
      simp only [withForcedBinTree_eq]
      rw [btGet_btSet_same' 58 (addr / 64) mt (LineTag.sparse t)]; exact hbase

theorem getMemTagAt_setMemTagAt_same (mt : BinTree LineTag) {addr : Nat} (ha : addr < 2 ^ 64)
    (tag : ByteTag) : getMemTagAt (setMemTagAt mt addr tag) addr = tag := by
  rw [getMemTagAt_eq]
  unfold setMemTagAt
  cases tag with
  | conc =>
    cases mt with
    | empty => simp [btGet_empty]
    | twig _ _ | branch _ _ => exact evalLineTag_setMemTagAt_core _ ha ByteTag.conc
  | unknown => exact evalLineTag_setMemTagAt_core mt ha ByteTag.unknown
  | relByte id idx off => exact evalLineTag_setMemTagAt_core mt ha (ByteTag.relByte id idx off)

private theorem evalLineTag_setMemTagAt_core_ne (mt : BinTree LineTag) {addr a : Nat}
    (haddr : addr < 2 ^ 64) (ha : a < 2 ^ 64) (hne : a ≠ addr) (tag : ByteTag) :
    (match btGet 58
        (let hi := Nat.div addr 64
         let lo := Nat.mod addr 64
         let old := btGet 58 mt hi
         match setLineTagByte old lo tag with
         | none => match old with | none => mt | some _ => btDel 58 mt hi
         | some .allUnknown => btSet 58 mt hi .allUnknown
         | some (.sparse t) => withForcedBinTree t fun t' => btSet 58 mt hi (.sparse t'))
        (a / 64) with
     | none => ByteTag.conc
     | some .allUnknown => ByteTag.unknown
     | some (.sparse ln) => (btGet 6 ln (a % 64)).getD ByteTag.conc) =
    (match btGet 58 mt (a / 64) with
     | none => ByteTag.conc
     | some .allUnknown => ByteTag.unknown
     | some (.sparse ln) => (btGet 6 ln (a % 64)).getD ByteTag.conc) := by
  have hhi_addr : addr / 64 < 2 ^ 58 := div64_lt_2pow58 haddr
  have hhi_a : a / 64 < 2 ^ 58 := div64_lt_2pow58 ha
  have hlo_addr : addr % 64 < 64 := mod64_lt_2pow6 addr
  have hlo_a : a % 64 < 64 := mod64_lt_2pow6 a
  have hdiv : Nat.div addr 64 = addr / 64 := rfl
  have hmod : Nat.mod addr 64 = addr % 64 := rfl
  dsimp only
  rw [hdiv, hmod]
  by_cases hhi_eq : a / 64 = addr / 64
  · have hlo_ne : a % 64 ≠ addr % 64 := by omega
    have hsl := lineTagEval_setLineTagByte_ne (btGet 58 mt (addr / 64)) hlo_addr hlo_a hlo_ne tag
    rw [hhi_eq]
    cases hset : setLineTagByte (btGet 58 mt (addr / 64)) (addr % 64) tag with
    | none =>
      rw [hset] at hsl
      cases hold : btGet 58 mt (addr / 64) with
      | none => rw [hold]
      | some _ => rw [hold] at hsl; rw [btGet_btDel_same]; exact hsl
    | some lt =>
      rw [hset] at hsl
      cases lt with
      | allUnknown => rw [btGet_btSet_same' 58 (addr / 64) mt LineTag.allUnknown]; exact hsl
      | sparse t =>
        simp only [withForcedBinTree_eq]
        rw [btGet_btSet_same' 58 (addr / 64) mt (LineTag.sparse t)]; exact hsl
  · cases hset : setLineTagByte (btGet 58 mt (addr / 64)) (addr % 64) tag with
    | none =>
      cases hold : btGet 58 mt (addr / 64) with
      | none => rfl
      | some _ => rw [btGet_btDel_ne 58 mt (addr / 64) (a / 64) hhi_addr hhi_a hhi_eq]
    | some lt =>
      cases lt with
      | allUnknown =>
        rw [btGet_btSet_ne 58 (addr / 64) (a / 64) mt LineTag.allUnknown hhi_addr hhi_a (Ne.symm hhi_eq)]
      | sparse t =>
        simp only [withForcedBinTree_eq]
        rw [btGet_btSet_ne 58 (addr / 64) (a / 64) mt (LineTag.sparse t) hhi_addr hhi_a (Ne.symm hhi_eq)]

theorem getMemTagAt_setMemTagAt_ne (mt : BinTree LineTag) {addr a : Nat}
    (haddr : addr < 2 ^ 64) (ha : a < 2 ^ 64) (hne : a ≠ addr) (tag : ByteTag) :
    getMemTagAt (setMemTagAt mt addr tag) a = getMemTagAt mt a := by
  rw [getMemTagAt_eq, getMemTagAt_eq]
  unfold setMemTagAt
  cases tag with
  | conc =>
    cases mt with
    | empty => rfl
    | twig _ _ | branch _ _ => exact evalLineTag_setMemTagAt_core_ne _ haddr ha hne ByteTag.conc
  | unknown => exact evalLineTag_setMemTagAt_core_ne mt haddr ha hne ByteTag.unknown
  | relByte id idx off =>
    exact evalLineTag_setMemTagAt_core_ne mt haddr ha hne (ByteTag.relByte id idx off)

theorem getMemTagAt_setMemTagBytesLoop (tag : ByteTag) :
    ∀ (len : Nat) (mt0 : BinTree LineTag) (b : Nat),
      b + len ≤ 2 ^ 64 →
      ∀ a < 2 ^ 64,
        getMemTagAt (setMemTagBytesLoop mt0 b tag len) a =
          if b ≤ a ∧ a < b + len then tag else getMemTagAt mt0 a
  | 0, mt0, b, _, a, _ => by
    unfold setMemTagBytesLoop
    split <;> first | omega | rfl
  | n + 1, mt0, b, hwrap, a, ha => by
    unfold setMemTagBytesLoop
    simp only [withForcedBinTree_eq, withForcedNat_eq]
    rw [getMemTagAt_setMemTagBytesLoop tag n _ (b + 1) (by omega) a ha]
    by_cases hab : a = b
    · subst hab
      have h1 : ¬ (a + 1 ≤ a ∧ a < a + 1 + n) := by omega
      have h2 : a ≤ a ∧ a < a + (n + 1) := by omega
      simp only [eq_false h1, eq_true h2, ↓reduceIte, getMemTagAt_setMemTagAt_same mt0 ha tag]
    · by_cases hr : b + 1 ≤ a ∧ a < b + 1 + n
      · have h2 : b ≤ a ∧ a < b + (n + 1) := by omega
        simp only [eq_true hr, eq_true h2, ↓reduceIte]
      · have h2 : ¬ (b ≤ a ∧ a < b + (n + 1)) := by omega
        simp only [eq_false hr, eq_false h2, ↓reduceIte,
          getMemTagAt_setMemTagAt_ne mt0 (by omega) ha hab tag]

theorem getMemTagAt_setAllUnknownLines :
    ∀ (n : Nat) (mt : BinTree LineTag) (hi : Nat),
      hi + n ≤ 2 ^ 58 →
      ∀ a < 2 ^ 64,
        getMemTagAt (setAllUnknownLines mt hi n) a =
          if hi ≤ a / 64 ∧ a / 64 < hi + n then .unknown else getMemTagAt mt a
  | 0, mt, hi, _, a, _ => by
    unfold setAllUnknownLines
    split <;> first | omega | rfl
  | n + 1, mt, hi, hwrap, a, ha => by
    unfold setAllUnknownLines
    simp only [withForcedBinTree_eq, withForcedNat_eq]
    rw [getMemTagAt_setAllUnknownLines n _ (hi + 1) (by omega) a ha]
    by_cases hhi : a / 64 = hi
    · have h1 : ¬ (hi + 1 ≤ a / 64 ∧ a / 64 < hi + 1 + n) := by omega
      have h2 : hi ≤ a / 64 ∧ a / 64 < hi + (n + 1) := by omega
      simp only [eq_false h1, eq_true h2, ↓reduceIte]
      rw [getMemTagAt_eq, hhi, btGet_btSet_same' 58 hi mt LineTag.allUnknown]
    · by_cases hr : hi + 1 ≤ a / 64 ∧ a / 64 < hi + 1 + n
      · have h2 : hi ≤ a / 64 ∧ a / 64 < hi + (n + 1) := by omega
        simp only [eq_true hr, eq_true h2, ↓reduceIte]
      · have h2 : ¬ (hi ≤ a / 64 ∧ a / 64 < hi + (n + 1)) := by omega
        simp only [eq_false hr, eq_false h2, ↓reduceIte, getMemTagAt_eq,
          btGet_btSet_ne 58 hi (a / 64) mt LineTag.allUnknown (by omega) (div64_lt_2pow58 ha) (Ne.symm hhi)]

theorem getMemTagAt_clearLinesLoop :
    ∀ (n : Nat) (mt : BinTree LineTag) (hi : Nat),
      hi + n ≤ 2 ^ 58 →
      ∀ a < 2 ^ 64,
        getMemTagAt (clearLinesLoop mt hi n) a =
          if hi ≤ a / 64 ∧ a / 64 < hi + n then .conc else getMemTagAt mt a
  | 0, mt, hi, _, a, _ => by
    unfold clearLinesLoop
    split <;> first | omega | rfl
  | n + 1, mt, hi, hwrap, a, ha => by
    unfold clearLinesLoop
    cases mt with
    | empty =>
      dsimp only
      simp only [getMemTagAt_eq, btGet_empty, ite_self]
    | twig _ _ | branch _ _ =>
      simp only [withForcedBinTree_eq, withForcedNat_eq]
      rw [getMemTagAt_clearLinesLoop n _ (hi + 1) (by omega) a ha]
      by_cases hhi : a / 64 = hi
      · have h1 : ¬ (hi + 1 ≤ a / 64 ∧ a / 64 < hi + 1 + n) := by omega
        have h2 : hi ≤ a / 64 ∧ a / 64 < hi + (n + 1) := by omega
        simp only [eq_false h1, eq_true h2, ↓reduceIte]
        rw [getMemTagAt_eq, hhi, btGet_btDel_same]
      · by_cases hr : hi + 1 ≤ a / 64 ∧ a / 64 < hi + 1 + n
        · have h2 : hi ≤ a / 64 ∧ a / 64 < hi + (n + 1) := by omega
          simp only [eq_true hr, eq_true h2, ↓reduceIte]
        · have h2 : ¬ (hi ≤ a / 64 ∧ a / 64 < hi + (n + 1)) := by omega
          simp only [eq_false hr, eq_false h2, ↓reduceIte, getMemTagAt_eq,
            btGet_btDel_ne 58 _ hi (a / 64) (by omega) (div64_lt_2pow58 ha) hhi]

private theorem rangeSplit_aux {base len : Nat} (_hlen : len ≠ 0) :
    let pre := if (base % 64 == 0) = true then 0 else min len (64 - base % 64)
    let afterPre := base + pre
    let remAfterPre := len - pre
    let fullLines := remAfterPre / 64
    let postBase := afterPre + fullLines * 64
    let post := remAfterPre % 64
    pre ≤ len ∧
    postBase + post = base + len ∧
    (fullLines > 0 → afterPre % 64 = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · have hpre_le : (if (base % 64 == 0) = true then 0 else min len (64 - base % 64)) ≤ len := by
      split <;> omega
    omega
  · intro hf
    by_cases h0 : base % 64 = 0
    · simp [h0]
    · have hb : (base % 64 == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      by_cases hge : 64 - base % 64 ≤ len
      · have hm : min len (64 - base % 64) = 64 - base % 64 := Nat.min_eq_right hge
        rw [hm]; omega
      · have hm : min len (64 - base % 64) = len := Nat.min_eq_left (by omega)
        rw [hm] at hf; omega

theorem getMemTagAt_poisonMemTagRange (mt : BinTree LineTag) {base len : Nat}
    (hwrap : base + len ≤ 2 ^ 64) {a : Nat} (ha : a < 2 ^ 64) :
    getMemTagAt (poisonMemTagRange mt base len) a =
      if base ≤ a ∧ a < base + len then .unknown else getMemTagAt mt a := by
  unfold poisonMemTagRange
  by_cases hlen : len = 0
  · subst hlen; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]
    split <;> first | omega | rfl
  · simp only [beq_false_of_ne hlen, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hpre_le, hpost_end, hmod_after⟩ := rangeSplit_aux (base := base) hlen
    set pre := if (base % 64 == 0) = true then 0 else min len (64 - base % 64)
    set afterPre := base + pre
    set remAfterPre := len - pre
    set fullLines := remAfterPre / 64
    set postBase := afterPre + fullLines * 64
    set post := remAfterPre % 64
    have hfl_bound : afterPre / 64 + fullLines ≤ 2 ^ 58 := by
      have : afterPre + fullLines * 64 ≤ 2 ^ 64 := by omega
      omega
    rw [getMemTagAt_setMemTagBytesLoop .unknown post _ postBase (by omega) a ha,
        getMemTagAt_setAllUnknownLines fullLines _ (afterPre / 64) hfl_bound a ha,
        getMemTagAt_setMemTagBytesLoop .unknown pre mt base (by omega) a ha]
    have hmid_iff : (afterPre / 64 ≤ a / 64 ∧ a / 64 < afterPre / 64 + fullLines) ↔
        (afterPre ≤ a ∧ a < postBase) := by
      by_cases hf : fullLines = 0
      · simp only [hf, postBase]; omega
      · have ha0 := hmod_after (by omega)
        dsimp only [postBase]
        omega
    by_cases h1 : postBase ≤ a ∧ a < postBase + post
    · have ht : base ≤ a ∧ a < base + len := by omega
      simp only [eq_true h1, eq_true ht, ↓reduceIte]
    · simp only [eq_false h1, ↓reduceIte]
      by_cases h2 : afterPre / 64 ≤ a / 64 ∧ a / 64 < afterPre / 64 + fullLines
      · have h2' := hmid_iff.mp h2
        have ht : base ≤ a ∧ a < base + len := by omega
        simp only [eq_true h2, eq_true ht, ↓reduceIte]
      · have h2' : ¬ (afterPre ≤ a ∧ a < postBase) := fun h => h2 (hmid_iff.mpr h)
        simp only [eq_false h2, ↓reduceIte]
        by_cases h3 : base ≤ a ∧ a < base + pre
        · have ht : base ≤ a ∧ a < base + len := by omega
          simp only [eq_true h3, eq_true ht, ↓reduceIte]
        · have hf : ¬ (base ≤ a ∧ a < base + len) := by omega
          simp only [eq_false h3, eq_false hf, ↓reduceIte]

theorem getMemTagAt_clearMemTagRange (mt : BinTree LineTag) {base len : Nat}
    (hwrap : base + len ≤ 2 ^ 64) {a : Nat} (ha : a < 2 ^ 64) :
    getMemTagAt (clearMemTagRange mt base len) a =
      if base ≤ a ∧ a < base + len then .conc else getMemTagAt mt a := by
  unfold clearMemTagRange
  cases mt with
  | empty =>
    dsimp only
    simp only [getMemTagAt_eq, btGet_empty, ite_self]
  | twig _ _ | branch _ _ =>
    dsimp only
    by_cases hlen : len = 0
    · subst hlen; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      split <;> first | omega | rfl
    · simp only [beq_false_of_ne hlen, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpre_le, hpost_end, hmod_after⟩ := rangeSplit_aux (base := base) hlen
      set pre := if (base % 64 == 0) = true then 0 else min len (64 - base % 64)
      set afterPre := base + pre
      set remAfterPre := len - pre
      set fullLines := remAfterPre / 64
      set postBase := afterPre + fullLines * 64
      set post := remAfterPre % 64
      have hfl_bound : afterPre / 64 + fullLines ≤ 2 ^ 58 := by
        have : afterPre + fullLines * 64 ≤ 2 ^ 64 := by omega
        omega
      rw [getMemTagAt_setMemTagBytesLoop .conc post _ postBase (by omega) a ha,
          getMemTagAt_clearLinesLoop fullLines _ (afterPre / 64) hfl_bound a ha,
          getMemTagAt_setMemTagBytesLoop .conc pre _ base (by omega) a ha]
      have hmid_iff : (afterPre / 64 ≤ a / 64 ∧ a / 64 < afterPre / 64 + fullLines) ↔
          (afterPre ≤ a ∧ a < postBase) := by
        by_cases hf : fullLines = 0
        · simp only [hf, postBase]; omega
        · have ha0 := hmod_after (by omega)
          dsimp only [postBase]
          omega
      by_cases h1 : postBase ≤ a ∧ a < postBase + post
      · have ht : base ≤ a ∧ a < base + len := by omega
        simp only [eq_true h1, eq_true ht, ↓reduceIte]
      · simp only [eq_false h1, ↓reduceIte]
        by_cases h2 : afterPre / 64 ≤ a / 64 ∧ a / 64 < afterPre / 64 + fullLines
        · have h2' := hmid_iff.mp h2
          have ht : base ≤ a ∧ a < base + len := by omega
          simp only [eq_true h2, eq_true ht, ↓reduceIte]
        · have h2' : ¬ (afterPre ≤ a ∧ a < postBase) := fun h => h2 (hmid_iff.mpr h)
          simp only [eq_false h2, ↓reduceIte]
          by_cases h3 : base ≤ a ∧ a < base + pre
          · have ht : base ≤ a ∧ a < base + len := by omega
            simp only [eq_true h3, eq_true ht, ↓reduceIte]
          · have hf : ¬ (base ≤ a ∧ a < base + len) := by omega
            simp only [eq_false h3, eq_false hf, ↓reduceIte]

theorem memRangeAllConc_sound {mt : BinTree LineTag} {a : BitVec 64} :
    ∀ {n : Nat}, memRangeAllConc mt a n = true →
      ∀ k < n, getMemTagAt mt (a + BitVec.ofNat 64 k).toNat = .conc
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    unfold memRangeAllConc at h
    cases mt with
    | empty =>
      simp only [getMemTagAt_eq, btGet_empty]
    | twig _ _ | branch _ _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      cases k with
      | zero => simpa using h.1
      | succ k' =>
        have hrec := memRangeAllConc_sound h.2 k' (Nat.lt_of_succ_lt_succ hk)
        have hadd : (a + 1#64) + BitVec.ofNat 64 k' = a + BitVec.ofNat 64 (k' + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rwa [hadd] at hrec

theorem getMemTagAt_writeMemByteTag8Loop (a : BitVec 64) (bs : ByteTag8) :
    ∀ (rem k : Nat) (mt : BinTree LineTag),
      k + rem ≤ 8 →
      a.toNat + k + rem ≤ 2 ^ 64 →
      ∀ x : BitVec 64,
        getMemTagAt (writeMemByteTag8Loop mt a bs k rem) x.toNat =
          if a.toNat + k ≤ x.toNat ∧ x.toNat < a.toNat + k + rem then
            bs.get (x.toNat - a.toNat)
          else
            getMemTagAt mt x.toNat
  | 0, k, mt, _, _, x => by
    unfold writeMemByteTag8Loop
    split <;> first | omega | rfl
  | rem + 1, k, mt, hk, hwrap, x => by
    unfold writeMemByteTag8Loop
    simp only [withForcedBinTree_eq]
    rw [getMemTagAt_writeMemByteTag8Loop a bs rem (k + 1) _ (by omega) (by omega) x]
    have hak : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hak]
    by_cases hx : x.toNat = a.toNat + k
    · have h1 : ¬ (a.toNat + (k + 1) ≤ x.toNat ∧ x.toNat < a.toNat + (k + 1) + rem) := by omega
      have h2 : a.toNat + k ≤ x.toNat ∧ x.toNat < a.toNat + k + (rem + 1) := by omega
      have hsub : x.toNat - a.toNat = k := by omega
      simp only [eq_false h1, eq_true h2, ↓reduceIte]
      rw [hsub, hx, getMemTagAt_setMemTagAt_same mt (by omega)]
    · by_cases hr : a.toNat + (k + 1) ≤ x.toNat ∧ x.toNat < a.toNat + (k + 1) + rem
      · have h2 : a.toNat + k ≤ x.toNat ∧ x.toNat < a.toNat + k + (rem + 1) := by omega
        simp only [eq_true hr, eq_true h2, ↓reduceIte]
      · have h2 : ¬ (a.toNat + k ≤ x.toNat ∧ x.toNat < a.toNat + k + (rem + 1)) := by omega
        simp only [eq_false hr, eq_false h2, ↓reduceIte,
          getMemTagAt_setMemTagAt_ne mt (by omega) x.isLt hx]

theorem getMemTagAt_writeMemByteTag8 (mt : BinTree LineTag) (a : BitVec 64) {len : Nat}
    (hlen : len ≤ 8) (hwrap : a.toNat + len ≤ 2 ^ 64) (bs : ByteTag8) (x : BitVec 64) :
    getMemTagAt (writeMemByteTag8 mt a len bs) x.toNat =
      if a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + len then
        bs.get (x.toNat - a.toNat)
      else
        getMemTagAt mt x.toNat := by
  unfold writeMemByteTag8
  cases mt with
  | empty =>
    dsimp only
    by_cases hc : bs.isAllConc = true
    · simp only [hc, ↓reduceIte]
      by_cases hr : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + len
      · simp only [eq_true hr, ↓reduceIte, getMemTagAt_eq, btGet_empty]
        unfold ByteTag8.isAllConc at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
        have hlt : x.toNat - a.toNat < 8 := by omega
        match x.toNat - a.toNat, hlt with
        | 0, _ => exact h0.symm
        | 1, _ => exact h1.symm
        | 2, _ => exact h2.symm
        | 3, _ => exact h3.symm
        | 4, _ => exact h4.symm
        | 5, _ => exact h5.symm
        | 6, _ => exact h6.symm
        | 7, _ => exact h7.symm
      · simp only [eq_false hr, ↓reduceIte]
    · have hcf : bs.isAllConc = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      simpa only [Nat.add_zero] using
        getMemTagAt_writeMemByteTag8Loop a bs len 0 .empty (by omega) (by omega) x
  | twig _ _ | branch _ _ =>
    simpa only [Nat.add_zero] using
      getMemTagAt_writeMemByteTag8Loop a bs len 0 _ (by omega) (by omega) x

theorem getMemTagAt_poisonExtraMemRanges :
    ∀ (ranges : List (BitVec 64 × Nat)) (mt : BinTree LineTag),
      (∀ p ∈ ranges, p.1.toNat + p.2 ≤ 2 ^ 64) →
      ∀ a < 2 ^ 64,
        getMemTagAt (poisonExtraMemRanges mt ranges) a =
          if ranges.any (fun p => decide (p.1.toNat ≤ a ∧ a < p.1.toNat + p.2)) then
            .unknown
          else
            getMemTagAt mt a
  | [], mt, _, a, _ => rfl
  | (base, len) :: rest, mt, hwrap, a, ha => by
    unfold poisonExtraMemRanges
    have hhd : base.toNat + len ≤ 2 ^ 64 := hwrap (base, len) (List.mem_cons_self ..)
    have htl : ∀ p ∈ rest, p.1.toNat + p.2 ≤ 2 ^ 64 := fun p hp =>
      hwrap p (List.mem_cons_of_mem _ hp)
    rw [getMemTagAt_poisonExtraMemRanges rest _ htl a ha,
        getMemTagAt_poisonMemTagRange mt hhd ha]
    by_cases h1 : base.toNat ≤ a ∧ a < base.toNat + len
    · simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, eq_true h1, true_or,
        ↓reduceIte, ite_self]
    · simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, eq_false h1, false_or,
        ↓reduceIte]

theorem withGuardedStatic_agrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    {gs : List (BitVec 64 × Nat)} (h : ps.Agrees ρ s) :
    (ps.withGuardedStatic gs).Agrees ρ s where
  gprs := h.gprs
  vregs := h.vregs
  sp := h.sp
  pc := h.pc
  pstate := h.pstate
  fpsr := h.fpsr
  mem :=
    { mmapsWf := h.mem.mmapsWf
      relBounds := h.mem.relBounds
      relDisjoint := h.mem.relDisjoint
      relDisjointStatic := h.mem.relDisjointStatic
      staticGapBounds := h.mem.staticGapBounds
      staticGapUnmapped := h.mem.staticGapUnmapped
      shadowFresh := h.mem.shadowFresh
      shadowPerm := h.mem.shadowPerm
      userVa := h.mem.userVa
      noLazyFree := h.mem.noLazyFree
      shadowNoLazyFree := h.mem.shadowNoLazyFree
      staticCells := h.mem.staticCells
      mmapCells := h.mem.mmapCells }
  tpidrEl0 := h.tpidrEl0
  brkStart := h.brkStart
  brk := h.brk
  physMemAvail := h.physMemAvail
  fs := h.fs
  exclFails := h.exclFails
  trace := h.trace
  status := h.status
  sigAltStack := h.sigAltStack
  sigInv := h.sigInv

end PartialFastState

end

end Symbolic.BugInjection.Proofs.CliExec.PartialFastState
