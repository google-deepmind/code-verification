/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import AsmCore.Process.Types
public import AsmCore.Process.Elf64
public import AsmCore.Syscalls.Fs.ReadWrite
public import AsmCore.Syscalls.Fs.Open

/-!
# Closure-Free File-System State (`ProofLib.Core.FastExec.FastFs`)

- **Layer / Role**: ISA-agnostic fast-execution foundation (`ProofLibFastExecCore`, `Role::Proof`,
  importing only `AsmCore.*` — zero ISA-specific or `Iris` dependencies).
- **Purpose & Key Exports**:
  - Association-list map operations (`assocLookup`, `fsAssocSet`, `filterNamesNe`, `anyIno`,
    `countIno`) and extensional lookup lemmas.
  - Closure-free inode-backed working-directory file-system and descriptor table (`FastFs`)
    mirroring `AsmCore.FsState` / `AsmCore.FsTree` with strict spine-forcing updates
    (`FastFs.getInode`, `FastFs.setInode`, `FastFs.lookupName`, `FastFs.setName`,
    `FastFs.allocInode`, `FastFs.linkCount`, `FastFs.getEntry`, `FastFs.setEntry`,
    `FastFs.files`, `FastFs.setFile`, `FastFs.setFileInode`, `FastFs.isOpaqueFile`,
    `FastFs.getFd`, `FastFs.setFd`, `FastFs.allocFd`, `FastFs.invalidateDirSnapshots`,
    `FastFs.readFile?`, `FastFs.fileBytes`, `FastFs.inodeBytes`, `FastFs.writePos`,
    `FastFs.fdBytes`, `FastFs.recordFileWrite`, `FastFs.recordFileTruncate0`,
    `FastFs.recordFileCreate`, `FastFs.writeLocalFile`, `FastFs.init`, `FastFs.initFiles`,
    `FastFs.toFsState`).
  - Kernel-reducible observable stream and regular-file extractors and checkers
    (`FastFs.streamBytes`, `FastFs.stdoutBytes`, `FastFs.stderrBytes`, `FastFs.checkStdout`,
    `FastFs.checkStderr`, `FastFs.checkStderrIn`, `FastFs.checkFile`, `FastFs.fileBytesAt`,
    `FastFs.matchesFastFs`, `FastFs.matchesFiles`, `FastFs.matchesFilesExcluding`).
  - Extensional agreement relation `FastFs.Agrees` against `AsmCore.FsState` and soundness theorems
    for every operation, initial loader state (`FastFs.init_agrees`), and observable output check.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.FastExec

open AsmCore AsmCore.Process

/-! ## 1. Association-List Primitives -/

/-- Look up key `k` in an association list, returning the first matching value if present. -/
@[expose] def assocLookup {α β : Type} [BEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | kv :: rest => if k == kv.1 then some kv.2 else assocLookup k rest

/-- Update key `k` to value `v` in an association list, replacing the first matching entry or
    appending `(k, v)` when absent. -/
@[expose] def fsAssocSet {α β : Type} [BEq α] (k : α) (v : β) : List (α × β) → List (α × β)
  | [] => [(k, v)]
  | kv :: rest =>
    if k == kv.1 then (k, v) :: rest
    else kv :: fsAssocSet k v rest

@[simp] theorem assocLookup_nil {α β : Type} [BEq α] (k : α) :
    assocLookup k ([] : List (α × β)) = none := rfl

theorem assocLookup_fsAssocSet {α β : Type} [BEq α] [LawfulBEq α]
    (k q : α) (v : β) (xs : List (α × β)) :
    assocLookup q (fsAssocSet k v xs) = if q == k then some v else assocLookup q xs := by
  induction xs with
  | nil =>
    simp only [fsAssocSet, assocLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [fsAssocSet]
    by_cases hkk : (k == k') = true
    · have hk_eq : k = k' := eq_of_beq hkk
      subst hk_eq
      simp only [beq_self_eq_true, ↓reduceIte, assocLookup]
      cases (q == k) <;> rfl
    · simp only [Bool.not_eq_true] at hkk
      simp only [hkk, Bool.false_eq_true, ↓reduceIte, assocLookup, ih]
      by_cases hqk' : (q == k') = true
      · have hq_eq : q = k' := eq_of_beq hqk'
        subst hq_eq
        have hqk : (q == k) = false :=
          Bool.eq_false_iff.mpr fun h => by
            have h1 : q = k := eq_of_beq h
            subst h1
            simp at hkk
        simp [hqk]
      · simp only [Bool.not_eq_true] at hqk'
        simp [hqk']

@[simp] theorem assocLookup_fsAssocSet_self {α β : Type} [BEq α] [LawfulBEq α]
    (k : α) (v : β) (xs : List (α × β)) :
    assocLookup k (fsAssocSet k v xs) = some v := by
  simp [assocLookup_fsAssocSet]

theorem assocLookup_fsAssocSet_ne {α β : Type} [BEq α] [LawfulBEq α]
    {k q : α} (hne : q ≠ k) (v : β) (xs : List (α × β)) :
    assocLookup q (fsAssocSet k v xs) = assocLookup q xs := by
  simp [assocLookup_fsAssocSet, beq_eq_false_iff_ne.mpr hne]

theorem assocLookup_eq_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    {q : α} {xs : List (α × β)} (h : q ∉ xs.map Prod.fst) :
    assocLookup q xs = none := by
  induction xs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hqk' : (q == k') = false :=
      Bool.eq_false_iff.mpr fun hb => h.1 (eq_of_beq hb)
    simp only [assocLookup, hqk', Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

theorem assocLookup_eq_find?_map {α β : Type} [BEq α] [LawfulBEq α]
    (k : α) (xs : List (α × β)) :
    assocLookup k xs = (xs.find? fun kv => kv.1 == k).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocLookup, List.find?_cons]
    by_cases h : k = k'
    · subst h
      simp
    · have h1 : (k == k') = false := beq_eq_false_iff_ne.mpr h
      have h2 : (k' == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [h1, h2, ih]

/-- Remove all bindings for canonical path `p` from `ns`. -/
@[expose] def filterNamesNe (p : FsPath) : List (FsPath × InodeId) → List (FsPath × InodeId)
  | [] => []
  | kv :: rest =>
    if kv.1 != p then kv :: filterNamesNe p rest
    else filterNamesNe p rest

theorem filterNamesNe_eq_filter (p : FsPath) (ns : List (FsPath × InodeId)) :
    filterNamesNe p ns = ns.filter (fun kv => kv.1 != p) := by
  induction ns with
  | nil => rfl
  | cons kv rest ih =>
    simp only [filterNamesNe, List.filter_cons]
    cases (kv.1 != p) <;> simp [ih]

/-- Return `true` iff any name binding in `ns` references inode `ino`. -/
@[expose] def anyIno (ino : InodeId) : List (FsPath × InodeId) → Bool
  | [] => false
  | kv :: rest => if kv.2 == ino then true else anyIno ino rest

theorem anyIno_eq_any (ino : InodeId) (ns : List (FsPath × InodeId)) :
    anyIno ino ns = ns.any (fun kv => kv.2 == ino) := by
  induction ns with
  | nil => rfl
  | cons kv rest ih =>
    simp only [anyIno, List.any_cons]
    cases (kv.2 == ino) <;> simp [ih]

/-- Count name bindings in `ns` referencing inode `ino`. -/
@[expose] def countIno (ino : InodeId) : List (FsPath × InodeId) → Nat
  | [] => 0
  | kv :: rest => (if kv.2 == ino then 1 else 0) + countIno ino rest

theorem countIno_eq_countP (ino : InodeId) (ns : List (FsPath × InodeId)) :
    countIno ino ns = ns.countP (fun kv => kv.2 == ino) := by
  induction ns with
  | nil => rfl
  | cons kv rest ih =>
    simp only [countIno, List.countP_cons, ih]
    cases (kv.2 == ino) <;> simp [Nat.add_comm]

/-- Return the first canonical path currently linked to `ino` in `ns`, or `none` if unlinked. -/
@[expose] def pathOfAux (ino : InodeId) : List (FsPath × InodeId) → Option FsPath
  | [] => none
  | kv :: rest => if kv.2 == ino then some kv.1 else pathOfAux ino rest

theorem pathOfAux_eq_find?_map (ino : InodeId) (ns : List (FsPath × InodeId)) :
    pathOfAux ino ns = (ns.find? fun kv => kv.2 == ino).map Prod.fst := by
  induction ns with
  | nil => rfl
  | cons kv rest ih =>
    simp only [pathOfAux, List.find?_cons]
    cases (kv.2 == ino) <;> simp [ih]

/-! ## 2. Closure-Free File-System State (`FastFs`) -/

/-- Closure-free inode-backed working-directory file-system and file-descriptor state
    corresponding to `AsmCore.FsState`, backed by association lists for kernel-reducible
    evaluation. -/
structure FastFs where
  names    : List (FsPath × InodeId) := [([], rootInodeId)]
  inodes   : List (InodeId × Option FsInode) := []
  nextIno  : InodeId := 2
  stdin    : List (BitVec 8) := []
  fds      : List (BitVec 64 × Option FdEntry) := []
  stdinPos : Nat := 0
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq, BEq for FastFs
end

namespace FastFs

/-- Force the cons-spine of a list to constructor WHNF before passing it to `k`, preventing
    lazy update thunks from accumulating across multi-step kernel reduction. -/
@[expose] def forceListSpine {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => forceListSpine xs fun xs' => k (x :: xs')

@[simp] theorem forceListSpine_eq {α β : Type} (xs : List α) (k : List α → β) :
    forceListSpine xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => exact ih (fun xs' => k (x :: xs'))

/-- Force all list spines of `ff` before invoking continuation `k`. -/
@[expose, inline] def withForced {α : Type} (ff : FastFs) (k : FastFs → α) : α :=
  forceListSpine ff.names fun ns' =>
  forceListSpine ff.inodes fun is' =>
  forceListSpine ff.stdin fun si' =>
  forceListSpine ff.fds fun fds' =>
    k ⟨ns', is', ff.nextIno, si', fds', ff.stdinPos⟩

@[simp] theorem withForced_eq {α : Type} (ff : FastFs) (k : FastFs → α) :
    ff.withForced k = k ff := by
  rcases ff with ⟨ns, is, ni, si, fds, sp⟩
  simp [withForced]

/-- Empty `FastFs` with root directory `[] ↦ rootInodeId` (`0o755`), `nextIno = 2`, and no open
    descriptors, matching `({} : FsState)`. -/
@[expose] def empty : FastFs := ⟨[([], rootInodeId)], [], 2, [], [], 0⟩

/-- Default root directory inode (`mode = 0o755`, `content = .dir`). -/
@[expose] def defaultRootInode : FsInode := { mode := 0o755#16, content := .dir }

/-- Resolve an association-list inode lookup, falling back to `defaultRootInode` at `rootInodeId`. -/
@[expose] def getInodeFromOpt (ino : InodeId) : Option (Option FsInode) → Option FsInode
  | some oi => oi
  | none => if ino == rootInodeId then some defaultRootInode else none

/-- Look up inode `ino` in `ff.inodes`, defaulting `rootInodeId` to `defaultRootInode`. -/
@[expose] def getInode (ff : FastFs) (ino : InodeId) : Option FsInode :=
  getInodeFromOpt ino (assocLookup ino ff.inodes)

/-- Store or clear inode `ino` in `ff.inodes`, forcing the updated list spine. -/
@[expose] def setInode (ff : FastFs) (ino : InodeId) (oi : Option FsInode) : FastFs :=
  forceListSpine (fsAssocSet ino oi ff.inodes) fun is' =>
    ⟨ff.names, is', ff.nextIno, ff.stdin, ff.fds, ff.stdinPos⟩

/-- Look up the `InodeId` currently bound to canonical path `p` in `ff.names`. -/
@[expose] def lookupName (ff : FastFs) (p : FsPath) : Option InodeId :=
  assocLookup p ff.names

/-- Return the first canonical path currently linked to `ino` in `ff.names`, mirroring
    `FsTree.pathOf`. -/
@[expose] def pathOf (ff : FastFs) (ino : InodeId) : Option FsPath :=
  pathOfAux ino ff.names

/-- Prepend `(p, i)` onto `filtered` when `ino = some i`, or keep `filtered` when `none`. -/
@[expose] def consNameOpt (p : FsPath) (filtered : List (FsPath × InodeId)) :
    Option InodeId → List (FsPath × InodeId)
  | some i => (p, i) :: filtered
  | none   => filtered

/-- Bind or unbind canonical path `p` in `ff.names`, mirroring `FsTree.setName`. -/
@[expose] def setName (ff : FastFs) (p : FsPath) (ino : Option InodeId) : FastFs :=
  forceListSpine (consNameOpt p (filterNamesNe p ff.names) ino) fun ns' =>
    ⟨ns', ff.inodes, ff.nextIno, ff.stdin, ff.fds, ff.stdinPos⟩

/-- Allocate a fresh inode at `ff.nextIno`, incrementing `nextIno` by `1`. -/
@[expose] def allocInode (ff : FastFs) (inode : FsInode) : FastFs × InodeId :=
  let ino := ff.nextIno
  forceListSpine (fsAssocSet ino (some inode) ff.inodes) fun is' =>
    (⟨ff.names, is', ino + 1, ff.stdin, ff.fds, ff.stdinPos⟩, ino)

/-- Extract `FsInode.content` from an optional `FsInode`. -/
@[expose] def optInodeContent? : Option FsInode → Option FsEntry
  | none => none
  | some inode => some inode.content

/-- Look up the `FsEntry` payload of an optional `InodeId` in `ff`. -/
@[expose] def lookupInodeContent? (ff : FastFs) : Option InodeId → Option FsEntry
  | none => none
  | some ino => optInodeContent? (ff.getInode ino)

/-- Look up the `FsEntry` payload at canonical path `p` via `ff.names` and `ff.inodes`. -/
@[expose] def entriesAt (ff : FastFs) (p : FsPath) : Option FsEntry :=
  ff.lookupInodeContent? (ff.lookupName p)

/-- Look up canonical relative path `p` in `ff`, treating root (`[]`) as always `.dir`. -/
@[expose] def getEntry (ff : FastFs) (p : FsPath) : Option FsEntry :=
  if p.isEmpty then some .dir else ff.entriesAt p

/-- Allocate a fresh inode for `e` and bind canonical path `p` to it. -/
@[expose] def setEntryAlloc (ff : FastFs) (p : FsPath) (e : FsEntry) : FastFs :=
  let r := ff.allocInode (FsInode.ofFsEntry e)
  r.1.setName p (some r.2)

/-- Helper for `setEntry` given an existing binding `p ↦ ino` and its looked-up `Option FsInode`. -/
@[expose] def setEntryWithInode (ff : FastFs) (p : FsPath) (e : FsEntry) (ino : InodeId) :
    Option FsInode → FastFs
  | none => ff.setEntryAlloc p e
  | some existing =>
    if existing.content == .dir && e == .dir then ff
    else if existing.content.kind == e.kind then
      ff.setInode ino (some { existing with content := e })
    else
      ff.setEntryAlloc p e

/-- Helper for `setEntry` given `ff.lookupName p`. -/
@[expose] def setEntryLookup (ff : FastFs) (p : FsPath) (e : FsEntry) : Option InodeId → FastFs
  | none => ff.setEntryAlloc p e
  | some ino => ff.setEntryWithInode p e ino (ff.getInode ino)

/-- Update canonical relative path `p` in `ff`, mirroring `FsTree.setEntry`. -/
@[expose] def setEntry (ff : FastFs) (p : FsPath) : Option FsEntry → FastFs
  | none => ff.setName p none
  | some e => ff.setEntryLookup p e (ff.lookupName p)

/-- Look up `path` in `ff` under its canonical `normalizePath` key. -/
@[expose] def files (ff : FastFs) (path : String) : Option FsEntry :=
  ff.getEntry (normalizePath path)

/-- Update `path` in `ff` under its canonical `normalizePath` key. -/
@[expose] def setFile (ff : FastFs) (path : String) (e : Option FsEntry) : FastFs :=
  ff.setEntry (normalizePath path) e

/-- Helper updating regular-file contents of `ino` given `ff.getInode ino`. -/
@[expose] def setFileInodeOpt (ff : FastFs) (ino : InodeId) (newBytes : List (BitVec 8)) :
    Option FsInode → FastFs
  | some inode => ff.setInode ino (some { inode with content := .file newBytes })
  | none       => ff.setInode ino (some (FsInode.ofFsEntry (.file newBytes)))

/-- Update regular-file payload of inode `ino` to `newBytes`, preserving its `mode` if present or
    installing `FsInode.ofFsEntry (.file newBytes)` if absent. -/
@[expose] def setFileInode (ff : FastFs) (ino : InodeId) (newBytes : List (BitVec 8)) : FastFs :=
  ff.setFileInodeOpt ino newBytes (ff.getInode ino)

/-- True when `e` is `.opaqueFile _`. -/
@[expose] def isOpaqueEntry : FsEntry → Bool
  | .opaqueFile _ => true
  | _ => false

/-- True when an optional `FsInode` holds an `.opaqueFile _`. -/
@[expose] def isOpaqueFileOpt : Option FsInode → Bool
  | some inode => isOpaqueEntry inode.content
  | none => false

/-- True when inode `ino` in `ff` is an `.opaqueFile _`. -/
@[expose] def isOpaqueFile (ff : FastFs) (ino : InodeId) : Bool :=
  isOpaqueFileOpt (ff.getInode ino)

/-- Compute `st_nlink` for an `FsInode` payload against `ns`. -/
@[expose] def linkCountForEntry (ns : List (FsPath × InodeId)) (ino : InodeId) : FsEntry → Nat
  | .dir => if anyIno ino ns then 2 else 0
  | _ => countIno ino ns

/-- Compute `st_nlink` for an optional `FsInode` against `ns`. -/
@[expose] def linkCountForOpt (ns : List (FsPath × InodeId)) (ino : InodeId) : Option FsInode → Nat
  | none => 0
  | some inode => linkCountForEntry ns ino inode.content

/-- Link count (`st_nlink`) of inode `ino` in `ff`, mirroring `FsTree.linkCount`. -/
@[expose] def linkCount (ff : FastFs) (ino : InodeId) : Nat :=
  linkCountForOpt ff.names ino (ff.getInode ino)

/-- Look up open file descriptor `fd` in `ff.fds`. -/
@[expose] def getFd (ff : FastFs) (fd : BitVec 64) : Option FdEntry :=
  (assocLookup fd ff.fds).join

/-- Update open file descriptor `fd` in `ff.fds`, forcing the updated list spine. -/
@[expose] def setFd (ff : FastFs) (fd : BitVec 64) (e : Option FdEntry) : FastFs :=
  forceListSpine (fsAssocSet fd e ff.fds) fun fds' =>
    ⟨ff.names, ff.inodes, ff.nextIno, ff.stdin, fds', ff.stdinPos⟩

/-- Invalidate a single optional `FdEntry` if it is a `.localDir` for `dirIno` with a snapshot. -/
@[expose] def invalidateFdOpt (dirIno : InodeId) : Option FdEntry → Option FdEntry
  | none => none
  | some desc =>
    if desc.kind == .localDir && desc.ino == dirIno && desc.dirSnapshot.isSome then
      some { desc with dirSnapshot := some .invalidated }
    else
      some desc

/-- Map `invalidateFdOpt dirIno` over an fd association list. -/
@[expose] def invalidateFdList (dirIno : InodeId) :
    List (BitVec 64 × Option FdEntry) → List (BitVec 64 × Option FdEntry)
  | [] => []
  | (k, oe) :: rest => (k, invalidateFdOpt dirIno oe) :: invalidateFdList dirIno rest

/-- Mark any active cached `dirSnapshot` on open `.localDir` descriptors referring to `dirIno`
    as `.invalidated`, mirroring `FsState.invalidateDirSnapshots`. -/
@[expose] def invalidateDirSnapshots (ff : FastFs) (dirIno : InodeId) : FastFs :=
  forceListSpine (invalidateFdList dirIno ff.fds) fun fds' =>
    ⟨ff.names, ff.inodes, ff.nextIno, ff.stdin, fds', ff.stdinPos⟩

/-- Replace the out-of-band `stdin` byte stream of `ff`. -/
@[expose] def setStdin (ff : FastFs) (stdin : List (BitVec 8)) : FastFs :=
  ⟨ff.names, ff.inodes, ff.nextIno, stdin, ff.fds, ff.stdinPos⟩

/-- Update the shared `stdin` byte read cursor of `ff`. -/
@[expose] def setStdinPos (ff : FastFs) (pos : Nat) : FastFs :=
  ⟨ff.names, ff.inodes, ff.nextIno, ff.stdin, ff.fds, pos⟩

/-- Linear scan for the lowest unused descriptor in `[i, i + rem)`. -/
@[expose] def allocFdLoop (ff : FastFs) : Nat → Nat → Option (BitVec 64)
  | _, 0 => none
  | i, rem + 1 =>
    if ff.getFd (BitVec.ofNat 64 i) == none then some (BitVec.ofNat 64 i)
    else ff.allocFdLoop (i + 1) rem

/-- Allocate the lowest unused file descriptor in `[3, FsState.maxOpenFds)`. -/
@[expose] def allocFd (ff : FastFs) : Option (BitVec 64) :=
  ff.allocFdLoop 3 (FsState.maxOpenFds - 3)

/-- Extract the byte payload of a regular-file `FsEntry` (`none` for non-regular entries). -/
@[expose] def fsEntryBytes? : FsEntry → Option (List (BitVec 8))
  | .file bs => some bs
  | .dir | .opaqueFile _ | .symlink _ | .opaqueSymlink _ => none

/-- Extract the byte payload of an optional `FsEntry` (`none` when absent or non-regular). -/
@[expose] def optEntryBytes? : Option FsEntry → Option (List (BitVec 8))
  | none => none
  | some e => fsEntryBytes? e

/-- Look up the byte contents of regular file `path` in `ff` (`none` if absent or non-regular). -/
@[expose] def readFile? (ff : FastFs) (path : String) : Option (List (BitVec 8)) :=
  optEntryBytes? (ff.files path)

/-- Current byte contents of regular file `path` in `ff` (`[]` if absent or non-regular). -/
@[expose] def fileBytes (ff : FastFs) (path : String) : List (BitVec 8) :=
  (ff.readFile? path).getD []

/-- Extract regular-file bytes from an optional `FsInode` (`[]` when absent or non-regular). -/
@[expose] def optInodeBytes : Option FsInode → List (BitVec 8)
  | some inode => (fsEntryBytes? inode.content).getD []
  | none => []

/-- Current regular-file byte contents of inode `ino` in `ff` (`[]` if absent or non-regular). -/
@[expose] def inodeBytes (ff : FastFs) (ino : InodeId) : List (BitVec 8) :=
  optInodeBytes (ff.getInode ino)

/-- Helper dispatching `fdBytes` on `FdKind`. -/
@[expose] def fdBytesForKind (ff : FastFs) (ino : InodeId) : FdKind → List (BitVec 8)
  | .stdio => ff.stdin
  | .localFile | .memfd => ff.inodeBytes ino
  | .localDir | .oPath | .socket _ | .devUrandom | .eventfd _ | .epoll _
  | .pipeEnd _ _ | .custom _ => []

/-- Byte sequence backing an open `.localFile`, `.memfd`, or `.stdio` descriptor in `ff`. -/
@[expose] def fdBytes (ff : FastFs) (desc : FdEntry) : List (BitVec 8) :=
  ff.fdBytesForKind desc.ino desc.kind

/-- Effective starting byte offset for `write` on `desc` in `ff`. -/
@[expose] def writePos (ff : FastFs) (desc : FdEntry) : Nat :=
  if desc.append then (ff.fdBytes desc).length else desc.offset

/-- Reported byte size (`st_size`) of an optional `FsInode` (`0` when absent). -/
@[expose] def optInodeSize : Option FsInode → Nat
  | some inode => inode.content.size
  | none => 0

/-- Reported byte size (`st_size`) of inode `ino` in `ff` (`0` when absent). -/
@[expose] def inodeSize (ff : FastFs) (ino : InodeId) : Nat :=
  optInodeSize (ff.getInode ino)

/-- Effective starting byte offset for `AsmCore.execWriteCommon` on `desc` in `ff`
    (`ff.inodeSize desc.ino` when `O_APPEND` is set, otherwise `desc.offset`). -/
@[expose] def writePosSize (ff : FastFs) (desc : FdEntry) : Nat :=
  if desc.append then ff.inodeSize desc.ino else desc.offset

/-- Helper updating regular-file inode `ino` given `ff.getInode ino` for `recordFileWrite`. -/
@[expose] def recordFileWriteOpt (ff : FastFs) (ino : InodeId) (off : Nat) (data : List (BitVec 8)) :
    Option FsInode → FastFs
  | some inode =>
    let oldBytes := (fsEntryBytes? inode.content).getD []
    ff.setInode ino (some { inode with content := .file (writeFileBytes oldBytes off data) })
  | none => ff

/-- Update regular-file payload of inode `ino` via a byte write at `off`. -/
@[expose] def recordFileWrite (ff : FastFs) (ino : InodeId) (off : Nat) (data : List (BitVec 8)) :
    FastFs :=
  if data.isEmpty then ff
  else ff.recordFileWriteOpt ino off data (ff.getInode ino)

/-- Helper truncating regular-file inode `ino` to length `0` given `ff.getInode ino`. -/
@[expose] def recordFileTruncate0Opt (ff : FastFs) (ino : InodeId) : Option FsInode → FastFs
  | some inode => ff.setInode ino (some { inode with content := .file [] })
  | none => ff

/-- Truncate regular-file inode `ino` to length `0`, mirroring `openatPure` `O_TRUNC`. -/
@[expose] def recordFileTruncate0 (ff : FastFs) (ino : InodeId) : FastFs :=
  ff.recordFileTruncate0Opt ino (ff.getInode ino)

/-- Create a new empty regular file at absent path `p` with mode `mode`, mirroring `openatPure` `O_CREAT`. -/
@[expose] def recordFileCreate (ff : FastFs) (p : FsPath) (mode : BitVec 16 := 0o644#16) : FastFs :=
  let r := ff.allocInode { mode := mode, content := .file [] }
  r.1.setName p (some r.2)

/-- Helper updating optional inode `ino` on a `.localFile` write at `pos`. -/
@[expose] def writeLocalFileOpt (ff : FastFs) (ino : InodeId)
    (pos : Nat) (data : List (BitVec 8)) : Option FsInode → FastFs
  | some inode =>
    let newContent := match inode.content with
      | .opaqueFile sz => .opaqueFile (max sz (pos + data.length))
      | .file bs => .file (writeFileBytes bs pos data)
      | _ => .file (writeFileBytes [] pos data)
    ff.setInode ino (some { inode with content := newContent })
  | none => ff.setInode ino (some (FsInode.ofFsEntry (.file (writeFileBytes [] pos data))))

/-- Update inode `ino` for a `.localFile` write at `pos` with bytes `data`, mirroring
    the VFS update of `AsmCore.execWriteCommon`. -/
@[expose] def writeLocalFile (ff : FastFs) (ino : InodeId) (pos : Nat) (data : List (BitVec 8)) :
    FastFs :=
  ff.writeLocalFileOpt ino pos data (ff.getInode ino)

/-- Strictly greater upper bound (`≥ 3`) on `fd.toNat` across every key present in `fds`, used as
    `KernelFsState.nextOfd` by `FastFs.toFsState`. -/
@[expose] def maxFdOfd (fds : List (BitVec 64 × Option FdEntry)) : OfdId :=
  fds.foldl (fun acc kv => max acc (kv.1.toNat + 1)) 3

/-- Convert `ff : FastFs` back to its corresponding `AsmCore.FsState`. -/
@[expose] def toFsState (ff : FastFs) : FsState where
  proc :=
    { umask       := 0o022#16
      cwd         := rootInodeId
      stdioClosed := 0#3
      fds         := fun fd =>
        (ff.getFd fd).map fun d => { ofd := fd.toNat, cloexec := d.cloexec } }
  kernel :=
    { tree     := { names := ff.names, inodes := fun i => ff.getInode i, nextIno := ff.nextIno }
      ofds     := fun id => (ff.getFd (BitVec.ofNat 64 id)).map FdEntry.toOfd
      nextOfd  := maxFdOfd ff.fds
      stdin    := ff.stdin
      stdinPos := ff.stdinPos }

/-- Construct the closure-free initial `FastFs` matching `AsmCore.Process.initFsState inputs`. -/
@[expose] def init (inputs : ProcessInputs) : FastFs :=
  let withDirs := inputs.dirs.foldl
    (fun ff d => (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ff) FastFs.empty
  let withFiles := inputs.files.foldl
    (fun ff pbs =>
      let norm := normalizePath pbs.1
      if norm.isEmpty then ff
      else
        let withAnc := ((FsPath.nonEmptyPrefixes norm).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) ff
        withAnc.setEntry norm (some (.file pbs.2))) withDirs
  let ff1 := withFiles.setFd 0#64
    (some { accMode := .rdonly, append := false, offset := 0, kind := .stdio })
  let ff2 := ff1.setFd 1#64
    (some { accMode := .wronly, append := false, offset := 0, kind := .stdio })
  let ff3 := ff2.setFd 2#64
    (some { accMode := .wronly, append := false, offset := 0, kind := .stdio })
  ff3.setStdin inputs.stdin

/-- Construct the initial `FastFs` populated with regular files `files` (and empty `dirs`/`stdin`). -/
@[expose] def initFiles (files : List (String × List (BitVec 8))) : FastFs :=
  FastFs.init { files := files }

/-! ## 3. Observable Stream & Regular-File Checkers -/

/-- Extract the byte carried by a `TraceEvent` if it targets `stream`. -/
@[expose] def traceEventByte? (stream : OutputStream) : TraceEvent → Option (BitVec 8)
  | .writeByte s b => if s == stream then some b else none
  | .fileChanged _ => none
  | .readStdinByte _ => none

/-- Prepend an optional element onto a list. -/
@[expose] def consOpt {α : Type} (xs : List α) : Option α → List α
  | none => xs
  | some x => x :: xs

/-- Tail-recursive accumulator loop for `streamBytes`. -/
@[expose] def streamBytesAux (stream : OutputStream) (acc : List (BitVec 8)) :
    List TraceEvent → List (BitVec 8)
  | [] => acc.reverse
  | ev :: rest =>
    streamBytesAux stream (consOpt acc (traceEventByte? stream ev)) rest

/-- Closure-free extractor of all bytes written to `stream` in `tr`, in order. -/
@[expose] def streamBytes (stream : OutputStream) (tr : List TraceEvent) : List (BitVec 8) :=
  streamBytesAux stream [] tr

/-- Closure-free extractor of all bytes written to `stdout` (`fd = 1`) in `tr`, in order. -/
@[expose] def stdoutBytes (tr : List TraceEvent) : List (BitVec 8) :=
  streamBytes .stdout tr

/-- Closure-free extractor of all bytes written to `stderr` (`fd = 2`) in `tr`, in order. -/
@[expose] def stderrBytes (tr : List TraceEvent) : List (BitVec 8) :=
  streamBytes .stderr tr

/-- Decidable check that `tr` wrote exactly `expected` bytes to `stdout`. -/
@[expose] def checkStdout (tr : List TraceEvent) (expected : List (BitVec 8)) : Bool :=
  stdoutBytes tr == expected

/-- Decidable check that `tr` wrote exactly `expected` bytes to `stderr`. -/
@[expose] def checkStderr (tr : List TraceEvent) (expected : List (BitVec 8)) : Bool :=
  stderrBytes tr == expected

/-- Decidable check that the `stderr` byte sequence of `tr` belongs to `allowed`. -/
@[expose] def checkStderrIn (tr : List TraceEvent) (allowed : List (List (BitVec 8))) : Bool :=
  allowed.contains (stderrBytes tr)

/-- Regular-file byte contents at canonical path `q` (`none` if absent or a directory). -/
@[expose] def fileBytesAt (ff : FastFs) (q : FsPath) : Option (List (BitVec 8)) :=
  optEntryBytes? (ff.getEntry q)

/-- Regular-file byte contents at canonical path `q`, returning `none` for paths in
    `excludedPaths`. -/
@[expose] def fileBytesAtExcluding (ff : FastFs) (excludedPaths : List FsPath) (q : FsPath) :
    Option (List (BitVec 8)) :=
  if excludedPaths.contains q then none else ff.fileBytesAt q

/-- Decidable check that regular file `path` in `ff` equals `expected`. -/
@[expose] def checkFile (ff : FastFs) (path : String) (expected : Option (List (BitVec 8))) : Bool :=
  ff.readFile? path == expected

/-- Decidable check that `ff1` and `ff2` have identical regular-file contents across all paths. -/
@[expose] def matchesFastFs (ff1 ff2 : FastFs) : Bool :=
  let keys := ff1.names.map Prod.fst ++ ff2.names.map Prod.fst
  keys.all fun q => ff1.fileBytesAt q == ff2.fileBytesAt q

/-- Decidable check that `ff` has the same regular-file contents across all paths as
    `FastFs.initFiles expected`. -/
@[expose] def matchesFiles (ff : FastFs) (expected : List (String × List (BitVec 8))) : Bool :=
  ff.matchesFastFs (FastFs.initFiles expected)

/-- Decidable check that `ff` and `FastFs.initFiles expected` agree on all regular files outside
    `excluded` (normalized via `normalizePath`). -/
@[expose] def matchesFilesExcluding (ff : FastFs) (excluded : List String)
    (expected : List (String × List (BitVec 8))) : Bool :=
  let excludedPaths := excluded.map normalizePath
  let ffExp := FastFs.initFiles expected
  let keys := ff.names.map Prod.fst ++ ffExp.names.map Prod.fst
  keys.all fun q =>
    ff.fileBytesAtExcluding excludedPaths q == ffExp.fileBytesAtExcluding excludedPaths q

/-! ## 4. Extensional Agreement (`Agrees`) & Soundness Theorems -/

/-- Well-formedness of Layer 1 (`fs.proc.fds`) and Layer 2 (`fs.kernel.ofds`) required for
    single-process `FastFs` to mirror `FsState`:
    - no dangling `OfdId`s (`fs.proc.fds fd = some slot → (fs.kernel.ofds slot.ofd).isSome`);
    - every open `OfdId` lies strictly below `fs.kernel.nextOfd`, with `3 ≤ fs.kernel.nextOfd`;
    - reserved stdio `OfdId`s `1` and `2` only appear on descriptors `1#64` and `2#64`;
    - distinct open descriptors point to distinct kernel `OfdId`s (no `dup` aliasing). -/
@[expose] def FsUnaliased (fs : FsState) : Prop :=
  (∀ fd slot, fs.proc.fds fd = some slot →
    (fs.kernel.ofds slot.ofd).isSome ∧
    slot.ofd < fs.kernel.nextOfd ∧
    (slot.ofd = 1 → fd = 1#64) ∧
    (slot.ofd = 2 → fd = 2#64)) ∧
  (∀ fd₁ fd₂ s₁ s₂, fs.proc.fds fd₁ = some s₁ → fs.proc.fds fd₂ = some s₂ →
    s₁.ofd = s₂.ofd → fd₁ = fd₂) ∧
  3 ≤ fs.kernel.nextOfd

/-- Extensional agreement between `ff : FastFs` and `fs : AsmCore.FsState`. -/
@[expose] def Agrees (ff : FastFs) (fs : FsState) : Prop :=
  ff.names = fs.tree.names ∧
  (∀ i : InodeId, ff.getInode i = fs.tree.inodes i) ∧
  ff.nextIno = fs.tree.nextIno ∧
  fs.umask = 0o022#16 ∧
  fs.cwd = rootInodeId ∧
  ff.stdin = fs.stdin ∧
  (∀ fd : BitVec 64, (assocLookup fd ff.fds).join = fs.fds fd) ∧
  ff.stdinPos = fs.stdinPos ∧
  fs.stdioClosed = 0#3 ∧
  fs.stdinQueue = [] ∧
  FsUnaliased fs

theorem names_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    ff.names = fs.tree.names :=
  h.1

theorem getInode_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (i : InodeId) :
    ff.getInode i = fs.tree.inodes i :=
  h.2.1 i

theorem nextIno_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    ff.nextIno = fs.tree.nextIno :=
  h.2.2.1

theorem umask_eq {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    fs.umask = 0o022#16 :=
  h.2.2.2.1

theorem cwd_eq {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    fs.cwd = rootInodeId :=
  h.2.2.2.2.1

theorem stdin_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    ff.stdin = fs.stdin :=
  h.2.2.2.2.2.1

theorem unaliased {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    FsUnaliased fs :=
  h.2.2.2.2.2.2.2.2.2.2

private theorem ofSlotOfd_toOfd (id : OfdId) (d : FdEntry) :
    FdEntry.ofSlotOfd { ofd := id, cloexec := d.cloexec } d.toOfd = d := by
  cases d
  rfl

private theorem le_foldl_max (xs : List (BitVec 64 × Option FdEntry)) (acc : Nat) :
    acc ≤ xs.foldl (fun a kv => max a (kv.1.toNat + 1)) acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons kv rest ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem lt_foldl_max_of_assocLookup {fd : BitVec 64} {oe : Option FdEntry}
    (xs : List (BitVec 64 × Option FdEntry)) (acc : Nat)
    (h : assocLookup fd xs = some oe) :
    fd.toNat < xs.foldl (fun a kv => max a (kv.1.toNat + 1)) acc := by
  induction xs generalizing acc with
  | nil => cases h
  | cons kv rest ih =>
    simp only [assocLookup] at h
    by_cases hfk : (fd == kv.1) = true
    · have heq : fd = kv.1 := eq_of_beq hfk
      simp only [List.foldl_cons]
      rw [← heq]
      have h1 : fd.toNat + 1 ≤ max acc (fd.toNat + 1) := Nat.le_max_right _ _
      have h2 := le_foldl_max rest (max acc (fd.toNat + 1))
      exact Nat.lt_of_succ_le (Nat.le_trans h1 h2)
    · simp only [hfk, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (max acc (kv.1.toNat + 1)) h

theorem agrees_toFsState (ff : FastFs) : ff.Agrees ff.toFsState := by
  refine ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun fd => ?_, rfl, rfl, rfl, ?_⟩
  · unfold FsState.fds toFsState
    change ff.getFd fd = _
    cases hfd : ff.getFd fd with
    | none => simp [hfd]
    | some d =>
      simp [BitVec.ofNat_toNat, hfd, ofSlotOfd_toOfd]
  · refine ⟨fun fd slot hslot => ?_, fun fd₁ fd₂ s₁ s₂ h₁ h₂ hofd => ?_, le_foldl_max ff.fds 3⟩
    · unfold toFsState at hslot
      dsimp only at hslot
      cases hfd : ff.getFd fd with
      | none => simp [hfd] at hslot
      | some d =>
        simp only [hfd, Option.map_some, Option.some.injEq] at hslot
        subst hslot
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold toFsState
          simp [BitVec.ofNat_toNat, hfd]
        · unfold getFd at hfd
          cases hal : assocLookup fd ff.fds with
          | none => simp [hal] at hfd
          | some oe => exact lt_foldl_max_of_assocLookup ff.fds 3 hal
        · intro h1
          exact BitVec.eq_of_toNat_eq h1
        · intro h2
          exact BitVec.eq_of_toNat_eq h2
    · unfold toFsState at h₁ h₂
      dsimp only at h₁ h₂
      cases hf₁ : ff.getFd fd₁ with
      | none => simp [hf₁] at h₁
      | some d₁ =>
        cases hf₂ : ff.getFd fd₂ with
        | none => simp [hf₂] at h₂
        | some d₂ =>
          simp only [hf₁, Option.map_some, Option.some.injEq] at h₁
          simp only [hf₂, Option.map_some, Option.some.injEq] at h₂
          subst h₁; subst h₂
          exact BitVec.eq_of_toNat_eq hofd

theorem empty_agrees : FastFs.empty.Agrees ({} : FsState) := by
  refine ⟨rfl, fun i => ?_, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, ?_⟩
  · simp [FastFs.empty, getInode, getInodeFromOpt, defaultRootInode, FsState.tree]
  · refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), Nat.le_refl 3⟩

theorem lookupName_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (p : FsPath) :
    ff.lookupName p = fs.tree.lookupName p := by
  unfold lookupName FsTree.lookupName
  rw [h.1, assocLookup_eq_find?_map]

theorem pathOf_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (ino : InodeId) :
    ff.pathOf ino = fs.tree.pathOf ino := by
  unfold pathOf FsTree.pathOf
  rw [h.1, pathOfAux_eq_find?_map]

theorem setInode_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (ino : InodeId) (oi : Option FsInode) :
    (ff.setInode ino oi).Agrees (fs.setTree (fs.tree.setInode ino oi)) := by
  rcases ff with ⟨ns, is, ni, si, fds, sp⟩
  simp only [setInode, forceListSpine_eq]
  refine ⟨h.1, fun q => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2⟩
  simp only [getInode, FsState.setTree, FsState.tree, FsTree.setInode, assocLookup_fsAssocSet]
  cases hqi : (q == ino)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h.2.1 q
  · simp only [↓reduceIte, getInodeFromOpt]

theorem setName_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (p : FsPath) (ino : Option InodeId) :
    (ff.setName p ino).Agrees (fs.setTree (fs.tree.setName p ino)) := by
  rcases ff with ⟨ns, is, ni, si, fds, sp⟩
  have hns : ns = fs.kernel.tree.names := h.1
  cases ino with
  | none =>
    simp only [setName, consNameOpt, forceListSpine_eq, FsTree.setName]
    refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2⟩
    dsimp only [FsState.setTree, FsState.tree]
    rw [filterNamesNe_eq_filter, hns]
  | some i =>
    simp only [setName, consNameOpt, forceListSpine_eq, FsTree.setName]
    refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2⟩
    dsimp only [FsState.setTree, FsState.tree]
    rw [filterNamesNe_eq_filter, hns]

theorem allocInode_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (inode : FsInode) :
    (ff.allocInode inode).1.Agrees (fs.setTree (fs.tree.allocInode inode).1) ∧
      (ff.allocInode inode).2 = (fs.tree.allocInode inode).2 := by
  rcases ff with ⟨ns, is, ni, si, fds, sp⟩
  have hni : ni = fs.tree.nextIno := h.2.2.1
  subst hni
  simp only [allocInode, forceListSpine_eq, FsTree.allocInode]
  refine ⟨⟨h.1, fun q => ?_, rfl,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩, trivial⟩
  simp only [getInode, FsState.setTree, FsState.tree, assocLookup_fsAssocSet]
  by_cases hqi : (q == fs.kernel.tree.nextIno) = true
  · simp [hqi, getInodeFromOpt]
  · simp only [hqi, Bool.false_eq_true, ↓reduceIte]
    exact h.2.1 q

theorem entriesAt_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (p : FsPath) :
    ff.entriesAt p = fs.entries p := by
  unfold entriesAt FsState.entries FsTree.entries
  have hlu : ff.lookupName p = fs.kernel.tree.lookupName p := lookupName_agrees h p
  rw [hlu]
  cases fs.kernel.tree.lookupName p with
  | none => rfl
  | some ino =>
    dsimp only [lookupInodeContent?, Option.bind_some]
    have hin : ff.getInode ino = fs.kernel.tree.inodes ino := getInode_agrees h ino
    rw [hin]
    cases fs.kernel.tree.inodes ino <;> rfl

theorem getEntry_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (p : FsPath) :
    ff.getEntry p = fs.getEntry p := by
  simp only [getEntry, FsState.getEntry, FsTree.getEntry]
  cases hp : p.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact entriesAt_agrees h p
  · simp only [↓reduceIte]

theorem files_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (path : String) :
    ff.files path = fs.files path :=
  getEntry_agrees h (normalizePath path)

private theorem setEntryAlloc_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (p : FsPath) (e : FsEntry) :
    (ff.setEntryAlloc p e).Agrees
      (fs.setTree
        ((fs.tree.allocInode (FsInode.ofFsEntry e)).1.setName p
          (some (fs.tree.allocInode (FsInode.ofFsEntry e)).2))) := by
  unfold setEntryAlloc
  dsimp only []
  have ⟨ha1, ha2⟩ := allocInode_agrees h (FsInode.ofFsEntry e)
  rw [ha2]
  exact setName_agrees ha1 p (some (fs.tree.allocInode (FsInode.ofFsEntry e)).2)

theorem setEntry_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (p : FsPath) (e : Option FsEntry) :
    (ff.setEntry p e).Agrees (fs.setEntry p e) := by
  cases e with
  | none => exact setName_agrees h p none
  | some entry =>
    change (ff.setEntry p (some entry)).Agrees (fs.setTree (fs.tree.setEntry p (some entry)))
    simp only [setEntry, setEntryLookup, FsTree.setEntry]
    rw [lookupName_agrees h p]
    cases hlu : fs.tree.lookupName p with
    | none => exact setEntryAlloc_agrees h p entry
    | some ino =>
      dsimp only []
      rw [getInode_agrees h ino]
      cases hin : fs.tree.inodes ino with
      | none => exact setEntryAlloc_agrees h p entry
      | some existing =>
        dsimp only [setEntryWithInode]
        split
        · exact h
        · split
          · exact setInode_agrees h ino (some { existing with content := entry })
          · exact setEntryAlloc_agrees h p entry

theorem setFile_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (path : String) (e : Option FsEntry) :
    (ff.setFile path e).Agrees (fs.setFile path e) :=
  setEntry_agrees h (normalizePath path) e

theorem setFileInode_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (ino : InodeId) (newBytes : List (BitVec 8)) :
    (ff.setFileInode ino newBytes).Agrees
      (match fs.tree.inodes ino with
       | some inode =>
         fs.setTree (fs.tree.setInode ino (some { inode with content := .file newBytes }))
       | none =>
         fs.setTree (fs.tree.setInode ino (some (FsInode.ofFsEntry (.file newBytes))))) := by
  unfold setFileInode
  rw [getInode_agrees h ino]
  cases fs.tree.inodes ino with
  | none => exact setInode_agrees h ino (some (FsInode.ofFsEntry (.file newBytes)))
  | some inode => exact setInode_agrees h ino (some { inode with content := .file newBytes })

theorem isOpaqueFile_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (ino : InodeId) :
    ff.isOpaqueFile ino =
      match fs.tree.inodes ino with
      | some { content := .opaqueFile _, .. } => true
      | _ => false := by
  unfold isOpaqueFile
  rw [getInode_agrees h ino]
  cases fs.tree.inodes ino with
  | none => rfl
  | some inode =>
    rcases inode with ⟨m, c⟩
    cases c <;> rfl

theorem linkCount_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (ino : InodeId) :
    ff.linkCount ino = fs.tree.linkCount ino := by
  unfold linkCount FsTree.linkCount
  rw [getInode_agrees h ino]
  cases fs.tree.inodes ino with
  | none => rfl
  | some inode =>
    rcases inode with ⟨m, c⟩
    dsimp only [linkCountForOpt]
    cases c with
    | dir =>
      simp only [linkCountForEntry, anyIno_eq_any, h.1]
    | file _ | opaqueFile _ | symlink _ | opaqueSymlink _ =>
      simp only [linkCountForEntry, countIno_eq_countP, h.1]

theorem getFd_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (fd : BitVec 64) :
    ff.getFd fd = fs.fds fd :=
  h.2.2.2.2.2.2.1 fd

theorem procFds_eq_none_iff {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (fd : BitVec 64) :
    (fs.proc.fds fd == none) = (fs.fds fd == none) := by
  unfold FsState.fds
  cases hslot : fs.proc.fds fd with
  | none => rfl
  | some slot =>
    have ⟨his, _⟩ := (unaliased h).1 fd slot hslot
    cases hofd : fs.kernel.ofds slot.ofd with
    | none => simp [hofd] at his
    | some ofd => simp [hofd]

theorem stdioOutputStream?_of_fd12 {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    {fd : BitVec 64} {slot : FdSlot}
    (h12 : (fd == 1#64 || fd == 2#64) = true) (hslot : fs.proc.fds fd = some slot) :
    fs.stdioOutputStream? fd slot = some (OutputStream.ofFd fd) := by
  have hsc : fs.isStdioClosed fd = false := by
    have h0 : fs.proc.stdioClosed = 0#3 := h.2.2.2.2.2.2.2.2.1
    unfold FsState.isStdioClosed ProcFsState.isStdioClosed
    rw [h0]
    simp
  have ⟨_, _, h1, h2⟩ := (unaliased h).1 fd slot hslot
  unfold FsState.stdioOutputStream? OutputStream.ofFd
  rcases Bool.or_eq_true_iff.mp h12 with hf1 | hf2
  · have hfd : fd = 1#64 := eq_of_beq hf1
    subst hfd
    by_cases ho1 : (slot.ofd == 1) = true
    · simp [ho1]
    · have ho2 : (slot.ofd == 2) = false :=
        Bool.eq_false_iff.mpr fun hb => by
          have := h2 (eq_of_beq hb)
          cases this
      simp [ho1, ho2, hsc]
  · have hfd : fd = 2#64 := eq_of_beq hf2
    subst hfd
    have ho1 : (slot.ofd == 1) = false :=
      Bool.eq_false_iff.mpr fun hb => by
        have := h1 (eq_of_beq hb)
        cases this
    by_cases ho2 : (slot.ofd == 2) = true
    · simp [ho1, ho2]
    · simp [ho1, ho2, hsc]

theorem setFd_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (fd : BitVec 64) (e : Option FdEntry) :
    (ff.setFd fd e).Agrees (fs.setFd fd e) := by
  have ⟨huSlot, huInj, huNext⟩ := unaliased h
  rcases ff with ⟨ns, is, ni, si, fds, sp⟩
  cases e with
  | none =>
    simp only [setFd, forceListSpine_eq, FsState.setFd, FsState.closeFd]
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      fun k => ?_, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, ?_⟩
    · simp only [assocLookup_fsAssocSet, FsState.fds, ProcFsState.setSlot]
      cases hkf : (k == fd)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact h.2.2.2.2.2.2.1 k
      · simp only [↓reduceIte, Option.join_some, Option.bind_none]
    · refine ⟨fun k slot hslot => ?_, fun fd₁ fd₂ s₁ s₂ h₁ h₂ hofd => ?_, huNext⟩
      · simp only [ProcFsState.setSlot] at hslot
        cases hkf : (k == fd)
        · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hslot
          exact huSlot k slot hslot
        · simp only [hkf, ↓reduceIte] at hslot
          cases hslot
      · simp only [ProcFsState.setSlot] at h₁ h₂
        cases hk₁ : (fd₁ == fd) <;> simp only [hk₁, Bool.false_eq_true, ↓reduceIte] at h₁
        · cases hk₂ : (fd₂ == fd) <;> simp only [hk₂, Bool.false_eq_true, ↓reduceIte] at h₂
          · exact huInj fd₁ fd₂ s₁ s₂ h₁ h₂ hofd
          · cases h₂
        · cases h₁
  | some d =>
    simp only [setFd, forceListSpine_eq, FsState.setFd]
    cases hcur : fs.proc.fds fd with
    | some slot =>
      have ⟨_, hslotLt, hslot1, hslot2⟩ := huSlot fd slot hcur
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        fun k => ?_, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, ?_⟩
      · simp only [assocLookup_fsAssocSet, FsState.fds, ProcFsState.setSlot, KernelFsState.setOfd]
        by_cases hkf : (k == fd) = true
        · simp only [hkf, ↓reduceIte, Option.join_some, Option.bind_some, beq_self_eq_true,
            Option.map_some]
          exact congrArg some (ofSlotOfd_toOfd slot.ofd d).symm
        · have hkf' : (k == fd) = false := Bool.eq_false_iff.mpr hkf
          have hkne : k ≠ fd := fun heq => hkf (beq_iff_eq.mpr heq)
          simp only [hkf', Bool.false_eq_true, ↓reduceIte]
          have hprev := h.2.2.2.2.2.2.1 k
          unfold FsState.fds at hprev
          rw [hprev]
          cases hkslot : fs.proc.fds k with
          | none => rfl
          | some sk =>
            have hofdNe : (sk.ofd == slot.ofd) = false :=
              Bool.eq_false_iff.mpr fun hb => hkne (huInj k fd sk slot hkslot hcur (eq_of_beq hb))
            simp only [Option.bind_some, hofdNe, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨fun k sk hsk => ?_, fun fd₁ fd₂ s₁ s₂ h₁ h₂ hofd => ?_, huNext⟩
        · simp only [ProcFsState.setSlot] at hsk
          by_cases hkf : (k == fd) = true
          · have hkeq : k = fd := eq_of_beq hkf
            subst k
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsk
            subst sk
            refine ⟨?_, hslotLt, hslot1, hslot2⟩
            simp [KernelFsState.setOfd]
          · have hkf' : (k == fd) = false := Bool.eq_false_iff.mpr hkf
            have hkne : k ≠ fd := fun heq => hkf (beq_iff_eq.mpr heq)
            simp only [hkf', Bool.false_eq_true, ↓reduceIte] at hsk
            have ⟨his, hlt, h1, h2⟩ := huSlot k sk hsk
            have hofdNe : (sk.ofd == slot.ofd) = false :=
              Bool.eq_false_iff.mpr fun hb => hkne (huInj k fd sk slot hsk hcur (eq_of_beq hb))
            refine ⟨?_, hlt, h1, h2⟩
            dsimp only [KernelFsState.setOfd]
            simp [hofdNe, his]
        · simp only [ProcFsState.setSlot] at h₁ h₂
          by_cases hk₁ : (fd₁ == fd) = true
          · have h1eq : fd₁ = fd := eq_of_beq hk₁
            subst fd₁
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₁
            subst s₁
            by_cases hk₂ : (fd₂ == fd) = true
            · exact (eq_of_beq hk₂).symm
            · simp only [hk₂, Bool.false_eq_true, ↓reduceIte] at h₂
              exact huInj fd fd₂ slot s₂ hcur h₂ hofd
          · simp only [hk₁, Bool.false_eq_true, ↓reduceIte] at h₁
            by_cases hk₂ : (fd₂ == fd) = true
            · have h2eq : fd₂ = fd := eq_of_beq hk₂
              subst fd₂
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₂
              subst s₂
              exact huInj fd₁ fd s₁ slot h₁ hcur hofd
            · simp only [hk₂, Bool.false_eq_true, ↓reduceIte] at h₂
              exact huInj fd₁ fd₂ s₁ s₂ h₁ h₂ hofd
    | none =>
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        fun k => ?_, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, ?_⟩
      · simp only [assocLookup_fsAssocSet, FsState.openNewFd, KernelFsState.allocOfd,
          FsState.fds, ProcFsState.setSlot]
        by_cases hkf : (k == fd) = true
        · simp only [hkf, ↓reduceIte, Option.join_some, Option.bind_some, beq_self_eq_true,
            Option.map_some]
          exact congrArg some (ofSlotOfd_toOfd fs.kernel.nextOfd d).symm
        · have hkf' : (k == fd) = false := Bool.eq_false_iff.mpr hkf
          simp only [hkf', Bool.false_eq_true, ↓reduceIte]
          have hprev := h.2.2.2.2.2.2.1 k
          unfold FsState.fds at hprev
          rw [hprev]
          cases hkslot : fs.proc.fds k with
          | none => rfl
          | some sk =>
            have hlt := (huSlot k sk hkslot).2.1
            have hofdNe : (sk.ofd == fs.kernel.nextOfd) = false :=
              Bool.eq_false_iff.mpr fun hb => Nat.ne_of_lt hlt (eq_of_beq hb)
            simp only [Option.bind_some, hofdNe, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨fun k sk hsk => ?_, fun fd₁ fd₂ s₁ s₂ h₁ h₂ hofd => ?_, Nat.le_succ_of_le huNext⟩
        · simp only [FsState.openNewFd, KernelFsState.allocOfd, ProcFsState.setSlot] at hsk ⊢
          by_cases hkf : (k == fd) = true
          · simp only [hkf, ↓reduceIte, Option.some.injEq] at hsk
            subst sk
            dsimp only
            refine ⟨by simp, Nat.lt_succ_self _,
              fun h1 => absurd (h1 ▸ huNext) (by decide),
              fun h2 => absurd (h2 ▸ huNext) (by decide)⟩
          · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hsk
            have ⟨his, hlt, h1, h2⟩ := huSlot k sk hsk
            have hofdNe : (sk.ofd == fs.kernel.nextOfd) = false :=
              Bool.eq_false_iff.mpr fun hb => Nat.ne_of_lt hlt (eq_of_beq hb)
            refine ⟨by simp [hofdNe, his], Nat.lt_succ_of_lt hlt, h1, h2⟩
        · simp only [FsState.openNewFd, KernelFsState.allocOfd, ProcFsState.setSlot] at h₁ h₂
          by_cases hk₁ : (fd₁ == fd) = true
          · have h1eq : fd₁ = fd := eq_of_beq hk₁
            subst fd₁
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₁
            subst s₁
            by_cases hk₂ : (fd₂ == fd) = true
            · exact (eq_of_beq hk₂).symm
            · simp only [hk₂, Bool.false_eq_true, ↓reduceIte] at h₂
              have hlt := (huSlot fd₂ s₂ h₂).2.1
              exact absurd hofd.symm (Nat.ne_of_lt hlt)
          · simp only [hk₁, Bool.false_eq_true, ↓reduceIte] at h₁
            by_cases hk₂ : (fd₂ == fd) = true
            · have h2eq : fd₂ = fd := eq_of_beq hk₂
              subst fd₂
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₂
              subst s₂
              have hlt := (huSlot fd₁ s₁ h₁).2.1
              exact absurd hofd (Nat.ne_of_lt hlt)
            · simp only [hk₂, Bool.false_eq_true, ↓reduceIte] at h₂
              exact huInj fd₁ fd₂ s₁ s₂ h₁ h₂ hofd

private theorem assocLookup_invalidateFdList (dirIno : InodeId) (k : BitVec 64)
    (xs : List (BitVec 64 × Option FdEntry)) :
    (assocLookup k (invalidateFdList dirIno xs)).join =
      invalidateFdOpt dirIno (assocLookup k xs).join := by
  induction xs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', oe⟩
    simp only [invalidateFdList, assocLookup]
    cases hkk : (k == k')
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [↓reduceIte, Option.join_some]

theorem invalidateDirSnapshots_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (dirIno : InodeId) :
    (ff.invalidateDirSnapshots dirIno).Agrees (fs.invalidateDirSnapshots dirIno) := by
  have ⟨huSlot, huInj, huNext⟩ := unaliased h
  rcases ff with ⟨ns, is, ni, si, fds, sp⟩
  simp only [invalidateDirSnapshots, forceListSpine_eq]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun k => ?_, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · rw [assocLookup_invalidateFdList, h.2.2.2.2.2.2.1 k]
    unfold FsState.invalidateDirSnapshots FsState.fds invalidateFdOpt
    cases hslot : fs.proc.fds k with
    | none => rfl
    | some slot =>
      dsimp only [Option.bind_some]
      cases hofd : fs.kernel.ofds slot.ofd with
      | none => rfl
      | some ofd =>
        dsimp only [Option.map_some, FdEntry.ofSlotOfd]
        split <;> rfl
  · refine ⟨fun k slot hslot => ?_, huInj, huNext⟩
    have ⟨his, hlt, h1, h2⟩ := huSlot k slot hslot
    refine ⟨?_, hlt, h1, h2⟩
    unfold FsState.invalidateDirSnapshots
    dsimp only
    cases hofd : fs.kernel.ofds slot.ofd with
    | none => simp [hofd] at his
    | some ofd =>
      dsimp only
      split <;> rfl

theorem setStdin_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (stdin : List (BitVec 8)) :
    (ff.setStdin stdin).Agrees (fs.setStdin stdin) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, rfl, h.2.2.2.2.2.2⟩

theorem setStdinPos_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (pos : Nat) :
    (ff.setStdinPos pos).Agrees (fs.setStdinPos pos) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2.2⟩

theorem stdinPos_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    ff.stdinPos = fs.stdinPos :=
  h.2.2.2.2.2.2.2.1

theorem stdinQueue_eq_nil {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    fs.stdinQueue = [] :=
  h.2.2.2.2.2.2.2.2.2.1

theorem isStdioClosed_eq_false {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (fd : BitVec 64) :
    fs.isStdioClosed fd = false := by
  have h0 : fs.proc.stdioClosed = 0#3 := h.2.2.2.2.2.2.2.2.1
  unfold FsState.isStdioClosed ProcFsState.isStdioClosed
  rw [h0]
  simp

private theorem allocFdLoop_eq_range' {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (k n : Nat) :
    ff.allocFdLoop (k + 3) n =
      ((List.range' k n).find? fun i => fs.proc.fds (BitVec.ofNat 64 (i + 3)) == none).map
        (fun i => BitVec.ofNat 64 (i + 3)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [allocFdLoop, List.range'_succ, List.find?_cons]
    rw [getFd_agrees h, ← procFds_eq_none_iff h]
    cases hfd : (fs.proc.fds (BitVec.ofNat 64 (k + 3)) == none)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hidx : k + 3 + 1 = k + 1 + 3 := by omega
      rw [hidx]
      exact ih (k + 1)
    · simp only [↓reduceIte, Option.map_some]

theorem allocFd_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    ff.allocFd = fs.allocFd := by
  unfold allocFd FsState.allocFd ProcFsState.allocFdFrom
  have hge : ∀ i : Nat, decide (i + 3 ≥ 3) = true := fun _ => decide_eq_true (by omega)
  simp only [show ¬ 3 ≥ ProcFsState.maxOpenFds by decide, ↓reduceIte, hge, Bool.true_or,
    Bool.and_true]
  rw [List.range_eq_range']
  change ff.allocFdLoop (0 + 3) (ProcFsState.maxOpenFds - 3) = _
  exact allocFdLoop_eq_range' h 0 (ProcFsState.maxOpenFds - 3)

theorem optEntryBytes?_eq_match (e : Option FsEntry) :
    optEntryBytes? e = match e with | some (.file bs) => some bs | _ => none := by
  cases e with
  | none => rfl
  | some x => cases x <;> rfl

theorem readFile?_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (path : String) :
    ff.readFile? path = optEntryBytes? (fs.files path) := by
  unfold readFile?
  rw [files_agrees h path]

theorem readFile?_eq_outcome {ff : FastFs} {out : ProcessOutcome}
    (h : ff.Agrees out.fs) (path : String) :
    ff.readFile? path = out.fileBytes? path := by
  rw [readFile?_agrees h path, optEntryBytes?_eq_match]
  rfl

theorem fileBytes_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (path : String) :
    ff.fileBytes path = fs.fileBytes path := by
  unfold fileBytes FsState.fileBytes
  rw [readFile?_agrees h path]
  cases fs.files path with
  | none => rfl
  | some e => cases e <;> rfl

theorem inodeBytes_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (ino : InodeId) :
    ff.inodeBytes ino =
      match fs.tree.inodes ino with
      | some inode => match inode.content with | .file bs => bs | _ => []
      | none => [] := by
  unfold inodeBytes
  rw [getInode_agrees h ino]
  cases fs.tree.inodes ino with
  | none => rfl
  | some inode =>
    rcases inode with ⟨m, c⟩
    cases c <;> rfl

theorem fdBytes_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (desc : FdEntry) :
    ff.fdBytes desc = fs.fdBytes desc := by
  unfold fdBytes FsState.fdBytes
  cases desc.kind with
  | stdio => exact stdin_agrees h
  | localFile | memfd =>
    simp only [fdBytesForKind]
    exact inodeBytes_agrees h desc.ino
  | localDir | oPath | socket _ | devUrandom | eventfd _ | epoll _
  | pipeEnd _ _ | custom _ => rfl

theorem writePos_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (desc : FdEntry) :
    ff.writePos desc = fs.writePos desc := by
  unfold writePos FsState.writePos
  rw [fdBytes_agrees h desc]

theorem inodeSize_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (ino : InodeId) :
    ff.inodeSize ino =
      match fs.tree.inodes ino with
      | some inode => inode.content.size
      | none => 0 := by
  unfold inodeSize
  rw [getInode_agrees h ino]
  cases fs.tree.inodes ino <;> rfl

theorem writePosSize_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (desc : FdEntry) :
    ff.writePosSize desc =
      if desc.append then
        match fs.tree.inodes desc.ino with
        | some inode => inode.content.size
        | none => 0
      else desc.offset := by
  unfold writePosSize
  rw [inodeSize_agrees h desc.ino]

theorem recordFileWrite_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (ino : InodeId) (off : Nat) (data : List (BitVec 8)) :
    (ff.recordFileWrite ino off data).Agrees
      (if data.isEmpty then fs
       else fs.setTree (fs.tree.updateInode ino fun inode =>
         let oldBytes := (fsEntryBytes? inode.content).getD []
         { inode with content := .file (writeFileBytes oldBytes off data) })) := by
  unfold recordFileWrite
  cases hEmp : data.isEmpty with
  | true => simp only [↓reduceIte]; exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, FsTree.updateInode]
    rw [getInode_agrees h ino]
    cases hin : fs.tree.inodes ino with
    | none => exact h
    | some inode =>
      exact setInode_agrees h ino _

theorem recordFileTruncate0_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (ino : InodeId) :
    (ff.recordFileTruncate0 ino).Agrees
      (fs.setTree (fs.tree.updateInode ino fun i => { i with content := .file [] })) := by
  unfold recordFileTruncate0 FsTree.updateInode
  rw [getInode_agrees h ino]
  cases fs.tree.inodes ino with
  | none => exact h
  | some inode => exact setInode_agrees h ino (some { inode with content := .file [] })

theorem recordFileCreate_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (p : FsPath) (mode : BitVec 16 := 0o644#16) :
    (ff.recordFileCreate p mode).Agrees
      (let r := fs.tree.allocInode { mode := mode, content := .file [] }
       fs.setTree (r.1.setName p (some r.2))) := by
  unfold recordFileCreate
  dsimp only []
  have ⟨ha1, ha2⟩ := allocInode_agrees h { mode := mode, content := .file [] }
  rw [ha2]
  exact setName_agrees ha1 p (some (fs.tree.allocInode { mode := mode, content := .file [] }).2)

theorem writeLocalFile_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (ino : InodeId) (pos : Nat) (data : List (BitVec 8)) :
    (ff.writeLocalFile ino pos data).Agrees
      (match fs.tree.inodes ino with
       | some inode =>
         let newContent := match inode.content with
           | .opaqueFile sz => .opaqueFile (max sz (pos + data.length))
           | .file bs => .file (writeFileBytes bs pos data)
           | _ => .file (writeFileBytes [] pos data)
         fs.setTree (fs.tree.setInode ino (some { inode with content := newContent }))
       | none =>
         fs.setTree
           (fs.tree.setInode ino (some (FsInode.ofFsEntry (.file (writeFileBytes [] pos data)))))) := by
  unfold writeLocalFile writeLocalFileOpt
  rw [getInode_agrees h ino]
  cases hin : fs.tree.inodes ino with
  | none =>
    exact setInode_agrees h ino (some (FsInode.ofFsEntry (.file (writeFileBytes [] pos data))))
  | some inode =>
    exact setInode_agrees h ino _

private theorem foldl_rel {α β γ : Type} (R : α → β → Prop)
    (f : α → γ → α) (g : β → γ → β)
    (hstep : ∀ a b x, R a b → R (f a x) (g b x)) :
    ∀ (xs : List γ) {a : α} {b : β}, R a b → R (xs.foldl f a) (xs.foldl g b)
  | [], _, _, h => h
  | x :: xs, _, _, h => foldl_rel R f g hstep xs (hstep _ _ x h)

private theorem setEntry_fds_stdinPos (ff : FastFs) (p : FsPath) (e : Option FsEntry) :
    (ff.setEntry p e).fds = ff.fds ∧ (ff.setEntry p e).stdinPos = ff.stdinPos := by
  cases e with
  | none => simp [setEntry, setName]
  | some entry =>
    simp only [setEntry, setEntryLookup]
    cases hlu : ff.lookupName p with
    | none => simp [setEntryAlloc, allocInode, setName]
    | some ino =>
      simp only [setEntryWithInode]
      cases hin : ff.getInode ino with
      | none => simp [setEntryAlloc, allocInode, setName]
      | some existing =>
        dsimp only
        by_cases hd : (existing.content == .dir && entry == .dir) = true
        · simp [hd]
        · by_cases hk : (existing.content.kind == entry.kind) = true
          · simp [hd, hk, setInode]
          · simp [hd, hk, setEntryAlloc, allocInode, setName]

private theorem initStdio_fds_cases {fd : BitVec 64} {slot : FdSlot}
    (h : ProcFsState.initStdio.fds fd = some slot) :
    (fd = 0#64 ∧ slot = { ofd := 0, cloexec := false }) ∨
    (fd = 1#64 ∧ slot = { ofd := 1, cloexec := false }) ∨
    (fd = 2#64 ∧ slot = { ofd := 2, cloexec := false }) := by
  simp only [ProcFsState.initStdio] at h
  by_cases h0 : (fd == 0#64) = true
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨eq_of_beq h0, h.symm⟩
  · by_cases h1 : (fd == 1#64) = true
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨eq_of_beq h1, h.symm⟩)
    · by_cases h2 : (fd == 2#64) = true
      · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        exact Or.inr (Or.inr ⟨eq_of_beq h2, h.symm⟩)
      · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at h
        cases h

/-- `FastFs.init inputs` agrees with `AsmCore.Process.initFsState inputs` for every
    `ProcessInputs`. -/
theorem init_agrees (inputs : ProcessInputs) :
    (FastFs.init inputs).Agrees (initFsState inputs) := by
  unfold FastFs.init initFsState
  dsimp only
  let R : FastFs → FsTree → Prop := fun ff t =>
    ff.Agrees (FsState.ofTree t) ∧ ff.fds = [] ∧ ff.stdinPos = 0
  have hR_step : ∀ (ff : FastFs) (t : FsTree) (p : FsPath) (e : Option FsEntry),
      R ff t → R (ff.setEntry p e) (t.setEntry p e) := by
    intro ff t p e ⟨hag, hfds, hsp⟩
    have ⟨hfds', hsp'⟩ := setEntry_fds_stdinPos ff p e
    exact ⟨setEntry_agrees hag p e, hfds'.trans hfds, hsp'.trans hsp⟩
  let stepDirF := fun (ff : FastFs) (d : String) =>
    (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ff
  let stepDirT := fun (t : FsTree) (d : String) =>
    (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) t
  have hdirs : R (inputs.dirs.foldl stepDirF FastFs.empty) (inputs.dirs.foldl stepDirT {}) := by
    refine foldl_rel R stepDirF stepDirT (fun a b d hab => ?_) inputs.dirs
      ⟨empty_agrees, rfl, rfl⟩
    exact foldl_rel R _ _ (fun a' b' pref h' => hR_step a' b' pref (some .dir) h')
      (FsPath.nonEmptyPrefixes (normalizePath d)) hab
  let stepFileF := fun (ff : FastFs) (pbs : String × List (BitVec 8)) =>
    let norm := normalizePath pbs.1
    if norm.isEmpty then ff
    else
      (((FsPath.nonEmptyPrefixes norm).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) ff).setEntry norm (some (.file pbs.2))
  let stepFileT := fun (t : FsTree) (pbs : String × List (BitVec 8)) =>
    let norm := normalizePath pbs.1
    if norm.isEmpty then t
    else
      (((FsPath.nonEmptyPrefixes norm).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) t).setEntry norm (some (.file pbs.2))
  have hfiles : R
      (inputs.files.foldl stepFileF (inputs.dirs.foldl stepDirF FastFs.empty))
      (inputs.files.foldl stepFileT (inputs.dirs.foldl stepDirT {})) := by
    refine foldl_rel R stepFileF stepFileT (fun a b pbs hab => ?_) inputs.files hdirs
    dsimp only [stepFileF, stepFileT]
    split
    · exact hab
    · apply hR_step
      exact foldl_rel R _ _ (fun a' b' pref h' => hR_step a' b' pref (some .dir) h')
        ((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast) hab
  rcases hfiles with ⟨hag, hfds, hsp⟩
  simp only [setStdin, setFd, forceListSpine_eq]
  refine ⟨hag.1, hag.2.1, hag.2.2.1, rfl, rfl, rfl, fun fd => ?_, hsp, rfl, rfl, ?_⟩
  · change (assocLookup fd (fsAssocSet 2#64 _ (fsAssocSet 1#64 _ (fsAssocSet 0#64 _ _)))).join = _
    rw [hfds]
    simp only [FsState.fds, ProcFsState.initStdio]
    by_cases h0 : fd = 0#64
    · subst h0; rfl
    · by_cases h1 : fd = 1#64
      · subst h1; rfl
      · by_cases h2 : fd = 2#64
        · subst h2; rfl
        · simp [assocLookup_fsAssocSet, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
            beq_eq_false_iff_ne.mpr h2]
  · refine ⟨fun fd slot hslot => ?_, fun fd₁ fd₂ s₁ s₂ h₁ h₂ hofd => ?_, Nat.le_refl 3⟩
    · rcases initStdio_fds_cases hslot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        exact ⟨rfl, by decide, (fun h => by cases h), (fun h => by cases h)⟩
      · dsimp only
        exact ⟨rfl, by decide, (fun _ => rfl), (fun h => by cases h)⟩
      · dsimp only
        exact ⟨rfl, by decide, (fun h => by cases h), (fun _ => rfl)⟩
    · rcases initStdio_fds_cases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases initStdio_fds_cases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | rfl | cases hofd

theorem initFiles_agrees (files : List (String × List (BitVec 8))) :
    (FastFs.initFiles files).Agrees (initFsState { files := files }) :=
  init_agrees { files := files }

/-! ## 5. Soundness of Stream & Regular-File Checks -/

private theorem streamBytesAux_eq (stream : OutputStream) (acc : List (BitVec 8))
    (tr : List TraceEvent) :
    streamBytesAux stream acc tr = acc.reverse ++ ProcessOutcome.traceStreamBytes stream tr := by
  induction tr generalizing acc with
  | nil =>
    simp [streamBytesAux, ProcessOutcome.traceStreamBytes]
  | cons ev rest ih =>
    cases ev with
    | writeByte s b =>
      cases hs : (s == stream) with
      | false =>
        simp only [streamBytesAux, traceEventByte?, hs, Bool.false_eq_true, ↓reduceIte, consOpt,
          ProcessOutcome.traceStreamBytes, List.filterMap_cons]
        exact ih acc
      | true =>
        simp only [streamBytesAux, traceEventByte?, hs, ↓reduceIte, consOpt,
          ProcessOutcome.traceStreamBytes, List.filterMap_cons]
        rw [ih (b :: acc), List.reverse_cons, List.append_assoc]
        rfl
    | fileChanged p =>
      simp only [streamBytesAux, traceEventByte?, consOpt, ProcessOutcome.traceStreamBytes,
        List.filterMap_cons]
      exact ih acc
    | readStdinByte _ =>
      simp only [streamBytesAux, traceEventByte?, consOpt, ProcessOutcome.traceStreamBytes,
        List.filterMap_cons]
      exact ih acc

theorem streamBytes_eq_traceStreamBytes (stream : OutputStream) (tr : List TraceEvent) :
    streamBytes stream tr = ProcessOutcome.traceStreamBytes stream tr := by
  simp [streamBytes, streamBytesAux_eq]

theorem stdoutBytes_eq_traceStreamBytes (tr : List TraceEvent) :
    stdoutBytes tr = ProcessOutcome.traceStreamBytes .stdout tr :=
  streamBytes_eq_traceStreamBytes .stdout tr

theorem stderrBytes_eq_traceStreamBytes (tr : List TraceEvent) :
    stderrBytes tr = ProcessOutcome.traceStreamBytes .stderr tr :=
  streamBytes_eq_traceStreamBytes .stderr tr

private theorem traceStreamBytes_stdout_eq_os (tr : List TraceEvent) :
    ProcessOutcome.traceStreamBytes .stdout tr =
      tr.filterMap (fun | .writeByte .stdout b => some b | _ => none) := by
  unfold ProcessOutcome.traceStreamBytes
  congr 1
  funext ev
  cases ev with
  | writeByte s b => cases s <;> rfl
  | fileChanged _ => rfl
  | readStdinByte _ => rfl

private theorem traceStreamBytes_stderr_eq_os (tr : List TraceEvent) :
    ProcessOutcome.traceStreamBytes .stderr tr =
      tr.filterMap (fun | .writeByte .stderr b => some b | _ => none) := by
  unfold ProcessOutcome.traceStreamBytes
  congr 1
  funext ev
  cases ev with
  | writeByte s b => cases s <;> rfl
  | fileChanged _ => rfl
  | readStdinByte _ => rfl

theorem stdoutBytes_eq_os (os : LinuxOsState) :
    stdoutBytes os.trace = os.stdoutBytes := by
  rw [stdoutBytes_eq_traceStreamBytes, traceStreamBytes_stdout_eq_os]
  rfl

theorem stderrBytes_eq_os (os : LinuxOsState) :
    stderrBytes os.trace = os.stderrBytes := by
  rw [stderrBytes_eq_traceStreamBytes, traceStreamBytes_stderr_eq_os]
  rfl

theorem checkStdout_sound {tr : List TraceEvent} {expected : List (BitVec 8)}
    (h : checkStdout tr expected = true) :
    ProcessOutcome.traceStreamBytes .stdout tr = expected := by
  rw [← stdoutBytes_eq_traceStreamBytes]
  exact eq_of_beq h

theorem checkStdout_os_sound {os : LinuxOsState} {expected : List (BitVec 8)}
    (h : checkStdout os.trace expected = true) :
    os.stdoutBytes = expected := by
  rw [← stdoutBytes_eq_os]
  exact eq_of_beq h

theorem checkStderr_sound {tr : List TraceEvent} {expected : List (BitVec 8)}
    (h : checkStderr tr expected = true) :
    ProcessOutcome.traceStreamBytes .stderr tr = expected := by
  rw [← stderrBytes_eq_traceStreamBytes]
  exact eq_of_beq h

theorem checkStderr_os_sound {os : LinuxOsState} {expected : List (BitVec 8)}
    (h : checkStderr os.trace expected = true) :
    os.stderrBytes = expected := by
  rw [← stderrBytes_eq_os]
  exact eq_of_beq h

theorem checkStderrIn_sound {tr : List TraceEvent} {allowed : List (List (BitVec 8))}
    (h : checkStderrIn tr allowed = true) :
    ProcessOutcome.traceStreamBytes .stderr tr ∈ allowed := by
  rw [← stderrBytes_eq_traceStreamBytes]
  exact List.contains_iff_mem.mp h

theorem checkStderrIn_os_sound {os : LinuxOsState} {allowed : List (List (BitVec 8))}
    (h : checkStderrIn os.trace allowed = true) :
    os.stderrBytes ∈ allowed := by
  rw [← stderrBytes_eq_os]
  exact List.contains_iff_mem.mp h

theorem fileBytesAt_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (q : FsPath) :
    ff.fileBytesAt q = optEntryBytes? (fs.getEntry q) := by
  unfold fileBytesAt
  rw [getEntry_agrees h q]

theorem fileBytesAt_eq_none_of_not_mem {ff : FastFs} {q : FsPath}
    (h : q ∉ ff.names.map Prod.fst) :
    ff.fileBytesAt q = none := by
  simp only [fileBytesAt, getEntry]
  cases hq : q.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, entriesAt, lookupName,
      assocLookup_eq_none_of_not_mem h, lookupInodeContent?]
    rfl
  · simp only [↓reduceIte]
    rfl

theorem fileBytesAtExcluding_eq_none_of_not_mem {ff : FastFs}
    {excludedPaths : List FsPath} {q : FsPath}
    (h : q ∉ ff.names.map Prod.fst) :
    ff.fileBytesAtExcluding excludedPaths q = none := by
  unfold fileBytesAtExcluding
  cases excludedPaths.contains q
  · simp only [Bool.false_eq_true, ↓reduceIte, fileBytesAt_eq_none_of_not_mem h]
  · rfl

theorem checkFile_sound {ff : FastFs} {fs : FsState} {path : String}
    {expected : Option (List (BitVec 8))}
    (h : ff.Agrees fs) (hchk : ff.checkFile path expected = true) :
    optEntryBytes? (fs.files path) = expected := by
  rw [← readFile?_agrees h path]
  exact eq_of_beq hchk

theorem checkFile_outcome_sound {ff : FastFs} {out : ProcessOutcome} {path : String}
    {expected : Option (List (BitVec 8))}
    (h : ff.Agrees out.fs) (hchk : ff.checkFile path expected = true) :
    out.fileBytes? path = expected := by
  rw [← readFile?_eq_outcome h path]
  exact eq_of_beq hchk

theorem matchesFastFs_sound {ff1 ff2 : FastFs} {fs1 fs2 : FsState}
    (h1 : ff1.Agrees fs1) (h2 : ff2.Agrees fs2)
    (hm : ff1.matchesFastFs ff2 = true) (path : String) :
    optEntryBytes? (fs1.files path) = optEntryBytes? (fs2.files path) := by
  change optEntryBytes? (fs1.getEntry (normalizePath path)) =
    optEntryBytes? (fs2.getEntry (normalizePath path))
  rw [← fileBytesAt_agrees h1 (normalizePath path), ← fileBytesAt_agrees h2 (normalizePath path)]
  unfold matchesFastFs at hm
  simp only [List.all_eq_true] at hm
  by_cases hmem : normalizePath path ∈ ff1.names.map Prod.fst ++ ff2.names.map Prod.fst
  · exact eq_of_beq (hm (normalizePath path) hmem)
  · simp only [List.mem_append, not_or] at hmem
    rw [fileBytesAt_eq_none_of_not_mem hmem.1, fileBytesAt_eq_none_of_not_mem hmem.2]

theorem matchesFiles_sound {ff : FastFs} {fs : FsState}
    {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees fs) (hm : ff.matchesFiles expected = true) (path : String) :
    optEntryBytes? (fs.files path) =
      optEntryBytes? ((initFsState { files := expected }).files path) :=
  matchesFastFs_sound h (initFiles_agrees expected) hm path

theorem matchesFiles_outcome_sound {ff : FastFs} {out : ProcessOutcome}
    {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees out.fs) (hm : ff.matchesFiles expected = true) (path : String) :
    out.fileBytes? path =
      optEntryBytes? ((initFsState { files := expected }).files path) := by
  rw [← readFile?_eq_outcome h path, readFile?_agrees h path]
  exact matchesFiles_sound h hm path

theorem matchesFilesExcluding_sound {ff : FastFs} {fs : FsState}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees fs) (hm : ff.matchesFilesExcluding excluded expected = true)
    (path : String) :
    (if (excluded.map normalizePath).contains (normalizePath path) then none
     else optEntryBytes? (fs.files path)) =
      (if (excluded.map normalizePath).contains (normalizePath path) then none
       else optEntryBytes? ((initFsState { files := expected }).files path)) := by
  have h1 :
      (if (excluded.map normalizePath).contains (normalizePath path) then none
       else optEntryBytes? (fs.files path)) =
        ff.fileBytesAtExcluding (excluded.map normalizePath) (normalizePath path) := by
    unfold fileBytesAtExcluding FsState.files
    rw [← fileBytesAt_agrees h (normalizePath path)]
  have hexp := initFiles_agrees expected
  have h2 :
      (if (excluded.map normalizePath).contains (normalizePath path) then none
       else optEntryBytes? ((initFsState { files := expected }).files path)) =
        (FastFs.initFiles expected).fileBytesAtExcluding (excluded.map normalizePath)
          (normalizePath path) := by
    unfold fileBytesAtExcluding FsState.files
    rw [← fileBytesAt_agrees hexp (normalizePath path)]
  rw [h1, h2]
  unfold matchesFilesExcluding at hm
  simp only [List.all_eq_true] at hm
  by_cases hmem : normalizePath path ∈
      ff.names.map Prod.fst ++ (FastFs.initFiles expected).names.map Prod.fst
  · exact eq_of_beq (hm (normalizePath path) hmem)
  · simp only [List.mem_append, not_or] at hmem
    rw [fileBytesAtExcluding_eq_none_of_not_mem hmem.1,
        fileBytesAtExcluding_eq_none_of_not_mem hmem.2]

theorem matchesFilesExcluding_outcome_sound {ff : FastFs} {out : ProcessOutcome}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees out.fs) (hm : ff.matchesFilesExcluding excluded expected = true)
    (path : String) :
    (if (excluded.map normalizePath).contains (normalizePath path) then none
     else out.fileBytes? path) =
      (if (excluded.map normalizePath).contains (normalizePath path) then none
       else optEntryBytes? ((initFsState { files := expected }).files path)) := by
  rw [← readFile?_eq_outcome h path, readFile?_agrees h path]
  exact matchesFilesExcluding_sound h hm path

theorem matchesFilesExcluding_outcome_of_not_excluded {ff : FastFs} {out : ProcessOutcome}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees out.fs) (hm : ff.matchesFilesExcluding excluded expected = true)
    {path : String}
    (hnot : (excluded.map normalizePath).contains (normalizePath path) = false) :
    out.fileBytes? path =
      optEntryBytes? ((initFsState { files := expected }).files path) := by
  have hEq := matchesFilesExcluding_outcome_sound h hm path
  simpa only [hnot, Bool.false_eq_true, ↓reduceIte] using hEq

end FastFs

end ProofLib.Core.FastExec
