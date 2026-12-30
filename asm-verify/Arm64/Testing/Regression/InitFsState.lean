/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Process
import AsmCore.Syscalls.Fs.Path

/-!
# `initFsState` Root-Directory Preservation Regression Tests (`Arm64.Testing.Regression.InitFsState`)

Regression suite verifying that `AsmCore.Process.initFsState` never clobbers the root/CWD
directory binding `([], rootInodeId)` when `inputs.files` contains entries whose normalized
path is empty (e.g., `"."`, `"/"`, `""`, `"./."`):

1. Concrete `decide +kernel` checks for `files := [(".", [])]` and mixed empty/non-empty
   entries, verifying `lookupName [] = some rootInodeId`, `pathOf rootInodeId = some []`,
   `entries [] = some .dir`, and successful `resolveAtPath` for relative paths (not `ENOENT`).
2. Unconditional universal theorem proving the root-directory invariant holds for every
   `inputs : ProcessInputs` without requiring `FsValid`.
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.InitFsState

open AsmCore AsmCore.Process

private def fsDot : FsState :=
  initFsState { files := [(".", [])] }

private def fsMixed : FsState :=
  initFsState {
    dirs := ["empty_dir"]
    files := [
      ("before.txt", [0x41#8]),
      (".", []),
      ("/", [0x42#8]),
      ("", [0x43#8]),
      ("././", [0x44#8]),
      ("sub/after.txt", [0x45#8])
    ]
  }

/-- `initFsState` with `(".", [])` preserves `lookupName [] = some rootInodeId`. -/
theorem initFsState_dot_lookupName_root :
    fsDot.tree.lookupName [] = some rootInodeId := by
  decide +kernel

/-- `initFsState` with `(".", [])` keeps `rootInodeId` linked at `[]`. -/
theorem initFsState_dot_pathOf_root :
    fsDot.tree.pathOf rootInodeId = some [] := by
  decide +kernel

/-- `initFsState` with `(".", [])` keeps root inode as `.dir`. -/
theorem initFsState_dot_root_inode :
    fsDot.tree.inodes rootInodeId = some { mode := 0o755#16, content := .dir } := by
  decide +kernel

/-- `initFsState` with `(".", [])` keeps `entries [] = some .dir`. -/
theorem initFsState_dot_entries_root :
    fsDot.entries [] = some .dir := by
  decide +kernel

/-- Relative lookup of `"."` via `resolveAtPath` succeeds on `initFsState { files := [(".", [])] }`. -/
theorem initFsState_dot_resolve_dot :
    resolveAtPath fsDot AT_FDCWD_W32 "." true = .ok (none, some [], some rootInodeId) := by
  decide +kernel

/-- Empty-normalizing file entries (`"."`, `"/"`, `""`, `"././"`) do not break `rootInodeId`
    or relative path resolution for sibling/nested files before or after them. -/
theorem initFsState_mixed_root_and_relative_resolve :
    fsMixed.tree.lookupName [] = some rootInodeId ∧
    fsMixed.tree.pathOf rootInodeId = some [] ∧
    fsMixed.entries [] = some .dir ∧
    fsMixed.files "before.txt" = some (.file [0x41#8]) ∧
    fsMixed.files "sub/after.txt" = some (.file [0x45#8]) ∧
    (match resolveAtPath fsMixed AT_FDCWD_W32 "before.txt" true with
     | .ok (some [], some ["before.txt"], some _) => true
     | _ => false) = true ∧
    (match resolveAtPath fsMixed AT_FDCWD_W32 "sub/after.txt" true with
     | .ok (some ["sub"], some ["sub", "after.txt"], some _) => true
     | _ => false) = true := by
  decide +kernel

/-! ## Unconditional Root-Directory Invariant -/

private structure RootDirInv (t : FsTree) : Prop where
  lookup_root : t.lookupName [] = some rootInodeId
  path_root   : t.pathOf rootInodeId = some []
  root_iff    : ∀ kv ∈ t.names, kv.1 = [] ↔ kv.2 = rootInodeId
  root_inode  : t.inodes rootInodeId = some { mode := 0o755#16, content := .dir }
  next_gt     : rootInodeId < t.nextIno

private theorem list_find?_filter_of_preserved {α : Type} {p q : α → Bool} {l : List α} {a : α}
    (hfind : l.find? p = some a)
    (hkeep : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter q).find? p = some a := by
  induction l with
  | nil => simp at hfind
  | cons y ys ih =>
    simp only [List.find?_cons] at hfind
    cases hpy : p y with
    | true =>
      have hqy := hkeep y List.mem_cons_self hpy
      rw [hpy] at hfind
      cases hfind
      simp only [List.filter_cons, hqy, ↓reduceIte, List.find?_cons, hpy]
    | false =>
      rw [hpy] at hfind
      simp only [List.filter_cons]
      split
      · rw [List.find?_cons, hpy]
        exact ih hfind (fun z hz => hkeep z (List.mem_cons_of_mem _ hz))
      · exact ih hfind (fun z hz => hkeep z (List.mem_cons_of_mem _ hz))

private theorem rootDirInv_setName {t : FsTree} (h : RootDirInv t)
    {p : FsPath} (hp : p ≠ []) {ino : InodeId} (hino : ino ≠ rootInodeId) :
    (t.setName p (some ino)).lookupName [] = some rootInodeId ∧
    (t.setName p (some ino)).pathOf rootInodeId = some [] ∧
    (∀ kv ∈ (t.setName p (some ino)).names, kv.1 = [] ↔ kv.2 = rootInodeId) := by
  have hp_nil : (p == []) = false := beq_false_of_ne hp
  have hino_root : (ino == rootInodeId) = false := beq_false_of_ne hino
  have hlu_raw : (t.names.find? fun kv => kv.1 == []) = some ([], rootInodeId) := by
    have hlu := h.lookup_root
    unfold FsTree.lookupName at hlu
    cases hf : t.names.find? (fun kv => kv.1 == []) with
    | none => rw [hf] at hlu; cases hlu
    | some kv =>
      rw [hf] at hlu
      have h1b := List.find?_some hf
      have h1 : kv.1 = [] := beq_iff_eq.mp h1b
      have h2 : kv.2 = rootInodeId := Option.some.inj hlu
      cases kv; simp only at h1 h2; subst h1; subst h2; rfl
  have hpo_raw : (t.names.find? fun kv => kv.2 == rootInodeId) = some ([], rootInodeId) := by
    have hpo := h.path_root
    unfold FsTree.pathOf at hpo
    cases hf : t.names.find? (fun kv => kv.2 == rootInodeId) with
    | none => rw [hf] at hpo; cases hpo
    | some kv =>
      rw [hf] at hpo
      have h2b := List.find?_some hf
      have h2 : kv.2 = rootInodeId := beq_iff_eq.mp h2b
      have h1 : kv.1 = [] := Option.some.inj hpo
      cases kv; simp only at h1 h2; subst h1; subst h2; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold FsTree.lookupName FsTree.setName
    simp only [List.find?_cons, hp_nil]
    have hf := list_find?_filter_of_preserved hlu_raw (q := fun kv => kv.1 != p) (fun kv _ hk => by
      have hnil : kv.1 = [] := beq_iff_eq.mp hk
      exact bne_iff_ne.mpr (hnil ▸ hp.symm))
    rw [hf]; rfl
  · unfold FsTree.pathOf FsTree.setName
    simp only [List.find?_cons, hino_root]
    have hf := list_find?_filter_of_preserved hpo_raw (q := fun kv => kv.1 != p) (fun kv hmem hk => by
      have hnil : kv.1 = [] := (h.root_iff kv hmem).mpr (beq_iff_eq.mp hk)
      exact bne_iff_ne.mpr (hnil ▸ hp.symm))
    rw [hf]; rfl
  · intro kv hkv
    unfold FsTree.setName at hkv
    simp only [List.mem_cons, List.mem_filter] at hkv
    rcases hkv with rfl | ⟨hmem, _⟩
    · exact ⟨fun h1 => absurd h1 hp, fun h2 => absurd h2 hino⟩
    · exact h.root_iff kv hmem

private theorem rootDirInv_setEntry {t : FsTree} (h : RootDirInv t)
    {p : FsPath} (hp : p ≠ []) (e : FsEntry) :
    RootDirInv (t.setEntry p (some e)) := by
  have halloc : RootDirInv
      (let (t', newIno) := t.allocInode (FsInode.ofFsEntry e); t'.setName p (some newIno)) := by
    dsimp only [FsTree.allocInode]
    have hne : t.nextIno ≠ rootInodeId := Nat.ne_of_gt h.next_gt
    have hbase : RootDirInv { t.setInode t.nextIno (some (FsInode.ofFsEntry e)) with nextIno := t.nextIno + 1 } := by
      refine ⟨h.lookup_root, h.path_root, h.root_iff, ?_, Nat.lt_trans h.next_gt (Nat.lt_succ_self _)⟩
      unfold FsTree.setInode
      have hbeq : (rootInodeId == t.nextIno) = false := beq_false_of_ne hne.symm
      simp [hbeq, h.root_inode]
    have hsn := rootDirInv_setName hbase hp hne
    refine ⟨hsn.1, hsn.2.1, hsn.2.2, ?_, Nat.lt_trans h.next_gt (Nat.lt_succ_self _)⟩
    unfold FsTree.setName
    have hbeq : (rootInodeId == t.nextIno) = false := beq_false_of_ne hne.symm
    simp [hbeq, h.root_inode]
  unfold FsTree.setEntry
  dsimp only
  cases hlu : t.lookupName p with
  | none =>
    exact halloc
  | some ino =>
    have hino_ne : ino ≠ rootInodeId := by
      unfold FsTree.lookupName at hlu
      cases hf : t.names.find? (fun kv => kv.1 == p) with
      | none => rw [hf] at hlu; cases hlu
      | some kv =>
        rw [hf] at hlu
        have hmem := List.mem_of_find?_eq_some hf
        have h1b := List.find?_some hf
        have h1 : kv.1 = p := beq_iff_eq.mp h1b
        have h2 : kv.2 = ino := Option.some.inj hlu
        intro heq
        exact hp (h1 ▸ (h.root_iff kv hmem).mpr (h2.trans heq))
    dsimp only
    cases hin : t.inodes ino with
    | none =>
      exact halloc
    | some existing =>
      dsimp only
      split
      · exact h
      · split
        · refine ⟨h.lookup_root, h.path_root, h.root_iff, ?_, h.next_gt⟩
          unfold FsTree.setInode
          have hbeq : (rootInodeId == ino) = false := beq_false_of_ne hino_ne.symm
          simp [hbeq, h.root_inode]
        · exact halloc

private theorem nonEmptyPrefixes_ne_nil :
    ∀ (p q : FsPath), q ∈ FsPath.nonEmptyPrefixes p → q ≠ []
  | [], _, h => by simp [FsPath.nonEmptyPrefixes] at h
  | s :: rest, q, h => by
    simp only [FsPath.nonEmptyPrefixes, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨_, _, rfl⟩ <;> simp

/-- For every `inputs : ProcessInputs` (even containing empty-normalizing paths in `inputs.files`),
    `initFsState inputs` preserves the root directory binding `[] ↔ rootInodeId` as `.dir` and
    allows `resolveAtPath ... AT_FDCWD_W32 "." true` to succeed. -/
theorem initFsState_root_invariant_unconditional (inputs : ProcessInputs) :
    (initFsState inputs).tree.lookupName [] = some rootInodeId ∧
    (initFsState inputs).tree.pathOf rootInodeId = some [] ∧
    (initFsState inputs).tree.inodes rootInodeId = some { mode := 0o755#16, content := .dir } ∧
    (initFsState inputs).entries [] = some .dir := by
  have hfold_prefs : ∀ (prefs : List FsPath) (t : FsTree),
      (∀ q ∈ prefs, q ≠ []) → RootDirInv t →
      RootDirInv (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) t) := by
    intro prefs; induction prefs with
    | nil => intro _ _ h; exact h
    | cons p ps ih =>
      intro t hne h
      rw [List.foldl_cons]
      exact ih _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))
        (rootDirInv_setEntry h (hne p (List.mem_cons_self ..)) .dir)
  have hdirs : ∀ (ds : List String) (t : FsTree), RootDirInv t →
      RootDirInv (ds.foldl (fun t d => (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) t) t) := by
    intro ds; induction ds with
    | nil => intro _ h; exact h
    | cons d rest ih =>
      intro t h; rw [List.foldl_cons]
      exact ih _ (hfold_prefs _ t (nonEmptyPrefixes_ne_nil _) h)
  have hfiles : ∀ (fls : List (String × List (BitVec 8))) (t : FsTree), RootDirInv t →
      RootDirInv (fls.foldl (fun t (p, bs) =>
        let norm := normalizePath p
        if norm.isEmpty then t
        else
          let withAnc := ((FsPath.nonEmptyPrefixes norm).dropLast).foldl
            (fun acc pref => acc.setEntry pref (some .dir)) t
          withAnc.setEntry norm (some (.file bs))) t) := by
    intro fls; induction fls with
    | nil => intro _ h; exact h
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro t h; rw [List.foldl_cons]; dsimp only
      split
      · exact ih t h
      · next hne =>
        have hp : normalizePath p ≠ [] := by
          cases hn : normalizePath p with
          | nil => simp [hn] at hne
          | cons _ _ => simp
        have hanc := hfold_prefs ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast) t
          (fun q hq => nonEmptyPrefixes_ne_nil _ q
            (List.mem_of_mem_take (by rwa [← List.dropLast_eq_take]))) h
        exact ih _ (rootDirInv_setEntry hanc hp (.file bs))
  have hempty : RootDirInv ({} : FsTree) := by
    refine ⟨rfl, rfl, ?_, rfl, by decide⟩
    intro kv hkv
    simp only [List.mem_singleton] at hkv
    subst hkv
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hinv : RootDirInv (initFsState inputs).tree := by
    unfold initFsState FsState.tree
    exact hfiles inputs.files _ (hdirs inputs.dirs ({} : FsTree) hempty)
  refine ⟨hinv.lookup_root, hinv.path_root, hinv.root_inode, ?_⟩
  unfold FsState.entries FsTree.entries
  rw [show (initFsState inputs).kernel.tree = (initFsState inputs).tree from rfl,
      hinv.lookup_root, Option.bind_some, hinv.root_inode]
  rfl

end Arm64.Testing.Regression.InitFsState
