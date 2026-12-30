/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import LibsignalBinary.UntrustedSpecs.SignalSession.FsFoldDefs

public section

set_option autoImplicit false

/-!
# Pure `FsState` Fold Lemmas for `Process.initFsState`

Proves `FsTreeWf` preservation and `entries_setEntry` over the inode-backed `FsTree`, together with
`NoFiles.base`, `initFsState_entries`, `SameFiles.setEntry`, and fold congruence lemmas.
-/

namespace CryptoVerification.SignalSession

open Arm64

private theorem find?_filter_ne (xs : List (FsPath × InodeId)) {p q : FsPath} (hq : q ≠ p) :
    (xs.filter fun kv => kv.1 != p).find? (fun kv => kv.1 == q) =
      xs.find? (fun kv => kv.1 == q) := by
  induction xs with
  | nil => rfl
  | cons kv rest ih =>
    by_cases h1 : kv.1 = p
    · have hne : kv.1 ≠ q := by intro h; exact hq (h.symm.trans h1)
      have hb1 : (kv.1 != p) = false := by simp [h1]
      have hb2 : (kv.1 == q) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.filter_cons, hb1, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hb2]
      exact ih
    · have hb1 : (kv.1 != p) = true := by simp [h1]
      simp only [List.filter_cons, hb1, ↓reduceIte, List.find?_cons]
      cases kv.1 == q
      · exact ih
      · rfl

private theorem find?_filter_self (xs : List (FsPath × InodeId)) (p : FsPath) :
    (xs.filter fun kv => kv.1 != p).find? (fun kv => kv.1 == p) = none := by
  rw [List.find?_eq_none]
  intro kv hmem
  rw [List.mem_filter] at hmem
  intro hbeq
  have hp : kv.1 = p := eq_of_beq hbeq
  simp [hp] at hmem

private theorem mem_of_lookupName_eq_some {t : FsTree} {p : FsPath} {ino : InodeId}
    (h : t.lookupName p = some ino) : (p, ino) ∈ t.names := by
  unfold FsTree.lookupName at h
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨⟨p', ino'⟩, hfind, rfl⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hbeq := List.find?_some hfind
  dsimp only at hbeq
  have hp : p' = p := eq_of_beq hbeq
  simpa [hp] using hmem

private theorem ofFsEntry_content (e : FsEntry) : (FsInode.ofFsEntry e).content = e := by
  cases e <;> rfl

private theorem eq_dir_of_beq {e : FsEntry} (h : (e == .dir) = true) : e = .dir := by
  cases e <;> first | rfl | contradiction

private theorem lookupName_setInode (t : FsTree) (ino : InodeId) (inode : Option FsInode)
    (q : FsPath) : (t.setInode ino inode).lookupName q = t.lookupName q := rfl

private theorem lookupName_allocInode (t : FsTree) (inode : FsInode) (q : FsPath) :
    (t.allocInode inode).1.lookupName q = t.lookupName q := rfl

private theorem lookupName_setName_none (t : FsTree) (p q : FsPath) :
    (t.setName p none).lookupName q = if q = p then none else t.lookupName q := by
  unfold FsTree.setName FsTree.lookupName
  dsimp only
  split
  · rename_i hq
    subst hq
    rw [find?_filter_self]
    rfl
  · rename_i hq
    rw [find?_filter_ne t.names hq]

private theorem lookupName_setName_some (t : FsTree) (p q : FsPath) (ino : InodeId) :
    (t.setName p (some ino)).lookupName q = if q = p then some ino else t.lookupName q := by
  unfold FsTree.setName FsTree.lookupName
  dsimp only
  split
  · rename_i hq
    subst hq
    simp
  · rename_i hq
    have hne : (p == q) = false := beq_eq_false_iff_ne.mpr (Ne.symm hq)
    simp only [List.find?_cons, hne]
    rw [find?_filter_ne t.names hq]

private theorem FsTreeWf.setName_none {t : FsTree} (ht : FsTreeWf t) (p : FsPath) :
    FsTreeWf (t.setName p none) := by
  rcases ht with ⟨hlt, hinj, hnodup⟩
  refine ⟨?_, ?_, ?_⟩
  · intro kv hmem
    exact hlt kv (List.mem_filter.mp hmem).1
  · intro r₁ r₂ ino h₁ h₂
    exact hinj r₁ r₂ ino (List.mem_filter.mp h₁).1 (List.mem_filter.mp h₂).1
  · exact hnodup.sublist (List.Sublist.map Prod.fst List.filter_sublist)

private theorem FsTreeWf.allocInode_setName {t : FsTree} (ht : FsTreeWf t) (p : FsPath)
    (inode : FsInode) :
    FsTreeWf ((t.allocInode inode).1.setName p (some (t.allocInode inode).2)) := by
  rcases ht with ⟨hlt, hinj, hnodup⟩
  unfold FsTree.allocInode FsTree.setName
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro kv hmem
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact Nat.lt_succ_self t.nextIno
    · exact Nat.lt_trans (hlt kv (List.mem_filter.mp hmem).1) (Nat.lt_succ_self t.nextIno)
  · intro r₁ r₂ ino h₁ h₂
    rw [List.mem_cons] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
    · have hino : ino = t.nextIno := (Prod.mk.inj h₁).2
      have hlt' : ino < t.nextIno := hlt (r₂, ino) (List.mem_filter.mp h₂).1
      exact absurd hino (Nat.ne_of_lt hlt')
    · have hino : ino = t.nextIno := (Prod.mk.inj h₂).2
      have hlt' : ino < t.nextIno := hlt (r₁, ino) (List.mem_filter.mp h₁).1
      exact absurd hino (Nat.ne_of_lt hlt')
    · exact hinj r₁ r₂ ino (List.mem_filter.mp h₁).1 (List.mem_filter.mp h₂).1
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, hnodup.sublist (List.Sublist.map Prod.fst List.filter_sublist)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨kv, hkv, hp⟩
    rw [List.mem_filter] at hkv
    simp [hp] at hkv

private theorem entries_allocInode_setName {t : FsTree} (ht : FsTreeWf t) (p q : FsPath)
    (e : FsEntry) :
    ((t.allocInode (FsInode.ofFsEntry e)).1.setName p
        (some (t.allocInode (FsInode.ofFsEntry e)).2)).entries q =
      if q = p then some e else t.entries q := by
  unfold FsTree.entries
  rw [lookupName_setName_some]
  split
  · rename_i hq
    subst hq
    simp [FsTree.allocInode, FsTree.setName, ofFsEntry_content]
  · rw [lookupName_allocInode]
    simp only [FsTree.allocInode, FsTree.setName]
    cases hl : t.lookupName q with
    | none => rfl
    | some ino =>
      have hlt : ino < t.nextIno := ht.1 (q, ino) (mem_of_lookupName_eq_some hl)
      have hne : ino ≠ t.nextIno := Nat.ne_of_lt hlt
      simp [hne]

theorem FsTreeWf.base : FsTreeWf ({} : FsState).tree := by
  refine ⟨?_, ?_, ?_⟩
  · intro kv hmem
    change kv ∈ [([], rootInodeId)] at hmem
    rw [List.mem_singleton] at hmem
    subst hmem
    decide
  · intro p q ino hp hq
    change (p, ino) ∈ [([], rootInodeId)] at hp
    change (q, ino) ∈ [([], rootInodeId)] at hq
    rw [List.mem_singleton] at hp hq
    exact (Prod.mk.inj hp).1.trans (Prod.mk.inj hq).1.symm
  · change ([[]] : List FsPath).Nodup
    simp

theorem FsTreeWf.setEntry {t : FsTree} (ht : FsTreeWf t) (p : FsPath) (e : Option FsEntry) :
    FsTreeWf (t.setEntry p e) := by
  unfold FsTree.setEntry
  cases e with
  | none => exact ht.setName_none p
  | some e =>
    dsimp only
    cases hlp : t.lookupName p with
    | none => exact ht.allocInode_setName p (FsInode.ofFsEntry e)
    | some ino =>
      dsimp only
      cases hino : t.inodes ino with
      | none => exact ht.allocInode_setName p (FsInode.ofFsEntry e)
      | some existing =>
        dsimp only
        split
        · exact ht
        · split
          · exact ht
          · exact ht.allocInode_setName p (FsInode.ofFsEntry e)

theorem FsTreeWf.entries_setEntry {t : FsTree} (ht : FsTreeWf t) (p q : FsPath)
    (e : Option FsEntry) :
    (t.setEntry p e).entries q = if q = p then e else t.entries q := by
  unfold FsTree.setEntry
  cases e with
  | none =>
    unfold FsTree.entries
    rw [lookupName_setName_none]
    split
    · rfl
    · rfl
  | some e =>
    dsimp only
    cases hlp : t.lookupName p with
    | none => exact entries_allocInode_setName ht p q e
    | some ino =>
      dsimp only
      cases hino : t.inodes ino with
      | none => exact entries_allocInode_setName ht p q e
      | some existing =>
        dsimp only
        split
        · rename_i hdir
          rw [Bool.and_eq_true] at hdir
          have hec : existing.content = .dir := eq_dir_of_beq hdir.1
          have he : e = .dir := eq_dir_of_beq hdir.2
          split
          · rename_i hq
            subst hq
            simp [FsTree.entries, hlp, hino, hec, he]
          · rfl
        · split
          · unfold FsTree.entries
            rw [lookupName_setInode]
            unfold FsTree.setInode
            dsimp only
            split
            · rename_i hq
              subst hq
              simp [hlp]
            · rename_i hq
              cases hlq : t.lookupName q with
              | none => rfl
              | some ino' =>
                have hne_ino : ino' ≠ ino := by
                  intro heq
                  subst heq
                  exact hq (ht.2.1 q p ino' (mem_of_lookupName_eq_some hlq)
                    (mem_of_lookupName_eq_some hlp))
                simp [hne_ino]
          · exact entries_allocInode_setName ht p q e

theorem FsTreeWf.state_entries_setEntry {a : FsState} (ha : FsTreeWf a.tree) (p q : FsPath)
    (e : Option FsEntry) :
    (a.setEntry p e).entries q = if q = p then e else a.entries q :=
  ha.entries_setEntry p q e

theorem FsTreeWf.foldl_dir {a : FsState} (ha : FsTreeWf a.tree) (l : List FsPath) :
    FsTreeWf (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).tree := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih (ha.setEntry x (some .dir))

theorem FsTreeWf.dirsFold {a : FsState} (ha : FsTreeWf a.tree) (dirs : List String) :
    FsTreeWf (dirsFold dirs a).tree := by
  induction dirs generalizing a with
  | nil => exact ha
  | cons d ds ih => exact ih (ha.foldl_dir _)

theorem FsTreeWf.filesFold {a : FsState} (ha : FsTreeWf a.tree)
    (files : List (String × List (BitVec 8))) :
    FsTreeWf (filesFold files a).tree := by
  induction files generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    obtain ⟨p, bs⟩ := x
    unfold SignalSession.filesFold
    dsimp only [List.foldl]
    split
    · exact ih ha
    · exact ih ((ha.foldl_dir _).setEntry (normalizePath p) (some (.file bs)))

private theorem foldl_dir_tree (a : FsState) (l : List FsPath) :
    (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).tree =
      l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a.tree := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (a.setEntry x (some .dir))

private theorem dirsFold_tree (a : FsState) (dirs : List String) :
    (dirsFold dirs a).tree =
      dirs.foldl (fun t d => (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) t) a.tree := by
  induction dirs generalizing a with
  | nil => rfl
  | cons d ds ih =>
    change (dirsFold ds ((FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a)).tree = _
    rw [ih, foldl_dir_tree]; rfl

private theorem filesFold_tree (a : FsState) (files : List (String × List (BitVec 8))) :
    (filesFold files a).tree =
      files.foldl (fun t (p, bs) =>
        let norm := normalizePath p
        if norm.isEmpty then t
        else
          let withAnc := ((FsPath.nonEmptyPrefixes norm).dropLast).foldl
            (fun acc pref => acc.setEntry pref (some .dir)) t
          withAnc.setEntry norm (some (.file bs))) a.tree := by
  induction files generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, bs⟩ := x
    change (filesFold xs (if (normalizePath p).isEmpty then a
      else (((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setEntry
          (normalizePath p) (some (.file bs)))).tree = _
    dsimp only [List.foldl]
    split
    · exact ih a
    · rw [ih]
      congr 1
      change (((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast.foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).tree).setEntry
          (normalizePath p) (some (.file bs)) = _
      rw [foldl_dir_tree]

theorem initFsState_tree (i : Process.ProcessInputs) :
    (Process.initFsState i).tree = (filesFold i.files (dirsFold i.dirs {})).tree := by
  rw [filesFold_tree, dirsFold_tree]
  rfl

theorem FsTreeWf.initFsState (i : Process.ProcessInputs) :
    FsTreeWf (Process.initFsState i).tree := by
  rw [initFsState_tree]
  exact FsTreeWf.filesFold (FsTreeWf.dirsFold FsTreeWf.base i.dirs) i.files

theorem SameFiles.setEntry {a b : FsState} (ha : FsTreeWf a.tree) (hb : FsTreeWf b.tree)
    (h : SameFiles a b) (p : FsPath) (e : Option FsEntry) :
    SameFiles (a.setEntry p e) (b.setEntry p e) := by
  intro q
  rw [ha.state_entries_setEntry, hb.state_entries_setEntry]
  split
  · rfl
  · exact h q

theorem NoFiles.base : NoFiles ({} : FsState) := by
  intro q
  cases q <;> rfl

/-- The loaded file system is the files fold over the directories fold. -/
theorem initFsState_entries (i : Process.ProcessInputs) (q : FsPath)
    (_hq : q ∉ stdioPaths.map normalizePath) :
    (Process.initFsState i).entries q = (filesFold i.files (dirsFold i.dirs {})).entries q := by
  change (Process.initFsState i).tree.entries q = (filesFold i.files (dirsFold i.dirs {})).tree.entries q
  rw [initFsState_tree]

/-! ## Fold Congruence Lemmas -/

section MoveCompat
private theorem SameFiles.foldl_dir {a b : FsState} (ha : FsTreeWf a.tree) (hb : FsTreeWf b.tree)
    (h : SameFiles a b) (l : List FsPath) :
    SameFiles (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a)
      (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) b) := by
  induction l generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    exact ih (ha.setEntry x (some .dir)) (hb.setEntry x (some .dir)) (h.setEntry ha hb x (some .dir))

theorem SameFiles.filesFold_same {a b : FsState} (ha : FsTreeWf a.tree) (hb : FsTreeWf b.tree)
    (h : SameFiles a b) (l : List (String × List (BitVec 8))) :
    SameFiles (filesFold l a) (filesFold l b) := by
  induction l generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨p, bs⟩ := x
    unfold SignalSession.filesFold
    dsimp only [List.foldl]
    split
    · exact ih ha hb h
    · exact ih
        ((ha.foldl_dir _).setEntry (normalizePath p) (some (.file bs)))
        ((hb.foldl_dir _).setEntry (normalizePath p) (some (.file bs)))
        ((h.foldl_dir ha hb _).setEntry (ha.foldl_dir _) (hb.foldl_dir _) _ _)

end MoveCompat

end CryptoVerification.SignalSession
