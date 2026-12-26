/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.UntrustedSpecs.SignalSession.FilesExtParityDefs
public import LibsignalBinary.Proofs.SpecLemmas.FsFold -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run
public section

set_option autoImplicit false

namespace LibsignalBinary.Proofs.SignalSession.Cli.Parity

open Arm64 Arm64.Process
open CryptoVerification.SignalSession

export LibsignalBinary.UntrustedSpecs.SignalSession (
  FilesVisibleRaw InputsEquivRaw LoadableFile
)

theorem loadState_error_of_not_loadable_files {elf : ElfImage} {i : Inputs}
    (hbad : ¬ ∀ f ∈ i.files, LoadableFile f) :
    ∃ msg, elf.loadState (cliProcessInputs i) = .error msg := by
  have hany : ((cliProcessInputs i).files.any fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = true := by
    rw [List.any_eq_true]
    exact Classical.byContradiction fun hno => hbad fun ⟨p, bs⟩ hf =>
      ⟨⟨by cases h : hasLeadingSlash p
           · rfl
           · exact False.elim (hno ⟨(p, bs), hf, by simp only [h, Bool.true_or]⟩),
        by cases h : hasDotDot p
           · rfl
           · exact False.elim (hno ⟨(p, bs), hf, by simp only [h, Bool.or_true, Bool.true_or]⟩)⟩,
       Classical.byContradiction fun hlen =>
         hno ⟨(p, bs), hf, by simp only [hlen, decide_false, Bool.not_false, Bool.or_true]⟩⟩
  unfold ElfImage.loadState
  by_cases hwf : (!elf.WellFormed) = true
  · simp only [hwf, ↓reduceIte]; exact ⟨_, rfl⟩
  · by_cases hd : ((cliProcessInputs i).dirs.any fun d => hasLeadingSlash d || hasDotDot d) = true
    · simp only [hwf, hd, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
    · rw [hany]; simp only [hwf, hd, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩

/-! ## Canonical `FsPath` Round-Trip and Prefix Characterization -/

private def CanonSeg (seg : String) : Bool :=
  !seg.isEmpty && seg != "." && decide ('/' ∉ seg.toList)

private def CanonPath (q : FsPath) : Prop :=
  ∀ seg ∈ q, CanonSeg seg = true

set_option linter.auxLemma false in
private theorem splitSlash_go_cons_ne_feb4b3 {c : Char} (cur rest : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: rest) = AsmCore.splitSlash.go (c :: cur) rest := by
  delta AsmCore.splitSlash.go AsmCore.splitSlash.go._f AsmCore.splitSlash.go.match_1
  dsimp only [List.brecOn, List.brecOn.go, List.casesOn]
  split_ifs with h
  · exact absurd h hc
  · rfl

private theorem splitSlash_go_no_slash :
    ∀ (cs cur : List Char), '/' ∉ cur → ∀ seg ∈ AsmCore.splitSlash.go cur cs, '/' ∉ seg.toList
  | [], cur, hcur, seg, hseg => by
    change seg ∈ [String.ofList cur.reverse] at hseg
    rw [List.mem_singleton] at hseg
    subst hseg; rw [String.toList_ofList, List.mem_reverse]; exact hcur
  | c :: cs, cur, hcur, seg, hseg => by
    by_cases hc : c = '/'
    · subst hc
      change seg ∈ String.ofList cur.reverse :: AsmCore.splitSlash.go [] cs at hseg
      rcases List.mem_cons.mp hseg with rfl | hrest
      · rw [String.toList_ofList, List.mem_reverse]; exact hcur
      · exact splitSlash_go_no_slash cs [] (by simp) seg hrest
    · rw [splitSlash_go_cons_ne_feb4b3 cur cs hc] at hseg
      exact splitSlash_go_no_slash cs (c :: cur)
        (by simp [List.mem_cons, Ne.symm hc, hcur]) seg hseg

private theorem canonPath_normalizePath (p : String) : CanonPath (normalizePath p) := by
  intro seg hseg
  unfold normalizePath splitSlash at hseg
  rw [List.mem_filter] at hseg
  have hns := splitSlash_go_no_slash p.toList [] (by simp) seg hseg.1
  simp [CanonSeg, hseg.2, hns]

private theorem splitSlash_go_append_nil :
    ∀ (cs cur : List Char), '/' ∉ cs →
      AsmCore.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)]
  | [], cur, _ => by rw [List.append_nil]; rfl
  | c :: cs, cur, hcs => by
    have hc : c ≠ '/' := fun h => hcs (h ▸ List.mem_cons_self ..)
    have hcs' : '/' ∉ cs := fun h => hcs (List.mem_cons_of_mem _ h)
    rw [splitSlash_go_cons_ne_feb4b3 cur cs hc, splitSlash_go_append_nil cs (c :: cur) hcs']
    simp [List.reverse_cons, List.append_assoc]

theorem splitSlash_go_append_slash :
    ∀ (cs cur rest : List Char), '/' ∉ cs →
      AsmCore.splitSlash.go cur (cs ++ '/' :: rest) =
        String.ofList (cur.reverse ++ cs) :: AsmCore.splitSlash.go [] rest
  | [], cur, rest, _ => by rw [List.nil_append, List.append_nil]; rfl
  | c :: cs, cur, rest, hcs => by
    have hc : c ≠ '/' := fun h => hcs (h ▸ List.mem_cons_self ..)
    have hcs' : '/' ∉ cs := fun h => hcs (List.mem_cons_of_mem _ h)
    rw [List.cons_append, splitSlash_go_cons_ne_feb4b3 cur _ hc,
        splitSlash_go_append_slash cs (c :: cur) rest hcs']
    simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_joinSlashChars :
    ∀ (q : FsPath), q ≠ [] → CanonPath q →
      AsmCore.splitSlash.go [] (joinSlashChars (q.map String.toList)) = q
  | [], hne, _ => absurd rfl hne
  | [seg], _, hcan => by
    have hseg := hcan seg (List.mem_singleton.mpr rfl); unfold CanonSeg at hseg
    have hns : '/' ∉ seg.toList := (Bool.and_eq_true_iff.mp hseg).2 |> of_decide_eq_true
    simp only [List.map_cons, List.map_nil, joinSlashChars]
    rw [splitSlash_go_append_nil seg.toList [] hns]; simp [String.ofList_toList]
  | seg :: seg2 :: rest, _, hcan => by
    have hseg := hcan seg (List.mem_cons_self ..); unfold CanonSeg at hseg
    have hns : '/' ∉ seg.toList := (Bool.and_eq_true_iff.mp hseg).2 |> of_decide_eq_true
    have hcan' : CanonPath (seg2 :: rest) := fun x hx =>
      hcan x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, joinSlashChars]
    rw [splitSlash_go_append_slash seg.toList [] _ hns, List.reverse_nil, List.nil_append,
        String.ofList_toList]
    change seg :: AsmCore.splitSlash.go [] (joinSlashChars ((seg2 :: rest).map String.toList)) =
      seg :: seg2 :: rest
    rw [splitSlash_go_joinSlashChars (seg2 :: rest) (by simp) hcan']

private theorem normalizePath_toPathString_of_canon {q : FsPath}
    (hcan : CanonPath q) (hne : q ≠ []) :
    normalizePath q.toPathString = q := by
  cases q with
  | nil => exact absurd rfl hne
  | cons seg rest =>
    unfold FsPath.toPathString normalizePath splitSlash
    rw [String.toList_ofList, splitSlash_go_joinSlashChars (seg :: rest) hne hcan]
    apply List.filter_eq_self.mpr
    intro x hx
    have hc := hcan x hx
    unfold CanonSeg at hc
    simp only [Bool.and_eq_true] at hc
    simp [hc.1]

private theorem nonEmptyPrefixes_nil : FsPath.nonEmptyPrefixes [] = [] := rfl
private theorem nonEmptyPrefixes_cons (s : String) (tl : FsPath) :
    FsPath.nonEmptyPrefixes (s :: tl) = [s] :: (FsPath.nonEmptyPrefixes tl).map (s :: ·) := rfl

private theorem mem_nonEmptyPrefixes :
    ∀ {q p : FsPath}, q ∈ FsPath.nonEmptyPrefixes p ↔ q ≠ [] ∧ q <+: p
  | q, [] => by simp [nonEmptyPrefixes_nil]
  | [], s :: rest => by simp [nonEmptyPrefixes_cons]
  | t :: qs, s :: rest => by
    simp only [nonEmptyPrefixes_cons, List.mem_cons, List.mem_map, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, List.cons_prefix_cons]
    constructor
    · rintro (h | ⟨r, hr, hcons⟩)
      · injection h with ht hqs; subst ht hqs; exact ⟨rfl, List.nil_prefix⟩
      · injection hcons with ht hqs; subst ht hqs
        exact ⟨rfl, (mem_nonEmptyPrefixes.mp hr).2⟩
    · rintro ⟨rfl, hpref⟩
      cases qs with
      | nil => exact Or.inl rfl
      | cons u us =>
        exact Or.inr ⟨u :: us, mem_nonEmptyPrefixes.mpr ⟨by simp, hpref⟩, rfl⟩

private theorem dropLast_concat {α : Type} : ∀ (l : List α) (x : α), (l ++ [x]).dropLast = l
  | [], _ => rfl
  | y :: ys, x => by
    have hne : ys ++ [x] ≠ [] := by simp
    simp [List.cons_append, List.dropLast_cons_of_ne_nil hne, dropLast_concat ys x]

private theorem nonEmptyPrefixes_eq_dropLast_append :
    ∀ {p : FsPath}, p ≠ [] →
      FsPath.nonEmptyPrefixes p = (FsPath.nonEmptyPrefixes p).dropLast ++ [p]
  | [], hp => absurd rfl hp
  | [s], _ => rfl
  | s :: t :: rest, _ => by
    have ih := nonEmptyPrefixes_eq_dropLast_append (p := t :: rest) (by simp)
    have hne : (FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·) ≠ [] := by rw [ih]; simp
    rw [nonEmptyPrefixes_cons s (t :: rest), List.dropLast_cons_of_ne_nil hne]
    conv_lhs => rw [ih]
    conv_rhs => rw [ih]
    rw [List.map_append, List.map_singleton, dropLast_concat]
    rfl

private theorem length_lt_of_mem_dropLast_nonEmptyPrefixes :
    ∀ {q p : FsPath}, q ∈ (FsPath.nonEmptyPrefixes p).dropLast → q.length < p.length
  | _, [], h => by simp [nonEmptyPrefixes_nil] at h
  | _, [_], h => by simp [nonEmptyPrefixes_cons, nonEmptyPrefixes_nil] at h
  | q, s :: t :: rest, h => by
    have ih_eq := nonEmptyPrefixes_eq_dropLast_append (p := t :: rest) (by simp)
    have hne : (FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·) ≠ [] := by rw [ih_eq]; simp
    have hsub : ((FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)).dropLast =
        ((FsPath.nonEmptyPrefixes (t :: rest)).dropLast).map (s :: ·) := by
      conv_lhs => rw [ih_eq]
      rw [List.map_append, List.map_singleton, dropLast_concat]
    rw [nonEmptyPrefixes_cons s (t :: rest), List.dropLast_cons_of_ne_nil hne, hsub,
        List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨r, hr, rfl⟩
    · simp
    · have hlt := length_lt_of_mem_dropLast_nonEmptyPrefixes hr
      simp only [List.length_cons] at hlt ⊢; omega

private theorem mem_dropLast_nonEmptyPrefixes {q p : FsPath} :
    q ∈ (FsPath.nonEmptyPrefixes p).dropLast ↔ q ≠ [] ∧ q <+: p ∧ q ≠ p := by
  by_cases hp : p = []
  · subst hp; simp [nonEmptyPrefixes_nil]
  · constructor
    · intro hq
      have hlen := length_lt_of_mem_dropLast_nonEmptyPrefixes hq
      have hmem : q ∈ FsPath.nonEmptyPrefixes p := by
        rw [nonEmptyPrefixes_eq_dropLast_append hp]; exact List.mem_append_left _ hq
      obtain ⟨hne, hpref⟩ := mem_nonEmptyPrefixes.mp hmem
      exact ⟨hne, hpref, fun he => by subst he; omega⟩
    · rintro ⟨hne, hpref, hne_p⟩
      have hmem : q ∈ FsPath.nonEmptyPrefixes p := mem_nonEmptyPrefixes.mpr ⟨hne, hpref⟩
      rw [nonEmptyPrefixes_eq_dropLast_append hp, List.mem_append, List.mem_singleton] at hmem
      exact hmem.resolve_right hne_p

/-! ## `initFsState` Entries & Field Parity Under `InputsEquivRaw` and `FilesVisibleRaw`

Under `arm64-semantics v0.92.0`'s inode-backed `FsTree`, `FsTree.setEntry` allocates sequential
inode IDs and prepends `(path, ino)` to `tree.names` in insertion order, so reordered equivalent
`files` lists produce distinct `FsTree` values (e.g., `[("a", [1]), ("b", [2])]` vs.
`[("b", [2]), ("a", [1])]`). Consequently, literal `initFsState` / `loadState` equality does not
hold; instead we prove derived `.entries` equality, exact non-`tree` field equality, default POSIX
inode modes, and `loadState` parity up to `os.fs.tree`. -/

private def HasFile (fs : FsState) (q : FsPath) : Prop :=
  ∃ bs, fs.entries q = some (.file bs)

private theorem hasFile_iff_fileOfEntry {fs : FsState} {q : FsPath} :
    HasFile fs q ↔ (fileOfEntry (fs.entries q)).isSome := by
  rcases h : fs.entries q with _ | e
  · simp [HasFile, fileOfEntry, h]
  · cases e <;> simp [HasFile, fileOfEntry, h]

private structure FoldInv (a fs : FsState) : Prop where
  wf          : FsTreeWf fs.tree
  dir_or_file : ∀ q e, fs.entries q = some e → e = .dir ∨ ∃ bs, e = .file bs
  some_imp    : ∀ q, (fs.entries q).isSome → a.entries q ≠ none ∨ ∃ r, q <+: r ∧ HasFile fs r
  base_some   : ∀ q, a.entries q ≠ none → (fs.entries q).isSome
  pref_some   : ∀ q r, q ≠ [] → q <+: r → HasFile fs r → (fs.entries q).isSome
  file_vis    : ∀ q, HasFile fs q → CanonPath q ∧ q ≠ [] ∧ q ∉ stdioPaths.map normalizePath

private theorem foldl_dir_entries {fs : FsState} (hwf : FsTreeWf fs.tree) (l : List FsPath)
    (q : FsPath) :
    (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries q =
      if q ∈ l then some .dir else fs.entries q := by
  induction l generalizing fs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (FsTreeWf.setEntry hwf x (some .dir)), FsTreeWf.state_entries_setEntry hwf]
    by_cases hqx : q = x
    · subst hqx; simp
    · simp [hqx]

private theorem dirsFold_dir_or_file (dirs : List String) :
    ∀ q e, (dirsFold dirs {}).entries q = some e → e = .dir := by
  suffices ∀ (a : FsState), FsTreeWf a.tree →
      (∀ q e, a.entries q = some e → e = .dir) →
      ∀ q e, (dirsFold dirs a).entries q = some e → e = .dir by
    apply this {} FsTreeWf.base
    intro q e h
    by_cases hq : q = []
    · subst hq
      have hroot : ({} : FsState).entries [] = some .dir := by decide
      rw [hroot] at h; exact (Option.some.inj h).symm
    · have hne : ([] == q) = false := beq_false_of_ne (Ne.symm hq)
      simp [FsState.entries, FsTree.entries, FsTree.lookupName, List.find?, hne] at h
  unfold dirsFold
  induction dirs with
  | nil => intro a _ ha; exact ha
  | cons d ds ih =>
    intro a ha hdir
    simp only [List.foldl_cons]
    apply ih _ (FsTreeWf.foldl_dir ha _)
    intro q e hq
    rw [foldl_dir_entries ha] at hq
    by_cases hm : q ∈ FsPath.nonEmptyPrefixes (normalizePath d)
    · simp only [hm, ↓reduceIte, Option.some.injEq] at hq; exact hq.symm
    · simp only [hm, ↓reduceIte] at hq; exact hdir q e hq

private theorem foldInv_base (dirs : List String) :
    FoldInv (dirsFold dirs {}) (dirsFold dirs {}) where
  wf := FsTreeWf.dirsFold FsTreeWf.base dirs
  dir_or_file := fun q e h => Or.inl (dirsFold_dir_or_file dirs q e h)
  some_imp := fun _ hs => Or.inl (Option.isSome_iff_ne_none.mp hs)
  base_some := fun _ hn => Option.isSome_iff_ne_none.mpr hn
  pref_some := fun _ r _ _ ⟨bs, hbs⟩ => by
    have hno : fileOfEntry ((dirsFold dirs {}).entries r) = none := NoFiles.dirsFold_none dirs r
    rw [hbs] at hno; cases hno
  file_vis := fun r ⟨bs, hbs⟩ => by
    have hno : fileOfEntry ((dirsFold dirs {}).entries r) = none := NoFiles.dirsFold_none dirs r
    rw [hbs] at hno; cases hno

private theorem dirsFold_root_ne_none (dirs : List String) :
    (dirsFold dirs {}).entries [] ≠ none := by
  suffices ∀ a : FsState, FsTreeWf a.tree → a.entries [] ≠ none →
      (dirsFold dirs a).entries [] ≠ none from
    this {} FsTreeWf.base (by decide)
  unfold dirsFold
  induction dirs with
  | nil => intro a _ ha; exact ha
  | cons d ds ih =>
    intro a hwf ha
    simp only [List.foldl_cons]
    apply ih _ (FsTreeWf.foldl_dir hwf _)
    rw [foldl_dir_entries hwf]
    split <;> [simp; exact ha]

private theorem foldInv_step {a fs : FsState} {p : String} {bs : List (BitVec 8)}
    (hinv : FoldInv a fs)
    (hp_ne : normalizePath p ≠ [])
    (hp_nstd : normalizePath p ∉ stdioPaths.map normalizePath) :
    FoldInv a
      ((((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))) := by
  let p₀ := normalizePath p
  let withAnc := ((FsPath.nonEmptyPrefixes p₀).dropLast).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs
  let fs' := withAnc.setFile p (some (.file bs))
  have hwf_anc : FsTreeWf withAnc.tree := FsTreeWf.foldl_dir hinv.wf _
  have hent : ∀ q, fs'.entries q =
      if q = p₀ then some (.file bs)
      else if q ≠ [] ∧ q <+: p₀ then some .dir
      else fs.entries q := by
    intro q
    change (withAnc.setEntry p₀ (some (.file bs))).entries q = _
    rw [FsTreeWf.state_entries_setEntry hwf_anc p₀ q (some (.file bs))]
    rw [foldl_dir_entries hinv.wf]
    simp only [mem_dropLast_nonEmptyPrefixes]
    by_cases hqp : q = p₀
    · simp [hqp]
    · by_cases hpr : q ≠ [] ∧ q <+: p₀
      · simp [hqp, hpr.1, hpr.2]
      · simp [hqp, hpr]
  have hp_file : HasFile fs' p₀ := ⟨bs, by rw [hent p₀]; simp⟩
  have hfile_iff : ∀ r, HasFile fs' r ↔ r = p₀ ∨ (¬ (r ≠ [] ∧ r <+: p₀) ∧ HasFile fs r) := by
    intro r
    by_cases hrp : r = p₀
    · subst hrp; simp [hp_file]
    · by_cases hpr : r ≠ [] ∧ r <+: p₀
      · simp [HasFile, hent r, hrp, hpr.1, hpr.2]
      · simp [HasFile, hent r, hrp, hpr]
  refine ⟨FsTreeWf.setEntry hwf_anc p₀ (some (.file bs)), ?_, ?_, ?_, ?_, ?_⟩
  · intro q e hqe
    change fs'.entries q = some e at hqe
    rw [hent q] at hqe
    by_cases hqp : q = p₀
    · simp only [hqp, ↓reduceIte, Option.some.injEq] at hqe
      exact Or.inr ⟨bs, hqe.symm⟩
    · by_cases hpr : q ≠ [] ∧ q <+: p₀
      · simp [hqp, hpr.1, hpr.2] at hqe
        exact Or.inl hqe.symm
      · simp only [hqp, hpr, ↓reduceIte] at hqe
        exact hinv.dir_or_file q e hqe
  · intro q hsome
    change (fs'.entries q).isSome = true at hsome
    by_cases hpr : q ≠ [] ∧ q <+: p₀
    · exact Or.inr ⟨p₀, hpr.2, hp_file⟩
    · have hqp : q ≠ p₀ := fun he => hpr ⟨he ▸ hp_ne, he ▸ List.prefix_refl _⟩
      rw [hent q] at hsome
      simp only [hqp, hpr, ↓reduceIte] at hsome
      rcases hinv.some_imp q hsome with ha | ⟨r, hqr, hrf⟩
      · exact Or.inl ha
      · by_cases hrp0 : r <+: p₀
        · exact Or.inr ⟨p₀, hqr.trans hrp0, hp_file⟩
        · exact Or.inr ⟨r, hqr, (hfile_iff r).mpr (Or.inr ⟨fun h => hrp0 h.2, hrf⟩)⟩
  · intro q ha
    change (fs'.entries q).isSome = true
    rw [hent q]
    by_cases hqp : q = p₀
    · simp [hqp]
    · by_cases hpr : q ≠ [] ∧ q <+: p₀
      · simp [hqp, hpr.1, hpr.2]
      · simp [hqp, hpr, hinv.base_some q ha]
  · intro q r hq_ne hqr hrf
    change (fs'.entries q).isSome = true
    rw [hent q]
    by_cases hqp0 : q <+: p₀
    · by_cases hqp : q = p₀
      · simp [hqp]
      · simp [hqp, hq_ne, hqp0]
    · rcases (hfile_iff r).mp hrf with rfl | ⟨_, hrf_old⟩
      · exact absurd hqr hqp0
      · have hqp : q ≠ p₀ := fun he => hqp0 (he ▸ List.prefix_refl _)
        have hpr : ¬ (q ≠ [] ∧ q <+: p₀) := fun h => hqp0 h.2
        simp [hqp, hpr, hinv.pref_some q r hq_ne hqr hrf_old]
  · intro q hqf
    rcases (hfile_iff q).mp hqf with rfl | ⟨_, hqf_old⟩
    · exact ⟨canonPath_normalizePath p, hp_ne, hp_nstd⟩
    · exact hinv.file_vis q hqf_old

private theorem foldInv_filesFold (dirs : List String) (files : List (String × List (BitVec 8)))
    (hvis : FilesVisibleRaw files) :
    FoldInv (dirsFold dirs {}) (filesFold files (dirsFold dirs {})) := by
  suffices ∀ (fs : FsState), FoldInv (dirsFold dirs {}) fs →
      FoldInv (dirsFold dirs {}) (filesFold files fs) from
    this _ (foldInv_base dirs)
  induction files with
  | nil => intro fs h; exact h
  | cons f fs_tl ih =>
    intro fs h
    obtain ⟨hp_ne, hp_nstd⟩ := hvis f (List.mem_cons_self ..)
    have hvis' : FilesVisibleRaw fs_tl := fun x hx => hvis x (List.mem_cons_of_mem _ hx)
    have hne_empty : (normalizePath f.1).isEmpty = false := by
      cases hnp : normalizePath f.1 with
      | nil => exact absurd hnp hp_ne
      | cons _ _ => rfl
    have hstep := foldInv_step (bs := f.2) h hp_ne hp_nstd
    unfold filesFold
    simp only [List.foldl_cons, hne_empty, Bool.false_eq_true, ↓reduceIte]
    exact ih hvis' _ hstep

private theorem foldl_dir_eq_with_tree (l : List FsPath) (b : FsState) :
    l.foldl (fun acc pref => acc.setEntry pref (some .dir)) b =
      { b with tree := (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) b).tree } := by
  induction l generalizing b with
  | nil => cases b; rfl
  | cons pref xs ih =>
    have h := ih (b.setEntry pref (some .dir))
    cases b; exact h

private theorem dirsFold_eq_with_tree (dirs : List String) (a : FsState) :
    dirsFold dirs a = { a with tree := (dirsFold dirs a).tree } := by
  induction dirs generalizing a with
  | nil => cases a; rfl
  | cons d ds ih =>
    let step := (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a
    have hstep : step = { a with tree := step.tree } :=
      foldl_dir_eq_with_tree (FsPath.nonEmptyPrefixes (normalizePath d)) a
    have htail := ih step
    show dirsFold ds step = { a with tree := (dirsFold ds step).tree }
    rw [htail, hstep]

private theorem filesFold_eq_with_tree (files : List (String × List (BitVec 8))) (a : FsState) :
    filesFold files a = { a with tree := (filesFold files a).tree } := by
  induction files generalizing a with
  | nil => cases a; rfl
  | cons f fs ih =>
    cases hempty : (normalizePath f.1).isEmpty
    · let withAnc := ((FsPath.nonEmptyPrefixes (normalizePath f.1)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a
      let step := withAnc.setEntry (normalizePath f.1) (some (.file f.2))
      have hstep : step = { a with tree := step.tree } := by
        have ha : withAnc = { a with tree := withAnc.tree } :=
          foldl_dir_eq_with_tree ((FsPath.nonEmptyPrefixes (normalizePath f.1)).dropLast) a
        dsimp only [step, FsState.setEntry]
        conv_lhs => rw [ha]
      have htail := ih step
      unfold filesFold
      simp only [List.foldl_cons, hempty, Bool.false_eq_true, ↓reduceIte]
      change filesFold fs step = { a with tree := (filesFold fs step).tree }
      rw [htail, hstep]
    · unfold filesFold
      simp only [List.foldl_cons, hempty, ↓reduceIte]
      exact ih a

private theorem fileOfEntry_filesFold_eq_filesOf (dirs : List String)
    (files : List (String × List (BitVec 8))) {q : FsPath}
    (hcan : CanonPath q) (hne : q ≠ []) (hnstd : q ∉ stdioPaths.map normalizePath) :
    fileOfEntry ((filesFold files (dirsFold dirs {})).entries q) = filesOf files q.toPathString := by
  have hnorm := normalizePath_toPathString_of_canon hcan hne
  have hv := congrFun (fsView_initFsState { dirs := dirs, files := files }) q.toPathString
  unfold fsView at hv
  simp only [hnorm, hnstd, ↓reduceIte] at hv
  have hempty : q.isEmpty = false := by cases q with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp only [FsState.files, FsState.getEntry, FsTree.getEntry, hnorm, hempty,
    Bool.false_eq_true, ↓reduceIte] at hv
  rw [show (Arm64.Process.initFsState { dirs := dirs, files := files }).tree.entries q =
      (Arm64.Process.initFsState { dirs := dirs, files := files }).entries q from rfl] at hv
  rw [initFsState_entries { dirs := dirs, files := files } q hnstd] at hv
  exact hv

private theorem filesFold_entries_eq_of_filesOf_eq (dirs : List String)
    {f₁ f₂ : List (String × List (BitVec 8))}
    (hfiles : ∀ p, filesOf f₁ p = filesOf f₂ p)
    (hvis : FilesVisibleRaw f₁) (hvis' : FilesVisibleRaw f₂) :
    (filesFold f₁ (dirsFold dirs {})).entries = (filesFold f₂ (dirsFold dirs {})).entries := by
  let a := dirsFold dirs {}
  let fs₁ := filesFold f₁ a; let fs₂ := filesFold f₂ a
  have hinv₁ : FoldInv a fs₁ := foldInv_filesFold dirs f₁ hvis
  have hinv₂ : FoldInv a fs₂ := foldInv_filesFold dirs f₂ hvis'
  have hsame : SameFiles fs₁ fs₂ := fun q => by
    by_cases hq : CanonPath q ∧ q ≠ [] ∧ q ∉ stdioPaths.map normalizePath
    · rw [fileOfEntry_filesFold_eq_filesOf dirs f₁ hq.1 hq.2.1 hq.2.2,
          fileOfEntry_filesFold_eq_filesOf dirs f₂ hq.1 hq.2.1 hq.2.2, hfiles q.toPathString]
    · have hn1 : ¬ HasFile fs₁ q := fun hf => hq (hinv₁.file_vis q hf)
      have hn2 : ¬ HasFile fs₂ q := fun hf => hq (hinv₂.file_vis q hf)
      rw [hasFile_iff_fileOfEntry, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hn1 hn2
      rw [hn1, hn2]
  have hhas : ∀ r, HasFile fs₁ r ↔ HasFile fs₂ r := fun r => by
    rw [hasFile_iff_fileOfEntry, hasFile_iff_fileOfEntry, hsame r]
  have hisSome : ∀ q, (fs₁.entries q).isSome = (fs₂.entries q).isSome := fun q => by
    apply Bool.eq_iff_iff.mpr
    by_cases hq0 : q = []
    · subst hq0; exact ⟨fun _ => hinv₂.base_some [] (dirsFold_root_ne_none dirs),
        fun _ => hinv₁.base_some [] (dirsFold_root_ne_none dirs)⟩
    · exact ⟨fun hs1 => (hinv₁.some_imp q hs1).elim (hinv₂.base_some q)
        (fun ⟨r, hqr, hrf⟩ => hinv₂.pref_some q r hq0 hqr ((hhas r).mp hrf)),
        fun hs2 => (hinv₂.some_imp q hs2).elim (hinv₁.base_some q)
        (fun ⟨r, hqr, hrf⟩ => hinv₁.pref_some q r hq0 hqr ((hhas r).mpr hrf))⟩
  exact funext fun q => by
    have hf := hsame q; have hs := hisSome q
    rcases h1 : fs₁.entries q with _ | e₁ <;> rcases h2 : fs₂.entries q with _ | e₂
    · rfl
    · simp [h1, h2] at hs
    · simp [h1, h2] at hs
    · rcases hinv₁.dir_or_file q e₁ h1 with rfl | ⟨bs₁, rfl⟩ <;>
        rcases hinv₂.dir_or_file q e₂ h2 with rfl | ⟨bs₂, rfl⟩ <;>
        simp [h1, h2, fileOfEntry] at hf ⊢
      exact hf

/-- Under `InputsEquivRaw i i'`, `FilesVisibleRaw i.files`, and `FilesVisibleRaw i'.files`,
`initFsState` produces identical path-to-entry lookup maps (`entries`). -/
theorem initFsState_entries_eq_of_inputsEquiv_of_visible {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files) :
    (Arm64.Process.initFsState (cliProcessInputs i)).entries =
      (Arm64.Process.initFsState (cliProcessInputs i')).entries := by
  obtain ⟨_, hdirs, _, hfiles⟩ := heq
  have hent := filesFold_entries_eq_of_filesOf_eq i.dirs hfiles hvis hvis'
  have hfold : ∀ inp : ProcessInputs,
      (Arm64.Process.initFsState inp).entries =
        (filesFold inp.files (dirsFold inp.dirs {})).entries := fun inp => by
    unfold Arm64.Process.initFsState filesFold dirsFold
    rfl
  rw [hfold, hfold]
  dsimp only [cliProcessInputs, processInputs]
  rw [← hdirs]
  exact hent

/-- Under `InputsEquivRaw i i'`, `initFsState` produces identical non-`tree` fields (`umask`, `cwd`,
`stdin`, `stdinQueue`, `stdinPos`, stdio kinds/flags/closed mask, `ttyWinsize`, `ttyTermios`, and
`fds`). -/
theorem initFsState_fields_eq_of_inputsEquiv {i i' : Inputs}
    (heq : InputsEquivRaw i i') :
    Arm64.Process.initFsState (cliProcessInputs i) =
      { Arm64.Process.initFsState (cliProcessInputs i') with
        tree := (Arm64.Process.initFsState (cliProcessInputs i)).tree } := by
  obtain ⟨_, _, hstdin, _⟩ := heq
  have h1 : filesFold i.files (dirsFold i.dirs {}) =
      { ({} : FsState) with tree := (filesFold i.files (dirsFold i.dirs {})).tree } := by
    rw [filesFold_eq_with_tree, dirsFold_eq_with_tree]
  have h2 : filesFold i'.files (dirsFold i'.dirs {}) =
      { ({} : FsState) with tree := (filesFold i'.files (dirsFold i'.dirs {})).tree } := by
    rw [filesFold_eq_with_tree, dirsFold_eq_with_tree]
  unfold Arm64.Process.initFsState cliProcessInputs processInputs
  change (let withFiles := filesFold i.files (dirsFold i.dirs {})
    let fs1 := withFiles.setFd 0#64 (some { accMode := .rdonly, append := false, offset := 0, kind := .stdio })
    let fs2 := fs1.setFd 1#64 (some { accMode := .wronly, append := false, offset := 0, kind := .stdio })
    { (fs2.setFd 2#64 (some { accMode := .wronly, append := false, offset := 0, kind := .stdio })) with
      stdin := i.stdin, stdinQueue := [], stdinPos := 0,
      stdinKind := .pipe, stdoutKind := .pipe, stderrKind := .pipe,
      ttyWinsize := {}, ttyTermios := {},
      stdinFlags := none, stdoutFlags := none, stderrFlags := none, stdioClosed := 0#3 }) =
    { (let withFiles := filesFold i'.files (dirsFold i'.dirs {})
      let fs1 := withFiles.setFd 0#64 (some { accMode := .rdonly, append := false, offset := 0, kind := .stdio })
      let fs2 := fs1.setFd 1#64 (some { accMode := .wronly, append := false, offset := 0, kind := .stdio })
      { (fs2.setFd 2#64 (some { accMode := .wronly, append := false, offset := 0, kind := .stdio })) with
        stdin := i'.stdin, stdinQueue := [], stdinPos := 0,
        stdinKind := .pipe, stdoutKind := .pipe, stderrKind := .pipe,
        ttyWinsize := {}, ttyTermios := {},
        stdinFlags := none, stdoutFlags := none, stderrFlags := none, stdioClosed := 0#3 }) with
      tree := (filesFold i.files (dirsFold i.dirs {})).tree }
  rw [h1, h2, hstdin]
  rfl

private theorem setEntry_inodes_ofFsEntry {t : FsTree}
    (ht : ∀ ino inode, t.inodes ino = some inode → inode = FsInode.ofFsEntry inode.content)
    (p : FsPath) (oe : Option FsEntry) :
    ∀ ino inode, (t.setEntry p oe).inodes ino = some inode →
      inode = FsInode.ofFsEntry inode.content := by
  intro ino inode h
  unfold FsTree.setEntry at h
  cases oe with
  | none =>
    exact ht ino inode h
  | some e =>
    have halloc : ∀ ino' inode',
        ((t.allocInode (FsInode.ofFsEntry e)).1.setName p
          (some (t.allocInode (FsInode.ofFsEntry e)).2)).inodes ino' = some inode' →
        inode' = FsInode.ofFsEntry inode'.content := by
      intro ino' inode' h'
      change (if ino' == t.nextIno then some (FsInode.ofFsEntry e) else t.inodes ino') = some inode' at h'
      by_cases hne : ino' = t.nextIno
      · simp only [hne, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h'
        subst h'; cases e <;> rfl
      · simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at h'
        exact ht ino' inode' h'
    cases hlu : t.lookupName p with
    | none => rw [hlu] at h; dsimp only at h; exact halloc ino inode h
    | some curIno =>
      rw [hlu] at h; dsimp only at h
      cases hcur : t.inodes curIno with
      | none => rw [hcur] at h; dsimp only at h; exact halloc ino inode h
      | some existing =>
        rw [hcur] at h; dsimp only at h
        by_cases hdir : (existing.content == .dir && e == .dir) = true
        · simp only [hdir, ↓reduceIte] at h; exact ht ino inode h
        · simp only [hdir] at h
          by_cases hk : (existing.content.kind == e.kind) = true
          · simp only [hk, ↓reduceIte] at h
            change (if ino == curIno then some { existing with content := e } else t.inodes ino) = some inode at h
            by_cases hic : ino = curIno
            · simp only [hic, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hex := ht curIno existing hcur
              have hmode : existing.mode = (FsInode.ofFsEntry e).mode := by
                rw [hex]
                cases hc : existing.content <;> cases e <;>
                  simp [hc, FsEntry.kind, FsInode.ofFsEntry] at hk ⊢ <;> cases hk
              cases e <;> simp [FsInode.ofFsEntry] at hmode ⊢ <;> exact hmode
            · simp only [beq_false_of_ne hic, Bool.false_eq_true, ↓reduceIte] at h
              exact ht ino inode h
          · simp only [hk] at h
            exact halloc ino inode h

/-- Every inode allocated in `(initFsState inp).tree` carries its default POSIX mode
(`FsInode.ofFsEntry`: `0o755` for directories, `0o644` for regular files). -/
theorem initFsState_inodes_ofFsEntry (inp : ProcessInputs) (ino : InodeId) (inode : FsInode)
    (h : (Arm64.Process.initFsState inp).tree.inodes ino = some inode) :
    inode = FsInode.ofFsEntry inode.content := by
  have hfold_dir : ∀ (l : List FsPath) (a : FsState),
      (∀ k v, a.tree.inodes k = some v → v = FsInode.ofFsEntry v.content) →
      ∀ k v, (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).tree.inodes k = some v →
        v = FsInode.ofFsEntry v.content := by
    intro l; induction l with
    | nil => intro a ha; exact ha
    | cons pref xs ih =>
      intro a ha
      exact ih (a.setEntry pref (some .dir)) (setEntry_inodes_ofFsEntry ha pref (some .dir))
  have hdirs : ∀ (ds : List String) (a : FsState),
      (∀ k v, a.tree.inodes k = some v → v = FsInode.ofFsEntry v.content) →
      ∀ k v, (dirsFold ds a).tree.inodes k = some v → v = FsInode.ofFsEntry v.content := by
    intro ds; induction ds with
    | nil => intro a ha; exact ha
    | cons d rest ih =>
      intro a ha
      exact ih _ (hfold_dir _ a ha)
  have hfiles : ∀ (fs : List (String × List (BitVec 8))) (a : FsState),
      (∀ k v, a.tree.inodes k = some v → v = FsInode.ofFsEntry v.content) →
      ∀ k v, (filesFold fs a).tree.inodes k = some v → v = FsInode.ofFsEntry v.content := by
    intro fs; induction fs with
    | nil => intro a ha; exact ha
    | cons f rest ih =>
      intro a ha
      unfold filesFold
      simp only [List.foldl_cons]
      split
      · exact ih a ha
      · exact ih _ (setEntry_inodes_ofFsEntry (hfold_dir _ a ha) _ (some (.file f.2)))
  have hbase : ∀ k v, ({} : FsState).tree.inodes k = some v → v = FsInode.ofFsEntry v.content := by
    intro k v hk
    change (if k == rootInodeId then some { mode := 0o755#16, content := .dir } else none) = some v at hk
    by_cases hkr : k = rootInodeId
    · simp only [hkr, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
      subst hk; rfl
    · simp [beq_false_of_ne hkr] at hk
  exact hfiles inp.files (dirsFold inp.dirs {}) (hdirs inp.dirs {} hbase) ino inode h

/-! ## `loadState` Parity (Up to `os.fs.tree`) and `cliRun` Extensionality -/

private theorem files_any_bad_false_of_loadable {files : List (String × List (BitVec 8))}
    (hl : ∀ f ∈ files, LoadableFile f) :
    (files.any fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false := by
  rw [List.any_eq_false]
  rintro ⟨p, bs⟩ hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hl (p, bs) hf
  simp only [h1, h2, h3, Bool.or_self, decide_true, Bool.not_true, Bool.false_eq_true,
    not_false_eq_true]

/-- Under `InputsEquivRaw i i'` and loadable files, `elf.loadState (cliProcessInputs i')` equals
`elf.loadState (cliProcessInputs i)` with only `os.fs.tree` replaced by
`(initFsState (cliProcessInputs i')).tree` (failing with the exact same error when `loadState`
fails). Note: literal `loadState` equality is false on `v0.92.0` because `FsTree` records
insertion-ordered inode allocations; callers whose binaries do not inspect `st_ino`/`getdents64`
combine this with `initFsState_entries_eq_of_inputsEquiv_of_visible` and
`initFsState_inodes_ofFsEntry`. -/
theorem loadState_map_eq_of_inputsEquiv_of_loadable (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i')
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    elf.loadState (cliProcessInputs i') =
      (elf.loadState (cliProcessInputs i)).map fun s =>
        { s with os := { s.os with fs := { s.os.fs with
          tree := (Arm64.Process.initFsState (cliProcessInputs i')).tree } } } := by
  have hfs := initFsState_fields_eq_of_inputsEquiv heq
  obtain ⟨hargv, hdirs, _, _⟩ := heq
  have hany := files_any_bad_false_of_loadable (files := (cliProcessInputs i).files) hload
  have hany' := files_any_bad_false_of_loadable (files := (cliProcessInputs i').files) hload'
  have hstack : buildInitialStack elf (cliProcessInputs i) = buildInitialStack elf (cliProcessInputs i') := by
    unfold buildInitialStack AsmCore.Process.buildInitialStackFor cliProcessInputs processInputs
    simp only [hargv]
  have hdirs_eq : (cliProcessInputs i).dirs = (cliProcessInputs i').dirs := hdirs
  have hinit : (cliProcessInputs i).init = (cliProcessInputs i').init := rfl
  have hims : ∀ s, AsmCore.Process.initialMappedStackBytes (cliProcessInputs i) s =
      AsmCore.Process.initialMappedStackBytes (cliProcessInputs i') s := by
    have hargv' : (cliProcessInputs i).argv = (cliProcessInputs i').argv := by
      simp only [cliProcessInputs, processInputs, hargv]
    have henvp : (cliProcessInputs i).envp = (cliProcessInputs i').envp := rfl
    have hexecfn : (cliProcessInputs i).execfn = (cliProcessInputs i').execfn := rfl
    intro s; unfold AsmCore.Process.initialMappedStackBytes; rw [hargv', henvp, hexecfn, hinit]
  have hfs_upd : { Arm64.Process.initFsState (cliProcessInputs i) with
      tree := (Arm64.Process.initFsState (cliProcessInputs i')).tree } =
      Arm64.Process.initFsState (cliProcessInputs i') := by
    rw [hfs]
  have hras : (cliProcessInputs i').init.rlimits.rlimAs = none := rfl
  have hrda : (cliProcessInputs i').init.rlimits.rlimData = none := rfl
  unfold ElfImage.loadState
  simp only [hany, hany', hdirs_eq, hstack, hinit, hims]
  cases hwf : !elf.WellFormed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : (cliProcessInputs i').dirs.any (fun d => hasLeadingSlash d || hasDotDot d)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst : buildInitialStack elf (cliProcessInputs i') with
      | error e => simp [bind, Except.bind, Except.map]
      | ok pair =>
        simp only [bind, Except.bind, hras, hrda, Bool.false_eq_true, ↓reduceIte,
          pure, Except.pure, Except.map]
        rw [hfs_upd]
    · simp [bind, Except.bind, Except.map]
  · simp [bind, Except.bind, Except.map]

/-- Visibility- and loadability-guarded file-extensionality predicate. -/
@[expose] def FilesExtVisibleRaw (run : CliRun) : Prop :=
  ∀ i i' : Inputs, InputsEquivRaw i i' → FilesVisibleRaw i.files → FilesVisibleRaw i'.files →
    (∀ f ∈ i'.files, LoadableFile f) → run i = none ∨ run i = run i'

theorem normalizePath_head_slash (dir rest : String)
    (hno : '/' ∉ dir.toList) (hne : (!dir.isEmpty && dir != ".") = true) :
    (normalizePath ((dir ++ "/") ++ rest)).head? = some dir := by
  have hsplit : splitSlash ((dir ++ "/") ++ rest) = dir :: AsmCore.splitSlash.go [] rest.toList := by
    unfold splitSlash
    simpa [String.toList_append] using splitSlash_go_append_slash dir.toList [] rest.toList hno
  simp [normalizePath, hsplit, hne]

theorem visible_of_head_slash {p : String} (dir rest : String)
    (hp : p = (dir ++ "/") ++ rest)
    (hno : '/' ∉ dir.toList) (hne : (!dir.isEmpty && dir != ".") = true)
    (hstd : some dir ∉ (stdioPaths.map normalizePath).map List.head?) :
    normalizePath p ≠ [] ∧ normalizePath p ∉ stdioPaths.map normalizePath := by
  subst hp
  have hhd := normalizePath_head_slash dir rest hno hne
  refine ⟨fun hnil => ?_, fun hmem => hstd (List.mem_map.mpr ⟨_, hmem, hhd⟩)⟩
  rw [hnil] at hhd; cases hhd

end LibsignalBinary.Proofs.SignalSession.Cli.Parity
