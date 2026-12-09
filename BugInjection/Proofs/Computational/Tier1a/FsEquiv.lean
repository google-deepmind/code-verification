/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# CLI Filesystem Key Discipline and `DirReadEquiv` → `FsReadEquiv` Bridge

Pure `LibsignalBinary`-only helpers establishing:
* `isCliFsKeyBool`: decidable classifier for valid CLI file paths;
* `filesOf_eq_filesLookup`: last-write-wins characterization of `filesOf`;
* `fsReadEquiv_of_dirReadEquiv`: lifts `DirReadEquiv` to `FsReadEquiv` for
  `CliSpecDirReadEquiv`;
* `dirReadEquiv_encodeDir_encodeKeygenOut`: connects `encodeKeygenOut` to
  `encodeDir`;
* `dirReadEquiv_of_check` and `dirReadEquiv_after_step`: decidable concrete
  file-list compatibility checkers for witness steps.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.FsEquiv

open CryptoGames (Party)
open CryptoVerification.E2E (Bytes PEParams PreKeyBundleFields partyAddressName)
open CryptoVerification.SignalSession (
  DirReadEquiv FsReadEquiv Inputs KeygenPublicDir PqParty PublicBundle
  addressFile baseKeysFile bundleDir coinsFile encodeDir encodeDirNoEmptyBaseKeys
  encodeKeygenOut encodePublicDir filesOf fsView identityFile identityKeyPairFile
  isBaseKeysPath isPublicPath lastResortKyberPreKeyFile oneTimeKyberPreKeyFile
  oneTimePreKeyFile partyAddress partyDirs publicBundleOf
  publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile publicRegistrationIdFile
  publicSignedPreKeyFile registrationIdFile sessionFile signedPreKeyFile
  stdioPaths cliProcessInputs
)

/-! ## 1. Valid CLI File Keys (`isCliFsKeyBool`) -/

def cliRootFiles : List String :=
  ["address", "identity-key-pair", "registration-id", "coins"]

def cliSubDirs : List String :=
  ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

def cliPublicFiles : List String :=
  ["identity-key", "registration-id"]

def cliPublicSubDirs : List String :=
  ["signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]

def isCliFsKeyBool : Arm64.FsPath → Bool
  | [r] => cliRootFiles.contains r
  | ["public", r] => cliPublicFiles.contains r
  | [d, _] => cliSubDirs.contains d
  | ["public", d, _] => cliPublicSubDirs.contains d
  | _ => false

def isBundleKeyBool : Arm64.FsPath → Bool
  | ["bundle", _] => true
  | _ => false

def isBaseKeysKeyBool : Arm64.FsPath → Bool
  | ["last-resort-kyber-pre-keys", s] => s.endsWith ".base-keys"
  | _ => false

private theorem isCliFsKeyBool_nonEmpty {k : Arm64.FsPath}
    (hk : isCliFsKeyBool k = true) : k.isEmpty = false := by
  cases k with
  | nil => cases hk
  | cons _ _ => rfl

private theorem isCliFsKeyBool_not_stdio {p : String}
    (hp : isCliFsKeyBool (Arm64.normalizePath p) = true) :
    Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath := by
  have hst : stdioPaths.map Arm64.normalizePath =
      [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide
  rw [hst]
  intro hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h <;> rw [h] at hp <;> cases hp

private theorem isCliFsKeyBool_not_dropLast_prefix {k k' : Arm64.FsPath}
    (hk : isCliFsKeyBool k = true) (hk' : isCliFsKeyBool k' = true) :
    k ∉ (Arm64.FsPath.nonEmptyPrefixes k').dropLast := by
  rcases k' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · cases hk'
  · simp [Arm64.FsPath.nonEmptyPrefixes]
  · change k ∉ [[a]]
    intro hmem; simp only [List.mem_singleton] at hmem; subst hmem
    unfold isCliFsKeyBool at hk hk'
    have ha_root : a = "address" ∨ a = "identity-key-pair" ∨
        a = "registration-id" ∨ a = "coins" := by
      simpa [cliRootFiles] using hk
    rcases ha_root with rfl | rfl | rfl | rfl <;> cases hk'
  · by_cases ha : a = "public"
    · subst ha
      change k ∉ [["public"], ["public", b]]
      intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · cases hk
      · unfold isCliFsKeyBool at hk hk'
        have hb_pub : b = "identity-key" ∨ b = "registration-id" := by
          simpa [cliPublicFiles] using hk
        rcases hb_pub with rfl | rfl <;> cases hk'
    · unfold isCliFsKeyBool at hk'
      simp [ha] at hk'
  · cases hk'

/-! ## 2. `dirsFold` / `filesFold` Characterization & `filesOf_eq_filesLookup` -/

private def dirsFold (dirs : List String) (fs : Arm64.FsState) : Arm64.FsState :=
  dirs.foldl (fun acc d =>
    (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
      (fun a pref => a.setEntry pref (some .dir)) acc) fs

private def addFileEntry (fs : Arm64.FsState) (e : String × Bytes) : Arm64.FsState :=
  let withAnc := ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs
  withAnc.setFile e.1 (some (.file e.2))

private def filesFold (files : List (String × Bytes)) (fs : Arm64.FsState) :
    Arm64.FsState :=
  files.foldl addFileEntry fs

private theorem setEntry_entries_ne (fs : Arm64.FsState) (p q : Arm64.FsPath)
    (v : Option Arm64.FsEntry) (hne : q ≠ p) :
    (fs.setEntry p v).entries q = fs.entries q := by
  simp [Arm64.FsState.setEntry, hne]

private theorem setFile_entries_ne (fs : Arm64.FsState) (p : String)
    (v : Option Arm64.FsEntry) (k : Arm64.FsPath)
    (hne : k ≠ Arm64.normalizePath p) :
    (fs.setFile p v).entries k = fs.entries k := by
  simp [Arm64.FsState.setFile, Arm64.FsState.setEntry, hne]

private theorem foldl_setDir_ne (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    (k : Arm64.FsPath) (hnot : k ∉ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k =
      fs.entries k := by
  induction prefs generalizing fs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : k ≠ hd := fun h => hnot (by simp [h])
    have htl : k ∉ tl := fun h => hnot (List.mem_cons_of_mem hd h)
    rw [List.foldl_cons, ih _ htl, setEntry_entries_ne _ _ _ _ hne]

private theorem foldl_setDir_mem (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    {k : Arm64.FsPath} (hmem : k ∈ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k =
      some .dir := by
  induction prefs generalizing fs with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.foldl_cons]
    by_cases htl : k ∈ tl
    · exact ih _ htl
    · have hEq : k = hd := by
        rcases List.mem_cons.mp hmem with rfl | h
        · rfl
        · exact absurd h htl
      subst hEq
      rw [foldl_setDir_ne _ _ k htl]
      simp [Arm64.FsState.setEntry]

private theorem dirsFold_setDir_mono (dirs : List String) (fs : Arm64.FsState)
    (k : Arm64.FsPath) (hk : fs.entries k = some .dir) :
    (dirsFold dirs fs).entries k = some .dir := by
  induction dirs generalizing fs with
  | nil => exact hk
  | cons d ds ih =>
    unfold dirsFold at ih ⊢; rw [List.foldl_cons]
    apply ih
    by_cases hmem : k ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)
    · exact foldl_setDir_mem _ fs hmem
    · rw [foldl_setDir_ne _ fs k hmem]; exact hk

private theorem dirsFold_entries_of_mem (dirs : List String) (fs : Arm64.FsState)
    {d : String} (hd : d ∈ dirs) {k : Arm64.FsPath}
    (hk : k ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) :
    (dirsFold dirs fs).entries k = some .dir := by
  induction dirs generalizing fs with
  | nil => cases hd
  | cons x xs ih =>
    unfold dirsFold at ih ⊢; rw [List.foldl_cons]
    rcases List.mem_cons.mp hd with rfl | htl
    · exact dirsFold_setDir_mono xs _ k (foldl_setDir_mem _ fs hk)
    · exact ih _ htl

private theorem dirsFold_entries_none (dirs : List String) (fs : Arm64.FsState)
    {k : Arm64.FsPath} (hfs : fs.entries k = none)
    (hnot : ∀ d ∈ dirs, k ∉ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) :
    (dirsFold dirs fs).entries k = none := by
  induction dirs generalizing fs with
  | nil => exact hfs
  | cons x xs ih =>
    unfold dirsFold at ih ⊢; rw [List.foldl_cons]
    refine ih _ ?_ (fun d hd => hnot d (List.mem_cons_of_mem x hd))
    rw [foldl_setDir_ne _ fs k (hnot x List.mem_cons_self)]; exact hfs

private theorem dirsFold_cliKey_none {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    {k : Arm64.FsPath} (hk : isCliFsKeyBool k = true) :
    (dirsFold dirs {}).entries k = none := by
  have hbase : ({} : Arm64.FsState).entries k = none := by
    change (if k.isEmpty then some Arm64.FsEntry.dir else none) = none
    rw [isCliFsKeyBool_nonEmpty hk]; rfl
  refine dirsFold_entries_none dirs {} hbase ?_
  intro d hd hmem
  have hd_all : d ∈ partyDirs ++ [bundleDir] := by
    rcases hdirs with rfl | rfl
    · exact List.mem_append_left _ hd
    · exact hd
  have hprefs : ∀ x ∈ partyDirs ++ [bundleDir],
      ∀ p ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath x),
      isCliFsKeyBool p = false := by decide
  have hf := hprefs d hd_all k hmem
  rw [hk] at hf; cases hf

/-- Last-write-wins lookup on a file list by normalized path. -/
def filesLookup : List (String × Bytes) → Arm64.FsPath → Option Bytes
  | [], _ => none
  | (p, bs) :: rest, np =>
    match filesLookup rest np with
    | some v => some v
    | none => if Arm64.normalizePath p == np then some bs else none

theorem filesLookup_append (l₁ l₂ : List (String × Bytes)) (np : Arm64.FsPath) :
    filesLookup (l₁ ++ l₂) np =
      match filesLookup l₂ np with
      | some v => some v
      | none => filesLookup l₁ np := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, filesLookup]
    cases filesLookup l₂ np <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, bs⟩
    simp only [List.cons_append, filesLookup, ih]
    cases filesLookup l₂ np with
    | some v => rfl
    | none => rfl

private theorem filesFold_entries_cliKey
    (files : List (String × Bytes))
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (fs : Arm64.FsState) {k : Arm64.FsPath} (hk : isCliFsKeyBool k = true) :
    (filesFold files fs).entries k =
      match filesLookup files k with
      | some bs => some (.file bs)
      | none => fs.entries k := by
  induction files generalizing fs with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨p, bs⟩
    have hp := hkeys (p, bs) List.mem_cons_self
    have hrest := fun f hf => hkeys f (List.mem_cons_of_mem _ hf)
    unfold filesFold at ih ⊢
    rw [List.foldl_cons, ih hrest]
    simp only [filesLookup]
    cases hlu : filesLookup rest k with
    | some v => rfl
    | none =>
      by_cases hEq : Arm64.normalizePath p = k
      · simp only [hEq, beq_self_eq_true, ↓reduceIte]
        unfold addFileEntry
        rw [← hEq]
        simp [Arm64.FsState.setFile, Arm64.FsState.setEntry]
      · have hbeq : (Arm64.normalizePath p == k) = false :=
          beq_false_of_ne hEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold addFileEntry
        rw [setFile_entries_ne _ _ _ _ (Ne.symm hEq),
          foldl_setDir_ne _ _ k (isCliFsKeyBool_not_dropLast_prefix hk hp)]

private theorem filesFold_entries_not_cliKey_empty
    (files : List (String × Bytes))
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (fs : Arm64.FsState) {k : Arm64.FsPath} (hk : isCliFsKeyBool k = false)
    (hfs : ∀ bs, fs.entries k ≠ some (.file bs)) :
    ∀ bs, (filesFold files fs).entries k ≠ some (.file bs) := by
  induction files generalizing fs with
  | nil => exact hfs
  | cons e rest ih =>
    rcases e with ⟨p, bs0⟩
    have hp := hkeys (p, bs0) List.mem_cons_self
    have hrest := fun f hf => hkeys f (List.mem_cons_of_mem _ hf)
    unfold filesFold at ih ⊢
    rw [List.foldl_cons]
    apply ih hrest
    intro bs
    have hne : k ≠ Arm64.normalizePath p := by
      intro h; rw [h, hp] at hk; cases hk
    unfold addFileEntry
    rw [setFile_entries_ne _ _ _ _ hne]
    by_cases hmem : k ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast
    · rw [foldl_setDir_mem _ _ hmem]; simp
    · rw [foldl_setDir_ne _ _ k hmem]; exact hfs bs

theorem filesOf_eq_filesLookup {files : List (String × Bytes)}
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    {p : String} (hp : isCliFsKeyBool (Arm64.normalizePath p) = true) :
    filesOf files p = filesLookup files (Arm64.normalizePath p) := by
  unfold filesOf fsView
  simp only [isCliFsKeyBool_not_stdio hp, ↓reduceIte, Arm64.FsState.files,
    Arm64.FsState.getEntry, isCliFsKeyBool_nonEmpty hp, Bool.false_eq_true]
  change (match (filesFold files {}).entries (Arm64.normalizePath p) with
    | some (.file bs) => some bs | _ => none) = _
  rw [filesFold_entries_cliKey files hkeys {} hp]
  cases filesLookup files (Arm64.normalizePath p) with
  | some v => rfl
  | none =>
    have hne : ({} : Arm64.FsState).entries (Arm64.normalizePath p) = none := by
      change (if (Arm64.normalizePath p).isEmpty then some Arm64.FsEntry.dir else none) = none
      rw [isCliFsKeyBool_nonEmpty hp]; rfl
    rw [hne]

private theorem list_head_ne {a b : String} {xs ys : List String} (h : a ≠ b) :
    a :: xs ≠ b :: ys :=
  fun he => h (List.cons.inj he).1

theorem filesOf_eq_none_of_not_cliKey {files : List (String × Bytes)}
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    {p : String} (hp : isCliFsKeyBool (Arm64.normalizePath p) = false) :
    filesOf files p = none := by
  unfold filesOf fsView
  split
  · rfl
  · simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
    have hnf := filesFold_entries_not_cliKey_empty files hkeys {} hp
      (by intro bs; change (if (Arm64.normalizePath p).isEmpty then _ else _) ≠ _; split <;> simp)
    change (match (if (Arm64.normalizePath p).isEmpty then some .dir
        else (filesFold files {}).entries (Arm64.normalizePath p)) with
      | some (.file bs) => some bs | _ => none) = none
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp [hemp]
    · simp only [hemp]
      cases h : (filesFold files {}).entries (Arm64.normalizePath p) with
      | none => rfl
      | some e => cases e with
        | dir => rfl
        | file bs => exact absurd h (hnf bs)

theorem filesOf_append_cliKeys {a b : List (String × Bytes)}
    (ha : ∀ f ∈ a, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hb : ∀ f ∈ b, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (p : String) :
    filesOf (a ++ b) p =
      match filesOf b p with
      | some v => some v
      | none => filesOf a p := by
  have hab : ∀ f ∈ a ++ b, isCliFsKeyBool (Arm64.normalizePath f.1) = true := by
    intro f hf; rcases List.mem_append.mp hf with h | h
    · exact ha f h
    · exact hb f h
  cases hp : isCliFsKeyBool (Arm64.normalizePath p) with
  | true =>
    rw [filesOf_eq_filesLookup hab hp, filesOf_eq_filesLookup hb hp,
      filesOf_eq_filesLookup ha hp, filesLookup_append]; rfl
  | false =>
    rw [filesOf_eq_none_of_not_cliKey hab hp, filesOf_eq_none_of_not_cliKey hb hp,
      filesOf_eq_none_of_not_cliKey ha hp]

theorem filesOf_append_congr {a b c : List (String × Bytes)}
    (ha : ∀ f ∈ a, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hb : ∀ f ∈ b, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hc : ∀ f ∈ c, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (heq : filesOf a = filesOf b) :
    filesOf (a ++ c) = filesOf (b ++ c) := by
  funext p
  rw [filesOf_append_cliKeys ha hc, filesOf_append_cliKeys hb hc, heq]

theorem dirReadEquiv_append_congr {a b c : List (String × Bytes)}
    (ha : ∀ f ∈ a, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hb : ∀ f ∈ b, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hc : ∀ f ∈ c, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hd : DirReadEquiv (filesOf a) (filesOf b)) :
    DirReadEquiv (filesOf (a ++ c)) (filesOf (b ++ c)) := by
  refine ⟨fun p hnp hnb => ?_, fun i => ?_⟩
  · rw [filesOf_append_cliKeys ha hc, filesOf_append_cliKeys hb hc,
      hd.1 p hnp hnb]
  · rw [filesOf_append_cliKeys ha hc, filesOf_append_cliKeys hb hc]
    cases filesOf c (baseKeysFile i) with
    | some v => rfl
    | none => exact hd.2 i

theorem dirReadEquiv_trans {f₁ f₂ f₃ : String → Option Bytes}
    (h12 : DirReadEquiv f₁ f₂) (h23 : DirReadEquiv f₂ f₃) :
    DirReadEquiv f₁ f₃ :=
  ⟨fun p hnp hnb => (h12.1 p hnp hnb).trans (h23.1 p hnp hnb),
   fun i => (h12.2 i).trans (h23.2 i)⟩

/-! ## 3. `DirReadEquiv` → `FsReadEquiv` Lifting -/

private theorem cliSubDirs_mem_cases {d : String}
    (hd : cliSubDirs.contains d = true) :
    d = "identities" ∨ d = "sessions" ∨ d = "signed-pre-keys" ∨
    d = "one-time-pre-keys" ∨ d = "one-time-kyber-pre-keys" ∨
    d = "last-resort-kyber-pre-keys" ∨ d = "bundle" := by
  simpa [cliSubDirs] using hd

private theorem dirsFold_subDir_dir {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    {d : String} (hd : cliSubDirs.contains d = true)
    (hb : dirs = partyDirs → d ≠ "bundle") :
    (dirsFold dirs {}).entries [d] = some .dir := by
  have hd_mem : d ∈ dirs := by
    rcases hdirs with rfl | rfl
    · have hne := hb rfl
      rcases cliSubDirs_mem_cases hd with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact absurd rfl hne
    · rcases cliSubDirs_mem_cases hd with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnorm : Arm64.normalizePath d = [d] := by
    rcases cliSubDirs_mem_cases hd with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine dirsFold_entries_of_mem dirs {} hd_mem ?_
  rw [hnorm]; simp [Arm64.FsPath.nonEmptyPrefixes]

private def NotPubPath : Arm64.FsPath → Prop
  | "public" :: _ => False
  | _ => True

private theorem filesFold_non_cliKey_eq_dirsFold {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (files : List (String × Bytes))
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hbun : dirs = partyDirs →
      ∀ f ∈ files, isBundleKeyBool (Arm64.normalizePath f.1) = false)
    {k : Arm64.FsPath} (hnot_cli : isCliFsKeyBool k = false)
    (hnot_pub : NotPubPath k) :
    (filesFold files (dirsFold dirs {})).entries k =
      (dirsFold dirs {}).entries k := by
  suffices ∀ (fs : Arm64.FsState),
      (∀ d, cliSubDirs.contains d = true → (dirs = partyDirs → d ≠ "bundle") →
        fs.entries [d] = some .dir) →
      (filesFold files fs).entries k = fs.entries k by
    exact this (dirsFold dirs {}) (fun d hd hb => dirsFold_subDir_dir hdirs hd hb)
  induction files with
  | nil => intro fs _; rfl
  | cons f rest ih =>
    intro fs hfs
    unfold filesFold at ih ⊢; rw [List.foldl_cons]
    have hf_cli := hkeys f List.mem_cons_self
    have hne_f : k ≠ Arm64.normalizePath f.1 := by
      intro h; rw [h, hf_cli] at hnot_cli; cases hnot_cli
    have hstep_k : (addFileEntry fs f).entries k = fs.entries k := by
      unfold addFileEntry
      rw [setFile_entries_ne _ _ _ _ hne_f]
      by_cases hmem :
          k ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
      · rw [foldl_setDir_mem _ fs hmem]
        rcases hnp : Arm64.normalizePath f.1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
        · rw [hnp] at hf_cli; cases hf_cli
        · rw [hnp] at hmem; cases hmem
        · rw [hnp] at hmem hf_cli
          by_cases ha : a = "public"
          · subst ha; change k ∈ [["public"]] at hmem
            rw [List.mem_singleton] at hmem; subst hmem; cases hnot_pub
          · change k ∈ [[a]] at hmem
            rw [List.mem_singleton] at hmem; subst hmem
            have hsub : cliSubDirs.contains a = true := by
              unfold isCliFsKeyBool at hf_cli
              simpa [ha] using hf_cli
            have hnb : dirs = partyDirs → a ≠ "bundle" := by
              intro hdp hab; subst hab
              have hbf := hbun hdp f List.mem_cons_self
              rw [hnp] at hbf; cases hbf
            exact (hfs a hsub hnb).symm
        · rw [hnp] at hmem hf_cli
          by_cases ha : a = "public"
          · subst ha; change k ∈ [["public"], ["public", b]] at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> cases hnot_pub
          · unfold isCliFsKeyBool at hf_cli; simp [ha] at hf_cli
        · rw [hnp] at hf_cli; cases hf_cli
      · exact foldl_setDir_ne _ fs k hmem
    have hstep_dirs : ∀ d, cliSubDirs.contains d = true →
        (dirs = partyDirs → d ≠ "bundle") →
        (addFileEntry fs f).entries [d] = some .dir := by
      intro d hd hnb
      have hne_d : [d] ≠ Arm64.normalizePath f.1 := by
        intro h; rw [← h] at hf_cli
        rcases cliSubDirs_mem_cases hd with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hf_cli
      unfold addFileEntry
      rw [setFile_entries_ne _ _ _ _ hne_d]
      by_cases hmem :
          [d] ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
      · exact foldl_setDir_mem _ fs hmem
      · rw [foldl_setDir_ne _ fs [d] hmem]; exact hfs d hd hnb
    rw [ih (fun x hx => hkeys x (List.mem_cons_of_mem _ hx))
      (fun hdp x hx => hbun hdp x (List.mem_cons_of_mem _ hx)) _ hstep_dirs,
      hstep_k]

private theorem initFsState_files_cliKey {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (i : Inputs) (hdi : i.dirs = dirs)
    (hkeys : ∀ f ∈ i.files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    {p : String} (hp : isCliFsKeyBool (Arm64.normalizePath p) = true) :
    (Arm64.Process.initFsState (cliProcessInputs i)).files p =
      (filesOf i.files p).map Arm64.FsEntry.file := by
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry,
    isCliFsKeyBool_nonEmpty hp, Bool.false_eq_true, ↓reduceIte]
  have hent :
      (Arm64.Process.initFsState (cliProcessInputs i)).entries
          (Arm64.normalizePath p) =
        (filesFold i.files (dirsFold dirs {})).entries (Arm64.normalizePath p) := by
    rw [← hdi]; rfl
  rw [hent, filesFold_entries_cliKey i.files hkeys (dirsFold dirs {}) hp,
    dirsFold_cliKey_none hdirs hp, filesOf_eq_filesLookup hkeys hp]
  cases filesLookup i.files (Arm64.normalizePath p) <;> rfl

/-! ## 4. Normalization Helpers for Symbolic Paths in `encodeDir` / `encodeKeygenOut` -/

private theorem splitSlash_go_cons_ne {c : Char} (cur cs : List Char)
    (hc : c ≠ '/') :
    Arm64.splitSlash.go cur (c :: cs) = Arm64.splitSlash.go (c :: cur) cs := by
  conv_lhs => unfold Arm64.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq
    injection heq with hc' _; exact absurd hc' hc
  · rename_i c' cs' _ heq
    injection heq with h1 h2; subst h1 h2; rfl

private theorem splitSlash_go_slash (cur cs : List Char) :
    Arm64.splitSlash.go cur ('/' :: cs) =
      String.ofList cur.reverse :: Arm64.splitSlash.go [] cs := by
  conv_lhs => unfold Arm64.splitSlash.go
  rfl

private theorem splitSlash_go_prefix (cur pref rest : List Char)
    (h : ∀ c ∈ pref, c ≠ '/') :
    Arm64.splitSlash.go cur (pref ++ rest) =
      Arm64.splitSlash.go (pref.reverse ++ cur) rest := by
  induction pref generalizing cur with
  | nil => rfl
  | cons c tl ih =>
    rw [List.cons_append, splitSlash_go_cons_ne cur _ (h c List.mem_cons_self),
      ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_no_slash (cur cs : List Char)
    (h : ∀ c ∈ cs, c ≠ '/') :
    Arm64.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)] := by
  induction cs generalizing cur with
  | nil => simp [Arm64.splitSlash.go]
  | cons c tl ih =>
    rw [splitSlash_go_cons_ne cur tl (h c List.mem_cons_self),
      ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem toString_nat_chars (a : Nat) :
    (∀ c ∈ (toString a).toList, c ≠ '/') ∧ (toString a).isEmpty = false ∧
      toString a ≠ "." := by
  have hl : (toString a).toList = Nat.toDigits 10 a := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  have hne_nil : (toString a).toList ≠ [] := hl ▸ Nat.toDigits_ne_nil
  refine ⟨?_, ?_, ?_⟩
  · intro c hc heq; have hd := hdig c hc; subst heq; cases hd
  · cases h : (toString a).isEmpty
    · rfl
    · rw [String.isEmpty_iff] at h
      exact absurd (congrArg String.toList h) hne_nil
  · intro heq
    have hdot : '.' ∈ (toString a).toList := by rw [heq]; decide
    exact absurd (hdig '.' hdot) (by decide)

private theorem normalizePath_two_seg (dir seg : String)
    (hd_sl : ∀ c ∈ dir.toList, c ≠ '/') (hs_sl : ∀ c ∈ seg.toList, c ≠ '/')
    (hd_keep : (!dir.isEmpty && dir != ".") = true)
    (hs_keep : (!seg.isEmpty && seg != ".") = true) :
    Arm64.normalizePath (dir ++ "/" ++ seg) = [dir, seg] := by
  have hgo : Arm64.splitSlash (dir ++ "/" ++ seg) = [dir, seg] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hsl : "/".toList = ['/'] := by decide
    rw [hsl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] dir.toList _ hd_sl, splitSlash_go_slash,
      splitSlash_go_no_slash [] seg.toList hs_sl]
    simp only [List.append_nil, List.reverse_nil, List.nil_append,
      List.reverse_reverse, String.ofList_toList]
  unfold Arm64.normalizePath
  rw [hgo]
  simp only [List.filter_cons, List.filter_nil, hd_keep, hs_keep, ↓reduceIte]

private theorem normalizePath_sub_nat (dir : String)
    (hd_sl : ∀ c ∈ dir.toList, c ≠ '/')
    (hd_keep : (!dir.isEmpty && dir != ".") = true) (a : Nat) :
    Arm64.normalizePath (dir ++ "/" ++ toString a) = [dir, toString a] := by
  obtain ⟨hsl, hemp, hdot⟩ := toString_nat_chars a
  have hkeep : (!(toString a).isEmpty && toString a != ".") = true := by
    simp only [hemp, Bool.not_false, Bool.true_and, bne_iff_ne]; exact hdot
  exact normalizePath_two_seg dir (toString a) hd_sl hsl hd_keep hkeep

private theorem normalizePath_public_sub_nat (sub : String)
    (hsub_sl : ∀ c ∈ sub.toList, c ≠ '/')
    (hsub_keep : (!sub.isEmpty && sub != ".") = true) (a : Nat) :
    Arm64.normalizePath ("public/" ++ sub ++ "/" ++ toString a) =
      ["public", sub, toString a] := by
  obtain ⟨hsl, hemp, hdot⟩ := toString_nat_chars a
  have hgo : Arm64.splitSlash ("public/" ++ sub ++ "/" ++ toString a) =
      ["public", sub, toString a] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hpub : "public/".toList = "public".toList ++ ['/'] := by decide
    have hsl' : "/".toList = ['/'] := by decide
    rw [hpub, hsl']
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] "public".toList _ (by decide), splitSlash_go_slash,
      splitSlash_go_prefix [] sub.toList _ hsub_sl, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hsl]
    simp only [List.append_nil, List.reverse_nil, List.nil_append,
      List.reverse_reverse, String.ofList_toList]
  unfold Arm64.normalizePath
  rw [hgo]
  have hpk : (!"public".isEmpty && "public" != ".") = true := by decide
  have hndot : (toString a != ".") = true := by rw [bne_iff_ne]; exact hdot
  simp only [List.filter_cons, List.filter_nil, hpk, hsub_keep, hemp, hndot,
    Bool.not_false, Bool.and_self, ↓reduceIte]

theorem norm_signedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile i) =
      ["signed-pre-keys", toString i.toNat] := by
  unfold signedPreKeyFile
  have h : "signed-pre-keys/" ++ toString i.toNat =
      "signed-pre-keys" ++ "/" ++ toString i.toNat := by simp
  rw [h]
  exact normalizePath_sub_nat "signed-pre-keys" (by decide) (by decide) i.toNat

theorem norm_oneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile i) =
      ["one-time-pre-keys", toString i.toNat] := by
  unfold oneTimePreKeyFile
  have h : "one-time-pre-keys/" ++ toString i.toNat =
      "one-time-pre-keys" ++ "/" ++ toString i.toNat := by simp
  rw [h]
  exact normalizePath_sub_nat "one-time-pre-keys" (by decide) (by decide) i.toNat

theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
      ["one-time-kyber-pre-keys", toString i.toNat] := by
  unfold oneTimeKyberPreKeyFile
  have h : "one-time-kyber-pre-keys/" ++ toString i.toNat =
      "one-time-kyber-pre-keys" ++ "/" ++ toString i.toNat := by simp
  rw [h]
  exact normalizePath_sub_nat "one-time-kyber-pre-keys" (by decide) (by decide)
    i.toNat

theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat] := by
  unfold lastResortKyberPreKeyFile
  have h : "last-resort-kyber-pre-keys/" ++ toString i.toNat =
      "last-resort-kyber-pre-keys" ++ "/" ++ toString i.toNat := by simp
  rw [h]
  exact normalizePath_sub_nat "last-resort-kyber-pre-keys" (by decide) (by decide)
    i.toNat

theorem norm_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
  unfold baseKeysFile
  obtain ⟨hsl, _, _⟩ := toString_nat_chars i.toNat
  have hs_sl : ∀ c ∈ (toString i.toNat ++ ".base-keys").toList, c ≠ '/' := by
    intro c hc
    rw [String.toList_append, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact hsl c h1
    · revert c h2; decide
  have hs_emp : (toString i.toNat ++ ".base-keys").isEmpty = false := by
    cases h : (toString i.toNat ++ ".base-keys").isEmpty
    · rfl
    · rw [String.isEmpty_iff] at h
      have hl := congrArg (fun s => s.toList.length) h
      rw [String.toList_append, List.length_append] at hl
      have h10 : ".base-keys".toList.length = 10 := by decide
      rw [h10] at hl; simp at hl
  have hs_dot : toString i.toNat ++ ".base-keys" ≠ "." := by
    intro h
    have hl := congrArg (fun s => s.toList.length) h
    rw [String.toList_append, List.length_append] at hl
    have h10 : ".base-keys".toList.length = 10 := by decide
    have h1 : ".".toList.length = 1 := by decide
    rw [h10, h1] at hl; omega
  have hkeep : (!(toString i.toNat ++ ".base-keys").isEmpty &&
      (toString i.toNat ++ ".base-keys") != ".") = true := by
    simp only [hs_emp, Bool.not_false, Bool.true_and, bne_iff_ne]; exact hs_dot
  have heq : "last-resort-kyber-pre-keys/" ++ toString i.toNat ++ ".base-keys" =
      "last-resort-kyber-pre-keys" ++ "/" ++ (toString i.toNat ++ ".base-keys") := by
    simp [String.append_assoc]
  rw [heq]
  exact normalizePath_two_seg "last-resort-kyber-pre-keys"
    (toString i.toNat ++ ".base-keys") (by decide) hs_sl (by decide) hkeep

theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    Nat.toDigits_eq_ite (by decide)]
  have h1 : "1".toList = ['1'] := by decide
  have hd1 : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.mpr rfl
  simp [h1, hd1]

theorem norm_baseKeysFile_one :
    Arm64.normalizePath (baseKeysFile 1#32) =
      ["last-resort-kyber-pre-keys", "1.base-keys"] := by
  rw [norm_baseKeysFile, show (1#32).toNat = 1 from rfl, toString_one]; rfl

theorem norm_coinsFile : Arm64.normalizePath coinsFile = ["coins"] := by decide

theorem norm_identityFile (P : Party) :
    Arm64.normalizePath (identityFile (partyAddressName P)) =
      ["identities", partyAddressName P] := by
  cases P <;> decide

theorem norm_sessionFile (P : Party) :
    Arm64.normalizePath (sessionFile (partyAddress P)) =
      ["sessions", (partyAddress P).text] := by
  unfold sessionFile CryptoVerification.SignalSession.Address.text
  cases P <;> simp only [partyAddress, toString_one] <;> decide

theorem fsReadEquiv_of_dirReadEquiv {i₁ i₂ : Inputs}
    (hdirs : i₁.dirs = i₂.dirs)
    (hdirs_shape : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir])
    (hkeys₁ : ∀ f ∈ i₁.files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hkeys₂ : ∀ f ∈ i₂.files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hbun : i₁.dirs = partyDirs →
      (∀ f ∈ i₁.files, isBundleKeyBool (Arm64.normalizePath f.1) = false) ∧
      (∀ f ∈ i₂.files, isBundleKeyBool (Arm64.normalizePath f.1) = false))
    (hdreq : DirReadEquiv (filesOf i₁.files) (filesOf i₂.files)) :
    FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
                (Arm64.Process.initFsState (cliProcessInputs i₂)) := by
  refine ⟨?_, ?_⟩
  · intro p hnpub hnbk
    cases hcli : isCliFsKeyBool (Arm64.normalizePath p) with
    | true =>
      rw [initFsState_files_cliKey hdirs_shape i₁ rfl hkeys₁ hcli,
        initFsState_files_cliKey hdirs_shape i₂ hdirs.symm hkeys₂ hcli,
        hdreq.1 p hnpub hnbk]
    | false =>
      simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
      split
      · rfl
      · have hnot_pub : NotPubPath (Arm64.normalizePath p) := by
          unfold isPublicPath at hnpub
          cases h : Arm64.normalizePath p with
          | nil => trivial
          | cons hd tl =>
            rw [h] at hnpub
            by_cases heq : hd = "public"
            · subst heq; simp at hnpub
            · unfold NotPubPath; split
              · rename_i h'; injection h' with h1; exact absurd h1 heq
              · trivial
        change (filesFold i₁.files (dirsFold i₁.dirs {})).entries
            (Arm64.normalizePath p) =
          (filesFold i₂.files (dirsFold i₂.dirs {})).entries
            (Arm64.normalizePath p)
        rw [← hdirs,
          filesFold_non_cliKey_eq_dirsFold hdirs_shape i₁.files hkeys₁
            (fun h => (hbun h).1) hcli hnot_pub,
          filesFold_non_cliKey_eq_dirsFold hdirs_shape i₂.files hkeys₂
            (fun h => (hbun h).2) hcli hnot_pub]
  · intro idx
    have hcli : isCliFsKeyBool (Arm64.normalizePath (baseKeysFile idx)) = true := by
      rw [norm_baseKeysFile]; rfl
    rw [initFsState_files_cliKey hdirs_shape i₁ rfl hkeys₁ hcli,
      initFsState_files_cliKey hdirs_shape i₂ hdirs.symm hkeys₂ hcli]
    have hbk := hdreq.2 idx
    cases h1 : filesOf i₁.files (baseKeysFile idx) <;>
      cases h2 : filesOf i₂.files (baseKeysFile idx) <;>
      simp only [h1, h2, Option.getD_none, Option.getD_some, Option.map_none,
        Option.map_some] at hbk ⊢
    · simp
    · exact Or.inr ⟨Or.inl trivial, Or.inr (by rw [← hbk])⟩
    · exact Or.inr ⟨Or.inr (by rw [hbk]), Or.inl trivial⟩
    · exact Or.inl (by rw [hbk])

/-! ## 5. Validity & `DirReadEquiv` for `encodeDir`, `encodeKeygenOut`, `publicBundleOf` -/

theorem encodeDir_keys_valid (W : PEParams) (st : PqParty) :
    ∀ f ∈ encodeDir W st,
      isCliFsKeyBool (Arm64.normalizePath f.1) = true ∧
      isBundleKeyBool (Arm64.normalizePath f.1) = false := by
  intro f hf
  unfold encodeDir at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;> dsimp only <;> decide
  · cases h : st.peerId with
    | none => simp [h] at h2
    | some k =>
      simp only [h, List.mem_singleton] at h2; subst h2
      dsimp only; rw [norm_identityFile]; exact ⟨rfl, rfl⟩
  · cases h : st.session with
    | none => simp [h] at h3
    | some sg =>
      simp only [h, List.mem_singleton] at h3; subst h3
      dsimp only; rw [norm_sessionFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h4 with ⟨⟨i, k⟩, _, rfl⟩
    dsimp only; rw [norm_signedPreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h5 with ⟨⟨i, k⟩, _, rfl⟩
    dsimp only; rw [norm_oneTimePreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h6 with ⟨⟨i, k⟩, _, rfl⟩
    dsimp only; rw [norm_oneTimeKyberPreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_flatten.mp h7 with ⟨xs, hxs, hfxs⟩
    rcases List.mem_map.mp hxs with ⟨⟨i, k, seen⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfxs
    rcases hfxs with rfl | rfl
    · dsimp only; rw [norm_lastResortKyberPreKeyFile]; exact ⟨rfl, rfl⟩
    · dsimp only; rw [norm_baseKeysFile]; exact ⟨rfl, rfl⟩

theorem encodeDirNoEmptyBaseKeys_keys_valid (W : PEParams) (st : PqParty) :
    ∀ f ∈ encodeDirNoEmptyBaseKeys W st,
      isCliFsKeyBool (Arm64.normalizePath f.1) = true ∧
      isBundleKeyBool (Arm64.normalizePath f.1) = false := by
  intro f hf
  unfold encodeDirNoEmptyBaseKeys
    CryptoVerification.SignalSession.encodeDirForNoEmptyBaseKeys at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;> dsimp only <;> decide
  · cases h : st.peerId with
    | none => simp [h] at h2
    | some k =>
      simp only [h, List.mem_singleton] at h2; subst h2
      dsimp only; rw [norm_identityFile]; exact ⟨rfl, rfl⟩
  · cases h : st.session with
    | none => simp [h] at h3
    | some sg =>
      simp only [h, List.mem_singleton] at h3; subst h3
      dsimp only; rw [norm_sessionFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h4 with ⟨⟨i, k⟩, _, rfl⟩
    dsimp only; rw [norm_signedPreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h5 with ⟨⟨i, k⟩, _, rfl⟩
    dsimp only; rw [norm_oneTimePreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h6 with ⟨⟨i, k⟩, _, rfl⟩
    dsimp only; rw [norm_oneTimeKyberPreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_flatten.mp h7 with ⟨xs, hxs, hfxs⟩
    rcases List.mem_map.mp hxs with ⟨⟨i, k, seen⟩, _, rfl⟩
    simp only [List.mem_cons] at hfxs
    rcases hfxs with rfl | htail
    · dsimp only; rw [norm_lastResortKyberPreKeyFile]; exact ⟨rfl, rfl⟩
    · split at htail
      · cases htail
      · simp only [List.mem_singleton] at htail; subst htail
        dsimp only; rw [norm_baseKeysFile]; exact ⟨rfl, rfl⟩

theorem encodePublicDir_keys_valid (pub : KeygenPublicDir) :
    ∀ f ∈ encodePublicDir pub,
      isCliFsKeyBool (Arm64.normalizePath f.1) = true ∧
      isBundleKeyBool (Arm64.normalizePath f.1) = false ∧
      isPublicPath f.1 = true := by
  intro f hf
  unfold encodePublicDir at hf
  simp only [List.mem_append] at hf
  rcases hf with (h1 | h2) | h3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · dsimp only; decide
    · dsimp only; decide
    · dsimp only; unfold publicSignedPreKeyFile
      have h : "public/signed-pre-keys/" ++ toString pub.signedPreKey.1.toNat =
          "public/" ++ "signed-pre-keys" ++ "/" ++
            toString pub.signedPreKey.1.toNat := by simp
      have hn : Arm64.normalizePath
            ("public/signed-pre-keys/" ++ toString pub.signedPreKey.1.toNat) =
          ["public", "signed-pre-keys", toString pub.signedPreKey.1.toNat] := by
        rw [h]; exact normalizePath_public_sub_nat "signed-pre-keys" (by decide) (by decide) _
      unfold isPublicPath; rw [hn]; exact ⟨rfl, rfl, rfl⟩
    · dsimp only; unfold publicLastResortKyberPreKeyFile
      have h : "public/last-resort-kyber-pre-keys/" ++
          toString pub.lastResort.1.toNat =
          "public/" ++ "last-resort-kyber-pre-keys" ++ "/" ++
            toString pub.lastResort.1.toNat := by simp
      have hn : Arm64.normalizePath
            ("public/last-resort-kyber-pre-keys/" ++
              toString pub.lastResort.1.toNat) =
          ["public", "last-resort-kyber-pre-keys",
            toString pub.lastResort.1.toNat] := by
        rw [h]
        exact normalizePath_public_sub_nat "last-resort-kyber-pre-keys"
          (by decide) (by decide) _
      unfold isPublicPath; rw [hn]; exact ⟨rfl, rfl, rfl⟩
  · rcases List.mem_map.mp h2 with ⟨⟨id, pk⟩, _, rfl⟩
    dsimp only; unfold publicOneTimePreKeyFile
    have h : "public/one-time-pre-keys/" ++ toString id.toNat =
        "public/" ++ "one-time-pre-keys" ++ "/" ++ toString id.toNat := by simp
    have hn : Arm64.normalizePath
          ("public/one-time-pre-keys/" ++ toString id.toNat) =
        ["public", "one-time-pre-keys", toString id.toNat] := by
      rw [h]; exact normalizePath_public_sub_nat "one-time-pre-keys" (by decide) (by decide) _
    unfold isPublicPath; rw [hn]; exact ⟨rfl, rfl, rfl⟩
  · rcases List.mem_map.mp h3 with ⟨⟨id, pk, sig⟩, _, rfl⟩
    dsimp only; unfold publicOneTimeKyberPreKeyFile
    have h : "public/one-time-kyber-pre-keys/" ++ toString id.toNat =
        "public/" ++ "one-time-kyber-pre-keys" ++ "/" ++ toString id.toNat := by simp
    have hn : Arm64.normalizePath
          ("public/one-time-kyber-pre-keys/" ++ toString id.toNat) =
        ["public", "one-time-kyber-pre-keys", toString id.toNat] := by
      rw [h]
      exact normalizePath_public_sub_nat "one-time-kyber-pre-keys"
        (by decide) (by decide) _
    unfold isPublicPath; rw [hn]; exact ⟨rfl, rfl, rfl⟩

theorem encodeKeygenOut_keys_valid (W : PEParams) (st : PqParty)
    (pub : KeygenPublicDir) (coins : Bytes) :
    ∀ f ∈ encodeKeygenOut W st pub coins,
      isCliFsKeyBool (Arm64.normalizePath f.1) = true ∧
      isBundleKeyBool (Arm64.normalizePath f.1) = false := by
  intro f hf
  unfold encodeKeygenOut CryptoVerification.SignalSession.encodeKeygenOutFor at hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (rfl | h2) | h3
  · dsimp only; decide
  · exact encodeDirNoEmptyBaseKeys_keys_valid W st f h2
  · have ⟨h1, h2, _⟩ := encodePublicDir_keys_valid pub f h3
    exact ⟨h1, h2⟩

theorem publicBundle_keys_valid (b : PreKeyBundleFields) :
    ∀ f ∈ (publicBundleOf b).files bundleDir,
      isCliFsKeyBool (Arm64.normalizePath f.1) = true := by
  intro f hf
  unfold PublicBundle.files bundleDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl | rfl) | h5
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · cases h : (publicBundleOf b).oneTime with
    | none => simp [h] at h5
    | some ok =>
      simp only [h, List.mem_singleton] at h5; subst h5; dsimp only; decide

private theorem filesLookup_none_of_forall_ne {l : List (String × Bytes)}
    {np : Arm64.FsPath} (h : ∀ f ∈ l, Arm64.normalizePath f.1 ≠ np) :
    filesLookup l np = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, bs⟩
    simp only [filesLookup, ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]
    have hne : (Arm64.normalizePath p == np) = false :=
      beq_false_of_ne (h (p, bs) List.mem_cons_self)
    simp [hne]

private theorem encodeDirNoEmpty_no_coins (W : PEParams) (st : PqParty) :
    ∀ f ∈ encodeDirNoEmptyBaseKeys W st, Arm64.normalizePath f.1 ≠ ["coins"] := by
  intro f hf
  unfold encodeDirNoEmptyBaseKeys
    CryptoVerification.SignalSession.encodeDirForNoEmptyBaseKeys at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;> dsimp only <;> decide
  · cases h : st.peerId <;> simp [h] at h2
    subst h2; dsimp only; rw [norm_identityFile]; exact list_head_ne (by decide)
  · cases h : st.session <;> simp [h] at h3
    subst h3; dsimp only; rw [norm_sessionFile]; exact list_head_ne (by decide)
  · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
    dsimp only; rw [norm_signedPreKeyFile]; exact list_head_ne (by decide)
  · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
    dsimp only; rw [norm_oneTimePreKeyFile]; exact list_head_ne (by decide)
  · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
    dsimp only; rw [norm_oneTimeKyberPreKeyFile]; exact list_head_ne (by decide)
  · rcases List.mem_flatten.mp h7 with ⟨xs, hxs, hfxs⟩
    rcases List.mem_map.mp hxs with ⟨⟨i, _, _⟩, _, rfl⟩
    simp only [List.mem_cons] at hfxs
    rcases hfxs with rfl | htail
    · dsimp only; rw [norm_lastResortKyberPreKeyFile]; exact list_head_ne (by decide)
    · split at htail
      · cases htail
      · simp only [List.mem_singleton] at htail; subst htail
        dsimp only; rw [norm_baseKeysFile]; exact list_head_ne (by decide)

private theorem klr_lookup_eq_non_bk
    (klr : List (BitVec 32 × CryptoVerification.SignalSession.PqKyberKey ×
      List (BitVec 32 × List.Vector (BitVec 8) 32)))
    {np : Arm64.FsPath}
    (hnbk : ∀ i : BitVec 32, np ≠ Arm64.normalizePath (baseKeysFile i)) :
    filesLookup
      (klr.map fun (i, k, seen) =>
        [(lastResortKyberPreKeyFile i,
            CryptoVerification.SignalSession.kyberRecordBytes i k),
         (baseKeysFile i,
            CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten np =
    filesLookup
      (klr.map fun (i, k, seen) =>
        (lastResortKyberPreKeyFile i,
            CryptoVerification.SignalSession.kyberRecordBytes i k) ::
          if seen.isEmpty then [] else
            [(baseKeysFile i,
                CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten np := by
  induction klr with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, k, seen⟩
    simp only [List.map_cons, List.flatten_cons, filesLookup_append, ih]
    cases filesLookup _ np with
    | some v => rfl
    | none =>
      have hne : (Arm64.normalizePath (baseKeysFile i) == np) = false :=
        beq_false_of_ne (Ne.symm (hnbk i))
      cases seen with
      | nil => simp [filesLookup, hne]
      | cons _ _ => simp [filesLookup, hne]

private theorem norm_lr_ne_bk (i idx : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) ≠
      Arm64.normalizePath (baseKeysFile idx) := by
  rw [norm_lastResortKyberPreKeyFile, norm_baseKeysFile]
  intro he; injection he with _ he2; injection he2 with he3
  have hdot : '.' ∈ (toString idx.toNat ++ ".base-keys").toList := by
    rw [String.toList_append, List.mem_append]; exact Or.inr (by decide)
  rw [← he3] at hdot
  have hd' : ∀ c ∈ (toString i.toNat).toList, c.isDigit = true := by
    intro c hc
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  exact absurd (hd' '.' hdot) (by decide)

/-- `encodeDir W st ++ [("coins", coins)]` is `DirReadEquiv` to
`encodeKeygenOut W st pub coins` right after `keygen` (all `.base-keys` empty). -/
theorem dirReadEquiv_encodeDir_encodeKeygenOut (W : PEParams) (st : PqParty)
    (pub : KeygenPublicDir) (coins : Bytes)
    (hklr : ∀ e ∈ st.kyberLastResort, e.2.2 = []) :
    DirReadEquiv
      (filesOf (encodeDir W st ++ [(coinsFile, coins)]))
      (filesOf (encodeKeygenOut W st pub coins)) := by
  have hk1 : ∀ f ∈ encodeDir W st ++ [(coinsFile, coins)],
      isCliFsKeyBool (Arm64.normalizePath f.1) = true := by
    intro f hf; rcases List.mem_append.mp hf with h | h
    · exact (encodeDir_keys_valid W st f h).1
    · simp only [List.mem_singleton] at h; subst h; dsimp only; decide
  have hk2 : ∀ f ∈ encodeKeygenOut W st pub coins,
      isCliFsKeyBool (Arm64.normalizePath f.1) = true :=
    fun f hf => (encodeKeygenOut_keys_valid W st pub coins f hf).1
  refine ⟨fun p hnpub hnbk => ?_, fun idx => ?_⟩
  · cases hp : isCliFsKeyBool (Arm64.normalizePath p) with
    | false =>
      rw [filesOf_eq_none_of_not_cliKey hk1 hp,
        filesOf_eq_none_of_not_cliKey hk2 hp]
    | true =>
      rw [filesOf_eq_filesLookup hk1 hp, filesOf_eq_filesLookup hk2 hp]
      unfold encodeKeygenOut CryptoVerification.SignalSession.encodeKeygenOutFor
      rw [filesLookup_append, filesLookup_append, filesLookup_append]
      have hpub_none :
          filesLookup (encodePublicDir pub) (Arm64.normalizePath p) = none := by
        apply filesLookup_none_of_forall_ne
        intro f hf heq
        have hpf := (encodePublicDir_keys_valid pub f hf).2.2
        unfold isPublicPath at hpf hnpub
        rw [heq] at hpf; rw [hpf] at hnpub; cases hnpub
      rw [hpub_none]
      have hnbk' : ∀ i : BitVec 32,
          Arm64.normalizePath p ≠ Arm64.normalizePath (baseKeysFile i) :=
        fun i h => hnbk ⟨i, h⟩
      have hdir_eq :
          filesLookup (encodeDir W st) (Arm64.normalizePath p) =
            filesLookup
              (CryptoVerification.SignalSession.encodeDirForNoEmptyBaseKeys W
                (partyAddress st.party) st)
              (Arm64.normalizePath p) := by
        unfold encodeDir
          CryptoVerification.SignalSession.encodeDirForNoEmptyBaseKeys
        simp only [filesLookup_append]
        rw [klr_lookup_eq_non_bk st.kyberLastResort hnbk']
      rw [hdir_eq]
      by_cases hc : Arm64.normalizePath p = ["coins"]
      · have hnc : filesLookup
            (CryptoVerification.SignalSession.encodeDirForNoEmptyBaseKeys W
              (partyAddress st.party) st)
            (Arm64.normalizePath p) = none :=
          filesLookup_none_of_forall_ne
            (fun f hf => by rw [hc]; exact encodeDirNoEmpty_no_coins W st f hf)
        rw [hnc]
        simp [filesLookup, norm_coinsFile, hc]
      · have hcn : filesLookup [(coinsFile, coins)] (Arm64.normalizePath p) = none := by
          simp only [filesLookup]
          rw [norm_coinsFile, beq_false_of_ne (Ne.symm hc)]; rfl
        rw [hcn]
        cases filesLookup
            (CryptoVerification.SignalSession.encodeDirForNoEmptyBaseKeys W
              (partyAddress st.party) st)
            (Arm64.normalizePath p) <;> rfl
  · have hcli : isCliFsKeyBool (Arm64.normalizePath (baseKeysFile idx)) = true := by
      rw [norm_baseKeysFile]; rfl
    rw [filesOf_eq_filesLookup hk1 hcli, filesOf_eq_filesLookup hk2 hcli]
    have hlhs :
        (filesLookup (encodeDir W st ++ [(coinsFile, coins)])
          (Arm64.normalizePath (baseKeysFile idx))).getD [] = [] := by
      rw [filesLookup_append]
      have hcn : filesLookup [(coinsFile, coins)]
          (Arm64.normalizePath (baseKeysFile idx)) = none := by
        apply filesLookup_none_of_forall_ne
        intro f hf; simp only [List.mem_singleton] at hf; subst hf
        dsimp only; rw [norm_coinsFile, norm_baseKeysFile]
        exact list_head_ne (by decide)
      rw [hcn]
      unfold encodeDir
      rw [filesLookup_append]
      have hklr_val : ∀ l : List (BitVec 32 × CryptoVerification.SignalSession.PqKyberKey ×
          List (BitVec 32 × List.Vector (BitVec 8) 32)),
          (∀ e ∈ l, e.2.2 = []) →
          (filesLookup
            (l.map fun (i, k, seen) =>
              [(lastResortKyberPreKeyFile i,
                  CryptoVerification.SignalSession.kyberRecordBytes i k),
               (baseKeysFile i,
                  CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten
            (Arm64.normalizePath (baseKeysFile idx))) = none ∨
          (filesLookup
            (l.map fun (i, k, seen) =>
              [(lastResortKyberPreKeyFile i,
                  CryptoVerification.SignalSession.kyberRecordBytes i k),
               (baseKeysFile i,
                  CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten
            (Arm64.normalizePath (baseKeysFile idx))) = some [] := by
        intro l hl
        induction l with
        | nil => exact Or.inl rfl
        | cons hd tl ih =>
          rcases hd with ⟨i, k, seen⟩
          have hs : seen = [] := hl (i, k, seen) List.mem_cons_self
          subst hs
          simp only [List.map_cons, List.flatten_cons, filesLookup_append]
          rcases ih (fun e he => hl e (List.mem_cons_of_mem _ he)) with h | h
          · rw [h]
            have hlr_ne :
                (Arm64.normalizePath (lastResortKyberPreKeyFile i) ==
                  Arm64.normalizePath (baseKeysFile idx)) = false :=
              beq_false_of_ne (norm_lr_ne_bk i idx)
            by_cases hbe :
                Arm64.normalizePath (baseKeysFile i) =
                  Arm64.normalizePath (baseKeysFile idx)
            · exact Or.inr (by simp [filesLookup, hbe, CryptoVerification.SignalSession.baseKeysBytes])
            · exact Or.inl (by simp [filesLookup, hlr_ne, beq_false_of_ne hbe])
          · rw [h]; exact Or.inr rfl
      rcases hklr_val st.kyberLastResort hklr with hnone | hsome
      · rw [hnone]
        dsimp only
        rw [filesLookup_none_of_forall_ne]
        · rfl
        · intro f hf
          rw [norm_baseKeysFile]
          simp only [List.mem_append] at hf
          rcases hf with (((((h1 | h2) | h3) | h4) | h5) | h6)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl <;> dsimp only
            · rw [show Arm64.normalizePath addressFile = ["address"] by decide]
              exact list_head_ne (by decide)
            · rw [show Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] by decide]
              exact list_head_ne (by decide)
            · rw [show Arm64.normalizePath registrationIdFile = ["registration-id"] by decide]
              exact list_head_ne (by decide)
          · cases h : st.peerId <;> simp [h] at h2
            subst h2; dsimp only; rw [norm_identityFile]; exact list_head_ne (by decide)
          · cases h : st.session <;> simp [h] at h3
            subst h3; dsimp only; rw [norm_sessionFile]; exact list_head_ne (by decide)
          · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
            dsimp only; rw [norm_signedPreKeyFile]; exact list_head_ne (by decide)
          · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
            dsimp only; rw [norm_oneTimePreKeyFile]; exact list_head_ne (by decide)
          · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
            dsimp only; rw [norm_oneTimeKyberPreKeyFile]; exact list_head_ne (by decide)
      · rw [hsome]; rfl
    have hrhs :
        (filesLookup (encodeKeygenOut W st pub coins)
          (Arm64.normalizePath (baseKeysFile idx))).getD [] = [] := by
      have hnone : filesLookup (encodeKeygenOut W st pub coins)
          (Arm64.normalizePath (baseKeysFile idx)) = none := by
        apply filesLookup_none_of_forall_ne
        intro f hf
        rw [norm_baseKeysFile]
        unfold encodeKeygenOut CryptoVerification.SignalSession.encodeKeygenOutFor
          CryptoVerification.SignalSession.encodeDirForNoEmptyBaseKeys at hf
        simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with (rfl | ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)) | h8
        · dsimp only; rw [norm_coinsFile]; exact list_head_ne (by decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl <;> dsimp only
          · rw [show Arm64.normalizePath addressFile = ["address"] by decide]
            exact list_head_ne (by decide)
          · rw [show Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] by decide]
            exact list_head_ne (by decide)
          · rw [show Arm64.normalizePath registrationIdFile = ["registration-id"] by decide]
            exact list_head_ne (by decide)
        · cases h : st.peerId <;> simp [h] at h2
          subst h2; dsimp only; rw [norm_identityFile]; exact list_head_ne (by decide)
        · cases h : st.session <;> simp [h] at h3
          subst h3; dsimp only; rw [norm_sessionFile]; exact list_head_ne (by decide)
        · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
          dsimp only; rw [norm_signedPreKeyFile]; exact list_head_ne (by decide)
        · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
          dsimp only; rw [norm_oneTimePreKeyFile]; exact list_head_ne (by decide)
        · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
          dsimp only; rw [norm_oneTimeKyberPreKeyFile]; exact list_head_ne (by decide)
        · rcases List.mem_flatten.mp h7 with ⟨xs, hxs, hfxs⟩
          rcases List.mem_map.mp hxs with ⟨⟨i, k, seen⟩, hmem, rfl⟩
          have hs : seen = [] := hklr (i, k, seen) hmem
          subst hs
          simp only [List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hfxs
          subst hfxs
          have hne := norm_lr_ne_bk i idx
          rw [norm_baseKeysFile] at hne; exact hne
        · have hpf := (encodePublicDir_keys_valid pub f h8).2.2
          intro he; unfold isPublicPath at hpf; rw [he] at hpf; cases hpf
      rw [hnone]; rfl
    rw [hlhs, hrhs]

/-- Pinning `peerId := some k` on a `PqParty` matches appending
`(identityFile (partyAddressName st.party.other), k.serialize)`. -/
theorem filesOf_encodeDir_withPeerId (W : PEParams) (st : PqParty)
    (k : CryptoGames.LibsignalSession.IdentityKey) :
    filesOf (encodeDir W { st with peerId := some k }) =
      filesOf (encodeDir W st ++
        [(identityFile (partyAddressName st.party.other), k.serialize)]) := by
  have hk1 := fun f hf =>
    (encodeDir_keys_valid W { st with peerId := some k } f hf).1
  have hk2 : ∀ f ∈ encodeDir W st ++
      [(identityFile (partyAddressName st.party.other), k.serialize)],
      isCliFsKeyBool (Arm64.normalizePath f.1) = true := by
    intro f hf; rcases List.mem_append.mp hf with h | h
    · exact (encodeDir_keys_valid W st f h).1
    · simp only [List.mem_singleton] at h; subst h
      dsimp only; rw [norm_identityFile]; rfl
  funext p
  cases hp : isCliFsKeyBool (Arm64.normalizePath p) with
  | false =>
    rw [filesOf_eq_none_of_not_cliKey hk1 hp,
      filesOf_eq_none_of_not_cliKey hk2 hp]
  | true =>
    rw [filesOf_eq_filesLookup hk1 hp, filesOf_eq_filesLookup hk2 hp]
    rw [filesLookup_append]
    unfold encodeDir
    simp only [filesLookup_append]
    by_cases hid : Arm64.normalizePath p =
        Arm64.normalizePath (identityFile (partyAddressName st.party.other))
    · rw [hid]
      have hne_all : ∀ (l : List (String × List (BitVec 8))),
          (∀ f ∈ l, Arm64.normalizePath f.1 ≠
            Arm64.normalizePath (identityFile (partyAddressName st.party.other))) →
          filesLookup l (Arm64.normalizePath (identityFile (partyAddressName st.party.other))) =
            none := fun _ h => filesLookup_none_of_forall_ne h
      rw [hne_all _ (fun f hf => by
        rcases List.mem_flatten.mp hf with ⟨xs, hxs, hfxs⟩
        rcases List.mem_map.mp hxs with ⟨⟨i, _, _⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfxs
        rcases hfxs with rfl | rfl
        · dsimp only; rw [norm_lastResortKyberPreKeyFile, norm_identityFile]
          exact list_head_ne (by decide)
        · dsimp only; rw [norm_baseKeysFile, norm_identityFile]
          exact list_head_ne (by decide))]
      rw [hne_all _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨⟨i, _⟩, _, rfl⟩
        dsimp only; rw [norm_oneTimeKyberPreKeyFile, norm_identityFile]
        exact list_head_ne (by decide))]
      rw [hne_all _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨⟨i, _⟩, _, rfl⟩
        dsimp only; rw [norm_oneTimePreKeyFile, norm_identityFile]
        exact list_head_ne (by decide))]
      rw [hne_all _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨⟨i, _⟩, _, rfl⟩
        dsimp only; rw [norm_signedPreKeyFile, norm_identityFile]
        exact list_head_ne (by decide))]
      rw [hne_all _ (fun f hf => by
        cases h : st.session <;> simp [h] at hf; subst hf
        dsimp only; rw [norm_sessionFile, norm_identityFile]
        exact list_head_ne (by decide))]
      simp only [filesLookup, beq_self_eq_true, ↓reduceIte]
    · have hne : (Arm64.normalizePath (identityFile (partyAddressName st.party.other)) ==
          Arm64.normalizePath p) = false := beq_false_of_ne (Ne.symm hid)
      simp only [filesLookup, hne, Bool.false_eq_true, ↓reduceIte]
      cases st.peerId with
      | none => rfl
      | some k0 => simp [filesLookup, hne]

/-! ## 6. Decidable Concrete File-List Checkers -/

/-- Decidable check that `l₁` and `l₂` have valid CLI keys and satisfy
`DirReadEquiv (filesOf l₁) (filesOf l₂)` (allowing empty vs missing for
`baseKeysFile 1#32`). -/
def dirReadEquivCheck (l₁ l₂ : List (String × Bytes)) : Bool :=
  l₁.all (fun f => isCliFsKeyBool (Arm64.normalizePath f.1)) &&
  l₂.all (fun f => isCliFsKeyBool (Arm64.normalizePath f.1)) &&
  (l₁ ++ l₂).all fun f =>
    let np := Arm64.normalizePath f.1
    if isPublicPath f.1 then true
    else if np == ["last-resort-kyber-pre-keys", "1.base-keys"] then
      (filesLookup l₁ np).getD [] == (filesLookup l₂ np).getD []
    else
      filesLookup l₁ np == filesLookup l₂ np

theorem dirReadEquiv_of_check {l₁ l₂ : List (String × Bytes)}
    (h : dirReadEquivCheck l₁ l₂ = true) :
    (∀ f ∈ l₁, isCliFsKeyBool (Arm64.normalizePath f.1) = true) ∧
    (∀ f ∈ l₂, isCliFsKeyBool (Arm64.normalizePath f.1) = true) ∧
    DirReadEquiv (filesOf l₁) (filesOf l₂) := by
  unfold dirReadEquivCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨hk1, hk2⟩, hcmp⟩
  have hbk1 := norm_baseKeysFile_one
  refine ⟨hk1, hk2, fun p hnpub hnbk => ?_, fun idx => ?_⟩
  · cases hp : isCliFsKeyBool (Arm64.normalizePath p) with
    | false =>
      rw [filesOf_eq_none_of_not_cliKey hk1 hp,
        filesOf_eq_none_of_not_cliKey hk2 hp]
    | true =>
      rw [filesOf_eq_filesLookup hk1 hp, filesOf_eq_filesLookup hk2 hp]
      by_cases hmem : ∃ f ∈ l₁ ++ l₂, Arm64.normalizePath f.1 = Arm64.normalizePath p
      · rcases hmem with ⟨f, hf, hfeq⟩
        have hcf := hcmp f hf
        have hfnp : isPublicPath f.1 = false := by
          unfold isPublicPath at hnpub ⊢; rw [hfeq]; exact hnpub
        have hne1 :
            (Arm64.normalizePath f.1 ==
              ["last-resort-kyber-pre-keys", "1.base-keys"]) = false := by
          apply beq_false_of_ne
          intro he
          exact hnbk ⟨1#32, hfeq.symm.trans (he.trans hbk1.symm)⟩
        rw [hfnp, hne1] at hcf
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hfeq] at hcf
        exact hcf
      · push Not at hmem
        have h1 : filesLookup l₁ (Arm64.normalizePath p) = none :=
          filesLookup_none_of_forall_ne (fun f hf => hmem f (List.mem_append_left _ hf))
        have h2 : filesLookup l₂ (Arm64.normalizePath p) = none :=
          filesLookup_none_of_forall_ne (fun f hf => hmem f (List.mem_append_right _ hf))
        rw [h1, h2]
  · have hcli : isCliFsKeyBool (Arm64.normalizePath (baseKeysFile idx)) = true := by
      rw [norm_baseKeysFile]; rfl
    rw [filesOf_eq_filesLookup hk1 hcli, filesOf_eq_filesLookup hk2 hcli]
    by_cases hmem : ∃ f ∈ l₁ ++ l₂,
        Arm64.normalizePath f.1 = Arm64.normalizePath (baseKeysFile idx)
    · rcases hmem with ⟨f, hf, hfeq⟩
      have hcf := hcmp f hf
      have hfnp : isPublicPath f.1 = false := by
        unfold isPublicPath; rw [hfeq, norm_baseKeysFile]; rfl
      rw [hfnp] at hcf
      simp only [Bool.false_eq_true, ↓reduceIte, hfeq] at hcf
      split at hcf
      · exact beq_iff_eq.mp hcf
      · rw [beq_iff_eq.mp hcf]
    · push Not at hmem
      have h1 : filesLookup l₁ (Arm64.normalizePath (baseKeysFile idx)) = none :=
        filesLookup_none_of_forall_ne (fun f hf => hmem f (List.mem_append_left _ hf))
      have h2 : filesLookup l₂ (Arm64.normalizePath (baseKeysFile idx)) = none :=
        filesLookup_none_of_forall_ne (fun f hf => hmem f (List.mem_append_right _ hf))
      rw [h1, h2]

/-- Decidable check that `nextFiles` (for a `send`/`recv` call with coins `c'`)
has valid non-bundle CLI keys, sets `"coins"` to `c'`, and agrees with `outFiles`
on every non-public, non-bundle, non-coins path. -/
def stepCompatCheck (outFiles nextFiles : List (String × Bytes))
    (c' : Bytes) : Bool :=
  outFiles.all (fun f => isCliFsKeyBool (Arm64.normalizePath f.1)) &&
  nextFiles.all (fun f => isCliFsKeyBool (Arm64.normalizePath f.1) &&
    !isBundleKeyBool (Arm64.normalizePath f.1)) &&
  (filesLookup nextFiles ["coins"] == some c') &&
  (outFiles ++ nextFiles).all fun f =>
    let np := Arm64.normalizePath f.1
    if isPublicPath f.1 || isBundleKeyBool np || (np == ["coins"]) then true
    else if np == ["last-resort-kyber-pre-keys", "1.base-keys"] then
      (filesLookup outFiles np).getD [] == (filesLookup nextFiles np).getD []
    else
      filesLookup outFiles np == filesLookup nextFiles np

private theorem encodeDir_same_domain {W : PEParams} {st st' : PqParty}
    (hparty : st'.party = st.party)
    (hpeer : st.peerId.isSome → st'.peerId.isSome)
    (hsess : st.session.isSome → st'.session.isSome)
    (hsig : ∀ i, i ∈ st.signed.map (·.1) → i ∈ st'.signed.map (·.1))
    (hot : ∀ i, i ∈ st.oneTime.map (·.1) → i ∈ st'.oneTime.map (·.1))
    (hkot : ∀ i, i ∈ st.kyberOneTime.map (·.1) → i ∈ st'.kyberOneTime.map (·.1))
    (hklr : ∀ i, i ∈ st.kyberLastResort.map (·.1) →
      i ∈ st'.kyberLastResort.map (·.1))
    {np : Arm64.FsPath} (hnone : filesLookup (encodeDir W st') np = none) :
    filesLookup (encodeDir W st) np = none := by
  have hmem_some : ∀ {l : List (String × Bytes)} {p : String} {bs : Bytes},
      (p, bs) ∈ l → Arm64.normalizePath p = np → filesLookup l np ≠ none := by
    intro l p bs hmem hnp
    induction l with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨q, qbs⟩
      simp only [filesLookup]
      cases htl : filesLookup tl np with
      | some v => simp
      | none =>
        rcases List.mem_cons.mp hmem with hEq | hIn
        · cases hEq; simp [hnp]
        · exact absurd htl (ih hIn)
  apply filesLookup_none_of_forall_ne
  intro f hf hnp
  have hnot : ∀ f' ∈ encodeDir W st', Arm64.normalizePath f'.1 ≠ np := by
    intro f' hf' hnp'
    exact hmem_some hf' hnp' hnone
  unfold encodeDir at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl
    · exact hnot (addressFile,
          CryptoVerification.SignalSession.textBytes (partyAddress st'.party).text)
        (by unfold encodeDir; simp) hnp
    · exact hnot (identityKeyPairFile,
          CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
            ⟨CryptoVerification.E2E.djbKey
                (CryptoVerification.E2E.keyPairOf W.C st'.me.idPriv).publicKey.bytes,
              st'.me.idPriv.toList⟩)
        (by unfold encodeDir; simp) hnp
    · exact hnot (registrationIdFile, CryptoVerification.SignalSession.le32 st'.me.regId)
        (by unfold encodeDir; simp) hnp
  · cases hp0 : st.peerId with
    | none => simp [hp0] at h2
    | some k0 =>
      simp only [hp0, List.mem_singleton] at h2; subst h2
      have hsp := hpeer (by simp [hp0])
      cases hp1 : st'.peerId with
      | none => simp [hp1] at hsp
      | some k1 =>
        exact hnot (identityFile (partyAddressName st'.party.other), k1.serialize)
          (by unfold encodeDir; simp [hp1]) (by rw [hparty]; exact hnp)
  · cases hs0 : st.session with
    | none => simp [hs0] at h3
    | some sg0 =>
      simp only [hs0, List.mem_singleton] at h3; subst h3
      have hss := hsess (by simp [hs0])
      cases hs1 : st'.session with
      | none => simp [hs1] at hss
      | some sg1 =>
        rcases sg1 with ⟨x1, g1⟩
        exact hnot (sessionFile (partyAddress st'.party.other),
            CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x1) g1)
          (by unfold encodeDir; simp [hs1]) (by rw [hparty]; exact hnp)
  · rcases List.mem_map.mp h4 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi := hsig i (List.mem_map.mpr ⟨(i, k), hmem, rfl⟩)
    rcases List.mem_map.mp hi with ⟨⟨i', k'⟩, hmem', hi'⟩
    dsimp only at hi'; subst hi'
    exact hnot (signedPreKeyFile i',
        CryptoVerification.SignalSession.signedRecordBytes W.C i' k')
      (by
        unfold encodeDir
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨(i', k'), hmem', rfl⟩)))))
      hnp
  · rcases List.mem_map.mp h5 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi := hot i (List.mem_map.mpr ⟨(i, k), hmem, rfl⟩)
    rcases List.mem_map.mp hi with ⟨⟨i', k'⟩, hmem', hi'⟩
    dsimp only at hi'; subst hi'
    cases k' with
    | none =>
      exact hnot (oneTimePreKeyFile i', [])
        (by
          unfold encodeDir
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨(i', none), hmem', rfl⟩))))
        hnp
    | some sk =>
      exact hnot (oneTimePreKeyFile i',
          CryptoVerification.SignalSession.oneTimeRecordBytes W.C i' sk)
        (by
          unfold encodeDir
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨(i', some sk), hmem', rfl⟩))))
        hnp
  · rcases List.mem_map.mp h6 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi := hkot i (List.mem_map.mpr ⟨(i, k), hmem, rfl⟩)
    rcases List.mem_map.mp hi with ⟨⟨i', k'⟩, hmem', hi'⟩
    dsimp only at hi'; subst hi'
    cases k' with
    | none =>
      exact hnot (oneTimeKyberPreKeyFile i', [])
        (by
          unfold encodeDir
          exact List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨(i', none), hmem', rfl⟩)))
        hnp
    | some kk =>
      exact hnot (oneTimeKyberPreKeyFile i',
          CryptoVerification.SignalSession.kyberRecordBytes i' kk)
        (by
          unfold encodeDir
          exact List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨(i', some kk), hmem', rfl⟩)))
        hnp
  · rcases List.mem_flatten.mp h7 with ⟨xs, hxs, hfxs⟩
    rcases List.mem_map.mp hxs with ⟨⟨i, k, seen⟩, hmem, rfl⟩
    have hi := hklr i (List.mem_map.mpr ⟨(i, k, seen), hmem, rfl⟩)
    rcases List.mem_map.mp hi with ⟨⟨i', k', seen'⟩, hmem', hi'⟩
    dsimp only at hi'; subst hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfxs
    rcases hfxs with rfl | rfl
    · exact hnot (lastResortKyberPreKeyFile i',
          CryptoVerification.SignalSession.kyberRecordBytes i' k')
        (by
          unfold encodeDir
          exact List.mem_append_right _
            (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(i', k', seen'), hmem', rfl⟩,
              by simp⟩))
        hnp
    · exact hnot (baseKeysFile i',
          CryptoVerification.SignalSession.baseKeysBytes seen')
        (by
          unfold encodeDir
          exact List.mem_append_right _
            (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(i', k', seen'), hmem', rfl⟩,
              by simp⟩))
        hnp

/-- Lift `DirReadEquiv` from an accepted step's output directory to the next
`send`/`recv` call's input directory (dropping `bundle/*`, replacing `coins`). -/
theorem dirReadEquiv_after_step {W : PEParams} {st st' : PqParty}
    {extra outFiles nextFiles : List (String × Bytes)} {c c' : Bytes}
    (hextra_k : ∀ f ∈ extra, isCliFsKeyBool (Arm64.normalizePath f.1) = true ∧
      isBundleKeyBool (Arm64.normalizePath f.1) = true)
    (hparty : st'.party = st.party)
    (hpeer : st.peerId.isSome → st'.peerId.isSome)
    (hsess : st.session.isSome → st'.session.isSome)
    (hsig : ∀ i, i ∈ st.signed.map (·.1) → i ∈ st'.signed.map (·.1))
    (hot : ∀ i, i ∈ st.oneTime.map (·.1) → i ∈ st'.oneTime.map (·.1))
    (hkot : ∀ i, i ∈ st.kyberOneTime.map (·.1) → i ∈ st'.kyberOneTime.map (·.1))
    (hklr : ∀ i, i ∈ st.kyberLastResort.map (·.1) →
      i ∈ st'.kyberLastResort.map (·.1))
    (hd : DirReadEquiv
      (filesOf ((encodeDir W st ++ extra ++ [(coinsFile, c)]) ++ encodeDir W st'))
      (filesOf outFiles))
    (hchk : stepCompatCheck outFiles nextFiles c' = true) :
    (∀ f ∈ nextFiles, isCliFsKeyBool (Arm64.normalizePath f.1) = true ∧
      isBundleKeyBool (Arm64.normalizePath f.1) = false) ∧
    DirReadEquiv
      (filesOf (encodeDir W st' ++ [(coinsFile, c')]))
      (filesOf nextFiles) := by
  unfold stepCompatCheck at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨hout_k, hnext_k⟩, hcoins⟩, hcmp⟩
  have hnext_cli : ∀ f ∈ nextFiles, isCliFsKeyBool (Arm64.normalizePath f.1) = true :=
    fun f hf => (hnext_k f hf).1
  have hnext_nb : ∀ f ∈ nextFiles, isBundleKeyBool (Arm64.normalizePath f.1) = false :=
    fun f hf => (hnext_k f hf).2
  have hlhs_k : ∀ f ∈ encodeDir W st' ++ [(coinsFile, c')],
      isCliFsKeyBool (Arm64.normalizePath f.1) = true := by
    intro f hf; rcases List.mem_append.mp hf with h | h
    · exact (encodeDir_keys_valid W st' f h).1
    · simp only [List.mem_singleton] at h; subst h; dsimp only; decide
  have hstep_k :
      ∀ f ∈ (encodeDir W st ++ extra ++ [(coinsFile, c)]) ++ encodeDir W st',
        isCliFsKeyBool (Arm64.normalizePath f.1) = true := by
    intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with (((h1 | h2) | rfl) | h4)
    · exact (encodeDir_keys_valid W st f h1).1
    · exact (hextra_k f h2).1
    · dsimp only; decide
    · exact (encodeDir_keys_valid W st' f h4).1
  have hbk1 := norm_baseKeysFile_one
  have hstep_eq_st' : ∀ np : Arm64.FsPath,
      isBundleKeyBool np = false → np ≠ ["coins"] →
      filesLookup ((encodeDir W st ++ extra ++ [(coinsFile, c)]) ++ encodeDir W st') np =
        filesLookup (encodeDir W st') np := by
    intro np hnb hnc
    rw [filesLookup_append]
    cases h : filesLookup (encodeDir W st') np with
    | some v => rfl
    | none =>
      rw [filesLookup_append, filesLookup_append]
      have hcn : filesLookup [(coinsFile, c)] np = none := by
        apply filesLookup_none_of_forall_ne
        intro f hf; simp only [List.mem_singleton] at hf; subst hf
        dsimp only; rw [norm_coinsFile]; exact Ne.symm hnc
      have hex : filesLookup extra np = none := by
        apply filesLookup_none_of_forall_ne
        intro f hf heq
        have hb := (hextra_k f hf).2
        rw [heq, hnb] at hb; cases hb
      rw [hcn, hex]
      exact encodeDir_same_domain hparty hpeer hsess hsig hot hkot hklr h
  refine ⟨fun f hf => ⟨hnext_cli f hf, hnext_nb f hf⟩, fun p hnpub hnbk => ?_, fun idx => ?_⟩
  · cases hp : isCliFsKeyBool (Arm64.normalizePath p) with
    | false =>
      rw [filesOf_eq_none_of_not_cliKey hlhs_k hp,
        filesOf_eq_none_of_not_cliKey hnext_cli hp]
    | true =>
      rw [filesOf_eq_filesLookup hlhs_k hp, filesOf_eq_filesLookup hnext_cli hp]
      by_cases hc : Arm64.normalizePath p = ["coins"]
      · rw [hc, beq_iff_eq.mp hcoins, filesLookup_append]
        have h1 : filesLookup [(coinsFile, c')] ["coins"] = some c' := by
          simp [filesLookup, norm_coinsFile]
        rw [h1]
      · by_cases hbun : isBundleKeyBool (Arm64.normalizePath p) = true
        · have h1 : filesLookup (encodeDir W st' ++ [(coinsFile, c')])
              (Arm64.normalizePath p) = none := by
            apply filesLookup_none_of_forall_ne
            intro f hf heq
            rcases List.mem_append.mp hf with h | h
            · have hb := (encodeDir_keys_valid W st' f h).2
              rw [heq, hbun] at hb; cases hb
            · simp only [List.mem_singleton] at h; subst h
              have : isBundleKeyBool (Arm64.normalizePath coinsFile) = false := by decide
              rw [heq, hbun] at this; cases this
          have h2 : filesLookup nextFiles (Arm64.normalizePath p) = none := by
            apply filesLookup_none_of_forall_ne
            intro f hf heq
            have hb := hnext_nb f hf
            rw [heq, hbun] at hb; cases hb
          rw [h1, h2]
        · have hbunf : isBundleKeyBool (Arm64.normalizePath p) = false :=
            Bool.eq_false_iff.mpr hbun
          have hd1 := hd.1 p hnpub hnbk
          rw [filesOf_eq_filesLookup hstep_k hp, filesOf_eq_filesLookup hout_k hp,
            hstep_eq_st' _ hbunf hc] at hd1
          rw [filesLookup_append]
          have hcn : filesLookup [(coinsFile, c')] (Arm64.normalizePath p) = none := by
            apply filesLookup_none_of_forall_ne
            intro f hf; simp only [List.mem_singleton] at hf; subst hf
            dsimp only; rw [norm_coinsFile]; exact Ne.symm hc
          rw [hcn, hd1]
          by_cases hmem : ∃ f ∈ outFiles ++ nextFiles,
              Arm64.normalizePath f.1 = Arm64.normalizePath p
          · rcases hmem with ⟨f, hf, hfeq⟩
            have hcf := hcmp f hf
            have hfnp : isPublicPath f.1 = false := by
              unfold isPublicPath at hnpub ⊢; rw [hfeq]; exact hnpub
            have hne1 :
                (Arm64.normalizePath f.1 ==
                  ["last-resort-kyber-pre-keys", "1.base-keys"]) = false := by
              apply beq_false_of_ne
              intro he
              exact hnbk ⟨1#32, hfeq.symm.trans (he.trans hbk1.symm)⟩
            have hfc : (Arm64.normalizePath f.1 == ["coins"]) = false :=
              beq_false_of_ne (hfeq.symm ▸ hc)
            rw [hfnp, hfeq, hbunf, ← hfeq, hfc, hne1] at hcf
            simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
              hfeq] at hcf
            exact hcf
          · push Not at hmem
            have h1 : filesLookup outFiles (Arm64.normalizePath p) = none :=
              filesLookup_none_of_forall_ne (fun f hf => hmem f (List.mem_append_left _ hf))
            have h2 : filesLookup nextFiles (Arm64.normalizePath p) = none :=
              filesLookup_none_of_forall_ne (fun f hf => hmem f (List.mem_append_right _ hf))
            rw [h1, h2]
  · have hcli : isCliFsKeyBool (Arm64.normalizePath (baseKeysFile idx)) = true := by
      rw [norm_baseKeysFile]; rfl
    have hbunf : isBundleKeyBool (Arm64.normalizePath (baseKeysFile idx)) = false := by
      rw [norm_baseKeysFile]; rfl
    have hnc : Arm64.normalizePath (baseKeysFile idx) ≠ ["coins"] := by
      rw [norm_baseKeysFile]; exact list_head_ne (by decide)
    have hd2 := hd.2 idx
    rw [filesOf_eq_filesLookup hstep_k hcli, filesOf_eq_filesLookup hout_k hcli,
      hstep_eq_st' _ hbunf hnc] at hd2
    rw [filesOf_eq_filesLookup hlhs_k hcli, filesOf_eq_filesLookup hnext_cli hcli,
      filesLookup_append]
    have hcn : filesLookup [(coinsFile, c')] (Arm64.normalizePath (baseKeysFile idx)) = none := by
      apply filesLookup_none_of_forall_ne
      intro f hf; simp only [List.mem_singleton] at hf; subst hf
      dsimp only; rw [norm_coinsFile]; exact Ne.symm hnc
    rw [hcn, hd2]
    by_cases hmem : ∃ f ∈ outFiles ++ nextFiles,
        Arm64.normalizePath f.1 = Arm64.normalizePath (baseKeysFile idx)
    · rcases hmem with ⟨f, hf, hfeq⟩
      have hcf := hcmp f hf
      have hfnp : isPublicPath f.1 = false := by
        unfold isPublicPath; rw [hfeq, norm_baseKeysFile]; rfl
      have hfc : (Arm64.normalizePath f.1 == ["coins"]) = false :=
        beq_false_of_ne (hfeq.symm ▸ hnc)
      rw [hfnp, hfeq, hbunf, ← hfeq, hfc] at hcf
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hfeq] at hcf
      split at hcf
      · exact beq_iff_eq.mp hcf
      · rw [beq_iff_eq.mp hcf]
    · push Not at hmem
      have h1 : filesLookup outFiles (Arm64.normalizePath (baseKeysFile idx)) = none :=
        filesLookup_none_of_forall_ne (fun f hf => hmem f (List.mem_append_left _ hf))
      have h2 : filesLookup nextFiles (Arm64.normalizePath (baseKeysFile idx)) = none :=
        filesLookup_none_of_forall_ne (fun f hf => hmem f (List.mem_append_right _ hf))
      rw [h1, h2]

end BugInjection.Proofs.Computational.Tier1a.FsEquiv

