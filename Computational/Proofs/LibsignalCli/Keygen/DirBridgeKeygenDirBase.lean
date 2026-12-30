/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
-- proof-setup: allow-public-import CliSpecDirReadEquivTotal appears in exported keygenRun_via_hDir signature
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
-- proof-setup: allow-public-import PqStep and lastResortUses appear in exported cliKeygenAfter_of_pqStep signature
public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs
import LibsignalBinary.UntrustedSpecs.SignalSession.FsFold
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Computational.Proofs.LibsignalCli.Entry.CliPqDirRoundtrip
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap

/-!
# Shared Keygen Directory, Path-Normalization, and `KeygenDirInv` Bridges (`DirBridgeKeygenDirBase`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Unifies the duplicated filesystem-key (`IsKeygenFsKey`), `filesOf` lookup/append, path-normalization,
`encodeKeygenOut` / `copyPublicBundle` roundtrip, `FsReadEquiv` / `InputsFsValid`, `KeygenDirInv`,
and universal CLI step (`cliKeygenAfter_of_pqStep`, `keygenRun_via_hDir`) infrastructure shared
between `Keygen/DirBridgeHopA` and `ProcessWellBehaved`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridgeKeygenDirBase

open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (CliSpecDirReadEquivTotal)
open CryptoVerification.E2E (
  Bytes PEParams PreKeyBundleFields cliKeygenAfter cliKeygenAllPaths cliKeygenDirInputs
  cliKeygenPartyPaths cliKeygenReadBack copyPublicBundle djbKey encodeRecordUnderExtras keyPairOf
  keygenDirLookup keygenPartyAddress kyberKey partyAddressName
)
open CryptoVerification.LibsignalCli.Entry (wfPq_step_r3)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open CryptoVerification.SignalSession (
  Address DirReadEquiv FsReadEquiv FsTreeWf Inputs InputsFsValid KeygenPublicDir Outcome
  OutcomeDirReadEquiv PqKyberKey PqParty PqSignedKey PqStep PqxdhPartyInSpecDomain PublicBundle
  addressFile baseKeysBytes baseKeysFile bundleDir cliProcessInputs coinsFile dirsFold encodeDir
  encodeDirForNoEmptyBaseKeys encodeKeygenOut encodeKeygenOutFor encodePublicDir fileCapBytes
  fileOfEntry filesFold filesOf fsView identityFile identityKeyPairFile isBaseKeysPath isPublicPath
  keygenTapeLen kyberRecordBytes lastResortKyberPreKeyFile lastResortUses le32
  oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes partyAddress partyDirs pqInitInputs
  pqKeygenModel pqRecvInputs pqSendInputs publicBundleOf publicIdentityKeyFile
  publicLastResortKyberPreKeyFile publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile
  publicRegistrationIdFile publicSignedPreKeyFile realPEParams registrationIdFile sessionFile
  signedPreKeyFile signedRecordBytes stdioPaths textBytes
)
open LibsignalBinary.UntrustedSpecs.SignalSession (initFsState_entries pqKeygenModel_inSpecDomain)
open LibsignalBinary.UntrustedSpecs.SignalSession.NoFiles (base)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.XEdDSA (realXeddsaSignVec)

private theorem find?_reverse_of_nodup_key {α β : Type} [BEq β] [LawfulBEq β]
    (key : α → β) (k : β) :
    ∀ (l : List α), (l.map key).Nodup →
      l.reverse.find? (fun q => key q == k) = l.find? (fun q => key q == k)
  | [], _ => rfl
  | hd :: tl, hnd => by
      rw [List.map_cons, List.nodup_cons] at hnd
      simp only [List.reverse_cons, List.find?_append, List.find?_cons]
      by_cases heq : (key hd == k) = true
      · have hnone : tl.reverse.find? (fun q => key q == k) = none :=
          List.find?_eq_none.mpr fun q hq hqp =>
            hnd.1 (List.mem_map.mpr ⟨q, List.mem_reverse.mp hq, (eq_of_beq hqp).trans (eq_of_beq heq).symm⟩)
        simp [heq, hnone]
      · simp only [Bool.not_eq_true] at heq
        rw [find?_reverse_of_nodup_key key k tl hnd.2]
        cases tl.find? (fun q => key q == k) with
        | none => simp [heq]
        | some _ => simp [heq]

private theorem find?_filterMap_of_nodup_key {α β γ : Type} [BEq β] [LawfulBEq β]
    (key : α → β) (fs : α → Option γ) (k : β) :
    ∀ (l : List α), (l.map key).Nodup →
      ((l.filterMap fun q => (fs q).map fun bs => (q, bs)).find?
        fun e => key e.1 == k).map Prod.snd =
      match l.find? (fun q => key q == k) with
      | some q => fs q
      | none => none
  | [], _ => rfl
  | hd :: tl, hnd => by
      rw [List.map_cons, List.nodup_cons] at hnd
      cases heq : key hd == k with
      | true =>
          simp only [List.find?_cons, heq]
          cases hfh : fs hd with
          | some _ => simp [hfh, heq]
          | none =>
              have hnone : (tl.filterMap fun q => (fs q).map fun bs => (q, bs)).find?
                  (fun e => key e.1 == k) = none := List.find?_eq_none.mpr fun e he hmatch => by
                rcases List.mem_filterMap.mp he with ⟨q, hq, hmap⟩
                rcases Option.map_eq_some_iff.mp hmap with ⟨_, _, rfl⟩
                exact hnd.1 (List.mem_map.mpr ⟨q, hq, (eq_of_beq hmatch).trans (eq_of_beq heq).symm⟩)
              simp [hfh, hnone]
      | false =>
          cases hfh : fs hd
          all_goals
            simp only [List.filterMap_cons, hfh, Option.map_none, Option.map_some, List.find?_cons, heq]
            exact find?_filterMap_of_nodup_key key fs k tl hnd.2

private theorem find?_eq_some_of_mem_nodup_key {α β : Type} [BEq β] [LawfulBEq β]
    (key : α → β) :
    ∀ {l : List α} {a : α}, (l.map key).Nodup → a ∈ l →
      l.find? (fun x => key x == key a) = some a
  | [], _, _, hm => nomatch hm
  | hd :: tl, a, hnd, hm => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · have hne : (key hd == key a) = false :=
          beq_eq_false_iff_ne.mpr fun h => hnd.1 (List.mem_map.mpr ⟨a, htl, h.symm⟩)
        simp only [List.find?_cons, hne]
        exact find?_eq_some_of_mem_nodup_key key hnd.2 htl

/-- Root-level filenames permitted in a keygen party directory. -/
@[expose] def kgRootNames : List String := ["address", "identity-key-pair", "registration-id", "coins"]

/-- First-level subdirectories permitted in a keygen party directory. -/
@[expose] def kgSubDirs : List String :=
  ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

/-- Root-level filenames permitted under `public/` in a keygen party directory. -/
@[expose] def kgPubRootNames : List String := ["identity-key", "registration-id"]

/-- Subdirectories permitted under `public/` in a keygen party directory. -/
@[expose] def kgPubSubDirs : List String :=
  ["signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]

/-- Predicate identifying normalized filesystem paths belonging to a keygen party or bundle directory. -/
@[expose] def IsKeygenFsKey (k : Arm64.FsPath) : Prop :=
  (∃ r, k = [r] ∧ r ∈ kgRootNames) ∨ (∃ d a, k = [d, a] ∧ d ∈ kgSubDirs) ∨
  (∃ r, k = ["public", r] ∧ r ∈ kgPubRootNames) ∨ (∃ d a, k = ["public", d, a] ∧ d ∈ kgPubSubDirs)

private def isKeygenFsKeyBool : Arm64.FsPath → Bool
  | [r] => kgRootNames.contains r
  | ["public", r] => kgPubRootNames.contains r
  | [d, _] => kgSubDirs.contains d
  | ["public", d, _] => kgPubSubDirs.contains d
  | _ => false

private theorem isKeygenFsKey_iff_bool {k : Arm64.FsPath} :
    IsKeygenFsKey k ↔ isKeygenFsKeyBool k = true := by
  cases k with
  | nil => simp [IsKeygenFsKey, isKeygenFsKeyBool]
  | cons a tl =>
      cases tl with
      | nil => simp [IsKeygenFsKey, isKeygenFsKeyBool]
      | cons b tl2 =>
          cases tl2 with
          | nil =>
              by_cases ha : a = "public"
              · subst ha
                have hnp : "public" ∉ kgSubDirs := by decide
                simp [IsKeygenFsKey, isKeygenFsKeyBool, hnp]
              · simp [IsKeygenFsKey, isKeygenFsKeyBool, ha]
          | cons c tl3 =>
              cases tl3 with
              | nil =>
                  by_cases ha : a = "public"
                  · subst ha
                    simp [IsKeygenFsKey, isKeygenFsKeyBool]
                  · simp [IsKeygenFsKey, isKeygenFsKeyBool, ha]
              | cons _ _ => simp [IsKeygenFsKey, isKeygenFsKeyBool]

private theorem isKeygenFsKey_nonEmpty {k : Arm64.FsPath} (hk : IsKeygenFsKey k) : k.isEmpty = false := by
  cases k with
  | nil => exact absurd (isKeygenFsKey_iff_bool.mp hk) (by decide)
  | cons _ _ => rfl

private theorem isKeygenFsKey_not_dropLast_prefix {k₁ k₂ : Arm64.FsPath}
    (hk₁ : IsKeygenFsKey k₁) (hk₂ : IsKeygenFsKey k₂) :
    k₁ ∉ (Arm64.FsPath.nonEmptyPrefixes k₂).dropLast := by
  intro hm
  have hfalse : isKeygenFsKeyBool k₁ = false := by
    rcases hk₂ with ⟨_, rfl, _⟩ | ⟨d₂, _, rfl, hd₂⟩ | ⟨_, rfl, _⟩ | ⟨d₂, _, rfl, hd₂⟩
    · cases hm
    · change k₁ ∈ [[d₂]] at hm
      rw [List.mem_singleton] at hm
      subst hm
      have hsub : ∀ d ∈ kgSubDirs, isKeygenFsKeyBool [d] = false := by decide
      exact hsub d₂ hd₂
    · change k₁ ∈ [["public"]] at hm
      rw [List.mem_singleton] at hm
      subst hm
      decide
    · change k₁ ∈ [["public"], ["public", d₂]] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · decide
      · have hpsub : ∀ d ∈ kgPubSubDirs, isKeygenFsKeyBool ["public", d] = false := by decide
        exact hpsub d₂ hd₂
  rw [isKeygenFsKey_iff_bool.mp hk₁] at hfalse
  cases hfalse

private theorem foldl_setDir_entries (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    (hwf : FsTreeWf fs.tree) (k : Arm64.FsPath) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k =
      if k ∈ prefs then some .dir else fs.entries k := by
  induction prefs generalizing fs with
  | nil => simp
  | cons p ps ih =>
      rw [List.foldl_cons, ih (fs.setEntry p (some .dir))
        (LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.setEntry hwf p (some .dir))]
      by_cases hps : k ∈ ps
      · simp [hps]
      · rw [LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.state_entries_setEntry hwf p k (some .dir)]
        by_cases hkp : k = p
        · subst hkp
          simp [hps]
        · simp [hps, hkp]

private theorem ite_exists_cons {α β : Type} (P : α → Prop) [DecidablePred P] (a : α) (l : List α)
    (x y : β) [Decidable (∃ z ∈ l, P z)] [Decidable (∃ z ∈ a :: l, P z)] :
    (if ∃ z ∈ l, P z then x else if P a then x else y) =
      if ∃ z ∈ a :: l, P z then x else y := by
  by_cases h1 : ∃ z ∈ l, P z
  · have h2 : ∃ z ∈ a :: l, P z := by
      obtain ⟨z, hz, hzp⟩ := h1
      exact ⟨z, List.mem_cons_of_mem a hz, hzp⟩
    simp only [h1, h2, ↓reduceIte]
  · by_cases h0 : P a
    · have h2 : ∃ z ∈ a :: l, P z := ⟨a, List.mem_cons_self, h0⟩
      simp only [h1, h0, h2, ↓reduceIte]
    · have h2 : ¬ ∃ z ∈ a :: l, P z := fun ⟨z, hz, hzp⟩ =>
        (List.mem_cons.mp hz).elim (fun h => h0 (h ▸ hzp)) fun h => h1 ⟨z, h, hzp⟩
      simp only [h1, h0, h2, ↓reduceIte]

private theorem dirsFold_entries (dirs : List String) (fs : Arm64.FsState)
    (hwf : FsTreeWf fs.tree) (k : Arm64.FsPath) :
    (dirsFold dirs fs).entries k =
      if ∃ d ∈ dirs, k ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then
        some .dir
      else fs.entries k := by
  induction dirs generalizing fs with
  | nil => simp [dirsFold]
  | cons d ds ih =>
      unfold dirsFold at ih ⊢
      rw [List.foldl_cons, ih _ (LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.foldl_dir hwf _),
        foldl_setDir_entries _ fs hwf]
      exact ite_exists_cons (fun x => k ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath x)) d ds _ _

private theorem filesFold_entries_of_isKeygenFsKey (files : List (String × List (BitVec 8)))
    (fs : Arm64.FsState) (hwf : FsTreeWf fs.tree)
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    {k : Arm64.FsPath} (hk : IsKeygenFsKey k) :
    (filesFold files fs).entries k =
      match files.reverse.find? (fun e => Arm64.normalizePath e.1 == k) with
      | some e => some (.file e.2)
      | none => fs.entries k := by
  induction files generalizing fs with
  | nil => simp [filesFold]
  | cons f rest ih =>
      unfold filesFold at ih ⊢
      have hf_kg := hfiles f (List.Mem.head _)
      let fsAnc := (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast.foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs
      let fsStep := fsAnc.setEntry (Arm64.normalizePath f.1) (some (.file f.2))
      have hwf_anc : FsTreeWf fsAnc.tree := LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.foldl_dir hwf
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
      have hwf_step : FsTreeWf fsStep.tree :=
        LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.setEntry hwf_anc
          (Arm64.normalizePath f.1) (some (.file f.2))
      rw [List.foldl_cons]
      dsimp only
      simp only [isKeygenFsKey_nonEmpty hf_kg, Bool.false_eq_true, ↓reduceIte]
      change (List.foldl _ fsStep rest).entries k = _
      rw [ih fsStep hwf_step (fun x hx => hfiles x (List.Mem.tail _ hx)), List.reverse_cons, List.find?_append]
      cases rest.reverse.find? (fun e => Arm64.normalizePath e.1 == k) with
      | some e => rfl
      | none =>
          dsimp only
          rw [LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.state_entries_setEntry hwf_anc _ k _]
          by_cases hkf : Arm64.normalizePath f.1 = k
          · simp [hkf]
          · have hne : k ≠ Arm64.normalizePath f.1 := Ne.symm hkf
            simp only [hne, ↓reduceIte]
            rw [foldl_setDir_entries _ fs hwf]
            simp [beq_false_of_ne hkf, isKeygenFsKey_not_dropLast_prefix hk hf_kg]

private theorem filesFold_entries_of_not_isKeygenFsKey (files : List (String × List (BitVec 8)))
    (fs : Arm64.FsState) (hwf : FsTreeWf fs.tree)
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    {k : Arm64.FsPath} (hnot : ¬ IsKeygenFsKey k) :
    (filesFold files fs).entries k =
      if ∃ f ∈ files, k ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast then
        some .dir
      else fs.entries k := by
  induction files generalizing fs with
  | nil => simp [filesFold]
  | cons f rest ih =>
      unfold filesFold at ih ⊢
      have hf_kg := hfiles f (List.Mem.head _)
      let fsAnc := (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast.foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs
      let fsStep := fsAnc.setEntry (Arm64.normalizePath f.1) (some (.file f.2))
      have hwf_anc : FsTreeWf fsAnc.tree := LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.foldl_dir hwf
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
      have hwf_step : FsTreeWf fsStep.tree :=
        LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.setEntry hwf_anc
          (Arm64.normalizePath f.1) (some (.file f.2))
      rw [List.foldl_cons]
      dsimp only
      simp only [isKeygenFsKey_nonEmpty hf_kg, Bool.false_eq_true, ↓reduceIte]
      change (List.foldl _ fsStep rest).entries k = _
      rw [ih fsStep hwf_step (fun x hx => hfiles x (List.Mem.tail _ hx))]
      have hne : k ≠ Arm64.normalizePath f.1 := fun h => hnot (h ▸ hf_kg)
      rw [LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.state_entries_setEntry hwf_anc _ k _]
      simp only [hne, ↓reduceIte]
      rw [foldl_setDir_entries _ fs hwf]
      exact ite_exists_cons (fun x : String × List (BitVec 8) =>
        k ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath x.1)).dropLast) f rest _ _

private theorem filesOf_eq_fileOfEntry_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p)) :
    filesOf files p = fileOfEntry ((filesFold files {}).entries (Arm64.normalizePath p)) := by
  have hns : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath := fun hm => by
    have hfalse : ∀ q ∈ stdioPaths.map Arm64.normalizePath, isKeygenFsKeyBool q = false := by decide
    have := hfalse _ hm
    rw [isKeygenFsKey_iff_bool.mp hp] at this
    cases this
  unfold filesOf fsView
  simp only [hns, ↓reduceIte]
  show fileOfEntry ((Arm64.Process.initFsState { files := files }).files p) = _
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, Arm64.FsTree.getEntry,
    isKeygenFsKey_nonEmpty hp, Bool.false_eq_true, ↓reduceIte]
  exact congrArg fileOfEntry (initFsState_entries { files := files } (Arm64.normalizePath p) hns)

/-- Expresses `filesOf` on a keygen-keyed list as last-write-wins `find?` over reversed entries. -/
theorem filesOf_eq_last_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1)) :
    filesOf files p =
      (files.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p)).map Prod.snd := by
  rw [filesOf_eq_fileOfEntry_kg files p hp,
    filesFold_entries_of_isKeygenFsKey files {} LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.base hfiles hp]
  cases files.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) with
  | none => exact base (Arm64.normalizePath p)
  | some _ => rfl

/-- Lookup hit lemma for `filesOf` when the rightmost matching normalized keygen path is at the split point. -/
theorem filesOf_hit_kg (pre suf : List (String × List (BitVec 8)))
    (p : String) (bs : List (BitVec 8)) (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hsuf : ∀ f ∈ suf, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ suf, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf (pre ++ (p, bs) :: suf) p = some bs := by
  rw [filesOf_eq_fileOfEntry_kg _ p hp]
  rw [show filesFold (pre ++ (p, bs) :: suf) {} = filesFold ((p, bs) :: suf) (filesFold pre {}) from
    List.foldl_append]
  have hwf_pre : FsTreeWf (filesFold pre {}).tree :=
    LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.filesFold
      LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.base pre
  let fsAnc := (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast.foldl
    (fun acc pref => acc.setEntry pref (some .dir)) (filesFold pre {})
  let fsStep := fsAnc.setEntry (Arm64.normalizePath p) (some (.file bs))
  have hwf_anc : FsTreeWf fsAnc.tree := LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.foldl_dir hwf_pre
    (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast
  have hwf_step : FsTreeWf fsStep.tree :=
    LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.setEntry hwf_anc
      (Arm64.normalizePath p) (some (.file bs))
  rw [show filesFold ((p, bs) :: suf) (filesFold pre {}) =
      filesFold suf (if (Arm64.normalizePath p).isEmpty then filesFold pre {} else fsStep) from rfl]
  simp only [isKeygenFsKey_nonEmpty hp, Bool.false_eq_true, ↓reduceIte]
  rw [filesFold_entries_of_isKeygenFsKey suf fsStep hwf_step hsuf hp,
    List.find?_eq_none.mpr fun e he => mt eq_of_beq (hnin e (List.mem_reverse.mp he)).symm,
    LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.state_entries_setEntry hwf_anc _ _ _]
  simp [fileOfEntry]

/-- Lookup miss lemma for `filesOf` when no entry in a keygen file list has the target normalized path. -/
theorem filesOf_miss_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf files p = none := by
  rw [filesOf_eq_last_kg files p hp hfiles,
    List.find?_eq_none.mpr fun e he => mt eq_of_beq (hnin e (List.mem_reverse.mp he)).symm]
  rfl

/-- Appending keygen-keyed entries disjoint from `p` leaves `filesOf _ p` unchanged. -/
theorem filesOf_append_kg_right (l₁ l₂ : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hl₂ : ∀ f ∈ l₂, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ l₂, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf (l₁ ++ l₂) p = filesOf l₁ p := by
  rw [filesOf_eq_fileOfEntry_kg _ p hp, filesOf_eq_fileOfEntry_kg l₁ p hp]
  unfold filesFold
  rw [List.foldl_append]
  change fileOfEntry ((filesFold l₂ (filesFold l₁ {})).entries (Arm64.normalizePath p)) = _
  rw [filesFold_entries_of_isKeygenFsKey l₂ _
    (LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.filesFold
      LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.base l₁) hl₂ hp,
    List.find?_eq_none.mpr fun e he => mt eq_of_beq (hnin e (List.mem_reverse.mp he)).symm]
  rfl

/-- Any non-keygen normalized path maps to `none` under `filesOf` on a keygen-keyed file list. -/
theorem filesOf_of_not_isKeygenFsKey (files : List (String × List (BitVec 8))) (p : String)
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnot : ¬ IsKeygenFsKey (Arm64.normalizePath p)) :
    filesOf files p = none := by
  unfold filesOf fsView
  split
  · rfl
  rename_i hnot_stdio
  show fileOfEntry ((Arm64.Process.initFsState { files := files }).files p) = none
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, Arm64.FsTree.getEntry]
  split
  · rfl
  change fileOfEntry ((Arm64.Process.initFsState { files := files }).entries (Arm64.normalizePath p)) = none
  rw [initFsState_entries { files := files } (Arm64.normalizePath p) hnot_stdio]
  change fileOfEntry ((filesFold files {}).entries (Arm64.normalizePath p)) = none
  rw [filesFold_entries_of_not_isKeygenFsKey files {} LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.base hfiles hnot]
  split_ifs
  · rfl
  · exact base _

/-- Path-normalization congruence for `filesOf` on keygen-keyed lists. -/
theorem filesOf_eq_of_norm_eq {files : List (String × List (BitVec 8))}
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1)) {p q : String}
    (h : Arm64.normalizePath p = Arm64.normalizePath q) : filesOf files p = filesOf files q := by
  by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg files p hp hfiles, filesOf_eq_last_kg files q (h ▸ hp) hfiles, h]
  · rw [filesOf_of_not_isKeygenFsKey files p hfiles hp, filesOf_of_not_isKeygenFsKey files q hfiles (h ▸ hp)]

private theorem filesOf_eq_some_imp_mem {files : List (String × List (BitVec 8))}
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    {p : String} {bs : List (BitVec 8)} (h : filesOf files p = some bs) :
    ∃ e ∈ files, Arm64.normalizePath e.1 = Arm64.normalizePath p ∧ e.2 = bs := by
  by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg files p hpk hfiles] at h
    cases hf : files.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) with
    | none => simp [hf] at h
    | some e =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        exact ⟨e, List.mem_reverse.mp (List.mem_of_find?_eq_some hf), eq_of_beq (by simpa using List.find?_some hf), h⟩
  · rw [filesOf_of_not_isKeygenFsKey files p hfiles hpk] at h
    cases h

private theorem filesOf_append_kg_point {l extra : List (String × List (BitVec 8))}
    (hl : ∀ f ∈ l, IsKeygenFsKey (Arm64.normalizePath f.1))
    (he : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1)) (p : String) :
    filesOf (l ++ extra) p =
      match (extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p)).map Prod.snd with
      | some bs => some bs
      | none => filesOf l p := by
  have hall : ∀ f ∈ l ++ extra, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => (List.mem_append.mp hf).elim (hl f) (he f)
  by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg _ p hp hall, filesOf_eq_last_kg l p hp hl, List.reverse_append, List.find?_append]
    cases extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) with
    | none => rfl
    | some _ => rfl
  · rw [filesOf_of_not_isKeygenFsKey _ p hall hp, filesOf_of_not_isKeygenFsKey l p hl hp]
    have hnone : extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) = none :=
      List.find?_eq_none.mpr fun e hme hmatch => hp (eq_of_beq hmatch ▸ he e (List.mem_reverse.mp hme))
    simp [hnone]

/-- Injectivity of `Nat.toString` (`toString n = toString m → n = m`). -/
theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

private def CleanSeg (s : String) : Prop :=
  s.toList.all (fun c => c != '/') = true ∧ s.isEmpty = false ∧ s ≠ "." ∧ s ≠ ".."

private theorem cleanSeg_noSlash {s : String} (h : CleanSeg s) : ∀ c ∈ s.toList, c ≠ '/' :=
  fun c hc => bne_iff_ne.mp (List.all_eq_true.mp h.1 c hc)

private theorem cleanSeg_nat (a : Nat) : CleanSeg (toString a) := by
  have hl : (toString a).toList = Nat.toDigits 10 a := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  have hnoDot : ∀ s : String, '.' ∈ s.toList → toString a ≠ s := fun s hs h =>
    absurd (hdig '.' (h ▸ hs)) (by decide)
  refine ⟨List.all_eq_true.mpr fun c hc => bne_iff_ne.mpr fun heq => absurd (heq ▸ hdig c hc) (by decide), ?_,
    hnoDot "." (by decide), hnoDot ".." (by decide)⟩
  cases h : (toString a).isEmpty with
  | false => rfl
  | true => exact absurd (congrArg String.toList (String.isEmpty_iff.mp h)) (hl ▸ Nat.toDigits_ne_nil)

private theorem cleanSeg_baseKeys (a : Nat) : CleanSeg (toString a ++ ".base-keys") := by
  have hlen : 10 ≤ (toString a ++ ".base-keys").toList.length := by
    rw [String.toList_append, List.length_append, show ".base-keys".toList.length = 10 by decide]
    omega
  have hneLen : ∀ s : String, s.toList.length < 10 → toString a ++ ".base-keys" ≠ s := fun s hs h => by
    have := congrArg (fun x => x.toList.length) h
    omega
  refine ⟨List.all_eq_true.mpr fun c hc => ?_, ?_, hneLen "." (by decide), hneLen ".." (by decide)⟩
  · rw [String.toList_append] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact bne_iff_ne.mpr (cleanSeg_noSlash (cleanSeg_nat a) c h1)
    · exact bne_iff_ne.mpr fun h => absurd (h ▸ h2) (by decide)
  · cases h : (toString a ++ ".base-keys").isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) (hneLen "" (by decide))

private theorem splitSlash_go_prefix (cur pref rest : List Char) (h : ∀ c ∈ pref, c ≠ '/') :
    AsmCore.splitSlash.go cur (pref ++ rest) = AsmCore.splitSlash.go (pref.reverse ++ cur) rest := by
  induction pref generalizing cur with
  | nil => rfl
  | cons c tl ih =>
      have hstep : AsmCore.splitSlash.go cur (c :: (tl ++ rest)) = AsmCore.splitSlash.go (c :: cur) (tl ++ rest) := by
        conv_lhs => unfold AsmCore.splitSlash.go
        split
        · contradiction
        · rename_i cs' heq
          injection heq with hc' _
          exact absurd hc' (h c List.mem_cons_self)
        · rename_i c' cs' _ heq
          injection heq with h1 h2
          subst h1 h2
          rfl
      rw [List.cons_append, hstep, ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
      simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_cons {a rest : String} (ha : CleanSeg a) :
    Arm64.splitSlash (a ++ "/" ++ rest) = a :: Arm64.splitSlash rest := by
  unfold Arm64.splitSlash
  simp only [String.toList_append, show "/".toList = ['/'] by decide,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [splitSlash_go_prefix [] a.toList _ (cleanSeg_noSlash ha)]
  conv_lhs => unfold AsmCore.splitSlash.go
  simp only [List.append_nil, List.reverse_reverse, String.ofList_toList]

private theorem splitSlash_single {a : String} (ha : CleanSeg a) :
    Arm64.splitSlash a = [a] := by
  unfold Arm64.splitSlash
  rw [show a.toList = a.toList ++ [] from (List.append_nil _).symm,
    splitSlash_go_prefix [] a.toList [] (cleanSeg_noSlash ha)]
  simp [AsmCore.splitSlash.go]

private theorem norm_and_loadable_of_splitSlash {p : String} {segs : List String}
    (hsplit : Arm64.splitSlash p = segs) (hsegs : ∀ s ∈ segs, CleanSeg s)
    {pre suf : String} (hp : p = pre ++ suf) (hpre : CleanSeg pre) :
    Arm64.normalizePath p = segs ∧ Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Arm64.normalizePath
    rw [hsplit]
    exact List.filter_eq_self.mpr fun s hs => by simp [(hsegs s hs).2.1, bne_iff_ne.mpr (hsegs s hs).2.2.1]
  · rw [hp]
    unfold Arm64.hasLeadingSlash
    rw [String.toList_append]
    cases hl : pre.toList with
    | nil =>
        have hem : pre.isEmpty = true := String.isEmpty_iff.mpr (by simpa using congrArg String.ofList hl)
        have hne := hpre.2.1
        rw [hem] at hne
        cases hne
    | cons c cs =>
        simp only [List.cons_append, List.head?_cons]
        exact beq_eq_false_iff_ne.mpr fun h =>
          cleanSeg_noSlash hpre c (hl ▸ List.mem_cons_self) (Option.some.inj h)
  · unfold Arm64.hasDotDot
    rw [hsplit]
    simp only [List.contains_eq_mem, decide_eq_false_iff_not]
    exact fun hm => (hsegs ".." hm).2.2.2 rfl

private theorem norm_twoSeg_clean {d s : String} (hd : CleanSeg d) (hs : CleanSeg s) :
    Arm64.normalizePath (d ++ "/" ++ s) = [d, s] ∧
    Arm64.hasLeadingSlash (d ++ "/" ++ s) = false ∧
    Arm64.hasDotDot (d ++ "/" ++ s) = false := by
  refine norm_and_loadable_of_splitSlash (suf := "/" ++ s)
    (by rw [splitSlash_cons hd, splitSlash_single hs]) ?_ String.append_assoc hd
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact hd
  · exact hs

private theorem norm_pubSub_clean {sub s : String} (hs : CleanSeg sub) (ht : CleanSeg s) :
    Arm64.normalizePath ("public/" ++ sub ++ "/" ++ s) = ["public", sub, s] ∧
    Arm64.hasLeadingSlash ("public/" ++ sub ++ "/" ++ s) = false ∧
    Arm64.hasDotDot ("public/" ++ sub ++ "/" ++ s) = false := by
  have hpub : CleanSeg "public" := by
    unfold CleanSeg
    decide
  rw [show "public/" ++ sub ++ "/" ++ s = "public" ++ "/" ++ (sub ++ "/" ++ s) by simp [String.append_assoc]]
  refine norm_and_loadable_of_splitSlash (suf := "/" ++ (sub ++ "/" ++ s))
    (by rw [splitSlash_cons hpub, splitSlash_cons hs, splitSlash_single ht]) ?_ String.append_assoc hpub
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hpub
  · exact hs
  · exact ht

/-- Normalized path of `addressFile` (`["address"]`). -/
theorem norm_addressFile : Arm64.normalizePath addressFile = ["address"] := by decide

/-- Normalized path of `identityKeyPairFile` (`["identity-key-pair"]`). -/
theorem norm_identityKeyPairFile : Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] := by
  decide

/-- Normalized path of `registrationIdFile` (`["registration-id"]`). -/
theorem norm_registrationIdFile : Arm64.normalizePath registrationIdFile = ["registration-id"] := by
  decide

/-- Normalized path of `coinsFile` (`["coins"]`). -/
theorem norm_coinsFile : Arm64.normalizePath coinsFile = ["coins"] := by decide

/-- Normalized path of `publicIdentityKeyFile` (`["public", "identity-key"]`). -/
theorem norm_publicIdentityKeyFile : Arm64.normalizePath publicIdentityKeyFile = ["public",
    "identity-key"] := by
  decide

/-- Normalized path of `publicRegistrationIdFile` (`["public", "registration-id"]`). -/
theorem norm_publicRegistrationIdFile : Arm64.normalizePath publicRegistrationIdFile = ["public",
    "registration-id"] := by
  decide

/-- Normalized path of `identityFile (partyAddressName P)`. -/
theorem norm_identityFile_party (P : Party) :
    Arm64.normalizePath (identityFile (partyAddressName P)) = ["identities", partyAddressName P] := by
      cases P with
      | A => decide
      | B => decide

private theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  simp [show "1".toList = ['1'] by decide, Nat.digitChar_eq_one.mpr rfl]

private theorem partyAddress_text (P : Party) :
    (partyAddress P).text = match P with
      | .A => "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"
      | .B => "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
  have h1 : Nat.repr 1 = "1" := toString_one
  cases P with
  | A => simp [partyAddress, Address.text, partyAddressName, h1]
  | B => simp [partyAddress, Address.text, partyAddressName, h1]

/-- Normalized path of `sessionFile (partyAddress P)`. -/
theorem norm_sessionFile_party (P : Party) :
    Arm64.normalizePath (sessionFile (partyAddress P)) = ["sessions", (partyAddress P).text] := by
  unfold sessionFile
  rw [partyAddress_text]
  cases P with
  | A => decide
  | B => decide

private theorem cleanSeg_subDir {d : String} (hd : d ∈ kgSubDirs) : CleanSeg d := by
  unfold CleanSeg
  revert d hd
  decide

/-- Normalized path of `signedPreKeyFile i`. -/
theorem norm_signedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] :=
  (norm_twoSeg_clean (cleanSeg_subDir (d := "signed-pre-keys") (by decide)) (cleanSeg_nat i.toNat)).1

/-- Normalized path of `oneTimePreKeyFile i`. -/
theorem norm_oneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] :=
  (norm_twoSeg_clean (cleanSeg_subDir (d := "one-time-pre-keys") (by decide)) (cleanSeg_nat i.toNat)).1

/-- Normalized path of `oneTimeKyberPreKeyFile i`. -/
theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile i) = ["one-time-kyber-pre-keys", toString i.toNat] :=
  (norm_twoSeg_clean (cleanSeg_subDir (d := "one-time-kyber-pre-keys") (by decide)) (cleanSeg_nat i.toNat)).1

/-- Normalized path of `lastResortKyberPreKeyFile i`. -/
theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) = ["last-resort-kyber-pre-keys", toString i.toNat] :=
  (norm_twoSeg_clean (cleanSeg_subDir (d := "last-resort-kyber-pre-keys") (by decide)) (cleanSeg_nat i.toNat)).1

/-- Normalized path of `baseKeysFile i`. -/
theorem norm_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) = ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
  rw [show baseKeysFile i = "last-resort-kyber-pre-keys" ++ "/" ++ (toString i.toNat ++ ".base-keys") by
    unfold baseKeysFile
    simp [String.append_assoc]]
  exact (norm_twoSeg_clean (cleanSeg_subDir (d := "last-resort-kyber-pre-keys") (by decide))
    (cleanSeg_baseKeys i.toNat)).1

/-- Normalized path of `publicSignedPreKeyFile i`. -/
theorem norm_publicSignedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicSignedPreKeyFile i) = ["public", "signed-pre-keys", toString i.toNat] :=
  (norm_pubSub_clean (cleanSeg_subDir (d := "signed-pre-keys") (by decide)) (cleanSeg_nat i.toNat)).1

/-- Normalized path of `publicOneTimePreKeyFile i`. -/
theorem norm_publicOneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicOneTimePreKeyFile i) = ["public", "one-time-pre-keys", toString i.toNat] :=
  (norm_pubSub_clean (cleanSeg_subDir (d := "one-time-pre-keys") (by decide)) (cleanSeg_nat i.toNat)).1

/-- Normalized path of `publicOneTimeKyberPreKeyFile i`. -/
theorem norm_publicOneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicOneTimeKyberPreKeyFile i) = ["public", "one-time-kyber-pre-keys", toString i.toNat] :=
  (norm_pubSub_clean (cleanSeg_subDir (d := "one-time-kyber-pre-keys") (by decide)) (cleanSeg_nat i.toNat)).1

/-- Normalized path of `publicLastResortKyberPreKeyFile i`. -/
theorem norm_publicLastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicLastResortKyberPreKeyFile i) = ["public", "last-resort-kyber-pre-keys",
      toString i.toNat] :=
  (norm_pubSub_clean (cleanSeg_subDir (d := "last-resort-kyber-pre-keys") (by decide)) (cleanSeg_nat i.toNat)).1

private theorem toString_ne_baseKeys (a b : Nat) : toString a ≠ toString b ++ ".base-keys" := fun h => by
  have hl := congrArg String.toList h
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true := fun c hc => by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hdot : '.' ∈ (toString b ++ ".base-keys").toList := by
    rw [String.toList_append]
    exact List.mem_append_right _ (by decide)
  exact absurd (hdig '.' (hl ▸ hdot)) (by decide)

private theorem mem_encodeDir_shape (W : PEParams) (st : PqParty) {f : String × List (BitVec 8)}
    (hf : f ∈ encodeDir W st) :
    (f.1 = addressFile ∨ f.1 = identityKeyPairFile ∨ f.1 = registrationIdFile) ∨
    f.1 = identityFile (partyAddressName st.party.other) ∨
    f.1 = sessionFile (partyAddress st.party.other) ∨
    (∃ i ∈ st.signed.map Prod.fst, f.1 = signedPreKeyFile i) ∨
    (∃ i ∈ st.oneTime.map Prod.fst, f.1 = oneTimePreKeyFile i) ∨
    (∃ i ∈ st.kyberOneTime.map Prod.fst, f.1 = oneTimeKyberPreKeyFile i) ∨
    (∃ i ∈ st.kyberLastResort.map Prod.fst, f.1 = lastResortKyberPreKeyFile i) ∨
    (∃ i k s, (i, k, s) ∈ st.kyberLastResort ∧ f = (baseKeysFile i, baseKeysBytes s)) := by
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
  · cases hp : st.peerId with
    | none => simp [hp] at h2
    | some _ =>
        simp only [hp, List.mem_singleton] at h2
        exact Or.inr (Or.inl (congrArg Prod.fst h2))
  · cases hs : st.session with
    | none => simp [hs] at h3
    | some _ =>
        simp only [hs, List.mem_singleton] at h3
        exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst h3)))
  · rcases List.mem_map.mp h4 with ⟨⟨i, k⟩, hm, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, List.mem_map.mpr ⟨(i, k), hm, rfl⟩, rfl⟩)))
  · rcases List.mem_map.mp h5 with ⟨⟨i, k⟩, hm, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, List.mem_map.mpr ⟨(i, k), hm, rfl⟩, rfl⟩))))
  · rcases List.mem_map.mp h6 with ⟨⟨i, k⟩, hm, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, List.mem_map.mpr ⟨(i, k), hm, rfl⟩, rfl⟩)))))
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, k, s⟩, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, List.mem_map.mpr ⟨(i, k, s), hm, rfl⟩, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, k, s, hm, rfl⟩))))))

private theorem encodeDir_key_props (W : PEParams) (st : PqParty) {f : String × List (BitVec 8)}
    (hf : f ∈ encodeDir W st) :
    IsKeygenFsKey (Arm64.normalizePath f.1) ∧ ∀ a, Arm64.normalizePath f.1 ≠ ["bundle", a] := by
  have hroot : ∀ r, Arm64.normalizePath f.1 = [r] → r ∈ kgRootNames →
      IsKeygenFsKey (Arm64.normalizePath f.1) ∧ ∀ a, Arm64.normalizePath f.1 ≠ ["bundle", a] :=
    fun r hr hm => ⟨Or.inl ⟨r, hr, hm⟩, fun _ h => by simp [hr] at h⟩
  have hsub : ∀ d x, Arm64.normalizePath f.1 = [d, x] → d ∈ kgSubDirs → d ≠ "bundle" →
      IsKeygenFsKey (Arm64.normalizePath f.1) ∧ ∀ a, Arm64.normalizePath f.1 ≠ ["bundle", a] :=
    fun d x hd hm hnb => ⟨Or.inr (Or.inl ⟨d, x, hd, hm⟩), fun _ h => hnb (by simpa [hd] using congrArg List.head? h)⟩
  rcases mem_encodeDir_shape W st hf with
    (h | h | h) | h | h | ⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, _, _, _, rfl⟩
  · exact hroot "address" (h ▸ norm_addressFile) (by decide)
  · exact hroot "identity-key-pair" (h ▸ norm_identityKeyPairFile) (by decide)
  · exact hroot "registration-id" (h ▸ norm_registrationIdFile) (by decide)
  · exact hsub "identities" _ (h ▸ norm_identityFile_party _) (by decide) (by decide)
  · exact hsub "sessions" _ (h ▸ norm_sessionFile_party _) (by decide) (by decide)
  · exact hsub "signed-pre-keys" _ (h ▸ norm_signedPreKeyFile i) (by decide) (by decide)
  · exact hsub "one-time-pre-keys" _ (h ▸ norm_oneTimePreKeyFile i) (by decide) (by decide)
  · exact hsub "one-time-kyber-pre-keys" _ (h ▸ norm_oneTimeKyberPreKeyFile i) (by decide) (by decide)
  · exact hsub "last-resort-kyber-pre-keys" _ (h ▸ norm_lastResortKyberPreKeyFile i) (by decide) (by decide)
  · exact hsub "last-resort-kyber-pre-keys" _ (norm_baseKeysFile i) (by decide) (by decide)

/-- Every path emitted by `encodeDir W st` satisfies `IsKeygenFsKey`. -/
theorem isKeygenFsKey_encodeDir (W : PEParams) (st : PqParty) :
    ∀ f ∈ encodeDir W st, IsKeygenFsKey (Arm64.normalizePath f.1) :=
  fun _ hf => (encodeDir_key_props W st hf).1

private theorem encodeDirForNoEmptyBaseKeys_mem_encodeDir (W : PEParams) (addr : Address) (st : PqParty)
    {f : String × List (BitVec 8)} (hf : f ∈ encodeDirForNoEmptyBaseKeys W addr st) :
    f = (addressFile, textBytes addr.text) ∨ f ∈ encodeDir W st := by
  unfold encodeDirForNoEmptyBaseKeys at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  unfold encodeDir
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
  · exact Or.inr (by simp [h2])
  · exact Or.inr (by simp [h3])
  · exact Or.inr (by simp [h4])
  · exact Or.inr (by simp [h5])
  · exact Or.inr (by simp [h6])
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, k, s⟩, hmem, rfl⟩
    simp only [List.mem_cons] at hfl
    refine Or.inr (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(i, k, s), hmem, rfl⟩, ?_⟩))
    rcases hfl with rfl | htail
    · simp
    · split_ifs at htail
      · cases htail
      · simp only [List.mem_singleton] at htail
        subst htail
        simp

/-- Every path emitted by `encodeKeygenOut W st pub` satisfies `IsKeygenFsKey`. -/
theorem isKeygenFsKey_encodeKeygenOut (W : PEParams) (st : PqParty) (pub : KeygenPublicDir)
    (coins : List (BitVec 8)) :
    ∀ f ∈ encodeKeygenOut W st pub coins, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodeKeygenOut encodeKeygenOutFor at hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (rfl | h2) | h3
  · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  · rcases encodeDirForNoEmptyBaseKeys_mem_encodeDir W _ st h2 with rfl | hmem
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact isKeygenFsKey_encodeDir W st f hmem
  · unfold encodePublicDir at h3
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with ((h1 | h2) | h3)
    · rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨"identity-key", norm_publicIdentityKeyFile, by decide⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨"registration-id", norm_publicRegistrationIdFile, by decide⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨"signed-pre-keys", _, norm_publicSignedPreKeyFile _, by decide⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨"last-resort-kyber-pre-keys", _,
          norm_publicLastResortKyberPreKeyFile _, by decide⟩))
    · rcases List.mem_map.mp h2 with ⟨⟨i, _⟩, _, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨"one-time-pre-keys", _, norm_publicOneTimePreKeyFile i, by decide⟩))
    · rcases List.mem_map.mp h3 with ⟨⟨i, _, _⟩, _, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨"one-time-kyber-pre-keys", _, norm_publicOneTimeKyberPreKeyFile i, by decide⟩))

private theorem cliKeygenAllPaths_spec {n : Nat} {p : String} (hp : p ∈ cliKeygenAllPaths n) :
    IsKeygenFsKey (Arm64.normalizePath p) ∧
    Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false ∧
    (Arm64.normalizePath p ∈ [["address"], ["identity-key-pair"], ["registration-id"],
        ["signed-pre-keys", "1"], ["last-resort-kyber-pre-keys", "1"], ["last-resort-kyber-pre-keys", "1.base-keys"],
        ["public", "identity-key"], ["public", "registration-id"],
        ["public", "signed-pre-keys", "1"], ["public", "last-resort-kyber-pre-keys", "1"]] ∨
      ∃ k < n, Arm64.normalizePath p = ["one-time-pre-keys", toString (BitVec.ofNat 32 (k + 1)).toNat] ∨
        Arm64.normalizePath p = ["one-time-kyber-pre-keys", toString (BitVec.ofNat 32 (k + 2)).toNat] ∨
        Arm64.normalizePath p = ["public", "one-time-pre-keys", toString (BitVec.ofNat 32 (k + 1)).toNat] ∨
        Arm64.normalizePath p = ["public", "one-time-kyber-pre-keys", toString (BitVec.ofNat 32 (k + 2)).toNat]) := by
  have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
  have h1s : Nat.repr 1 = "1" := toString_one
  have hsub : ∀ d (hd : d ∈ kgSubDirs) (i : BitVec 32),
      Arm64.normalizePath (d ++ "/" ++ toString i.toNat) = [d, toString i.toNat] ∧
      IsKeygenFsKey (Arm64.normalizePath (d ++ "/" ++ toString i.toNat)) ∧
      Arm64.hasLeadingSlash (d ++ "/" ++ toString i.toNat) = false ∧
      Arm64.hasDotDot (d ++ "/" ++ toString i.toNat) = false := fun d hd i =>
    let h := norm_twoSeg_clean (cleanSeg_subDir hd) (cleanSeg_nat i.toNat)
    ⟨h.1, Or.inr (Or.inl ⟨d, _, h.1, hd⟩), h.2.1, h.2.2⟩
  have hpsub : ∀ d (hd : d ∈ kgSubDirs) (hpd : d ∈ kgPubSubDirs) (i : BitVec 32),
      Arm64.normalizePath ("public/" ++ d ++ "/" ++ toString i.toNat) = ["public", d, toString i.toNat] ∧
      IsKeygenFsKey (Arm64.normalizePath ("public/" ++ d ++ "/" ++ toString i.toNat)) ∧
      Arm64.hasLeadingSlash ("public/" ++ d ++ "/" ++ toString i.toNat) = false ∧
      Arm64.hasDotDot ("public/" ++ d ++ "/" ++ toString i.toNat) = false := fun d hd hpd i =>
    let h := norm_pubSub_clean (cleanSeg_subDir hd) (cleanSeg_nat i.toNat)
    ⟨h.1, Or.inr (Or.inr (Or.inr ⟨d, _, h.1, hpd⟩)), h.2.1, h.2.2⟩
  unfold cliKeygenAllPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl ⟨_, norm_addressFile, by decide⟩, by decide, by decide, Or.inl (by simp [norm_addressFile])⟩
    · exact ⟨Or.inl ⟨_, norm_identityKeyPairFile, by decide⟩, by decide, by decide,
        Or.inl (by simp [norm_identityKeyPairFile])⟩
    · exact ⟨Or.inl ⟨_, norm_registrationIdFile, by decide⟩, by decide, by decide,
        Or.inl (by simp [norm_registrationIdFile])⟩
    · obtain ⟨_, h1, h2, h3⟩ := hsub "signed-pre-keys" (by decide) 1#32
      exact ⟨h1, h2, h3, Or.inl (by simp [norm_signedPreKeyFile, h1n, h1s])⟩
    · obtain ⟨_, h1, h2, h3⟩ := hsub "last-resort-kyber-pre-keys" (by decide) 1#32
      exact ⟨h1, h2, h3, Or.inl (by simp [norm_lastResortKyberPreKeyFile, h1n, h1s])⟩
    · have hload := norm_twoSeg_clean (cleanSeg_subDir (d := "last-resort-kyber-pre-keys") (by decide))
        (cleanSeg_baseKeys (1#32).toNat)
      rw [show "last-resort-kyber-pre-keys" ++ "/" ++ (toString (1#32).toNat ++ ".base-keys") = baseKeysFile 1#32 by
        unfold baseKeysFile
        simp [String.append_assoc]] at hload
      exact ⟨Or.inr (Or.inl ⟨_, _, norm_baseKeysFile 1#32, by decide⟩), hload.2.1, hload.2.2,
        Or.inl (by simp [norm_baseKeysFile, h1n, h1s])⟩
  · rcases List.mem_map.mp h2 with ⟨k, hk, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := hsub "one-time-pre-keys" (by decide) (BitVec.ofNat 32 (k + 1))
    exact ⟨h1, h2, h3, Or.inr ⟨k, List.mem_range.mp hk, Or.inl h0⟩⟩
  · rcases List.mem_map.mp h3 with ⟨k, hk, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := hsub "one-time-kyber-pre-keys" (by decide) (BitVec.ofNat 32 (k + 2))
    exact ⟨h1, h2, h3, Or.inr ⟨k, List.mem_range.mp hk, Or.inr (Or.inl h0)⟩⟩
  · rcases h4 with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨_, norm_publicIdentityKeyFile, by decide⟩)), by decide, by decide,
        Or.inl (by simp [norm_publicIdentityKeyFile])⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨_, norm_publicRegistrationIdFile, by decide⟩)), by decide, by decide,
        Or.inl (by simp [norm_publicRegistrationIdFile])⟩
    · obtain ⟨_, h1, h2, h3⟩ := hpsub "signed-pre-keys" (by decide) (by decide) 1#32
      exact ⟨h1, h2, h3, Or.inl (by simp [norm_publicSignedPreKeyFile, h1n, h1s])⟩
    · obtain ⟨_, h1, h2, h3⟩ := hpsub "last-resort-kyber-pre-keys" (by decide) (by decide) 1#32
      exact ⟨h1, h2, h3, Or.inl (by simp [norm_publicLastResortKyberPreKeyFile, h1n, h1s])⟩
  · rcases List.mem_map.mp h5 with ⟨k, hk, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := hpsub "one-time-pre-keys" (by decide) (by decide) (BitVec.ofNat 32 (k + 1))
    exact ⟨h1, h2, h3, Or.inr ⟨k, List.mem_range.mp hk, Or.inr (Or.inr (Or.inl h0))⟩⟩
  · rcases List.mem_map.mp h6 with ⟨k, hk, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := hpsub "one-time-kyber-pre-keys" (by decide) (by decide) (BitVec.ofNat 32 (k + 2))
    exact ⟨h1, h2, h3, Or.inr ⟨k, List.mem_range.mp hk, Or.inr (Or.inr (Or.inr h0))⟩⟩

/-- Every path in `cliKeygenPartyPaths P n` satisfies `IsKeygenFsKey`. -/
theorem isKeygenFsKey_cliKeygenPartyPaths (P : Party) (n : Nat) :
    ∀ p ∈ cliKeygenPartyPaths P n, IsKeygenFsKey (Arm64.normalizePath p) := by
  intro p hp
  unfold cliKeygenPartyPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | h3
  · exact Or.inr (Or.inl ⟨"identities", _, norm_identityFile_party P.other, by decide⟩)
  · exact Or.inr (Or.inl ⟨"sessions", _, norm_sessionFile_party P.other, by decide⟩)
  · exact (cliKeygenAllPaths_spec h3).1

private theorem nodup_range_norm_kg {n off : Nat} (hn : n ≤ 100) (hoff : off ≤ 2)
    (f : BitVec 32 → String) (pre : List String)
    (hnorm : ∀ i : BitVec 32, Arm64.normalizePath (f i) = pre ++ [toString i.toNat]) :
    (((List.range n).map (fun k => f (BitVec.ofNat 32 (k + off)))).map Arm64.normalizePath).Nodup := by
  rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb heq
  rw [List.mem_range] at ha hb
  simp only [Function.comp_apply, hnorm, List.append_cancel_left_eq, List.cons.injEq, and_true] at heq
  have hto := toString_nat_inj heq
  simp only [BitVec.toNat_ofNat] at hto
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
  omega

private theorem cliKeygenAllPaths_norm_nodup {n : Nat} (hn : n ≤ 100) :
    ((cliKeygenAllPaths n).map Arm64.normalizePath).Nodup := by
  let tag : Arm64.FsPath → Nat
    | ["one-time-pre-keys", _] => 2
    | ["one-time-kyber-pre-keys", _] => 3
    | ["public", "one-time-pre-keys", _] => 5
    | ["public", "one-time-kyber-pre-keys", _] => 6
    | "public" :: _ => 4
    | _ => 1
  have hstep : ∀ {l₁ l₂ : List Arm64.FsPath} (k : Nat),
      (l₁.Nodup ∧ ∀ x ∈ l₁, tag x < k) → l₂.Nodup → (∀ x ∈ l₂, tag x = k) →
      (l₁ ++ l₂).Nodup ∧ ∀ x ∈ l₁ ++ l₂, tag x < k + 1 := fun _ ⟨h1, ht1⟩ h2 ht2 =>
    ⟨List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => by
        have hlt := ht1 a ha
        have heq := ht2 b hb
        rw [hab] at hlt
        omega⟩,
     fun x hx => (List.mem_append.mp hx).elim (fun h => Nat.lt_succ_of_lt (ht1 x h)) (fun h => by
       have := ht2 x h
       omega)⟩
  have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
  have h1 : ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32,
      lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32].map Arm64.normalizePath).Nodup := by
    simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
      norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile, norm_baseKeysFile, h1n, toString_one]
    decide
  have h4 : ([publicIdentityKeyFile, publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
      publicLastResortKyberPreKeyFile 1#32].map Arm64.normalizePath).Nodup := by
    simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
      norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile, h1n, toString_one]
    decide
  unfold cliKeygenAllPaths
  simp only [List.map_append]
  refine (hstep 6 (hstep 5 (hstep 4 (hstep 3 (hstep 2 ⟨h1, ?_⟩
    (nodup_range_norm_kg (off := 1) hn (by omega) oneTimePreKeyFile ["one-time-pre-keys"] norm_oneTimePreKeyFile) ?_)
    (nodup_range_norm_kg (off := 2) hn (by omega) oneTimeKyberPreKeyFile ["one-time-kyber-pre-keys"]
      norm_oneTimeKyberPreKeyFile) ?_)
    h4 ?_)
    (nodup_range_norm_kg (off := 1) hn (by omega) publicOneTimePreKeyFile ["public", "one-time-pre-keys"]
      norm_publicOneTimePreKeyFile) ?_)
    (nodup_range_norm_kg (off := 2) hn (by omega) publicOneTimeKyberPreKeyFile ["public", "one-time-kyber-pre-keys"]
      norm_publicOneTimeKyberPreKeyFile) ?_).1
  · simp [tag, norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
      norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile, norm_baseKeysFile]
  · simp [tag, norm_oneTimePreKeyFile]
  · simp [tag, norm_oneTimeKyberPreKeyFile]
  · simp [tag, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
      norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile]
  · simp [tag, norm_publicOneTimePreKeyFile]
  · simp [tag, norm_publicOneTimeKyberPreKeyFile]

private theorem cliKeygenPartyPaths_norm_nodup (P : Party) {n : Nat} (hn : n ≤ 100) :
    ((cliKeygenPartyPaths P n).map Arm64.normalizePath).Nodup := by
  unfold cliKeygenPartyPaths
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, cliKeygenAllPaths_norm_nodup hn, ?_⟩
  · simp only [List.map_cons, List.map_nil, norm_identityFile_party,
      show keygenPartyAddress P.other = partyAddress P.other from rfl, norm_sessionFile_party, partyAddress_text]
    cases P with
    | A => decide
    | B => decide
  · intro a ha b hb hab
    subst hab
    simp only [List.map_cons, List.map_nil, norm_identityFile_party,
      show keygenPartyAddress P.other = partyAddress P.other from rfl, norm_sessionFile_party,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases List.mem_map.mp hb with ⟨q, hq, hqeq⟩
    rcases (cliKeygenAllPaths_spec hq).2.2.2 with h | ⟨_, _, h | h | h | h⟩
    all_goals
      rw [hqeq] at h
      rcases ha with rfl | rfl
      all_goals simp at h

private theorem filesOf_cliKeygenReadBack_of_norm_nodup {paths : List String}
    (hnd : (paths.map Arm64.normalizePath).Nodup)
    (hkeys : ∀ p ∈ paths, IsKeygenFsKey (Arm64.normalizePath p))
    (fs : String → Option (List (BitVec 8))) (p : String) :
    filesOf (cliKeygenReadBack paths fs) p =
      match paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
      | some q => fs q
      | none => none := by
  have hrb_keys : ∀ f ∈ cliKeygenReadBack paths fs, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    rcases List.mem_filterMap.mp hf with ⟨q, hq, hmap⟩
    cases hfq : fs q with
    | none => simp [hfq] at hmap
    | some _ =>
        simp only [hfq, Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact hkeys q hq
  by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg _ p hpk hrb_keys]
    unfold cliKeygenReadBack
    rw [← List.filterMap_reverse]
    have hrev_nd : (paths.reverse.map Arm64.normalizePath).Nodup := by
      simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
    rw [find?_filterMap_of_nodup_key Arm64.normalizePath fs (Arm64.normalizePath p) paths.reverse hrev_nd,
      find?_reverse_of_nodup_key Arm64.normalizePath (Arm64.normalizePath p) paths hnd]
    cases paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
    | none => rfl
    | some _ => rfl
  · rw [filesOf_of_not_isKeygenFsKey _ p hrb_keys hpk]
    have hnone : paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) = none :=
      List.find?_eq_none.mpr fun q hq hmatch => hpk (eq_of_beq hmatch ▸ hkeys q hq)
    simp [hnone]

private theorem filesOf_mem_of_norm_nodup {files : List (String × List (BitVec 8))}
    (hkeys : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnd : (files.map (fun f => Arm64.normalizePath f.1)).Nodup)
    {p : String} {bs : List (BitVec 8)} (hmem : (p, bs) ∈ files) :
    filesOf files p = some bs := by
  rw [filesOf_eq_last_kg files p (hkeys (p, bs) hmem) hkeys]
  have hrev_nd : (files.reverse.map (fun f => Arm64.normalizePath f.1)).Nodup := by
    simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
  have hfind := find?_eq_some_of_mem_nodup_key (fun f : String × List (BitVec 8) => Arm64.normalizePath f.1)
    hrev_nd (List.mem_reverse.mpr hmem)
  simp [hfind]

/-- Explicit ordered path list emitted by `encodeKeygenOut` for `pqKeygenModel`. -/
theorem encodeKeygenOut_paths_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    (encodeKeygenOut W r.1 r.2 t.toList).map Prod.fst =
      [coinsFile, addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
       publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
      (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) := by
  unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys encodePublicDir
  simp [List.map_map, Function.comp_def, List.append_assoc]

private def kgEncPre (n : Nat) : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
  (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
  (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
  [lastResortKyberPreKeyFile 1#32]

private def kgEncPub (n : Nat) : List String :=
  [publicIdentityKeyFile, publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
   publicLastResortKyberPreKeyFile 1#32] ++
  (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
  (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))

private theorem perm_kgEnc_cliKeygenAllPaths (n : Nat) :
    List.Perm (kgEncPre n ++ baseKeysFile 1#32 :: kgEncPub n) (cliKeygenAllPaths n) := by
  unfold kgEncPre kgEncPub cliKeygenAllPaths
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
  simpa [kgEncPub, List.append_assoc] using List.Perm.append_right (kgEncPub n)
    (List.perm_append_comm
      (l₁ := (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
        (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
      (l₂ := [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32]))

private theorem encodeKeygenOut_norm_nodup (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    ((encodeKeygenOut W r.1 r.2 t.toList).map (fun f => Arm64.normalizePath f.1)).Nodup := by
  dsimp only
  have hpaths : (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
      (pqKeygenModel W xeddsaSign P n t).2 t.toList).map Prod.fst =
      coinsFile :: (kgEncPre n ++ kgEncPub n) := by
    rw [encodeKeygenOut_paths_eq]
    simp [kgEncPre, kgEncPub, List.append_assoc]
  have hsub_sl : (kgEncPre n ++ kgEncPub n).Sublist (kgEncPre n ++ baseKeysFile 1#32 :: kgEncPub n) :=
    List.Sublist.append_left (.cons _ (.refl _)) _
  have hsub_nd := (hsub_sl.map Arm64.normalizePath).nodup
    (((perm_kgEnc_cliKeygenAllPaths n).map Arm64.normalizePath).nodup_iff.mpr (cliKeygenAllPaths_norm_nodup hn))
  rw [show (fun f : String × List (BitVec 8) => Arm64.normalizePath f.1) = Arm64.normalizePath ∘ Prod.fst from rfl,
    ← List.map_map, hpaths, List.map_cons, List.nodup_cons]
  refine ⟨?_, hsub_nd⟩
  rw [norm_coinsFile, List.mem_map]
  rintro ⟨q, hq, hqeq⟩
  rcases (cliKeygenAllPaths_spec ((perm_kgEnc_cliKeygenAllPaths n).subset (hsub_sl.subset hq))).2.2.2 with
    h | ⟨_, _, h | h | h | h⟩
  all_goals simp [hqeq] at h

/-- Reading back `encodeKeygenOut` via `cliKeygenReadBack` agrees with `filesOf` on all `cliKeygenAllPaths`. -/
theorem keygenDirLookup_readBack_encodeKeygenOut (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {p : String} {bs : List (BitVec 8)} (hp_all : p ∈ cliKeygenAllPaths n)
    (hmem : (p, bs) ∈ encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
      (pqKeygenModel W xeddsaSign P n t).2 t.toList) :
    keygenDirLookup (cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W
      (pqKeygenModel W xeddsaSign P n t).1 (pqKeygenModel W xeddsaSign P n t).2 t.toList))) p = some bs := by
  have hnd : (cliKeygenAllPaths n).Nodup := List.Nodup.of_map Arm64.normalizePath (cliKeygenAllPaths_norm_nodup hn)
  have hnd_id : ((cliKeygenAllPaths n).reverse.map id).Nodup := by
    simpa [List.map_id] using List.nodup_reverse.mpr hnd
  have h1 := find?_filterMap_of_nodup_key id
    (filesOf (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1 (pqKeygenModel W xeddsaSign P n t).2 t.toList))
    p (cliKeygenAllPaths n).reverse hnd_id
  have h2 := find?_eq_some_of_mem_nodup_key id hnd_id (List.mem_reverse.mpr hp_all)
  simp only [id_eq] at h1 h2
  rw [h2] at h1
  unfold cliKeygenReadBack keygenDirLookup
  rw [← List.filterMap_reverse, h1]
  exact filesOf_mem_of_norm_nodup (isKeygenFsKey_encodeKeygenOut W _ _ _)
    (encodeKeygenOut_norm_nodup W xeddsaSign P hn t) hmem

/-- The public identity key written by `pqKeygenModel` equals `djbKey` of the generated identity keypair. -/
theorem pqKeygenModel_pubIdentityKey_mem (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    (publicIdentityKeyFile,
      djbKey (keyPairOf W.C r.1.me.idPriv).publicKey.bytes) ∈ encodeKeygenOut W r.1 r.2 t.toList := by
  unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir
  simp

/-- The signed prekey written by `pqKeygenModel` has its expected public encoding under `encodeKeygenOut`. -/
theorem pqKeygenModel_signed_pub_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {spk : PqSignedKey} (hspk : (pqKeygenModel W xeddsaSign P n t).1.signed = [(1#32, spk)]) :
    (pqKeygenModel W xeddsaSign P n t).2.signedPreKey =
      (1#32, djbKey (keyPairOf W.C spk.priv).publicKey.bytes, spk.sig.toList) ∧ spk.timestamp = 0#64 := by
  unfold pqKeygenModel at hspk ⊢
  dsimp only at hspk ⊢
  injection hspk with h1
  injection h1 with _ h2
  subst h2
  exact ⟨rfl, rfl⟩

/-- The last-resort Kyber prekey written by `pqKeygenModel` has its expected public encoding under `encodeKeygenOut`. -/
theorem pqKeygenModel_lastResort_pub_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {klr : PqKyberKey} (hklr : (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])]) :
    (pqKeygenModel W xeddsaSign P n t).2.lastResort = (1#32, kyberKey klr.pub,
      klr.sig.toList) ∧ klr.timestamp = 0#64 := by
  unfold pqKeygenModel at hklr ⊢
  dsimp only at hklr ⊢
  injection hklr with h1
  injection h1 with _ h2
  injection h2 with h3 _
  subst h3
  exact ⟨rfl, rfl⟩

/-- Copying the public directory of `pqKeygenModel` yields `publicBundleOf` of its honest bundle. -/
theorem copyPublicBundle_keygen_eq_publicBundleOf (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {spk : PqSignedKey} (hspk : (pqKeygenModel W xeddsaSign P n t).1.signed = [(1#32, spk)])
    {klr : PqKyberKey} (hklr : (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])])
    (opkIdx? : Option (Fin n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    let opkB? := opkIdx?.map fun o =>
      let opkSk := CryptoGames.Ratchet.clampScalar (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 +
        352 * o.val)).take 32))
      (BitVec.ofNat 32 (o.val + 1), (keyPairOf W.C opkSk).publicKey.bytes)
    let b : PreKeyBundleFields :=
      { idPub := (keyPairOf W.C r.1.me.idPriv).publicKey.bytes, regId := r.1.me.regId, spkId := 1#32
        spkPub := (keyPairOf W.C spk.priv).publicKey.bytes, spkSig := spk.sig, kpkId := 1#32
        kpkPub := klr.pub, kpkSig := klr.sig, opk := opkB? }
    copyPublicBundle dir (opkIdx?.map fun o => UInt32.ofNat (o.val + 1)) =
      some ((publicBundleOf b).files bundleDir) := by
  dsimp only
  have hlu := fun {p bs} hp hm => keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t (p := p) (bs := bs) hp hm
  have hpub_spk := (pqKeygenModel_signed_pub_eq W xeddsaSign P n t hspk).1
  have hpub_klr := (pqKeygenModel_lastResort_pub_eq W xeddsaSign P n t hklr).1
  unfold copyPublicBundle
  rw [hlu (by simp [cliKeygenAllPaths]) (pqKeygenModel_pubIdentityKey_mem W xeddsaSign P n t),
      hlu (by simp [cliKeygenAllPaths])
        (show (publicRegistrationIdFile, le32 (pqKeygenModel W xeddsaSign P n t).1.me.regId) ∈ _ by
          simp [pqKeygenModel, encodeKeygenOut, encodeKeygenOutFor, encodePublicDir]),
      hlu (by simp [cliKeygenAllPaths])
        (show (publicSignedPreKeyFile 1#32,
          le32 1#32 ++ djbKey (keyPairOf W.C spk.priv).publicKey.bytes ++ spk.sig.toList) ∈ _ by
          simp [encodeKeygenOut, encodeKeygenOutFor, encodePublicDir, hpub_spk]),
      hlu (by simp [cliKeygenAllPaths])
        (show (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList) ∈ _ by
          simp [encodeKeygenOut, encodeKeygenOutFor, encodePublicDir, hpub_klr])]
  cases opkIdx? with
  | none => simp [publicBundleOf, PublicBundle.files]
  | some o =>
      have hlu_opk := hlu
        (by
          unfold cliKeygenAllPaths
          simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨o.val, List.mem_range.mpr o.isLt, rfl⟩))
        (show (publicOneTimePreKeyFile (BitVec.ofNat 32 (o.val + 1)),
            le32 (BitVec.ofNat 32 (o.val + 1)) ++ djbKey (keyPairOf W.C (CryptoGames.Ratchet.clampScalar
              (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32)))).publicKey.bytes) ∈ _ by
          unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir
          simp only [List.mem_append, List.map_map, Function.comp_def, List.mem_map]
          exact Or.inr (Or.inl (Or.inr ⟨o.val, List.mem_range.mpr o.isLt, rfl⟩)))
      have ho : (UInt32.ofNat (o.val + 1)).toBitVec = BitVec.ofNat 32 (o.val + 1) := rfl
      rw [Option.map_some]
      dsimp only
      rw [ho, hlu_opk]
      simp [publicBundleOf, PublicBundle.files]

/-- Predicate asserting that no file in a list normalizes into the `bundle/` subdirectory. -/
@[expose] def NoBundleFiles (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files, ∀ a, Arm64.normalizePath f.1 ≠ ["bundle", a]

private theorem filesFold_non_keygen_eq_dirsFold {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (files : List (String × List (BitVec 8))) (hkeys : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hbun : dirs = partyDirs → NoBundleFiles files) {k : Arm64.FsPath}
    (hnot_kg : ¬ IsKeygenFsKey k) (hnot_pub : k.head? ≠ some "public") :
    (filesFold files (dirsFold dirs {})).entries k = (dirsFold dirs {}).entries k := by
  rw [filesFold_entries_of_not_isKeygenFsKey files _
    (LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.dirsFold
      LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.base dirs) hkeys hnot_kg]
  split_ifs with hpref
  · obtain ⟨f, hf, hmem⟩ := hpref
    rcases hkeys f hf with ⟨_, hr, _⟩ | ⟨d, a, hda, hd⟩ | ⟨_, hr, _⟩ | ⟨d, _, hda, _⟩
    · rw [hr] at hmem
      cases hmem
    · rw [hda] at hmem
      change k ∈ [[d]] at hmem
      rw [List.mem_singleton] at hmem
      subst hmem
      have hd_mem : d ∈ dirs := by
        rcases hdirs with rfl | rfl
        · have hne : d ≠ "bundle" := fun hdb => hbun rfl f hf a (hdb ▸ hda)
          have hsub : ∀ x ∈ kgSubDirs, x ≠ "bundle" → x ∈ partyDirs := by decide
          exact hsub d hd hne
        · have hsub : ∀ x ∈ kgSubDirs, x ∈ partyDirs ++ [bundleDir] := by decide
          exact hsub d hd
      have hnorm : Arm64.normalizePath d = [d] := by
        have hsub : ∀ x ∈ kgSubDirs, Arm64.normalizePath x = [x] := by decide
        exact hsub d hd
      rw [dirsFold_entries _ {} LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.base,
        ite_eq_left_iff.mpr fun h => absurd ⟨d, hd_mem, by
          rw [hnorm]
          simp [Arm64.FsPath.nonEmptyPrefixes]⟩ h]
    · rw [hr] at hmem
      change k ∈ [["public"]] at hmem
      rw [List.mem_singleton] at hmem
      subst hmem
      exact absurd rfl hnot_pub
    · rw [hda] at hmem
      change k ∈ [["public"], ["public", d]] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      all_goals exact absurd rfl hnot_pub
  · rfl

private theorem initFsState_entries_all (i : Arm64.Process.ProcessInputs) (q : Arm64.FsPath) :
    (Arm64.Process.initFsState i).kernel.tree.entries q = (filesFold i.files (dirsFold i.dirs {})).entries q := by
  change (Arm64.Process.initFsState i).tree.entries q = _
  rw [LibsignalBinary.UntrustedSpecs.SignalSession.initFsState_tree]
  rfl

private theorem initFsState_files_keygen_eq {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir]) (i : Inputs) (hdi : i.dirs = dirs)
    (hkeys : ∀ f ∈ i.files, IsKeygenFsKey (Arm64.normalizePath f.1)) {p : String}
    (hp : IsKeygenFsKey (Arm64.normalizePath p)) :
    (Arm64.Process.initFsState (cliProcessInputs i)).files p = (filesOf i.files p).map Arm64.FsEntry.file := by
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, Arm64.FsTree.getEntry,
    isKeygenFsKey_nonEmpty hp, Bool.false_eq_true, ↓reduceIte]
  rw [initFsState_entries_all (cliProcessInputs i) (Arm64.normalizePath p)]
  change (filesFold i.files (dirsFold i.dirs {})).entries (Arm64.normalizePath p) = _
  rw [hdi,
    filesFold_entries_of_isKeygenFsKey i.files _
      (LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.dirsFold
        LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.base dirs) hkeys hp,
    filesOf_eq_last_kg i.files p hp hkeys]
  cases i.files.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) with
  | some _ => rfl
  | none =>
      rw [dirsFold_entries _ {} LibsignalBinary.UntrustedSpecs.SignalSession.FsTreeWf.base,
        ite_eq_right_iff.mpr fun h => absurd h ?_]
      · have hne := isKeygenFsKey_nonEmpty hp
        cases hnp : Arm64.normalizePath p with
        | nil => simp [hnp] at hne
        | cons _ _ => rfl
      · rintro ⟨d, hd, hmem⟩
        have hd_all : d ∈ partyDirs ++ [bundleDir] :=
          hdirs.elim (fun h => h ▸ List.mem_append_left _ hd) (fun h => h ▸ hd)
        have hfalse : ∀ x ∈ partyDirs ++ [bundleDir],
            ∀ q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath x), isKeygenFsKeyBool q = false := by
          decide
        have := hfalse d hd_all _ hmem
        rw [isKeygenFsKey_iff_bool.mp hp] at this
        cases this

/-- Lifts `DirReadEquiv` on keygen-keyed file lists to full `FsReadEquiv` over `cliProcessInputs`. -/
theorem fsReadEquiv_of_dirReadEquiv_kg {i₁ i₂ : Inputs} (hdirs : i₁.dirs = i₂.dirs)
    (hdirs_shape : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir])
    (hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeys₂ : ∀ f ∈ i₂.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hbun : i₁.dirs = partyDirs → NoBundleFiles i₁.files ∧ NoBundleFiles i₂.files)
    (hdreq : DirReadEquiv (filesOf i₁.files) (filesOf i₂.files)) :
    FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
      (Arm64.Process.initFsState (cliProcessInputs i₂)) := by
  refine ⟨?_, ?_⟩
  · intro p hnpub hnbk
    by_cases hkg : IsKeygenFsKey (Arm64.normalizePath p)
    · rw [initFsState_files_keygen_eq hdirs_shape i₁ rfl hkeys₁ hkg,
        initFsState_files_keygen_eq hdirs_shape i₂ hdirs.symm hkeys₂ hkg, hdreq.1 p hnpub hnbk]
    · simp only [Arm64.FsState.files, Arm64.FsState.getEntry, Arm64.FsTree.getEntry]
      split
      · rfl
      have hnot_pub : (Arm64.normalizePath p).head? ≠ some "public" := fun heq => by
        cases h : Arm64.normalizePath p with
        | nil => simp [h] at heq
        | cons hd _ =>
            rw [h] at heq
            rcases Option.some.inj heq with rfl
            simp [isPublicPath, h] at hnpub
      rw [initFsState_entries_all (cliProcessInputs i₁), initFsState_entries_all (cliProcessInputs i₂)]
      dsimp only [cliProcessInputs, CryptoVerification.SignalSession.processInputs]
      rw [← hdirs, filesFold_non_keygen_eq_dirsFold hdirs_shape i₁.files hkeys₁ (fun h => (hbun h).1) hkg hnot_pub,
        filesFold_non_keygen_eq_dirsFold hdirs_shape i₂.files hkeys₂ (fun h => (hbun h).2) hkg hnot_pub]
  · intro idx
    have hkg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
      Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", _, norm_baseKeysFile idx, by decide⟩)
    rw [initFsState_files_keygen_eq hdirs_shape i₁ rfl hkeys₁ hkg,
      initFsState_files_keygen_eq hdirs_shape i₂ hdirs.symm hkeys₂ hkg]
    have hbk := hdreq.2 idx
    cases h1 : filesOf i₁.files (baseKeysFile idx)
    all_goals cases h2 : filesOf i₂.files (baseKeysFile idx)
    all_goals simp [h1, h2] at hbk ⊢
    all_goals simp [hbk]

/-- Validates `InputsFsValid` for `cliKeygenDirInputs` built from a valid keygen party directory. -/
theorem inputsFsValid_of_keygenDir {P : Party} {n : Nat}
    {dir extra : List (String ×
      List (BitVec 8))} {cmd : CryptoVerification.SignalSession.Cmd} {coins stdin : List (BitVec 8)}
    (hdir : ∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n ∧ f.2.length ≤ fileCapBytes)
    (hextra : ∀ f ∈ extra, Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧ f.2.length ≤ fileCapBytes)
    (hcmd : ∀ a d, cmd = .init a d → d = bundleDir) (hcoins : coins.length ≤ fileCapBytes) :
    InputsFsValid (cliKeygenDirInputs dir cmd extra coins stdin) := by
  have hcap : fileCapBytes ≤ Arm64.MAX_LFS_FILESIZE := by decide
  have hload : ∀ p ∈ cliKeygenPartyPaths P n, Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
    intro p hp
    simp only [cliKeygenPartyPaths, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl) | hall
    · cases P
      all_goals decide
    · unfold sessionFile
      rw [show keygenPartyAddress P.other = partyAddress P.other from rfl, partyAddress_text]
      cases P
      all_goals decide
    · exact ⟨(cliKeygenAllPaths_spec hall).2.1, (cliKeygenAllPaths_spec hall).2.2.1⟩
  unfold InputsFsValid cliKeygenDirInputs
  refine ⟨List.any_eq_false.mpr fun d hd => ?_, List.any_eq_false.mpr fun f hf => ?_⟩
  · rcases List.mem_append.mp hd with hpd | hcd
    · have hok : ∀ x ∈ partyDirs, (Arm64.hasLeadingSlash x || Arm64.hasDotDot x) = false := by decide
      simpa using hok d hpd
    · cases cmd with
      | init a dirB =>
          rw [List.mem_singleton.mp hcd, hcmd a dirB rfl]
          decide
      | _ => simp at hcd
  · simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with (h1 | h2) | rfl
    · obtain ⟨hL, hD⟩ := hload f.1 (hdir f h1).1
      simp [hL, hD, le_trans (hdir f h1).2 hcap]
    · obtain ⟨hL, hD, hlen⟩ := hextra f h2
      simp [hL, hD, le_trans hlen hcap]
    · simp [show Arm64.hasLeadingSlash coinsFile = false by decide,
        show Arm64.hasDotDot coinsFile = false by decide, le_trans hcoins hcap]

/-- Structural key-ID shape invariant maintained on a `PqParty` produced by `pqKeygenModel`. -/
@[expose] def KeygenPartyShape (P : Party) (n : Nat) (st : PqParty) : Prop :=
  st.party = P ∧ st.signed.map Prod.fst = [1#32] ∧
  st.oneTime.map Prod.fst = (List.range n).map (fun k => BitVec.ofNat 32 (k + 1)) ∧
  st.kyberOneTime.map Prod.fst = (List.range n).map (fun k => BitVec.ofNat 32 (k + 2)) ∧
  st.kyberLastResort.map Prod.fst = [1#32]

/-- Full directory invariant relating an abstract `PqParty` state `st` to a concrete keygen directory `dir`. -/
@[expose] def KeygenDirInv (W : PEParams) (P : Party) (n : Nat) (st : PqParty)
    (dir : List (String × List (BitVec 8))) : Prop :=
  KeygenPartyShape P n st ∧ PqxdhPartyInSpecDomain W st ∧
  (∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n ∧ f.2.length ≤ fileCapBytes) ∧
  DirReadEquiv (filesOf (encodeDir W st)) (filesOf dir)

private theorem encodeDir_path_mem_partyPaths {W : PEParams} {P : Party} {n : Nat} {st : PqParty}
    (hsh : KeygenPartyShape P n st) : ∀ f ∈ encodeDir W st, f.1 ∈ cliKeygenPartyPaths P n := by
  obtain ⟨hP, hsig, hot, hkot, hklr⟩ := hsh
  intro f hf
  unfold cliKeygenPartyPaths cliKeygenAllPaths
  rcases mem_encodeDir_shape W st hf with
    (h | h | h) | h | h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, k, s, hm, rfl⟩
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h, hP]
  · rw [h, hP]
    exact List.mem_append_left _ (by simp [keygenPartyAddress, partyAddress])
  · rw [hsig, List.mem_singleton] at hi
    simp [h, hi]
  · rw [hot, List.mem_map] at hi
    rcases hi with ⟨j, hj, rfl⟩
    simp only [h, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))))
  · rw [hkot, List.mem_map] at hi
    rcases hi with ⟨j, hj, rfl⟩
    simp only [h, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))))
  · rw [hklr, List.mem_singleton] at hi
    simp [h, hi]
  · have hi : i ∈ st.kyberLastResort.map Prod.fst := List.mem_map.mpr ⟨(i, k, s), hm, rfl⟩
    rw [hklr, List.mem_singleton] at hi
    simp [hi]

/-- `encodeDir W st` contains no files under `bundle/`. -/
theorem encodeDir_noBundle (W : PEParams) (st : PqParty) : NoBundleFiles (encodeDir W st) :=
  fun _ hf => (encodeDir_key_props W st hf).2

/-- A directory whose paths lie in `cliKeygenPartyPaths P n` satisfies `NoBundleFiles`. -/
theorem partyPaths_noBundle (P : Party) (n : Nat) {dir : List (String × List (BitVec 8))}
    (hdir : ∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n) : NoBundleFiles dir := by
  intro f hf a hbun
  have hp := hdir f hf
  unfold cliKeygenPartyPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (h1 | h2) | hall
  · rw [h1, norm_identityFile_party] at hbun
    simp at hbun
  · rw [h2, show keygenPartyAddress P.other = partyAddress P.other from rfl, norm_sessionFile_party] at hbun
    simp at hbun
  · rcases (cliKeygenAllPaths_spec hall).2.2.2 with h | ⟨_, _, h | h | h | h⟩
    all_goals simp [hbun] at h

/-- `DirReadEquiv` is preserved when appending identical keygen-keyed files to both sides. -/
theorem dirReadEquiv_append_right {l₁ l₂ extra : List (String × List (BitVec 8))}
    (hkeys₁ : ∀ f ∈ l₁, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeys₂ : ∀ f ∈ l₂, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeysE : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hdreq : DirReadEquiv (filesOf l₁) (filesOf l₂)) :
    DirReadEquiv (filesOf (l₁ ++ extra)) (filesOf (l₂ ++ extra)) := by
  refine ⟨fun p hnpub hnbk => by
      rw [filesOf_append_kg_point hkeys₁ hkeysE, filesOf_append_kg_point hkeys₂ hkeysE, hdreq.1 p hnpub hnbk],
    fun idx => by
      rw [filesOf_append_kg_point hkeys₁ hkeysE, filesOf_append_kg_point hkeys₂ hkeysE]
      cases (extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath (baseKeysFile idx))).map Prod.snd
      · exact hdreq.2 idx
      · rfl⟩

private theorem eq_baseKeys1_of_mem_partyPaths {P : Party} {n : Nat} (hn : n ≤ 100) {q : String}
    (hq : q ∈ cliKeygenPartyPaths P n) {idx : BitVec 32}
    (hidx : Arm64.normalizePath q = Arm64.normalizePath (baseKeysFile idx)) :
    q = baseKeysFile 1#32 ∧ idx = 1#32 := by
  have hbk1_norm : Arm64.normalizePath (baseKeysFile 1#32) = ["last-resort-kyber-pre-keys", "1.base-keys"] := by
    rw [norm_baseKeysFile, show (1#32 : BitVec 32).toNat = 1 from rfl, toString_one]
    rfl
  have hq_norm : Arm64.normalizePath q = Arm64.normalizePath (baseKeysFile 1#32) := by
    unfold cliKeygenPartyPaths at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hall
    · simp [norm_identityFile_party, norm_baseKeysFile] at hidx
    · simp [show keygenPartyAddress P.other = partyAddress P.other from rfl,
        norm_sessionFile_party, norm_baseKeysFile] at hidx
    · rcases (cliKeygenAllPaths_spec hall).2.2.2 with h | ⟨_, _, h | h | h | h⟩
      · rw [hidx, norm_baseKeysFile] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true, reduceCtorEq] at h
        rcases h with h | h | h | h | h | h | h | h | h | h
        all_goals simp at h
        · rw [← toString_one] at h
          exact absurd h (toString_ne_baseKeys 1 idx.toNat).symm
        · rw [hidx, norm_baseKeysFile, hbk1_norm]
          exact congrArg (fun x => ["last-resort-kyber-pre-keys", x]) h
      all_goals simp [h, norm_baseKeysFile] at hidx
  have hq1 : baseKeysFile 1#32 ∈ cliKeygenPartyPaths P n := by
    unfold cliKeygenPartyPaths cliKeygenAllPaths
    simp
  have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Arm64.normalizePath
    (cliKeygenPartyPaths_norm_nodup P hn))).mp (cliKeygenPartyPaths_norm_nodup P hn)
  refine ⟨hinj q hq (baseKeysFile 1#32) hq1 hq_norm, ?_⟩
  have hnorm_eq : Arm64.normalizePath (baseKeysFile 1#32) = Arm64.normalizePath (baseKeysFile idx) :=
    hq_norm.symm.trans hidx
  rw [norm_baseKeysFile, norm_baseKeysFile] at hnorm_eq
  injection hnorm_eq with _ h2
  injection h2 with h3
  have hst := congrArg String.toList h3
  simp only [String.toList_append, List.append_cancel_right_eq] at hst
  exact (BitVec.eq_of_toNat_eq (toString_nat_inj (String.ext hst))).symm

private theorem dirReadEquiv_encodeDir_readBack {W : PEParams} {st : PqParty} {paths : List String}
    {fs : String → Option (List (BitVec 8))}
    (hnd : (paths.map Arm64.normalizePath).Nodup)
    (hkeys_p : ∀ p ∈ paths, IsKeygenFsKey (Arm64.normalizePath p))
    (hcov : ∀ f ∈ encodeDir W st, f.1 ∈ paths)
    (heq_npub : ∀ q ∈ paths, isPublicPath q = false → ¬ isBaseKeysPath q →
      filesOf (encodeDir W st) q = fs q)
    (heq_bk : ∀ idx, (filesOf (encodeDir W st) (baseKeysFile idx)).getD [] =
      (match paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile idx)) with
      | some q => fs q
      | none => none).getD []) :
    DirReadEquiv (filesOf (encodeDir W st)) (filesOf (cliKeygenReadBack paths fs)) := by
  have hkeys_st := isKeygenFsKey_encodeDir W st
  refine ⟨fun p hnpub hnbk => ?_, fun idx => ?_⟩
  · rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd hkeys_p]
    cases hfind : paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
    | some q =>
        have hqp : Arm64.normalizePath q = Arm64.normalizePath p :=
          eq_of_beq (by simpa using List.find?_some hfind)
        have hq_npub : isPublicPath q = false := by
          unfold isPublicPath at hnpub ⊢
          rw [hqp]
          exact hnpub
        dsimp only
        rw [filesOf_eq_of_norm_eq hkeys_st hqp.symm]
        exact heq_npub q (List.mem_of_find?_eq_some hfind) hq_npub (fun ⟨i, hi⟩ => hnbk ⟨i, hqp ▸ hi⟩)
    | none =>
        by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
        · exact filesOf_miss_kg (encodeDir W st) p hpk hkeys_st fun f hf heq =>
            List.find?_eq_none.mp hfind f.1 (hcov f hf) (beq_iff_eq.mpr heq.symm)
        · exact filesOf_of_not_isKeygenFsKey (encodeDir W st) p hkeys_st hpk
  · rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd hkeys_p]
    exact heq_bk idx

private theorem filesOf_encodeDir_eq_encodeKeygenOut_of_nonPublic (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    DirReadEquiv (filesOf (encodeDir W r.1)) (filesOf dir) := by
  dsimp only
  set r := pqKeygenModel W xeddsaSign P n t
  set encOut := encodeKeygenOut W r.1 r.2 t.toList
  have hkeys_out := isKeygenFsKey_encodeKeygenOut W r.1 r.2 t.toList
  have hnd_out := encodeKeygenOut_norm_nodup W xeddsaSign P hn t
  have hkeys_dir := isKeygenFsKey_encodeDir W r.1
  have hnd_all := cliKeygenAllPaths_norm_nodup hn
  have hkeys_all : ∀ p ∈ cliKeygenAllPaths n, IsKeygenFsKey (Arm64.normalizePath p) :=
    fun _ hp => (cliKeygenAllPaths_spec hp).1
  have hpub_enc : ∀ f ∈ encodePublicDir r.2, isPublicPath f.1 = true := by
    intro f hf
    unfold encodePublicDir at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    unfold isPublicPath
    rcases hf with ((h1 | h2) | h3)
    · rcases h1 with rfl | rfl | rfl | rfl
      all_goals simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile]
    · rcases List.mem_map.mp h2 with ⟨⟨i, _⟩, _, rfl⟩
      simp [norm_publicOneTimePreKeyFile]
    · rcases List.mem_map.mp h3 with ⟨⟨i, _, _⟩, _, rfl⟩
      simp [norm_publicOneTimeKyberPreKeyFile]
  have hmem_iff : ∀ (p : String) (bs : List (BitVec 8)), isPublicPath p = false → ¬ isBaseKeysPath p →
      Arm64.normalizePath p ≠ Arm64.normalizePath coinsFile → ((p, bs) ∈ encodeDir W r.1 ↔ (p, bs) ∈ encOut) := by
    intro p bs hnpub hnbk hncoins
    have hpub_no : (p, bs) ∉ encodePublicDir r.2 := fun hm => by
      rw [hpub_enc _ hm] at hnpub
      cases hnpub
    have hcoins_no : (p, bs) ≠ (coinsFile, t.toList) := fun h =>
      hncoins (congrArg Arm64.normalizePath (congrArg Prod.fst h))
    have hbk_no : p ≠ baseKeysFile 1#32 := fun h => hnbk ⟨1#32, congrArg Arm64.normalizePath h⟩
    obtain ⟨klr, hklr⟩ : ∃ klr, r.1.kyberLastResort = [(1#32, klr, [])] := ⟨_, rfl⟩
    unfold encOut encodeKeygenOut encodeKeygenOutFor encodeDir encodeDirForNoEmptyBaseKeys
    rw [hklr]
    simp only [List.mem_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.isEmpty_nil, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      hpub_no, hcoins_no, false_or, Prod.mk.injEq, hbk_no, false_and]
  have henc_paths : (encodeDir W r.1).map Prod.fst = kgEncPre n ++ [baseKeysFile 1#32] := by
    unfold r pqKeygenModel encodeDir kgEncPre
    simp [List.map_map, Function.comp_def, List.append_assoc]
  have hsub2 : (kgEncPre n ++ [baseKeysFile 1#32]).Sublist (kgEncPre n ++ baseKeysFile 1#32 :: kgEncPub n) :=
    List.Sublist.append_left (.cons_cons _ (List.nil_sublist _)) _
  have hperm_nd : ((kgEncPre n ++ baseKeysFile 1#32 :: kgEncPub n).map Arm64.normalizePath).Nodup :=
    ((perm_kgEnc_cliKeygenAllPaths n).map Arm64.normalizePath).nodup_iff.mpr hnd_all
  have hencDir_nd : ((encodeDir W r.1).map (fun f => Arm64.normalizePath f.1)).Nodup := by
    rw [show (fun f : String × List (BitVec 8) => Arm64.normalizePath f.1) = Arm64.normalizePath ∘ Prod.fst from rfl,
      ← List.map_map, henc_paths]
    exact (hsub2.map Arm64.normalizePath).nodup hperm_nd
  have hcov : ∀ f ∈ encodeDir W r.1, f.1 ∈ cliKeygenAllPaths n := fun f hf =>
    (perm_kgEnc_cliKeygenAllPaths n).subset (hsub2.subset (henc_paths ▸ List.mem_map_of_mem hf))
  have hfiles_iff : ∀ {files : List (String × List (BitVec 8))}
      (hk : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
      (hnd : (files.map (fun f => Arm64.normalizePath f.1)).Nodup)
      {q : String} {bs : List (BitVec 8)},
      filesOf files q = some bs ↔ ∃ e ∈ files, Arm64.normalizePath e.1 = Arm64.normalizePath q ∧ e.2 = bs :=
    fun hk hnd => ⟨filesOf_eq_some_imp_mem hk, fun ⟨e, he, heq, hbs⟩ => by
      rw [filesOf_eq_of_norm_eq hk heq.symm, filesOf_mem_of_norm_nodup hk hnd he, hbs]⟩
  refine dirReadEquiv_encodeDir_readBack hnd_all hkeys_all hcov ?_ ?_
  · intro q hq_mem hq_npub hq_nbk
    have hq_ncoins : Arm64.normalizePath q ≠ Arm64.normalizePath coinsFile := fun hqeq => by
      rw [norm_coinsFile] at hqeq
      rcases (cliKeygenAllPaths_spec hq_mem).2.2.2 with h | ⟨_, _, h | h | h | h⟩
      all_goals simp [hqeq] at h
    refine Option.ext fun bs => ?_
    rw [hfiles_iff hkeys_dir hencDir_nd, hfiles_iff hkeys_out hnd_out]
    refine exists_congr fun e => and_congr_left fun ⟨heq, _⟩ => ?_
    have he_npub : isPublicPath e.1 = false := by
      unfold isPublicPath at hq_npub ⊢
      rw [heq]
      exact hq_npub
    exact hmem_iff e.1 e.2 he_npub (fun ⟨i, hi⟩ => hq_nbk ⟨i, heq ▸ hi⟩) (heq ▸ hq_ncoins)
  · intro idx
    have hbk_kg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
      Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", _, norm_baseKeysFile idx, by decide⟩)
    have hout_bk : filesOf encOut (baseKeysFile idx) = none := by
      refine filesOf_miss_kg encOut (baseKeysFile idx) hbk_kg hkeys_out fun f hf heq => ?_
      have hm : f.1 ∈ coinsFile :: (kgEncPre n ++ kgEncPub n) := by
        have h1 : f.1 ∈ encOut.map Prod.fst := List.mem_map_of_mem hf
        rw [show encOut.map Prod.fst = _ from encodeKeygenOut_paths_eq W xeddsaSign P n t] at h1
        simpa [kgEncPre, kgEncPub, List.append_assoc] using h1
      rcases List.mem_cons.mp hm with h1 | h2
      · simp [h1, norm_baseKeysFile, norm_coinsFile] at heq
      · have hsub_sl : (kgEncPre n ++ kgEncPub n).Sublist (kgEncPre n ++ baseKeysFile 1#32 :: kgEncPub n) :=
          List.Sublist.append_left (.cons _ (.refl _)) _
        have hf_eq := (eq_baseKeys1_of_mem_partyPaths (P := P) hn
          (List.mem_append_right _ ((perm_kgEnc_cliKeygenAllPaths n).subset (hsub_sl.subset h2))) heq.symm).1
        rw [hf_eq] at h2
        have hnd_p := List.nodup_append.mp (by simpa [List.map_append] using hperm_nd)
        rcases List.mem_append.mp h2 with hpre | hpub
        · exact hnd_p.2.2 _ (List.mem_map_of_mem hpre) _ List.mem_cons_self rfl
        · exact (List.nodup_cons.mp hnd_p.2.1).1 (List.mem_map_of_mem hpub)
    have hdir_eq : filesOf (encodeDir W r.1) (baseKeysFile idx) = if idx = 1#32 then some [] else none := by
      split_ifs with h1
      · subst h1
        refine filesOf_mem_of_norm_nodup hkeys_dir hencDir_nd ?_
        unfold encodeDir r pqKeygenModel
        simp [baseKeysBytes]
      · exact filesOf_miss_kg (encodeDir W r.1) (baseKeysFile idx) hbk_kg hkeys_dir fun f hf heq =>
          h1 (eq_baseKeys1_of_mem_partyPaths (P := P) hn (List.mem_append_right _ (hcov f hf)) heq.symm).2
    rw [hdir_eq]
    cases hfind : (cliKeygenAllPaths n).find? (fun q => Arm64.normalizePath q ==
      Arm64.normalizePath (baseKeysFile idx)) with
    | none =>
        split_ifs
        all_goals rfl
    | some q =>
        dsimp only
        rw [filesOf_eq_of_norm_eq hkeys_out (eq_of_beq (by simpa using List.find?_some hfind)), hout_bk]
        split_ifs
        all_goals rfl

private theorem encodeDir_len_le_fileCap {W : PEParams} {st : PqParty} (hwf : PqxdhPartyInSpecDomain W st)
    (hlr : lastResortUses st ≤ 50000) {e : String × List (BitVec 8)}
    (he : e ∈ encodeDir W st) :
    e.2.length ≤ fileCapBytes := by
  by_cases hbk : ∀ i, e.1 ≠ baseKeysFile i
  · exact (hwf.2.1 e he).2 hbk
  · push Not at hbk
    rcases hbk with ⟨idx, hidx⟩
    have hnorm := congrArg Arm64.normalizePath hidx
    rcases mem_encodeDir_shape W st he with
      (h | h | h) | h | h | ⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, k, s, hmem, rfl⟩
    · simp [h, norm_addressFile, norm_baseKeysFile] at hnorm
    · simp [h, norm_identityKeyPairFile, norm_baseKeysFile] at hnorm
    · simp [h, norm_registrationIdFile, norm_baseKeysFile] at hnorm
    · simp [h, norm_identityFile_party, norm_baseKeysFile] at hnorm
    · simp [h, norm_sessionFile_party, norm_baseKeysFile] at hnorm
    · simp [h, norm_signedPreKeyFile, norm_baseKeysFile] at hnorm
    · simp [h, norm_oneTimePreKeyFile, norm_baseKeysFile] at hnorm
    · simp [h, norm_oneTimeKyberPreKeyFile, norm_baseKeysFile] at hnorm
    · rw [h, norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hnorm
      injection hnorm with _ h2
      injection h2 with h3
      exact absurd h3 (toString_ne_baseKeys _ _)
    · have hlen_bk : ∀ xs : List (BitVec 32 × List.Vector (BitVec 8) 32),
          (baseKeysBytes xs).length = 37 * xs.length := by
        intro xs
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
            unfold baseKeysBytes at ih ⊢
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, ih]
            have h1 : (le32 hd.1).length = 4 := rfl
            have h2 : (djbKey hd.2).length = 33 := by simp [djbKey]
            omega
      have hsle : s.length ≤ lastResortUses st := List.le_sum_of_mem (List.mem_map.mpr ⟨(i, k, s), hmem, rfl⟩)
      rw [hlen_bk s]
      unfold fileCapBytes
      omega

/-- Establishes `KeygenDirInv` after initializing a `.B`-addressed keygen directory for party `P`
with pinned peer identity `ikPeer` (re-addressing `addressFile` when `P = .A`). -/
theorem keygenDirInv_initPeer {W : PEParams} {n : Nat} {st : PqParty}
    {dir : List (String × List (BitVec 8))} (P : Party)
    (hInv : KeygenDirInv W .B n st dir) (hpeer : st.peerId = none) (hsess : st.session = none)
    (hdir_all : P = .A → ∀ f ∈ dir, f.1 ∈ cliKeygenAllPaths n)
    (ikPeer : List.Vector (BitVec 8) 32) :
    let st' : PqParty :=
      { st with
        party := P
        peerId := some ⟨⟨ikPeer⟩⟩ }
    let dir' : List (String × List (BitVec 8)) :=
      match P with
      | .A =>
          dir.filter (·.1 != addressFile) ++
            [(addressFile, textBytes (keygenPartyAddress .A).text),
             (identityFile (partyAddressName .B), djbKey ikPeer)]
      | .B =>
          dir ++ [(identityFile (partyAddressName .A), djbKey ikPeer)]
    KeygenDirInv W P n st' dir' := by
  dsimp only
  obtain ⟨hsh, hwf, hmem_dir, hdreq⟩ := hInv
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    isKeygenFsKey_cliKeygenPartyPaths .B n f.1 (hmem_dir f hf).1
  set st' : PqParty :=
    { st with
      party := P
      peerId := some ⟨⟨ikPeer⟩⟩ }
  set extra : List (String × List (BitVec 8)) :=
    (if P = .A then [(addressFile, textBytes (keygenPartyAddress .A).text)] else []) ++
      [(identityFile (partyAddressName P.other), djbKey ikPeer)]
  set dirBase : List (String × List (BitVec 8)) :=
    if P = .A then dir.filter (·.1 != addressFile) else dir
  have hkeys_st := isKeygenFsKey_encodeDir W st
  have hkeys_st' := isKeygenFsKey_encodeDir W st'
  have hkeys_base : ∀ f ∈ dirBase, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf => by
    cases P
    · exact hkeys_dir f (List.mem_of_mem_filter hf)
    · exact hkeys_dir f hf
  have hextra_mem : ∀ f ∈ extra,
      (P = .A ∧ f = (addressFile, textBytes (keygenPartyAddress .A).text)) ∨
      f = (identityFile (partyAddressName P.other), djbKey ikPeer) := fun f hf => by
    cases P
    all_goals simp [extra] at hf ⊢
    all_goals exact hf
  have hkeys_extra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (hextra_mem f hf).elim (fun ⟨_, h⟩ => h ▸ Or.inl ⟨"address", norm_addressFile, by decide⟩)
      (fun h => h ▸ Or.inr (Or.inl ⟨"identities", _, norm_identityFile_party P.other, by decide⟩))
  have haddr_len : (textBytes (keygenPartyAddress .A).text).length ≤ fileCapBytes := by
    have hwfA := pqKeygenModel_inSpecDomain realPEParams realXeddsaSignVec .A 0 (by omega)
      (List.Vector.replicate (keygenTapeLen 0) 0#8)
    exact (hwfA.2.1 (addressFile, textBytes (partyAddress .A).text) (by
      unfold encodeDir pqKeygenModel
      simp)).2 fun i h => by
      have := congrArg Arm64.normalizePath h
      simp [norm_addressFile, norm_baseKeysFile] at this
  have hid_len : (djbKey ikPeer).length ≤ fileCapBytes := by simp [djbKey, fileCapBytes]
  set mid :=
    [(identityKeyPairFile, IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes,
        st.me.idPriv.toList⟩),
     (registrationIdFile, le32 st.me.regId)]
  set head0 := (addressFile, textBytes (partyAddress st.party).text) :: mid
  set head1 := (addressFile, textBytes (partyAddress P).text) :: mid ++
    [(identityFile (partyAddressName P.other), djbKey ikPeer)]
  set tailFiles := st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)) ++
    st.oneTime.map (fun (i, k) => (oneTimePreKeyFile i,
      match k with
      | some sk => oneTimeRecordBytes W.C i sk
      | none => [])) ++
    st.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i,
      match k with
      | some k => kyberRecordBytes i k
      | none => [])) ++
    (st.kyberLastResort.map fun x => [(lastResortKyberPreKeyFile x.1, kyberRecordBytes x.1 x.2.1),
      (baseKeysFile x.1, baseKeysBytes x.2.2)]).flatten
  have hst_eq : encodeDir W st = head0 ++ tailFiles := by
    unfold encodeDir
    rw [hpeer, hsess]
    simp only [head0, mid, tailFiles, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
    rfl
  have hst'_eq : encodeDir W st' = head1 ++ tailFiles := by
    unfold encodeDir
    simp only [st', hsess, head1, mid, tailFiles, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
    rfl
  suffices hgoal : KeygenDirInv W P n st' (dirBase ++ extra) by
    cases P with
    | A => exact hgoal
    | B => exact hgoal
  refine ⟨⟨rfl, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2⟩, ?_, ?_, ?_⟩
  · have hcap_lt : ∀ {m : Nat}, m ≤ fileCapBytes → m < 2 ^ 31 := fun hm => by
      have hcap : fileCapBytes < 2 ^ 31 := by decide
      omega
    refine ⟨fun _ _ h => by simp [st', hsess] at h, ?_, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
    intro f hf
    rw [hst'_eq] at hf
    simp only [head1, List.append_assoc, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, false_or] at hf
    rcases hf with rfl | hmid | rfl | htail
    · cases P with
      | A => exact ⟨hcap_lt haddr_len, fun _ => haddr_len⟩
      | B => exact hwf.2.1 _ (hst_eq ▸ by simp [head0, hsh.1])
    · exact hwf.2.1 f (hst_eq ▸ by simp [head0, hmid])
    · exact ⟨hcap_lt hid_len, fun _ => hid_len⟩
    · exact hwf.2.1 f (hst_eq ▸ by simp [htail])
  · intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · cases P with
      | A => exact ⟨List.mem_append_right _ (hdir_all rfl f (List.mem_of_mem_filter h1)),
          (hmem_dir f (List.mem_of_mem_filter h1)).2⟩
      | B => exact hmem_dir f h1
    · rcases hextra_mem f h2 with ⟨_, rfl⟩ | rfl
      · exact ⟨by simp [cliKeygenPartyPaths, cliKeygenAllPaths], haddr_len⟩
      · exact ⟨by simp [cliKeygenPartyPaths], hid_len⟩
  · have htail_ne : ∀ f ∈ tailFiles, Arm64.normalizePath addressFile ≠ Arm64.normalizePath f.1 ∧
        Arm64.normalizePath (identityFile (partyAddressName P.other)) ≠ Arm64.normalizePath f.1 := by
      intro f hf
      simp only [tailFiles, List.mem_append, List.mem_map, List.mem_flatten] at hf
      rcases hf with (((⟨⟨_, _⟩, _, rfl⟩ | ⟨⟨_, _⟩, _, rfl⟩) | ⟨⟨_, _⟩, _, rfl⟩) | ⟨_, ⟨⟨_, _, _⟩, _, rfl⟩, hfl⟩)
      · simp [norm_addressFile, norm_identityFile_party, norm_signedPreKeyFile]
      · simp [norm_addressFile, norm_identityFile_party, norm_oneTimePreKeyFile]
      · simp [norm_addressFile, norm_identityFile_party, norm_oneTimeKyberPreKeyFile]
      · rcases by simpa using hfl with rfl | rfl
        · simp [norm_addressFile, norm_identityFile_party, norm_lastResortKyberPreKeyFile]
        · simp [norm_addressFile, norm_identityFile_party, norm_baseKeysFile]
    have hbase_eq : ∀ p, IsKeygenFsKey (Arm64.normalizePath p) →
        Arm64.normalizePath p ≠ Arm64.normalizePath (identityFile (partyAddressName P.other)) →
        (P = .A → Arm64.normalizePath p ≠ Arm64.normalizePath addressFile) →
        filesOf (dirBase ++ extra) p = filesOf dir p := fun p hp hpi hpa => by
      rw [filesOf_append_kg_right dirBase extra p hp hkeys_extra fun f hf =>
        (hextra_mem f hf).elim (fun ⟨hA, h⟩ => h ▸ hpa hA) (fun h => h ▸ hpi)]
      cases P with
      | B => rfl
      | A =>
          have hdb : dirBase = dir.filter (·.1 != addressFile) := by simp [dirBase]
          rw [hdb] at hkeys_base ⊢
          rw [filesOf_eq_last_kg _ p hp hkeys_base, filesOf_eq_last_kg _ p hp hkeys_dir, ← List.filter_reverse]
          generalize dir.reverse = l
          induction l with
          | nil => simp
          | cons hd tl ih =>
              rw [List.filter_cons]
              by_cases hha : (hd.1 != addressFile) = true
              · simp only [hha, ↓reduceIte, List.find?_cons]
                cases Arm64.normalizePath hd.1 == Arm64.normalizePath p with
                | false => exact ih
                | true => rfl
              · simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hha
                simp only [hha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons,
                  beq_eq_false_iff_ne.mpr (Ne.symm (hpa rfl))]
                exact ih
    have hpt : ∀ p, (filesOf (encodeDir W st') p = filesOf (encodeDir W st) p ∧
        filesOf (dirBase ++ extra) p = filesOf dir p) ∨
        filesOf (encodeDir W st') p = filesOf (dirBase ++ extra) p := fun p => by
      have hkeys_d' : ∀ f ∈ dirBase ++ extra, IsKeygenFsKey (Arm64.normalizePath f.1) :=
        fun f hf => (List.mem_append.mp hf).elim (hkeys_base f) (hkeys_extra f)
      by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
      · rw [filesOf_eq_last_kg _ p hp hkeys_st', filesOf_eq_last_kg _ p hp hkeys_st,
          hst'_eq, hst_eq, List.reverse_append (as := head1) (bs := tailFiles),
          List.reverse_append (as := head0) (bs := tailFiles),
          List.find?_append (xs := tailFiles.reverse), List.find?_append (xs := tailFiles.reverse)]
        cases htf : tailFiles.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) with
        | some e =>
            have he_eq : Arm64.normalizePath e.1 = Arm64.normalizePath p :=
              eq_of_beq (by simpa using List.find?_some htf)
            have hne := htail_ne e (List.mem_reverse.mp (List.mem_of_find?_eq_some htf))
            exact Or.inl ⟨rfl, hbase_eq p hp (fun h => hne.2 (h.symm.trans he_eq.symm))
              (fun _ h => hne.1 (h.symm.trans he_eq.symm))⟩
        | none =>
            simp only [Option.none_or]
            by_cases hpi : Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName P.other))
            · refine Or.inr ?_
              rw [filesOf_eq_last_kg _ p hp hkeys_d', List.reverse_append, List.find?_append]
              simp [extra, hpi]
            · by_cases hpa : P = .A ∧ Arm64.normalizePath p = Arm64.normalizePath addressFile
              · rcases hpa with ⟨rfl, hpa⟩
                refine Or.inr ?_
                rw [filesOf_eq_last_kg _ p hp hkeys_d', List.reverse_append, List.find?_append]
                simp [mid, extra, hpa, norm_addressFile, norm_identityFile_party, norm_identityKeyPairFile,
                  norm_registrationIdFile, keygenPartyAddress, partyAddress]
              · refine Or.inl ⟨?_, hbase_eq p hp hpi (fun hA h => hpa ⟨hA, h⟩)⟩
                have hne_i : (Arm64.normalizePath (identityFile (partyAddressName P.other)) ==
                    Arm64.normalizePath p) = false := beq_false_of_ne (Ne.symm hpi)
                cases P with
                | A =>
                    have hne_a : (Arm64.normalizePath addressFile == Arm64.normalizePath p) = false :=
                      beq_false_of_ne fun h => hpa ⟨rfl, h.symm⟩
                    simp only [head1, head0, mid, List.reverse_cons, List.reverse_nil,
                      List.nil_append, List.cons_append, List.find?_cons, hne_i, hne_a]
                | B =>
                    have hstb : st.party = .B := hsh.1
                    simp only [head1, head0, mid, hstb, List.reverse_cons, List.reverse_nil,
                      List.nil_append, List.cons_append, List.find?_cons, hne_i]
      · exact Or.inl ⟨(filesOf_of_not_isKeygenFsKey _ p hkeys_st' hp).trans
            (filesOf_of_not_isKeygenFsKey _ p hkeys_st hp).symm,
          (filesOf_of_not_isKeygenFsKey _ p hkeys_d' hp).trans
            (filesOf_of_not_isKeygenFsKey _ p hkeys_dir hp).symm⟩
    refine ⟨fun p hnpub hnbk => ?_, fun idx => ?_⟩
    · rcases hpt p with ⟨h1, h2⟩ | h
      · rw [h1, h2, hdreq.1 p hnpub hnbk]
      · exact h
    · rcases hpt (baseKeysFile idx) with ⟨h1, h2⟩ | h
      · rw [h1, h2, hdreq.2 idx]
      · exact congrArg (fun o => o.getD []) h

/-- Establishes `KeygenDirInv` immediately after a `keygen` step. -/
theorem keygenDirInv_after_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    KeygenDirInv W P n r.1 dir := by
  dsimp only
  have hwf := pqKeygenModel_inSpecDomain W xeddsaSign P n hn t
  refine ⟨by
      unfold KeygenPartyShape pqKeygenModel
      simp [List.map_map, Function.comp_def],
    hwf, ?_, filesOf_encodeDir_eq_encodeKeygenOut_of_nonPublic W xeddsaSign P hn t⟩
  intro f hf
  rcases List.mem_filterMap.mp hf with ⟨q, hq, hmap⟩
  set r := pqKeygenModel W xeddsaSign P n t
  rcases Option.map_eq_some_iff.mp hmap with ⟨bs, hfq, rfl⟩
  obtain ⟨e, he_mem, _, he_bs⟩ := filesOf_eq_some_imp_mem (isKeygenFsKey_encodeKeygenOut W _ _ _) hfq
  refine ⟨List.mem_append_right _ hq, he_bs ▸ ?_⟩
  dsimp only
  simp only [encodeKeygenOut, encodeKeygenOutFor, List.mem_append, List.mem_singleton] at he_mem
  rcases he_mem with (rfl | hdir) | hpub
  · rw [t.toList_length]
    unfold keygenTapeLen fileCapBytes
    omega
  · have hlr : lastResortUses r.1 ≤ 50000 := by simp [lastResortUses, r, pqKeygenModel]
    rcases encodeDirForNoEmptyBaseKeys_mem_encodeDir W _ _ hdir with rfl | hmem
    · exact encodeDir_len_le_fileCap hwf hlr (e := (addressFile, textBytes (partyAddress P).text))
        (by simp [encodeDir, r, pqKeygenModel])
    · exact encodeDir_len_le_fileCap hwf hlr hmem
  · simp only [encodePublicDir, r, pqKeygenModel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.map_map, Function.comp_def, List.mem_map] at hpub
    rcases hpub with ((rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    all_goals simp [djbKey, kyberKey, le32, fileCapBytes]

/-- Establishes `KeygenDirInv` for party A after re-addressing its raw `.B`-addressed keygen directory to `.A` and pinning peer identity `ikB`. -/
theorem keygenDirInv_dirA_init {W : PEParams} {n : Nat} {st : PqParty} {dir : List (String × List (BitVec 8))}
    (hInv : KeygenDirInv W .B n st dir) (hpeer : st.peerId = none) (hsess : st.session = none)
    (hdir_all : ∀ f ∈ dir, f.1 ∈ cliKeygenAllPaths n) (ikB : List.Vector (BitVec 8) 32) :
    let stA : PqParty := { st with party := .A, peerId := some ⟨⟨ikB⟩⟩ }
    let dirA : List (String × List (BitVec 8)) :=
      dir.filter (·.1 != addressFile) ++
        [(addressFile, CryptoVerification.SignalSession.textBytes (keygenPartyAddress .A).text),
         (identityFile (partyAddressName .B), djbKey ikB)]
    KeygenDirInv W .A n stA dirA :=
  keygenDirInv_initPeer .A hInv hpeer hsess (fun _ => hdir_all) ikB

private theorem encodeDir_full_covers_nonPublic {W : PEParams} {P : Party} {n : Nat} {st' : PqParty}
    (hsh : KeygenPartyShape P n st') (hpeer : st'.peerId.isSome = true) (hsess : st'.session.isSome = true)
    {q : String} (hq : q ∈ cliKeygenPartyPaths P n) (hnpub : isPublicPath q = false) :
    ∃ bs, (q, bs) ∈ encodeDir W st' := by
  obtain ⟨hP, hsig, hot, hkot, hklr⟩ := hsh
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  unfold encodeDir
  rcases hq with (rfl | rfl) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · cases hp : st'.peerId with
    | none => simp [hp] at hpeer
    | some k => exact ⟨k.serialize, by simp [hP]⟩
  · cases hs : st'.session with
    | none => simp [hs] at hsess
    | some xg =>
        rcases xg with ⟨x, g⟩
        exact ⟨encodeRecordUnderExtras (fun _ => x) g, by simp [hP, keygenPartyAddress, partyAddress]⟩
  · have hmem1 : ∀ {α : Type} {l : List (BitVec 32 × α)}, l.map Prod.fst = [1#32] → ∃ v, (1#32, v) ∈ l :=
      fun {α l} hl => by
        rcases List.mem_map.mp (hl ▸ List.mem_cons_self) with ⟨⟨i, v⟩, hm, hi⟩
        exact ⟨v, (show i = 1#32 from hi) ▸ hm⟩
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨textBytes (partyAddress st'.party).text, by simp⟩
    · exact ⟨IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W.C st'.me.idPriv).publicKey.bytes, st'.me.idPriv.toList⟩, by simp⟩
    · exact ⟨le32 st'.me.regId, by simp⟩
    · obtain ⟨k, hk⟩ := hmem1 hsig
      refine ⟨signedRecordBytes W.C 1#32 k, ?_⟩
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(1#32, k), hk, rfl⟩)))
    · obtain ⟨⟨k, s⟩, hk⟩ := hmem1 hklr
      exact ⟨kyberRecordBytes 1#32 k, List.mem_append_right _ (List.mem_flatten.mpr
        ⟨_, List.mem_map.mpr ⟨(1#32, k, s), hk, rfl⟩, by simp⟩)⟩
    · obtain ⟨⟨k, s⟩, hk⟩ := hmem1 hklr
      exact ⟨baseKeysBytes s, List.mem_append_right _ (List.mem_flatten.mpr
        ⟨_, List.mem_map.mpr ⟨(1#32, k, s), hk, rfl⟩, by simp⟩)⟩
  · rcases List.mem_map.mp h2 with ⟨k, hk, rfl⟩
    rcases List.mem_map.mp (hot ▸ List.mem_map.mpr ⟨k, hk, rfl⟩) with ⟨⟨_, opt⟩, hmem, rfl⟩
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(_, opt), hmem, rfl⟩)))⟩
  · rcases List.mem_map.mp h3 with ⟨k, hk, rfl⟩
    rcases List.mem_map.mp (hkot ▸ List.mem_map.mpr ⟨k, hk, rfl⟩) with ⟨⟨_, opt⟩, hmem, rfl⟩
    exact ⟨_, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(_, opt), hmem, rfl⟩))⟩
  · rcases h4 with rfl | rfl | rfl | rfl
    all_goals simp [isPublicPath, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
      norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hnpub
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩
    simp [isPublicPath, norm_publicOneTimePreKeyFile] at hnpub
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩
    simp [isPublicPath, norm_publicOneTimeKyberPreKeyFile] at hnpub

/-- Transfers a `PqStep` and `OutcomeDirReadEquiv` through `cliKeygenAfter`, preserving `KeygenDirInv`. -/
theorem cliKeygenAfter_of_pqStep {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    {W : PEParams} {P : Party} {n : Nat} (hn : n ≤ 100) {st st' : PqParty}
    {dir : List (String × List (BitVec 8))} {i₁ i₂ : Inputs} {out : List (BitVec 8)} {o₂ : Outcome}
    (hInv : KeygenDirInv W P n st dir) (hstep : PqStep X W st st')
    (hlr : CryptoVerification.SignalSession.lastResortUses st' ≤ 50000)
    (hi₁_keys : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hi₂_pub : ∀ p, isPublicPath p = true → filesOf i₂.files p = filesOf dir p)
    (hODRE : OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) (.exited 0 out (filesOf (i₁.files ++
      encodeDir W st'))) o₂) :
    ∃ (dir' : List (String × List (BitVec 8))) (x' : CryptoVerification.E2E.RecordExtras)
      (g' : CryptoGames.LibsignalSession.GhostState Bytes),
      st'.session = some (x', g') ∧
      cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) = some (dir', encodeRecordUnderExtras (fun _ => x') g',
        out) ∧
      KeygenDirInv W P n st' dir' := by
  obtain ⟨hsh, hwf, hmem_dir, _⟩ := hInv
  obtain ⟨hP', _, hsig', hot', hkot', hklr', _, _, hpeer',
    hsess'⟩ := CryptoVerification.SignalSession.pqStep_preserves_shape hstep
  have hsh' : KeygenPartyShape P n st' := ⟨hP'.trans hsh.1, hsig'.trans hsh.2.1, hot'.trans hsh.2.2.1,
    hkot'.trans hsh.2.2.2.1, hklr'.trans hsh.2.2.2.2⟩
  have hwf' : PqxdhPartyInSpecDomain W st' := (wfPq_step_r3 hwf hstep (by omega)).1
  cases hs' : st'.session with
  | none => simp [hs'] at hsess'
  | some xg =>
      rcases xg with ⟨x', g'⟩
      cases o₂ with
      | aborted => cases hODRE
      | exited c₂ out₂ fs₂ =>
          obtain ⟨rfl, rfl, hdreq₂, hpub₂⟩ := hODRE
          have hkeys_st' := isKeygenFsKey_encodeDir W st'
          have hkeys_all₁ : ∀ f ∈ i₁.files ++ encodeDir W st', IsKeygenFsKey (Arm64.normalizePath f.1) :=
            fun f hf => (List.mem_append.mp hf).elim (hi₁_keys f) (hkeys_st' f)
          have hkeys_pp := isKeygenFsKey_cliKeygenPartyPaths P n
          have hnd_pp := cliKeygenPartyPaths_norm_nodup P hn
          have hkeys_dir := fun f hf => hkeys_pp f.1 (hmem_dir f hf).1
          have hcov : ∀ q ∈ cliKeygenPartyPaths P n, isPublicPath q = false →
              filesOf (i₁.files ++ encodeDir W st') q = filesOf (encodeDir W st') q := fun q hq hnpub => by
            obtain ⟨bs, hbs⟩ := encodeDir_full_covers_nonPublic hsh' hpeer' hsess' hq hnpub
            rw [filesOf_eq_last_kg _ q (hkeys_pp q hq) hkeys_all₁, filesOf_eq_last_kg _ q (hkeys_pp q hq) hkeys_st',
              List.reverse_append, List.find?_append]
            cases hf : (encodeDir W st').reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
            | some _ => rfl
            | none =>
                exact absurd (List.find?_eq_none.mp hf (q, bs) (List.mem_reverse.mpr hbs) (beq_self_eq_true _))
                  (by simp)
          have hsess_fs₂ : fs₂ (sessionFile (keygenPartyAddress P.other)) =
              some (encodeRecordUnderExtras (fun _ => x') g') := by
            rw [← hdreq₂.1 _
              (by simp [isPublicPath, show keygenPartyAddress P.other = partyAddress P.other from rfl,
                norm_sessionFile_party])
              (fun ⟨i, hi⟩ => by simp [show keygenPartyAddress P.other = partyAddress P.other from rfl,
                norm_sessionFile_party, norm_baseKeysFile] at hi)]
            change filesOf (i₁.files ++ encodeDir W st') (sessionFile (partyAddress P.other)) = _
            rw [← hsh'.1]
            exact CryptoVerification.SignalSession.filesOf_append_encodeDir_sessionFile_eq W i₁.files st' x' g' hs'
          refine ⟨cliKeygenReadBack (cliKeygenPartyPaths P n) fs₂, x', g', rfl,
            by simp [cliKeygenAfter, hsess_fs₂], hsh', hwf', ?_, ?_⟩
          · intro f hf
            rcases List.mem_filterMap.mp hf with ⟨q, hq, hmap⟩
            rcases Option.map_eq_some_iff.mp hmap with ⟨bs, hfq, rfl⟩
            refine ⟨hq, ?_⟩
            cases hpub : isPublicPath q with
            | true =>
                obtain ⟨e, he, _, hbs⟩ :=
                  filesOf_eq_some_imp_mem hkeys_dir (by rw [← hi₂_pub q hpub, ← (hpub₂ q hpub).2, hfq])
                exact hbs ▸ (hmem_dir e he).2
            | false =>
                by_cases hbk : isBaseKeysPath q
                · rcases hbk with ⟨idx, hidx⟩
                  obtain ⟨rfl, rfl⟩ := eq_baseKeys1_of_mem_partyPaths hn hq hidx
                  have hgd := hdreq₂.2 1#32
                  rw [hfq, hcov _ hq hpub, Option.getD_some] at hgd
                  rw [← hgd]
                  cases hfe : filesOf (encodeDir W st') (baseKeysFile 1#32) with
                  | none => simp
                  | some bs' =>
                      obtain ⟨e, he, _, hbs⟩ := filesOf_eq_some_imp_mem hkeys_st' hfe
                      dsimp only
                      rw [Option.getD_some, ← hbs]
                      exact encodeDir_len_le_fileCap hwf' hlr he
                · obtain ⟨e, he, _, hbs⟩ :=
                    filesOf_eq_some_imp_mem hkeys_st' (by rw [← hcov q hq hpub, hdreq₂.1 q hpub hbk, hfq])
                  dsimp only
                  rw [← hbs]
                  exact encodeDir_len_le_fileCap hwf' hlr he
          · refine dirReadEquiv_encodeDir_readBack hnd_pp hkeys_pp (encodeDir_path_mem_partyPaths hsh')
              (fun q hq_mem hq_npub hq_nbk => by rw [← hcov q hq_mem hq_npub, hdreq₂.1 q hq_npub hq_nbk]) ?_
            intro idx
            by_cases h1 : idx = 1#32
            · subst h1
              have hq1 : baseKeysFile 1#32 ∈ cliKeygenPartyPaths P n := by
                unfold cliKeygenPartyPaths cliKeygenAllPaths
                simp
              cases hfind : (cliKeygenPartyPaths P n).find? (fun q => Arm64.normalizePath q ==
                  Arm64.normalizePath (baseKeysFile 1#32)) with
              | none => exact absurd (List.find?_eq_none.mp hfind _ hq1 (beq_self_eq_true _)) (by simp)
              | some q =>
                  have hq_eq := (eq_baseKeys1_of_mem_partyPaths hn (List.mem_of_find?_eq_some hfind)
                    (eq_of_beq (by simpa using List.find?_some hfind))).1
                  subst hq_eq
                  dsimp only
                  have hnpub1 : isPublicPath (baseKeysFile 1#32) = false := by
                    unfold isPublicPath
                    rw [norm_baseKeysFile]
                    rfl
                  rw [← hcov _ hq1 hnpub1, hdreq₂.2 1#32]
            · have hfind_none : (cliKeygenPartyPaths P n).find? (fun q => Arm64.normalizePath q ==
                  Arm64.normalizePath (baseKeysFile idx)) = none :=
                List.find?_eq_none.mpr fun q hq hm => h1 (eq_baseKeys1_of_mem_partyPaths hn hq (eq_of_beq hm)).2
              have hbk_kg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
                Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", _, norm_baseKeysFile idx, by decide⟩)
              rw [filesOf_miss_kg _ _ hbk_kg hkeys_st' fun f hf heq =>
                    List.find?_eq_none.mp hfind_none f.1 (encodeDir_path_mem_partyPaths hsh' f hf)
                      (beq_iff_eq.mpr heq.symm),
                  hfind_none]

/-- Maps any non-zero exit or aborted `OutcomeDirReadEquiv` through `cliKeygenAfter` to `none`. -/
theorem cliKeygenAfter_of_nonZero_outcome {P : Party} {n : Nat}
    {f₁ f₂ : String → Option (List (BitVec 8))} {o₁ o₂ : Outcome}
    (hODRE : OutcomeDirReadEquiv f₁ f₂ o₁ o₂) (hnz : ∀ out fs, o₁ ≠ .exited 0 out fs) :
    cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) = none := by
  cases o₁
  all_goals cases o₂
  · obtain ⟨rfl, _⟩ := hODRE
    cases ‹Nat› with
    | zero => exact absurd rfl (hnz _ _)
    | succ _ => rfl
  · cases hODRE
  · cases hODRE
  · rfl

/-- Spec-domain precondition for `CliSpecDirReadEquivTotal` on `init`/`send`/`recv` inputs. -/
abbrev KgSpecDom (W : PEParams) (i₁ : Inputs) : Prop :=
  ∃ st₀ : PqParty, PqxdhPartyInSpecDomain W st₀ ∧
    ((st₀.session = none ∧
      ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen),
        i₁ = pqInitInputs W st₀ b t) ∨
      (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64), m.length < 2 ^ 32 ∧ i₁ = pqSendInputs W st₀ m r) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256),
        c.length < 2 ^ 32 ∧ i₁ = pqRecvInputs W st₀ (CryptoVerification.E2E.wireWhisper :: c) rc) ∨
      (∃ (m : CryptoVerification.E2E.PreKeyMessageFields) (rc : BitVec 256), m.inner.length + 2048 < 2 ^ 32 ∧
        (∀ x g, st₀.session = some (x, g) → CryptoVerification.SignalSession.PqSessionMatches x g m) ∧
        i₁ = pqRecvInputs W st₀ (CryptoVerification.E2E.wirePrekey :: m.bytes) rc) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256), c.length < 2 ^ 32 ∧
        c.head? ≠ some CryptoVerification.E2E.wireWhisper ∧ c.head? ≠ some CryptoVerification.E2E.wirePrekey ∧
        i₁ = pqRecvInputs W st₀ c rc) ∨
      (∃ (body : List (BitVec 8)) (rc : BitVec 256), body.length < 2 ^ 32 ∧
        CryptoVerification.SignalSession.PksmRejectedAt st₀ body ∧
        i₁ = pqRecvInputs W st₀ (CryptoVerification.E2E.wirePrekey :: body) rc))

/-- Universal CLI step lemma lifting `CliSpecDirReadEquivTotal` through `KeygenDirInv` to `cliKeygenDirInputs`. -/
theorem keygenRun_via_hDir {run₀ : CryptoVerification.SignalSession.CliRun} {W : PEParams}
    {P : Party} {n : Nat} {st : PqParty} {dir extra : List (String × List (BitVec 8))}
    {cmd : CryptoVerification.SignalSession.Cmd} {coins stdin : List (BitVec 8)} {i₁ : Inputs}
    (hDir : CliSpecDirReadEquivTotal run₀ W) (hInv : KeygenDirInv W P n st dir) (hDom : KgSpecDom W i₁)
    (hargv : i₁.argv = cmd.argv) (hstdin : i₁.stdin = stdin)
    (hdirs : i₁.dirs = (cliKeygenDirInputs dir cmd extra coins stdin).dirs)
    (hcmd : ∀ a d, cmd = .init a d → d = bundleDir)
    (hfiles : i₁.files = encodeDir W st ++ extra ++ [(coinsFile, coins)])
    (hextra_kg : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hextra_load : ∀ f ∈ extra,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧ f.2.length ≤ fileCapBytes)
    (hextra_nbun : i₁.dirs = partyDirs → NoBundleFiles extra) (hcoins : coins.length ≤ fileCapBytes) :
    let i₂ := cliKeygenDirInputs dir cmd extra coins stdin
    ∃ o₁ o₂, run₀ i₁ = some o₁ ∧ run₀ i₂ = some o₂ ∧
      OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂ := by
  dsimp only
  obtain ⟨_, _, hmem_dir, hdreq⟩ := hInv
  set i₂ := cliKeygenDirInputs dir cmd extra coins stdin
  have hdirs_shape : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir] := by
    rw [hdirs]
    dsimp only [i₂, cliKeygenDirInputs]
    cases hc : cmd with
    | init a d => exact Or.inr (by rw [hcmd a d hc])
    | _ => exact Or.inl (by simp)
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hmem_dir f hf).1
  have hkeys_ec : ∀ f ∈ extra ++ [(coinsFile, coins)], IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (hextra_kg f) fun h => by
      rw [List.mem_singleton] at h
      subst h
      exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  have hnb_app : ∀ {l : List (String × List (BitVec 8))},
      NoBundleFiles l → NoBundleFiles extra → NoBundleFiles (l ++ extra ++ [(coinsFile, coins)]) :=
    fun hl he f hf a h => by
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with (h1 | h2) | rfl
      · exact hl f h1 a h
      · exact he f h2 a h
      · simp [norm_coinsFile] at h
  have hbun : i₁.dirs = partyDirs → NoBundleFiles i₁.files ∧ NoBundleFiles i₂.files := fun hpd =>
    ⟨hfiles ▸ hnb_app (encodeDir_noBundle W st) (hextra_nbun hpd),
     hnb_app (partyPaths_noBundle P n fun x hx => (hmem_dir x hx).1) (hextra_nbun hpd)⟩
  refine hDir i₁ i₂ hDom (inputsFsValid_of_keygenDir hmem_dir hextra_load hcmd hcoins) hargv hstdin
    (fsReadEquiv_of_dirReadEquiv_kg hdirs hdirs_shape
      (by
        rw [hfiles, List.append_assoc]
        exact fun f hf => (List.mem_append.mp hf).elim (isKeygenFsKey_encodeDir W st f) (hkeys_ec f))
      (by
        change ∀ f ∈ dir ++ extra ++ _, _
        rw [List.append_assoc]
        exact fun f hf => (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_ec f))
      hbun ?_)
  rw [hfiles, List.append_assoc]
  change DirReadEquiv (filesOf (encodeDir W st ++ _)) (filesOf (dir ++ extra ++ _))
  rw [List.append_assoc]
  exact dirReadEquiv_append_right (isKeygenFsKey_encodeDir W st) hkeys_dir hkeys_ec hdreq

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeKeygenDirBase
