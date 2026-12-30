/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.Spec
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.SignalSession.FsFoldDefs
import LibsignalBinary.Proofs.SpecLemmas.FsFold
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run

/-! # CLI Filesystem, Two-Tier VFS, & `CommitStores` Bridge (`Cli.MainBridge1`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge1

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open AtomSep (ValidRelFilePath cStringOfBytes updateFsEntries fsResolveParentTarget? fsResolveTargetIno? fsTreePathHasMode parentDir)
open CryptoVerification.SignalSession (
  stdioPaths fsView filesOf partyDirs bundleDir fileCapBytes
  fileOfEntry filesFold dirsFold NoFiles FsTreeWf initFsState_entries
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (splitSlash_go_append_slash)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP writeFileTree)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes StoresState)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  pathBytes decimalBytes_length_pos decimalBytes_u32_length_le_ten decimalBytes_no_nul
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirEffectivePath regIdFileBytes idKeyPairFileBytes baseKeysSuffixBytes
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes pubDirBytes CommitEntryValid commitDirChanges commitDirTree CommitDirValid
  totalStoresEntries commitStoresEntries commitStoresTree CommitStoresValid
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes idKeyFileBytes spkFileBytes kpkFileBytes opkFileBytes
)

/-! ## 1. Byte/String Conversions & Pathname Lemmas -/

theorem file_cap_eq : FILE_CAP = fileCapBytes := rfl
theorem ext_pathBytes_eq (d nm : List (BitVec 8)) : ExtDepsTypes.pathBytes d nm = pathBytes d nm := rfl

theorem ext_decimalBytes_eq (n : Nat) : ExtDepsTypes.decimalBytes n = ParseDefs.decimalBytes n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [ExtDepsTypes.decimalBytes, ParseDefs.decimalBytes]
    by_cases hk : k ≤ 9
    · simp [hk]
    · simp [hk, ih (k / 10) (Nat.div_lt_self (by omega) (by decide))]

theorem ext_addressTextBytes_eq (nm : List (BitVec 8)) (dev : BitVec 8) :
    ExtDepsTypes.addressTextBytes nm dev = ParseDefs.addressTextBytes nm dev := by
  unfold ExtDepsTypes.addressTextBytes ParseDefs.addressTextBytes; rw [ext_decimalBytes_eq]

theorem cStringOfBytes_append (a b : List (BitVec 8)) : cStringOfBytes (a ++ b) = cStringOfBytes a ++ cStringOfBytes b := by
  apply String.ext; simp [cStringOfBytes, String.toList_append, String.toList_ofList, List.map_append]

theorem cStringOfBytes_length (bs : List (BitVec 8)) : (cStringOfBytes bs).length = bs.length := by
  rw [← String.length_toList, cStringOfBytes, String.toList_ofList, List.length_map]

theorem bytesOfString_no_nul {s : String} (h : ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < 256) : 0#8 ∉ bytesOfString s := by
  intro hm; rw [bytesOfString, List.mem_map] at hm; rcases hm with ⟨c, hc, heq⟩; obtain ⟨_, hc_lt⟩ := h c hc
  have hv : (BitVec.ofNat 8 c.toNat).toNat = 0 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt] at hv; omega

theorem cStringOfBytes_bytesOfString {s : String} (h : ∀ c ∈ s.toList, c.toNat < 256) : cStringOfBytes (bytesOfString s) = s := by
  apply String.ext; rw [cStringOfBytes, bytesOfString, String.toList_ofList, List.map_map]
  suffices hmap : ∀ l : List Char, (∀ c ∈ l, c.toNat < 256) →
      l.map ((fun b : BitVec 8 => Char.ofNat b.toNat) ∘ fun c : Char => BitVec.ofNat 8 c.toNat) = l from hmap s.toList h
  intro l hl; induction l with
  | nil => rfl
  | cons c cs ih =>
    have hmod : (BitVec.ofNat 8 c.toNat).toNat = c.toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl c (List.mem_cons_self ..))]
    simp only [List.map_cons, Function.comp_apply, hmod, Char.ofNat_toNat]
    exact congrArg (c :: ·) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem digit_or_char (d : Nat) (hd : d < 10) : Char.ofNat (0x30#8 ||| BitVec.ofNat 8 d).toNat = d.digitChar := by
  have hc (b : BitVec 8) (c : Char) (h : b.toNat = c.toNat) : Char.ofNat b.toNat = c := by rw [h, Char.ofNat_toNat]
  match d with
  | 0 => exact (hc _ '0' (by decide)).trans (Nat.digitChar_eq_zero.mpr rfl).symm
  | 1 => exact (hc _ '1' (by decide)).trans (Nat.digitChar_eq_one.mpr rfl).symm
  | 2 => exact (hc _ '2' (by decide)).trans (Nat.digitChar_eq_two.mpr rfl).symm
  | 3 => exact (hc _ '3' (by decide)).trans (Nat.digitChar_eq_three.mpr rfl).symm
  | 4 => exact (hc _ '4' (by decide)).trans (Nat.digitChar_eq_four.mpr rfl).symm
  | 5 => exact (hc _ '5' (by decide)).trans (Nat.digitChar_eq_five.mpr rfl).symm
  | 6 => exact (hc _ '6' (by decide)).trans (Nat.digitChar_eq_six.mpr rfl).symm
  | 7 => exact (hc _ '7' (by decide)).trans (Nat.digitChar_eq_seven.mpr rfl).symm
  | 8 => exact (hc _ '8' (by decide)).trans (Nat.digitChar_eq_eight.mpr rfl).symm
  | 9 => exact (hc _ '9' (by decide)).trans (Nat.digitChar_eq_nine.mpr rfl).symm
  | _ + 10 => omega

private theorem decimalBytes_map_toDigits (n : Nat) : (ParseDefs.decimalBytes n).map (fun b => Char.ofNat b.toNat) = Nat.toDigits 10 n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    by_cases hk : k ≤ 9
    · rw [ParseDefs.decimalBytes_le_nine hk, List.map_singleton, digit_or_char k (by omega)]; simp [show k < 10 by omega]
    · rw [ParseDefs.decimalBytes_gt_nine (by omega), List.map_append, List.map_singleton,
          ih (k / 10) (Nat.div_lt_self (by omega) (by decide)), digit_or_char (k % 10) (by omega)]; simp [show ¬ k < 10 by omega]

theorem cStringOfBytes_parseDecimalBytes (n : Nat) : cStringOfBytes (ParseDefs.decimalBytes n) = toString n := by
  apply String.ext; rw [cStringOfBytes, Nat.toString_eq_ofList_toDigits, String.toList_ofList, String.toList_ofList]; exact decimalBytes_map_toDigits n

theorem cStringOfBytes_decimalBytes (n : Nat) : cStringOfBytes (decimalBytes n) = toString n := by
  rw [ext_decimalBytes_eq, cStringOfBytes_parseDecimalBytes]

theorem cStringOfBytes_pathBytes (d nm : List (BitVec 8)) : cStringOfBytes (pathBytes d nm) = cStringOfBytes d ++ "/" ++ cStringOfBytes nm := by
  unfold pathBytes; rw [cStringOfBytes_append, cStringOfBytes_append, show cStringOfBytes [0x2f#8] = "/" by decide]

theorem cStringOfBytes_static :
    cStringOfBytes addressFileBytes = "address" ∧ cStringOfBytes idKeyPairFileBytes = "identity-key-pair" ∧
    cStringOfBytes regIdFileBytes = "registration-id" ∧ cStringOfBytes coinsPathBytes = "coins" ∧
    cStringOfBytes identitiesDirBytes = "identities" ∧ cStringOfBytes sessionsDirBytes = "sessions" ∧
    cStringOfBytes signedPreKeysDirBytes = "signed-pre-keys" ∧ cStringOfBytes oneTimePreKeysDirBytes = "one-time-pre-keys" ∧
    cStringOfBytes oneTimeKyberDirBytes = "one-time-kyber-pre-keys" ∧ cStringOfBytes lastResortKyberDirBytes = "last-resort-kyber-pre-keys" ∧
    cStringOfBytes pubDirBytes = "public" ∧ cStringOfBytes baseKeysSuffixBytes = ".base-keys" ∧
    cStringOfBytes idKeyFileBytes = "identity-key" ∧ cStringOfBytes spkFileBytes = "signed-pre-key" ∧
    cStringOfBytes kpkFileBytes = "kyber-pre-key" ∧ cStringOfBytes opkFileBytes = "one-time-pre-key" :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

@[expose] def ValidComp (s : String) : Prop := s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ '/' ∉ s.toList ∧ s.length ≤ NAME_MAX

private theorem splitSlash_go_cons_ne {c : Char} (cur rest : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: rest) = AsmCore.splitSlash.go (c :: cur) rest := by
  conv_lhs => unfold AsmCore.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq; injection heq with hc' _; exact absurd hc' hc
  · rename_i c' cs' _ heq; injection heq with h1 h2; subst h1 h2; rfl

private theorem splitSlash_go_no_slash_end :
    ∀ (cs cur : List Char), '/' ∉ cs → AsmCore.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)]
  | [], cur, _ => by rw [List.append_nil]; rfl
  | c :: cs, cur, hcs => by
    rw [splitSlash_go_cons_ne cur cs (fun h => hcs (h ▸ List.mem_cons_self ..)),
        splitSlash_go_no_slash_end cs (c :: cur) (fun h => hcs (List.mem_cons_of_mem _ h))]
    simp [List.reverse_cons, List.append_assoc]

theorem splitSlash_single {s : String} (hns : '/' ∉ s.toList) : splitSlash s = [s] := by
  unfold splitSlash; rw [splitSlash_go_no_slash_end s.toList [] hns, List.reverse_nil, List.nil_append, String.ofList_toList]

theorem splitSlash_pair {d nm : String} (hd : '/' ∉ d.toList) (hnm : '/' ∉ nm.toList) : splitSlash (d ++ "/" ++ nm) = [d, nm] := by
  unfold splitSlash; have hl : (d ++ "/" ++ nm).toList = d.toList ++ '/' :: nm.toList := by simp [String.toList_append]
  rw [hl, splitSlash_go_append_slash d.toList [] nm.toList hd, splitSlash_go_no_slash_end nm.toList [] hnm]; simp [String.ofList_toList]

theorem splitSlash_triple {d1 d2 nm : String} (h1 : '/' ∉ d1.toList) (h2 : '/' ∉ d2.toList) (hnm : '/' ∉ nm.toList) :
    splitSlash (d1 ++ "/" ++ d2 ++ "/" ++ nm) = [d1, d2, nm] := by
  unfold splitSlash; have hl : (d1 ++ "/" ++ d2 ++ "/" ++ nm).toList = d1.toList ++ '/' :: (d2.toList ++ '/' :: nm.toList) := by simp [String.toList_append, List.append_assoc]
  rw [hl, splitSlash_go_append_slash d1.toList [] _ h1, splitSlash_go_append_slash d2.toList [] nm.toList h2, splitSlash_go_no_slash_end nm.toList [] hnm]; simp [String.ofList_toList]

private theorem isEmpty_false_of_ne {s : String} (hne : s ≠ "") : s.isEmpty = false := by
  cases hb : s.isEmpty <;> [rfl; exact absurd (String.isEmpty_iff.mp hb) hne]

theorem normalizePath_single {s : String} (h : ValidComp s) : normalizePath s = [s] := by
  rcases h with ⟨hne, hndot, _, hns, _⟩; unfold normalizePath; rw [splitSlash_single hns]; simp [isEmpty_false_of_ne hne, hndot]

theorem normalizePath_pair {d nm : String} (hd : ValidComp d) (hnm : ValidComp nm) : normalizePath (d ++ "/" ++ nm) = [d, nm] := by
  rcases hd with ⟨hd_ne, hd_dot, _, hd_ns, _⟩; rcases hnm with ⟨hn_ne, hn_dot, _, hn_ns, _⟩
  unfold normalizePath; rw [splitSlash_pair hd_ns hn_ns]; simp [isEmpty_false_of_ne hd_ne, hd_dot, isEmpty_false_of_ne hn_ne, hn_dot]

theorem normalizePath_triple {d1 d2 nm : String} (h1 : ValidComp d1) (h2 : ValidComp d2) (hnm : ValidComp nm) :
    normalizePath (d1 ++ "/" ++ d2 ++ "/" ++ nm) = [d1, d2, nm] := by
  rcases h1 with ⟨h1_ne, h1_dot, _, h1_ns, _⟩; rcases h2 with ⟨h2_ne, h2_dot, _, h2_ns, _⟩; rcases hnm with ⟨hn_ne, hn_dot, _, hn_ns, _⟩
  unfold normalizePath; rw [splitSlash_triple h1_ns h2_ns hn_ns]; simp [isEmpty_false_of_ne h1_ne, h1_dot, isEmpty_false_of_ne h2_ne, h2_dot, isEmpty_false_of_ne hn_ne, hn_dot]

private theorem validRelFilePath_of_parts {p hd last : String} {cs : List String}
    (hne : p ≠ "") (hdot : p ≠ ".") (hsplit : splitSlash p = cs) (hnorm : normalizePath p = cs) (hcs_ne : cs ≠ [])
    (hnd2 : ∀ c ∈ cs, c ≠ "..") (hhd : ValidComp hd) (hlast : ValidComp last)
    (hhead : p.toList.head? = hd.toList.head?) (hrev : p.toList.reverse = last.toList.reverse ∨ ∃ r, p.toList.reverse = last.toList.reverse ++ '/' :: r) :
    ValidRelFilePath p := by
  refine ⟨isEmpty_false_of_ne hne, ?_, ?_, ?_, by rw [hnorm]; cases cs <;> [exact absurd rfl hcs_ne; rfl]⟩
  · unfold hasLeadingSlash; rw [hhead]
    cases hl : hd.toList with
    | nil => rfl
    | cons c cs => simp only [List.head?_cons, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; exact fun hc => hhd.2.2.2.1 (hl ▸ hc ▸ List.mem_cons_self ..)
  · unfold hasDotDot; rw [hsplit]; simp; exact fun h => hnd2 ".." h rfl
  · unfold AtomSep.trailingDir hasTrailingSlash AtomSep.endsWithSlashDotList AtomSep.endsWithSlashDotDotList
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    have hlt_ne : last.toList.reverse ≠ [] := fun h => hlast.1 (String.ext (List.reverse_eq_nil_iff.mp h))
    have hdd : p ≠ ".." := fun h => hnd2 ".." (by rw [← hsplit, h]; decide) rfl
    refine ⟨⟨⟨⟨hdot, hdd⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases hlr : last.toList.reverse with _ | ⟨c, cs⟩
      · exact absurd hlr hlt_ne
      · have hc : c ≠ '/' := fun h => hlast.2.2.2.1 (List.mem_reverse.mp (hlr ▸ h ▸ List.mem_cons_self ..))
        rcases hrev with hr | ⟨r, hr⟩ <;> simp [hr, hlr, hc]
    · rcases hlr : last.toList.reverse with _ | ⟨c1, _ | ⟨c2, rest⟩⟩
      · exact absurd hlr hlt_ne
      · have hc1 : c1 ≠ '.' := fun h => hlast.2.1 (String.ext (by simpa [h] using congrArg List.reverse hlr))
        rcases hrev with hr | ⟨r, hr⟩ <;> simp [hr, hlr, hc1]
      · have hc2 : c2 ≠ '/' := fun h => hlast.2.2.2.1 (List.mem_reverse.mp (hlr ▸ h ▸ List.mem_cons_of_mem c1 (List.mem_cons_self ..)))
        rcases hrev with hr | ⟨r, hr⟩ <;> (rw [hr, hlr]; by_cases hc1 : c1 = '.' <;> simp [hc1, hc2])
    · rcases hlr : last.toList.reverse with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩
      · exact absurd hlr hlt_ne
      · rcases hrev with hr | ⟨r, hr⟩ <;> simp [hr, hlr]
      · have hne_dd : ¬ (c1 = '.' ∧ c2 = '.') := fun ⟨h1, h2⟩ =>
          hlast.2.2.1 (String.ext (by simpa [h1, h2] using congrArg List.reverse hlr))
        rcases hrev with hr | ⟨r, hr⟩
        · simp [hr, hlr]
        · rw [hr, hlr]; by_cases hc1 : c1 = '.' <;> by_cases hc2 : c2 = '.' <;> simp [hc1, hc2]
          exact hne_dd ⟨hc1, hc2⟩
      · have hc3 : c3 ≠ '/' := fun h => hlast.2.2.2.1 (List.mem_reverse.mp (hlr ▸ h ▸ List.mem_cons_of_mem c1 (List.mem_cons_of_mem c2 (List.mem_cons_self ..))))
        rcases hrev with hr | ⟨r, hr⟩ <;> (rw [hr, hlr]; by_cases hc1 : c1 = '.' <;> by_cases hc2 : c2 = '.' <;> simp [hc1, hc2, hc3])

theorem validRelFilePath_single {s : String} (h : ValidComp s) : ValidRelFilePath s :=
  validRelFilePath_of_parts h.1 h.2.1 (splitSlash_single h.2.2.2.1) (normalizePath_single h) (by simp)
    (fun _ hc => (List.mem_singleton.mp hc) ▸ h.2.2.1) h h rfl (Or.inl rfl)

theorem validRelFilePath_pair {d nm : String} (hd : ValidComp d) (hnm : ValidComp nm) : ValidRelFilePath (d ++ "/" ++ nm) := by
  have hl : (d ++ "/" ++ nm).toList = d.toList ++ '/' :: nm.toList := by simp [String.toList_append]
  have hhd_ne : d.toList ≠ [] := fun h => hd.1 (String.ext h)
  refine validRelFilePath_of_parts (fun h => by have := congrArg String.toList h; rw [hl] at this; simp at this)
    (fun h => by have := congrArg String.toList h; rw [hl] at this; cases hdl : d.toList <;> [exact hhd_ne hdl; (rw [hdl] at this; simp at this)])
    (splitSlash_pair hd.2.2.2.1 hnm.2.2.2.1) (normalizePath_pair hd hnm) (by simp)
    (fun _ hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> [exact hd.2.2.1; exact hnm.2.2.1])
    hd hnm (by rw [hl]; cases hdl : d.toList <;> [exact absurd hdl hhd_ne; rfl])
    (Or.inr ⟨d.toList.reverse, by rw [hl, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl⟩)

theorem validRelFilePath_triple {d1 d2 nm : String} (h1 : ValidComp d1) (h2 : ValidComp d2) (hnm : ValidComp nm) :
    ValidRelFilePath (d1 ++ "/" ++ d2 ++ "/" ++ nm) := by
  have hl : (d1 ++ "/" ++ d2 ++ "/" ++ nm).toList = d1.toList ++ '/' :: (d2.toList ++ '/' :: nm.toList) := by simp [String.toList_append, List.append_assoc]
  have h1_ne : d1.toList ≠ [] := fun h => h1.1 (String.ext h)
  refine validRelFilePath_of_parts (fun h => by have := congrArg String.toList h; rw [hl] at this; simp at this)
    (fun h => by have := congrArg String.toList h; rw [hl] at this; cases hdl : d1.toList <;> [exact h1_ne hdl; (rw [hdl] at this; simp at this)])
    (splitSlash_triple h1.2.2.2.1 h2.2.2.2.1 hnm.2.2.2.1) (normalizePath_triple h1 h2 hnm) (by simp)
    (fun _ hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> [exact h1.2.2.1; exact h2.2.2.1; exact hnm.2.2.1])
    h1 hnm (by rw [hl]; cases hdl : d1.toList <;> [exact absurd hdl h1_ne; rfl])
    (Or.inr ⟨d2.toList.reverse ++ '/' :: d1.toList.reverse, by simp [hl, List.reverse_append, List.append_assoc]⟩)

/-! ## 1b. `StdFsTree` Invariant, `writeFileTree`, & `resolveAtPath` Lemmas -/

/-- Well-formedness and default-mode invariant for `FsTree` states built by `initFsState`
(over non-empty normalized file paths) and updated via `writeFileTree`:
`FsTreeWf`, root `[]` bound to `rootInodeId` (`0o755`, `.dir`), and every linked inode exists
with `FsInode.ofFsEntry` mode (`0o755` for `.dir`, `0o644` for `.file _`; no symlinks or
opaque entries). -/
@[expose] def StdFsTree (t : FsTree) : Prop :=
  FsTreeWf t ∧
  t.lookupName [] = some rootInodeId ∧
  t.inodes rootInodeId = some { mode := 0o755#16, content := .dir } ∧
  (∀ p ino, t.lookupName p = some ino →
    ∃ inode, t.inodes ino = some inode ∧
      inode = FsInode.ofFsEntry inode.content ∧
      (inode.content = .dir ∨ ∃ bs, inode.content = .file bs))

private theorem mem_of_lookupName_eq_some {t : FsTree} {p : FsPath} {ino : InodeId}
    (h : t.lookupName p = some ino) : (p, ino) ∈ t.names := by
  unfold FsTree.lookupName at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨p', i'⟩, hf, rfl⟩
  have hp := List.find?_some hf; simp only [beq_iff_eq] at hp; subst hp
  exact List.mem_of_find?_eq_some hf

private theorem lookupName_setInode (t : FsTree) (ino : InodeId) (inode : Option FsInode) (q : FsPath) :
    (t.setInode ino inode).lookupName q = t.lookupName q := rfl

private theorem lookupName_allocInode (t : FsTree) (inode : FsInode) (q : FsPath) :
    (t.allocInode inode).1.lookupName q = t.lookupName q := rfl

private theorem find?_filter_ne (xs : List (FsPath × InodeId)) {p q : FsPath} (hq : q ≠ p) :
    (xs.filter fun kv => kv.1 != p).find? (fun kv => kv.1 == q) = xs.find? (fun kv => kv.1 == q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxp : x.1 = p
    · have hxq : x.1 ≠ q := fun h => hq (h.symm.trans hxp)
      rw [List.filter_cons_of_neg (by simp [hxp]), List.find?_cons_of_neg (by simp [hxq]), ih]
    · rw [List.filter_cons_of_pos (by simp [hxp]), List.find?_cons, List.find?_cons]
      by_cases hxq : x.1 = q
      · simp [hxq]
      · simp [ih]

private theorem lookupName_setName_some (t : FsTree) (p q : FsPath) (ino : InodeId) :
    (t.setName p (some ino)).lookupName q = if q = p then some ino else t.lookupName q := by
  unfold FsTree.lookupName FsTree.setName
  by_cases hqp : q = p
  · subst hqp; simp
  · simp only [hqp, ↓reduceIte, List.find?_cons, beq_false_of_ne (Ne.symm hqp), find?_filter_ne _ hqp]

theorem StdFsTree.pathOf_of_lookupName {t : FsTree} (ht : StdFsTree t) {p : FsPath} {ino : InodeId}
    (h : t.lookupName p = some ino) : t.pathOf ino = some p := by
  have hmem := mem_of_lookupName_eq_some h
  unfold FsTree.pathOf
  cases hf : t.names.find? (fun kv => kv.2 == ino) with
  | none =>
    have hnone := List.find?_eq_none.mp hf (p, ino) hmem
    simp at hnone
  | some kv =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf; simp only [beq_iff_eq] at h2
    simp only [Option.map_some, Option.some.injEq]
    exact ht.1.2.1 kv.1 p ino (h2 ▸ h1) hmem

theorem StdFsTree.entries_eq_none_iff {t : FsTree} (ht : StdFsTree t) (p : FsPath) :
    t.entries p = none ↔ t.lookupName p = none := by
  unfold FsTree.entries
  cases hlk : t.lookupName p with
  | none => simp
  | some ino =>
    obtain ⟨inode, hino, _, _⟩ := ht.2.2.2 p ino hlk
    simp [hino]

theorem StdFsTree.entries_root {t : FsTree} (ht : StdFsTree t) : t.entries [] = some .dir := by
  unfold FsTree.entries; rw [ht.2.1]; simp [ht.2.2.1]

theorem StdFsTree.entry_cases {t : FsTree} (ht : StdFsTree t) {p : FsPath} {e : FsEntry}
    (h : t.entries p = some e) :
    (e = .dir ∨ ∃ bs, e = .file bs) ∧
    ∃ ino, t.lookupName p = some ino ∧ t.inodes ino = some (FsInode.ofFsEntry e) := by
  unfold FsTree.entries at h
  cases hlk : t.lookupName p with
  | none => simp [hlk] at h
  | some ino =>
    obtain ⟨inode, hino, hof, hkind⟩ := ht.2.2.2 p ino hlk
    simp only [hlk, Option.bind_some, hino, Option.map_some, Option.some.injEq] at h
    subst h; exact ⟨hkind, ino, rfl, hof ▸ hino⟩

theorem StdFsTree.base : StdFsTree ({} : FsState).tree := by
  refine ⟨FsTreeWf.base, rfl, rfl, fun p ino hlk => ?_⟩
  have hmem := mem_of_lookupName_eq_some hlk
  change (p, ino) ∈ [([], rootInodeId)] at hmem
  rw [List.mem_singleton] at hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
  exact ⟨{ mode := 0o755#16, content := .dir }, rfl, rfl, Or.inl rfl⟩

private theorem StdFsTree.alloc_setName {t : FsTree} (ht : StdFsTree t) {p : FsPath} (hp : p ≠ [])
    {e : FsEntry} (he : e = .dir ∨ ∃ bs, e = .file bs) :
    StdFsTree ((t.allocInode (FsInode.ofFsEntry e)).1.setName p (some (t.allocInode (FsInode.ofFsEntry e)).2)) := by
  have hlt_root : rootInodeId < t.nextIno := ht.1.1 ([], rootInodeId) (mem_of_lookupName_eq_some ht.2.1)
  have hne_root : rootInodeId ≠ t.nextIno := Nat.ne_of_lt hlt_root
  have hwf' : FsTreeWf ((t.allocInode (FsInode.ofFsEntry e)).1.setName p (some (t.allocInode (FsInode.ofFsEntry e)).2)) := by
    have hlt_all : ∀ kv ∈ t.names, kv.2 < t.nextIno := ht.1.1
    refine ⟨?_, ?_, ?_⟩
    · intro kv hkv
      simp only [FsTree.setName, FsTree.allocInode, List.mem_cons, List.mem_filter] at hkv
      rcases hkv with rfl | ⟨hm, _⟩
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hlt_all kv hm) (Nat.lt_succ_self _)
    · intro q1 q2 ino h1 h2
      simp only [FsTree.setName, FsTree.allocInode, List.mem_cons, List.mem_filter] at h1 h2
      rcases h1 with h1 | ⟨h1, _⟩ <;> rcases h2 with h2 | ⟨h2, _⟩
      · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      · exact absurd ((Prod.mk.inj h1).2 ▸ hlt_all _ h2) (Nat.lt_irrefl _)
      · exact absurd ((Prod.mk.inj h2).2 ▸ hlt_all _ h1) (Nat.lt_irrefl _)
      · exact ht.1.2.1 q1 q2 ino h1 h2
    · simp only [FsTree.setName, FsTree.allocInode, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter,
        bne_iff_ne, not_exists, not_and]
      refine ⟨fun kv ⟨_, hne⟩ heq => hne heq, ?_⟩
      have hnd : ∀ xs : List (FsPath × InodeId), (xs.map Prod.fst).Nodup → ((xs.filter fun kv => kv.1 != p).map Prod.fst).Nodup := by
        intro xs; induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          rw [List.map_cons, List.nodup_cons]; rintro ⟨hx, hxs⟩
          by_cases hxp : x.1 = p
          · rw [List.filter_cons_of_neg (by simp [hxp])]; exact ih hxs
          · rw [List.filter_cons_of_pos (by simp [hxp]), List.map_cons, List.nodup_cons]
            refine ⟨fun hm => hx ?_, ih hxs⟩
            rcases List.mem_map.mp hm with ⟨kv, hkv, heq⟩
            exact List.mem_map.mpr ⟨kv, (List.mem_filter.mp hkv).1, heq⟩
      exact hnd t.names ht.1.2.2
  refine ⟨hwf', ?_, ?_, ?_⟩
  · simp only [lookupName_setName_some, Ne.symm hp, ↓reduceIte, lookupName_allocInode, ht.2.1]
  · change (if rootInodeId == t.nextIno then some (FsInode.ofFsEntry e) else t.inodes rootInodeId) = _
    rw [beq_false_of_ne hne_root]; exact ht.2.2.1
  · intro q ino hlk
    rw [lookupName_setName_some] at hlk
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte, Option.some.injEq] at hlk; subst hlk
      refine ⟨FsInode.ofFsEntry e, ?_, ?_, ?_⟩
      · change (if t.nextIno == t.nextIno then some (FsInode.ofFsEntry e) else t.inodes t.nextIno) = _; simp
      · rcases he with rfl | ⟨bs, rfl⟩ <;> rfl
      · rcases he with rfl | ⟨bs, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨bs, rfl⟩]
    · simp only [hqp, ↓reduceIte, lookupName_allocInode] at hlk
      have hlt_ino : ino < t.nextIno := ht.1.1 (q, ino) (mem_of_lookupName_eq_some hlk)
      obtain ⟨inode, hino, hof, hkind⟩ := ht.2.2.2 q ino hlk
      refine ⟨inode, ?_, hof, hkind⟩
      change (if ino == t.nextIno then some (FsInode.ofFsEntry e) else t.inodes ino) = _
      rw [beq_false_of_ne (Nat.ne_of_lt hlt_ino)]; exact hino

theorem StdFsTree.setEntry_dir {t : FsTree} (ht : StdFsTree t) (p : FsPath) :
    StdFsTree (t.setEntry p (some .dir)) := by
  unfold FsTree.setEntry; dsimp only
  cases hlk : t.lookupName p with
  | none =>
    have hp : p ≠ [] := fun h => by rw [h, ht.2.1] at hlk; cases hlk
    exact ht.alloc_setName hp (Or.inl rfl)
  | some ino =>
    obtain ⟨inode, hino, _, hkind⟩ := ht.2.2.2 p ino hlk
    dsimp only; rw [hino]; dsimp only
    rcases hkind with hdir | ⟨bs, hfile⟩
    · simp [hdir]; exact ht
    · have hp : p ≠ [] := fun h => by
        subst h; rw [ht.2.1] at hlk; injection hlk with hi; subst hi
        rw [ht.2.2.1] at hino; injection hino with hin; rw [← hin] at hfile; cases hfile
      simp [hfile, FsEntry.kind]
      exact ht.alloc_setName hp (Or.inl rfl)

theorem StdFsTree.setEntry_file {t : FsTree} (ht : StdFsTree t) {p : FsPath} (hp : p ≠ [])
    (bs : List (BitVec 8)) : StdFsTree (t.setEntry p (some (.file bs))) := by
  unfold FsTree.setEntry; dsimp only
  cases hlk : t.lookupName p with
  | none => exact ht.alloc_setName hp (Or.inr ⟨bs, rfl⟩)
  | some ino =>
    obtain ⟨inode, hino, hof, hkind⟩ := ht.2.2.2 p ino hlk
    dsimp only; rw [hino]; dsimp only
    rcases hkind with hdir | ⟨bs0, hfile⟩
    · simp [hdir, FsEntry.kind]
      exact ht.alloc_setName hp (Or.inr ⟨bs, rfl⟩)
    · have hne_root : rootInodeId ≠ ino := fun h => hp (ht.1.2.1 p [] ino (mem_of_lookupName_eq_some hlk) (h ▸ mem_of_lookupName_eq_some ht.2.1))
      have hinode_eq : inode = { mode := 0o644#16, content := .file bs0 } := by rw [hof, hfile]; rfl
      have hcond1 : (inode.content == .dir && FsEntry.file bs == .dir) = false := by rw [hfile]; rfl
      have hcond2 : (inode.content.kind == (FsEntry.file bs).kind) = true := by rw [hfile]; rfl
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hcond2]
      refine ⟨ht.1, ht.2.1, ?_, fun q ino' hlk' => ?_⟩
      · change (if rootInodeId == ino then _ else t.inodes rootInodeId) = _
        rw [beq_false_of_ne hne_root]; exact ht.2.2.1
      · change t.lookupName q = some ino' at hlk'
        by_cases hi : ino' = ino
        · subst hi
          refine ⟨{ inode with content := .file bs }, ?_, ?_, Or.inr ⟨bs, rfl⟩⟩
          · change (if ino' == ino' then some { inode with content := .file bs } else t.inodes ino') = _; simp
          · rw [hinode_eq]; rfl
        · obtain ⟨inode', hino', hof', hkind'⟩ := ht.2.2.2 q ino' hlk'
          refine ⟨inode', ?_, hof', hkind'⟩
          change (if ino' == ino then _ else t.inodes ino') = _
          rw [beq_false_of_ne hi]; exact hino'

theorem StdFsTree.foldl_dir {a : FsState} (ha : StdFsTree a.tree) (l : List FsPath) :
    StdFsTree (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).tree := by
  induction l generalizing a with
  | nil => exact ha
  | cons p ps ih => exact ih (ha.setEntry_dir p)

theorem StdFsTree.dirsFold {a : FsState} (ha : StdFsTree a.tree) (dirs : List String) :
    StdFsTree (CryptoVerification.SignalSession.dirsFold dirs a).tree := by
  unfold CryptoVerification.SignalSession.dirsFold
  induction dirs generalizing a with
  | nil => exact ha
  | cons d ds ih => exact ih (ha.foldl_dir _)

theorem StdFsTree.filesFold {a : FsState} (ha : StdFsTree a.tree)
    (files : List (String × List (BitVec 8))) :
    StdFsTree (CryptoVerification.SignalSession.filesFold files a).tree := by
  unfold CryptoVerification.SignalSession.filesFold
  induction files generalizing a with
  | nil => exact ha
  | cons f fs ih =>
    rcases f with ⟨p, bs⟩
    dsimp only [List.foldl_cons]
    split
    · exact ih ha
    · rename_i hne
      exact ih ((ha.foldl_dir _).setEntry_file (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hne)) bs)

theorem StdFsTree.initFsState (i : ProcessInputs) :
    StdFsTree (Arm64.Process.initFsState i).tree := by
  rw [CryptoVerification.SignalSession.initFsState_tree]
  exact (StdFsTree.base.dirsFold i.dirs).filesFold i.files

theorem StdFsTree.writeFileTree_eq_setEntry {t : FsTree} (ht : StdFsTree t) {p : FsPath}
    (hnd : t.entries p ≠ some .dir) (bs : List (BitVec 8)) :
    writeFileTree t p bs = t.setEntry p (some (.file bs)) := by
  unfold writeFileTree FsTree.setEntry; dsimp only
  cases hlk : t.lookupName p with
  | none =>
    have hmode : ((0o666#16 &&& S_IALLUGO) &&& ~~~0o022#16) = 0o644#16 := by decide
    simp only [hmode, FsInode.ofFsEntry, FsTree.allocInode]
  | some ino =>
    obtain ⟨inode, hino, _, hkind⟩ := ht.2.2.2 p ino hlk
    rcases hkind with hdir | ⟨bs0, hfile⟩
    · exfalso; apply hnd; unfold FsTree.entries; rw [hlk]; simp [hino, hdir]
    · dsimp only; unfold FsTree.updateInode; rw [hino]; dsimp only
      have hcond1 : (inode.content == .dir && FsEntry.file bs == .dir) = false := by rw [hfile]; rfl
      have hcond2 : (inode.content.kind == (FsEntry.file bs).kind) = true := by rw [hfile]; rfl
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hcond2]

theorem StdFsTree.writeFileTree {t : FsTree} (ht : StdFsTree t) {p : FsPath} (hp : p ≠ [])
    (hnd : t.entries p ≠ some .dir) (bs : List (BitVec 8)) :
    StdFsTree (LibsignalBinary.Proofs.Cli.IoDefs.writeFileTree t p bs) ∧
    (LibsignalBinary.Proofs.Cli.IoDefs.writeFileTree t p bs).entries = updateFsEntries t.entries p (some (.file bs)) := by
  rw [ht.writeFileTree_eq_setEntry hnd bs]
  refine ⟨ht.setEntry_file hp bs, funext fun q => ?_⟩
  rw [FsTreeWf.entries_setEntry ht.1 p q (some (.file bs))]
  by_cases hqp : q = p
  · subst hqp; simp [updateFsEntries]
  · simp [hqp]

theorem StdFsTree.fsTreePathHasMode_dir {t : FsTree} (ht : StdFsTree t) {p : FsPath}
    (h : t.entries p = some .dir) :
    fsTreePathHasMode t p S_IRUSR = true ∧
    fsTreePathHasMode t p S_IWUSR = true ∧
    fsTreePathHasMode t p S_IXUSR = true := by
  obtain ⟨_, ino, hlk, hino⟩ := ht.entry_cases h
  unfold fsTreePathHasMode; rw [hlk]; simp only [Bind.bind, Option.bind_some, hino, Option.elim_some]
  exact ⟨by decide, by decide, by decide⟩

theorem StdFsTree.fsTreePathHasMode_file {t : FsTree} (ht : StdFsTree t) {p : FsPath} {bs : List (BitVec 8)}
    (h : t.entries p = some (.file bs)) :
    fsTreePathHasMode t p S_IRUSR = true ∧ fsTreePathHasMode t p S_IWUSR = true := by
  obtain ⟨_, ino, hlk, hino⟩ := ht.entry_cases h
  unfold fsTreePathHasMode; rw [hlk]; simp only [Bind.bind, Option.bind_some, hino, Option.elim_some]
  dsimp only [FsInode.ofFsEntry, FsInode.hasMode]
  exact ⟨by decide, by decide⟩

private theorem resolveDirFd_std {t : FsTree} (ht : StdFsTree t) :
    resolveDirFd (FsState.ofTree t) AT_FDCWD_W32 = .ok (rootInodeId, some []) := by
  unfold resolveDirFd FsState.ofTree FsState.tree FsState.cwd
  simp only [beq_self_eq_true, ↓reduceIte, ht.2.2.1, ht.pathOf_of_lookupName ht.2.1]
  rfl

private theorem walkStep_last {t : FsTree} (ht : StdFsTree t) {curPath : FsPath} {curIno : InodeId}
    {onSym : Option FsPath → InodeId → Bool → Option (List (BitVec 8)) → List String →
      FsResolve (Option FsPath × Option FsPath × Option InodeId)}
    (hcur : t.inodes curIno = some { mode := 0o755#16, content := .dir })
    {s : String} (hs : ValidComp s) (hnd : t.entries (curPath ++ [s]) ≠ some .dir) :
    AsmCore.resolveAtPath.walkStep (FsState.ofTree t) true false false false (some []) rootInodeId
      onSym (some curPath) curIno false [s] =
      .ok (some curPath, some (curPath ++ [s]), t.lookupName (curPath ++ [s])) := by
  rcases hs with ⟨_, hndot, hndd, _, hlen⟩
  unfold AsmCore.resolveAtPath.walkStep
  have hperm : checkOwnerPerm { mode := 0o755#16, content := .dir } S_IXUSR = .ok () := by decide
  have hnbne : (FsEntry.dir != FsEntry.dir) = false := rfl
  simp only [FsState.ofTree, FsState.tree, hcur, hnbne, Bool.false_eq_true, ↓reduceIte, hperm,
    show ¬ s.length > NAME_MAX by omega, beq_false_of_ne hndot, beq_false_of_ne hndd]
  cases hlk : t.lookupName (curPath ++ [s]) with
  | none => rfl
  | some nextIno =>
    obtain ⟨inode, hino, _, hkind⟩ := ht.2.2.2 (curPath ++ [s]) nextIno hlk
    rcases hkind with hdir | ⟨bs, hfile⟩
    · exfalso; apply hnd; unfold FsTree.entries; rw [hlk]; simp [hino, hdir]
    · dsimp only; rw [hino]; dsimp only; rw [hfile]; rfl

private theorem walkStep_dir {t : FsTree} {curPath : FsPath} {curIno : InodeId}
    {onSym : Option FsPath → InodeId → Bool → Option (List (BitVec 8)) → List String →
      FsResolve (Option FsPath × Option FsPath × Option InodeId)}
    (hcur : t.inodes curIno = some { mode := 0o755#16, content := .dir })
    {d : String} (hd : ValidComp d) {dIno : InodeId}
    (hdlk : t.lookupName (curPath ++ [d]) = some dIno)
    (hdino : t.inodes dIno = some { mode := 0o755#16, content := .dir })
    {rest : List String} (hrest : rest ≠ []) :
    AsmCore.resolveAtPath.walkStep (FsState.ofTree t) true false false false (some []) rootInodeId
      onSym (some curPath) curIno false (d :: rest) =
      AsmCore.resolveAtPath.walkStep (FsState.ofTree t) true false false false (some []) rootInodeId
        onSym (some (curPath ++ [d])) dIno false rest := by
  rcases hd with ⟨_, hndot, hndd, _, hlen⟩
  conv_lhs => unfold AsmCore.resolveAtPath.walkStep
  have hperm : checkOwnerPerm { mode := 0o755#16, content := .dir } S_IXUSR = .ok () := by decide
  have hnbne : (FsEntry.dir != FsEntry.dir) = false := rfl
  have hr_ne : rest.isEmpty = false := by cases rest <;> [exact absurd rfl hrest; rfl]
  simp only [FsState.ofTree, FsState.tree, hcur, hnbne, Bool.false_eq_true, ↓reduceIte, hperm,
    show ¬ d.length > NAME_MAX by omega, beq_false_of_ne hndot, beq_false_of_ne hndd, hdlk, hdino, hr_ne]

private theorem hasLeading_and_trailing_false_of_validRel {p : String} (h : ValidRelFilePath p) :
    p.isEmpty = false ∧ hasLeadingSlash p = false ∧ hasTrailingSlash p = false := by
  refine ⟨h.1, h.2.1, ?_⟩
  have ht := h.2.2.2.1
  unfold AtomSep.trailingDir at ht
  simp only [Bool.or_eq_false_iff] at ht
  exact ht.1.1.2

theorem StdFsTree.resolveAtPath_single {t : FsTree} (ht : StdFsTree t) {s : String}
    (hs : ValidComp s) (hnd : t.entries [s] ≠ some .dir) :
    resolveAtPath (FsState.ofTree t) AT_FDCWD_W32 s (followLast := true) =
      .ok (some [], some [s], t.lookupName [s]) := by
  obtain ⟨hne, hlead, htrail⟩ := hasLeading_and_trailing_false_of_validRel (validRelFilePath_single hs)
  have hroot : (FsState.ofTree t).tree.pathOf rootInodeId = some [] := ht.pathOf_of_lookupName ht.2.1
  unfold resolveAtPath
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlead, htrail, Bool.false_and, Bool.or_self,
    resolveDirFd_std ht, hroot,
    splitSlash_single hs.2.2.2.1, List.filter_cons, Bool.not_false, List.filter_nil]
  unfold AsmCore.resolveAtPath.walk
  exact walkStep_last ht ht.2.2.1 hs (by simpa using hnd)

theorem StdFsTree.resolveAtPath_pair {t : FsTree} (ht : StdFsTree t) {d nm : String}
    (hd : ValidComp d) (hnm : ValidComp nm) (hdir : t.entries [d] = some .dir)
    (hnd : t.entries [d, nm] ≠ some .dir) :
    resolveAtPath (FsState.ofTree t) AT_FDCWD_W32 (d ++ "/" ++ nm) (followLast := true) =
      .ok (some [d], some [d, nm], t.lookupName [d, nm]) := by
  obtain ⟨hne, hlead, htrail⟩ := hasLeading_and_trailing_false_of_validRel (validRelFilePath_pair hd hnm)
  obtain ⟨_, dIno, hdlk, hdino⟩ := ht.entry_cases hdir
  have hroot : (FsState.ofTree t).tree.pathOf rootInodeId = some [] := ht.pathOf_of_lookupName ht.2.1
  dsimp only [FsInode.ofFsEntry] at hdino
  unfold resolveAtPath
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlead, htrail, Bool.false_and, Bool.or_self,
    resolveDirFd_std ht, hroot,
    splitSlash_pair hd.2.2.2.1 hnm.2.2.2.1, List.filter_cons, isEmpty_false_of_ne hd.1,
    isEmpty_false_of_ne hnm.1, Bool.not_false, List.filter_nil]
  unfold AsmCore.resolveAtPath.walk; dsimp only [MAXSYMLINKS]
  rw [walkStep_dir ht.2.2.1 hd (by simpa using hdlk) hdino (by simp)]
  exact walkStep_last ht hdino hnm (by simpa using hnd)

theorem StdFsTree.resolveAtPath_triple {t : FsTree} (ht : StdFsTree t) {d1 d2 nm : String}
    (h1 : ValidComp d1) (h2 : ValidComp d2) (hnm : ValidComp nm)
    (hdir1 : t.entries [d1] = some .dir) (hdir2 : t.entries [d1, d2] = some .dir)
    (hnd : t.entries [d1, d2, nm] ≠ some .dir) :
    resolveAtPath (FsState.ofTree t) AT_FDCWD_W32 (d1 ++ "/" ++ d2 ++ "/" ++ nm) (followLast := true) =
      .ok (some [d1, d2], some [d1, d2, nm], t.lookupName [d1, d2, nm]) := by
  obtain ⟨hne, hlead, htrail⟩ := hasLeading_and_trailing_false_of_validRel (validRelFilePath_triple h1 h2 hnm)
  obtain ⟨_, d1Ino, hd1lk, hd1ino⟩ := ht.entry_cases hdir1
  obtain ⟨_, d2Ino, hd2lk, hd2ino⟩ := ht.entry_cases hdir2
  have hroot : (FsState.ofTree t).tree.pathOf rootInodeId = some [] := ht.pathOf_of_lookupName ht.2.1
  dsimp only [FsInode.ofFsEntry] at hd1ino hd2ino
  unfold resolveAtPath
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlead, htrail, Bool.false_and, Bool.or_self,
    resolveDirFd_std ht, hroot,
    splitSlash_triple h1.2.2.2.1 h2.2.2.2.1 hnm.2.2.2.1, List.filter_cons, isEmpty_false_of_ne h1.1,
    isEmpty_false_of_ne h2.1, isEmpty_false_of_ne hnm.1, Bool.not_false, List.filter_nil]
  unfold AsmCore.resolveAtPath.walk; dsimp only [MAXSYMLINKS]
  rw [walkStep_dir ht.2.2.1 h1 (by simpa using hd1lk) hd1ino (by simp),
      walkStep_dir hd1ino h2 (by simpa using hd2lk) hd2ino (by simp)]
  exact walkStep_last ht hd2ino hnm (by simpa using hnd)

theorem StdFsTree.validRead_of_resolve {t : FsTree} (ht : StdFsTree t) {pathStr : String} {norm : FsPath}
    {parent? : Option FsPath} (hnd : t.entries norm ≠ some .dir)
    (hres : resolveAtPath (FsState.ofTree t) AT_FDCWD_W32 pathStr (followLast := true) =
      .ok (parent?, some norm, t.lookupName norm)) :
    match t.entries norm with
    | none => fsResolveTargetIno? (resolveAtPath (FsState.ofTree t) AT_FDCWD_W32 pathStr (followLast := true)) = some none
    | some (.file _) =>
      fsResolveTargetIno? (resolveAtPath (FsState.ofTree t) AT_FDCWD_W32 pathStr (followLast := true)) = some (t.lookupName norm) ∧
      fsTreePathHasMode t norm S_IRUSR = true
    | some .dir | some (.opaqueFile _) | some (.symlink _) | some (.opaqueSymlink _) => False := by
  cases he : t.entries norm with
  | none =>
    rw [hres, (ht.entries_eq_none_iff norm).mp he]; rfl
  | some e =>
    rcases (ht.entry_cases he).1 with rfl | ⟨bs, rfl⟩
    · exact absurd he hnd
    · exact ⟨by rw [hres]; rfl, (ht.fsTreePathHasMode_file he).1⟩

theorem StdFsTree.commitEntryTail_of_resolve {t : FsTree} (ht : StdFsTree t) {effStr : String} {norm : FsPath}
    (hne : norm ≠ []) (hnd : t.entries norm ≠ some .dir) (hpdir : t.entries (parentDir norm) = some .dir)
    (hres : resolveAtPath (FsState.ofTree t) AT_FDCWD_W32 effStr (followLast := true) =
      .ok (some (parentDir norm), some norm, t.lookupName norm)) :
    (∀ e, t.entries norm = some e → e.kind = .regFile) ∧
    fsResolveParentTarget? (resolveAtPath (FsState.ofTree t) AT_FDCWD_W32 effStr (followLast := true)) =
      some (some (parentDir norm), some norm, t.lookupName norm) ∧
    (if (t.lookupName norm).isSome then fsTreePathHasMode t norm S_IWUSR
     else fsTreePathHasMode t (parentDir norm) S_IWUSR) = true ∧
    (∀ i, t.lookupName norm = some i →
      (t.inodes i).isSome = true ∧
      (∀ p, t.pathOf i = some p → p.isEmpty = false ∧ t.lookupName p = some i)) := by
  refine ⟨fun e he => ?_, by rw [hres]; rfl, ?_, fun i hi => ?_⟩
  · rcases (ht.entry_cases he).1 with rfl | ⟨bs, rfl⟩
    · exact absurd he hnd
    · rfl
  · cases hlk : t.lookupName norm with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; exact (ht.fsTreePathHasMode_dir hpdir).2.1
    | some i =>
      obtain ⟨inode, hino, _, hkind⟩ := ht.2.2.2 norm i hlk
      have he : t.entries norm = some inode.content := by unfold FsTree.entries; rw [hlk]; simp [hino]
      rcases hkind with hdir | ⟨bs, hfile⟩
      · exact absurd (hdir ▸ he) hnd
      · simp only [Option.isSome_some, ↓reduceIte]; exact (ht.fsTreePathHasMode_file (hfile ▸ he)).2
  · obtain ⟨inode, hino, _, _⟩ := ht.2.2.2 norm i hi
    refine ⟨by simp [hino], fun p hp => ?_⟩
    have hp_eq : p = norm := Option.some.inj (hp.symm.trans (ht.pathOf_of_lookupName hi))
    subst hp_eq
    exact ⟨by cases p <;> [exact absurd rfl hne; rfl], hi⟩

theorem validComp_toString_u32 (id : BitVec 32) : ValidComp (toString id.toNat) := by
  have hl : (toString id.toNat).toList = Nat.toDigits 10 id.toNat := by rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hne_l : (toString id.toNat).toList ≠ [] := hl ▸ Nat.toDigits_ne_nil
  have hdig : ∀ c ∈ (toString id.toNat).toList, c.isDigit = true := fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  have hlen : (toString id.toNat).length ≤ 10 := by rw [← cStringOfBytes_parseDecimalBytes id.toNat, cStringOfBytes_length]; exact decimalBytes_u32_length_le_ten id.isLt
  refine ⟨fun h => hne_l (by simp [h]), fun h => ?_, fun h => ?_, fun h => ?_, by show _ ≤ 255; omega⟩
  · have := hdig '.' (by rw [h]; decide); revert this; decide
  · have := hdig '.' (by rw [h]; decide); revert this; decide
  · have := hdig '/' h; revert this; decide

theorem validComp_baseKeys_u32 (id : BitVec 32) : ValidComp (toString id.toNat ++ ".base-keys") := by
  rcases validComp_toString_u32 id with ⟨_, _, _, hns, _⟩
  have hlen : (toString id.toNat).length ≤ 10 := by rw [← cStringOfBytes_parseDecimalBytes id.toNat, cStringOfBytes_length]; exact decimalBytes_u32_length_le_ten id.isLt
  have hb : (".base-keys" : String).length = 10 := rfl
  refine ⟨fun h => by have := congrArg String.length h; rw [String.length_append] at this; change _ = 0 at this; omega,
    fun h => by have := congrArg String.length h; rw [String.length_append] at this; change _ = 1 at this; omega,
    fun h => by have := congrArg String.length h; rw [String.length_append] at this; change _ = 2 at this; omega,
    by rw [String.toList_append, List.mem_append]; rintro (h1 | h2) <;> [exact hns h1; (revert h2; decide)],
    by rw [String.length_append]; show _ ≤ 255; omega⟩

/-! ## 2. Two-Tier Canonical VFS (`FlatTwoTierFiles`, `revLookup`) & `pqInputs` Structure -/

@[expose] def pqRootFileNames : List String := ["address", "identity-key-pair", "registration-id", "coins"]
@[expose] def pqTopDirNames : List String := ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public", "bundle"]
@[expose] def pqFileSecNames : List String := ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

@[expose] def FlatTwoTierFiles (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files, (∃ r ∈ pqRootFileNames, normalizePath f.1 = [r]) ∨ (∃ sec ∈ pqFileSecNames, ∃ sub, normalizePath f.1 = [sec, sub])

@[expose] def revLookup : List (String × List (BitVec 8)) → FsPath → Option (List (BitVec 8))
  | [], _ => none
  | (p, bs) :: rest, q => match revLookup rest q with | some v => some v | none => if normalizePath p = q then some bs else none

theorem revLookup_append (l1 l2 : List (String × List (BitVec 8))) (q : FsPath) : revLookup (l1 ++ l2) q = (revLookup l2 q).or (revLookup l1 q) := by
  induction l1 with
  | nil => simp only [List.nil_append, revLookup]; cases revLookup l2 q <;> rfl
  | cons kv rest ih => rcases kv with ⟨p, bs⟩; simp only [List.cons_append, revLookup, ih]; cases revLookup l2 q <;> cases revLookup rest q <;> rfl

theorem flatTwoTierFiles_append {l1 l2 : List (String × List (BitVec 8))} (h1 : FlatTwoTierFiles l1) (h2 : FlatTwoTierFiles l2) : FlatTwoTierFiles (l1 ++ l2) :=
  fun f hf => (List.mem_append.mp hf).elim (h1 f) (h2 f)

private theorem root_not_in_topDirs {r : String} (hr : r ∈ pqRootFileNames) : r ∉ pqTopDirNames := by
  simp only [pqRootFileNames, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem sec_in_topDirs {sec : String} (hs : sec ∈ pqFileSecNames) : sec ∈ pqTopDirNames ∧ sec ≠ "public" := by
  simp only [pqFileSecNames, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

@[expose] def IsFileQueryPath (q : FsPath) : Prop := q ≠ [] ∧ (∀ d ∈ pqTopDirNames, q ≠ [d]) ∧ (∀ sub, q ≠ ["public", sub])
@[expose] def isFileQueryPathB (q : FsPath) : Bool := !q.isEmpty && !pqTopDirNames.any (fun d => q == [d]) && !(q.length == 2 && q.head? == some "public")

theorem isFileQueryPathB_iff (q : FsPath) : isFileQueryPathB q = true ↔ IsFileQueryPath q := by
  unfold isFileQueryPathB IsFileQueryPath; constructor
  · intro h; simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    refine ⟨by cases q <;> simp_all, fun d hd => h.1.2 d hd, fun sub hq => by rw [hq] at h; simp at h⟩
  · rintro ⟨hne, htop, hpub⟩
    have hemp : (!q.isEmpty) = true := by cases q <;> [exact absurd rfl hne; rfl]
    have hany : (!pqTopDirNames.any (fun d => q == [d])) = true := by rw [Bool.not_eq_true', List.any_eq_false]; intro d hd; simp [htop d hd]
    have hp : (!(q.length == 2 && q.head? == some "public")) = true := by rcases q with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩ <;> simp; exact fun hs => hpub s2 (hs ▸ rfl)
    simp [hemp, hany, hp]

theorem flat_mem_isFileQueryPath {files : List (String × List (BitVec 8))} (hflat : FlatTwoTierFiles files) {f : String × List (BitVec 8)} (hf : f ∈ files) :
    IsFileQueryPath (normalizePath f.1) := by
  rcases hflat f hf with ⟨r, hr, hnorm⟩ | ⟨sec, hsec, sub, hnorm⟩
  · rw [hnorm]; exact ⟨by simp, fun d hd he => root_not_in_topDirs hr ((List.singleton_inj.mp he) ▸ hd), fun _ he => by simp at he⟩
  · rw [hnorm]; exact ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with hs _; exact (sec_in_topDirs hsec).2 hs⟩

private theorem foldl_setEntry_dir {fs : FsState} (hwf : FsTreeWf fs.tree) (l : List FsPath) (q : FsPath) :
    (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries q = if q ∈ l then some .dir else fs.entries q := by
  induction l generalizing fs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih (fs := fs.setEntry x (some .dir)) (FsTreeWf.setEntry hwf x (some .dir)),
      FsTreeWf.state_entries_setEntry hwf]
    simp only [List.mem_cons]; by_cases hqx : q = x <;> simp [hqx]

theorem filesFold_entries_of_flat {files : List (String × List (BitVec 8))} (hflat : FlatTwoTierFiles files)
    (a : FsState) (hwf : FsTreeWf a.tree) :
    (∀ d ∈ pqTopDirNames, a.entries [d] = some .dir → (filesFold files a).entries [d] = some .dir) ∧
    (∀ q, IsFileQueryPath q → (filesFold files a).entries q = match revLookup files q with | some bs => some (.file bs) | none => a.entries q) ∧
    (∀ q, (∀ d ∈ pqTopDirNames, q = [d] → False) → a.entries q ≠ some .dir → (filesFold files a).entries q ≠ some .dir) ∧
    (∀ q, ¬ IsFileQueryPath q → fileOfEntry (a.entries q) = none → fileOfEntry ((filesFold files a).entries q) = none) := by
  induction files generalizing a with
  | nil => exact ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩
  | cons f rest ih =>
    rcases f with ⟨p, bs⟩; have hf0 := hflat (p, bs) (List.mem_cons_self ..); have hfp_q := flat_mem_isFileQueryPath hflat (List.mem_cons_self ..)
    let anc := ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl (fun acc pref => acc.setEntry pref (some .dir)) a
    have hwf_anc : FsTreeWf anc.tree := FsTreeWf.foldl_dir hwf _
    let step := anc.setFile p (some (.file bs))
    have hwf_step : FsTreeWf step.tree := FsTreeWf.setEntry hwf_anc (normalizePath p) (some (.file bs))
    obtain ⟨ih_dir, ih_q, ih_ndir, ih_nf⟩ := ih (fun x hx => hflat x (List.mem_cons_of_mem _ hx)) step hwf_step
    have hstep_entries : ∀ u : FsPath, step.entries u = if u = normalizePath p then some (.file bs) else if u ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast then some .dir else a.entries u := fun u => by
      dsimp only [step, FsState.setFile]
      rw [FsTreeWf.state_entries_setEntry hwf_anc (normalizePath p) u (some (.file bs)), foldl_setEntry_dir hwf]
    have hanc_top : ∀ u ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast, ∃ d ∈ pqTopDirNames, u = [d] := fun u hu => by
      rcases hf0 with ⟨r, _, hnorm⟩ | ⟨sec, hsec, sub, hnorm⟩
      · rw [hnorm] at hu; simp [FsPath.nonEmptyPrefixes] at hu
      · rw [hnorm] at hu; simp [FsPath.nonEmptyPrefixes] at hu; exact ⟨sec, (sec_in_topDirs hsec).1, hu⟩
    have hff : filesFold ((p, bs) :: rest) a = filesFold rest step := by
      have hne : (normalizePath p).isEmpty = false := by
        cases hn : normalizePath p with
        | nil => exact absurd hn hfp_q.1
        | cons _ _ => rfl
      unfold filesFold; dsimp only [List.foldl_cons]; rw [hne]; rfl
    rw [hff]
    refine ⟨fun d hd_top hd_dir => ih_dir d hd_top ?_, fun q hq => ?_, fun q hq_nt hnd => ih_ndir q hq_nt ?_, fun q hnq hnf => ih_nf q hnq ?_⟩
    · rw [hstep_entries [d]]; simp only [show [d] ≠ normalizePath p from fun he => hfp_q.2.1 d hd_top he.symm, ↓reduceIte]; split <;> [rfl; exact hd_dir]
    · rw [ih_q q hq]; dsimp only [revLookup]; cases revLookup rest q with
      | some _ => rfl
      | none =>
        rw [hstep_entries q]; by_cases hqp : normalizePath p = q
        · subst hqp; simp
        · have hna : q ∉ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast := fun ha => let ⟨d, hd, hqd⟩ := hanc_top q ha; hq.2.1 d hd hqd
          simp [hqp, Ne.symm hqp, hna]
    · rw [hstep_entries q]; by_cases hqp : q = normalizePath p
      · simp [hqp]
      · have hna : q ∉ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast := fun ha => let ⟨d, hd, hqd⟩ := hanc_top q ha; hq_nt d hd hqd
        simp [hqp, hna, hnd]
    · rw [hstep_entries q]; simp only [show q ≠ normalizePath p from fun he => hnq (he ▸ hfp_q), ↓reduceIte]; split <;> [rfl; exact hnf]

private theorem partyDir_pref_not_fq {d0 : String} (hd0 : d0 ∈ partyDirs ∨ d0 = bundleDir) {q : FsPath} (hq : IsFileQueryPath q) :
    q ∉ FsPath.nonEmptyPrefixes (normalizePath d0) := by
  intro hm
  have hcheck : ∀ d ∈ partyDirs ++ [bundleDir], ∀ p ∈ FsPath.nonEmptyPrefixes (normalizePath d),
      (∃ t ∈ pqTopDirNames, p = [t]) ∨ (p.length = 2 ∧ p.head? = some "public") := by decide
  rcases hcheck d0 (hd0.elim (List.mem_append_left _) (fun hr => hr ▸ List.mem_append_right _ (by simp))) q hm with ⟨t, ht, hqt⟩ | ⟨hl, hh⟩
  · exact hq.2.1 t ht hqt
  · rcases q with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩ <;> simp at hl hh; exact hq.2.2 s2 (hh ▸ rfl)

theorem dirsFold_partyDirs_entries (extraDirs : List String) (hextra : ∀ d ∈ extraDirs, d = bundleDir) :
    (∀ d ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public"],
      (dirsFold (partyDirs ++ extraDirs) {}).entries [d] = some .dir) ∧
    (bundleDir ∈ extraDirs → (dirsFold (partyDirs ++ extraDirs) {}).entries [bundleDir] = some .dir) ∧
    (∀ q, IsFileQueryPath q → (dirsFold (partyDirs ++ extraDirs) {}).entries q = none) := by
  have hstep : ∀ (ds : List String) (fs : FsState), FsTreeWf fs.tree → (∀ d ∈ ds, d ∈ partyDirs ∨ d = bundleDir) →
      (∀ d, fs.entries [d] = some .dir → (dirsFold ds fs).entries [d] = some .dir) ∧
      (∀ d ∈ ds, d ∈ pqTopDirNames → (dirsFold ds fs).entries [d] = some .dir) ∧
      (∀ q, IsFileQueryPath q → fs.entries q = none → (dirsFold ds fs).entries q = none) := by
    intro ds; induction ds with
    | nil => exact fun _ _ _ => ⟨fun _ h => h, fun _ h _ => False.elim (List.not_mem_nil h), fun _ _ h => h⟩
    | cons d0 rest ih =>
      intro fs hwf hds; let fs1 := (FsPath.nonEmptyPrefixes (normalizePath d0)).foldl (fun acc pref => acc.setEntry pref (some .dir)) fs
      obtain ⟨ih1, ih2, ih3⟩ := ih fs1 (FsTreeWf.foldl_dir hwf _) (fun x hx => hds x (List.mem_cons_of_mem _ hx))
      have hdf : dirsFold (d0 :: rest) fs = dirsFold rest fs1 := rfl; rw [hdf]
      refine ⟨fun d hd_fs => ih1 d (by dsimp only [fs1]; rw [foldl_setEntry_dir hwf]; split <;> [rfl; exact hd_fs]), fun d hd_m hd_t => ?_,
        fun q hq hn => ih3 q hq (by dsimp only [fs1]; rw [foldl_setEntry_dir hwf]; simp [partyDir_pref_not_fq (hds d0 (List.mem_cons_self ..)) hq, hn])⟩
      rcases List.mem_cons.mp hd_m with rfl | hd_r
      · apply ih1 d; dsimp only [fs1]; rw [foldl_setEntry_dir hwf]
        have hms : ∀ t ∈ pqTopDirNames, [t] ∈ FsPath.nonEmptyPrefixes (normalizePath t) := by decide
        simp [hms d hd_t]
      · exact ih2 d hd_r hd_t
  obtain ⟨_, h2, h3⟩ := hstep (partyDirs ++ extraDirs) {} FsTreeWf.base (fun d hd => (List.mem_append.mp hd).elim Or.inl (fun h2 => Or.inr (hextra d h2)))
  refine ⟨fun d hd => ?_, fun hb => h2 bundleDir (List.mem_append_right _ hb) (by decide),
    fun q hq => h3 q hq (by
      have hlk : ({} : FsState).tree.lookupName q = none := by
        unfold FsTree.lookupName; change (([([], rootInodeId)].find? fun kv => kv.1 == q).map Prod.snd) = none
        simp [hq.1]
      change ({} : FsState).tree.entries q = none
      unfold FsTree.entries; rw [hlk]; rfl)⟩
  have hm : ∀ x ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public"],
      x ∈ partyDirs ∧ x ∈ pqTopDirNames := by decide
  exact h2 d (List.mem_append_left _ (hm d hd).1) (hm d hd).2

theorem fileOfEntry_filesFold_flat {files : List (String × List (BitVec 8))} (hflat : FlatTwoTierFiles files) (dirs : List String) (q : FsPath) :
    fileOfEntry ((filesFold files (dirsFold dirs {})).entries q) = if isFileQueryPathB q then revLookup files q else none := by
  obtain ⟨_, hfq, _, hnfq⟩ := filesFold_entries_of_flat hflat (dirsFold dirs {}) (FsTreeWf.dirsFold FsTreeWf.base dirs)
  have hno := NoFiles.dirsFold_none dirs q
  by_cases hq : isFileQueryPathB q = true
  · simp only [hq, ↓reduceIte, hfq q ((isFileQueryPathB_iff q).mp hq)]; cases revLookup files q <;> [exact hno; rfl]
  · simp only [Bool.not_eq_true] at hq; simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact hnfq q (fun h => absurd ((isFileQueryPathB_iff q).mpr h) (by simp [hq])) hno

theorem filesOf_eq_of_flat {files : List (String × List (BitVec 8))} (hflat : FlatTwoTierFiles files) (p : String) :
    filesOf files p = if normalizePath p ∈ stdioPaths.map normalizePath then none else if isFileQueryPathB (normalizePath p) then revLookup files (normalizePath p) else none := by
  unfold filesOf fsView
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hstd]
  · simp only [hstd, ↓reduceIte]; show fileOfEntry ((initFsState { files := files }).files p) = _
    simp only [FsState.files, FsState.getEntry, FsTree.getEntry]
    cases hemp : (normalizePath p).isEmpty with
    | true => rw [List.isEmpty_iff.mp hemp]; rfl
    | false => rw [show (initFsState { files := files }).kernel.tree.entries (normalizePath p) = (initFsState { files := files }).entries (normalizePath p) from rfl, initFsState_entries { files := files } (normalizePath p) hstd]; exact fileOfEntry_filesFold_flat hflat [] (normalizePath p)

/-! ## 3. `CommitStoresValid` & `fsView` of `commitStoresEntries` ↔ `filesOf` Updates -/

@[expose] def storeCommitDirNames : List String := ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]
@[expose] def ValidStoreKey (k : List (BitVec 8)) : Prop := 1 ≤ k.length ∧ k.length ≤ 250 ∧ 0#8 ∉ k ∧ ValidComp (cStringOfBytes k)
@[expose] def dirChangesToFiles (dirBytes : List (BitVec 8)) (ch : DirChanges) : List (String × List (BitVec 8)) := ch.map fun (k, v) => (cStringOfBytes (dirEffectivePath dirBytes k), v)
@[expose] def storesChangesToFiles (st : StoresState) : List (String × List (BitVec 8)) :=
  dirChangesToFiles [] st.identityOwn ++ dirChangesToFiles identitiesDirBytes st.identityPeers ++
  dirChangesToFiles signedPreKeysDirBytes st.signed ++ dirChangesToFiles oneTimeKyberDirBytes st.kyberOneTime ++
  dirChangesToFiles lastResortKyberDirBytes st.kyberLastResort ++ dirChangesToFiles oneTimePreKeysDirBytes st.oneTime ++
  dirChangesToFiles sessionsDirBytes st.sessions ++ dirChangesToFiles pubDirBytes st.pubDir

theorem validComp_storeDirs :
    ValidComp "identities" ∧ ValidComp "sessions" ∧ ValidComp "signed-pre-keys" ∧ ValidComp "one-time-pre-keys" ∧
    ValidComp "one-time-kyber-pre-keys" ∧ ValidComp "last-resort-kyber-pre-keys" ∧ ValidComp "bundle" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem commitDirValid_and_entries {dirBytes : List (BitVec 8)} {dirStr : String}
    (hdir_ne : dirBytes.isEmpty = false) (hdir_len : dirBytes.length ≤ 32) (hdir_nul : 0#8 ∉ dirBytes)
    (hdir_str : cStringOfBytes dirBytes = dirStr) (hdir_comp : ValidComp dirStr) (hdir_mem : dirStr ∈ storeCommitDirNames) :
    ∀ (ch : DirChanges) (tree : FsTree),
      StdFsTree tree →
      (∀ kv ∈ ch, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) →
      (∀ d ∈ storeCommitDirNames, tree.entries [d] = some .dir) → (∀ q, IsFileQueryPath q → tree.entries q ≠ some .dir) →
      CommitDirValid dirBytes tree ch ∧
      StdFsTree (commitDirTree dirBytes tree ch) ∧
      (commitDirTree dirBytes tree ch).entries = commitDirChanges dirBytes tree.entries ch ∧
      FlatTwoTierFiles (dirChangesToFiles dirBytes ch) ∧
      (∀ d ∈ storeCommitDirNames, (commitDirTree dirBytes tree ch).entries [d] = some .dir) ∧
      (∀ q, IsFileQueryPath q → (commitDirTree dirBytes tree ch).entries q ≠ some .dir) ∧
      (∀ q, fileOfEntry ((commitDirTree dirBytes tree ch).entries q) =
        if isFileQueryPathB q then (revLookup (dirChangesToFiles dirBytes ch) q).or (fileOfEntry (tree.entries q)) else fileOfEntry (tree.entries q)) := by
  have hdir_sec : dirStr ∈ pqFileSecNames := (by decide : ∀ x ∈ storeCommitDirNames, x ∈ pqFileSecNames) dirStr hdir_mem
  intro ch; induction ch with
  | nil =>
    intro tree ht _ hdirs hndir; refine ⟨trivial, ht, rfl, fun _ h => False.elim (List.not_mem_nil h), hdirs, hndir, fun q => ?_⟩
    simp only [commitDirTree, dirChangesToFiles, List.map_nil, revLookup]; split <;> cases fileOfEntry (tree.entries q) <;> rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; intro tree ht hch hdirs hndir
    obtain ⟨⟨hk1, hk250, hk_nul, hk_comp⟩, hv_max⟩ := hch (k, v) (List.mem_cons_self ..); dsimp only at hk1 hk250 hk_nul hk_comp hv_max
    have heff_eq : dirEffectivePath dirBytes k = pathBytes dirBytes k := by simp [dirEffectivePath, hdir_ne]
    have heff_str : cStringOfBytes (dirEffectivePath dirBytes k) = dirStr ++ "/" ++ cStringOfBytes k := by rw [heff_eq, cStringOfBytes_pathBytes, hdir_str]
    have hnorm : normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)) = [dirStr, cStringOfBytes k] := by rw [heff_str]; exact normalizePath_pair hdir_comp hk_comp
    have hfq_p : IsFileQueryPath [dirStr, cStringOfBytes k] := ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with hs _; exact (sec_in_topDirs hdir_sec).2 hs⟩
    have hnd_p : tree.entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) ≠ some .dir := by rw [hnorm]; exact hndir _ hfq_p
    have hne_p : normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)) ≠ [] := by rw [hnorm]; simp
    let tree1 := writeFileTree tree (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) v
    obtain ⟨ht1, he1⟩ := ht.writeFileTree hne_p hnd_p v
    have hvalid_entry : CommitEntryValid tree dirBytes k v := by
      unfold CommitEntryValid; dsimp only
      have hres := ht.resolveAtPath_pair hdir_comp hk_comp (hdirs dirStr hdir_mem) (hndir _ hfq_p)
      have htail := ht.commitEntryTail_of_resolve (effStr := cStringOfBytes (dirEffectivePath dirBytes k))
        hne_p hnd_p (by rw [hnorm]; exact hdirs dirStr hdir_mem)
        (by rw [hnorm, heff_str]; exact hres)
      refine ⟨hk1, by omega, by omega, by rw [heff_eq]; unfold pathBytes; simp; omega, ?_, hv_max,
        by rw [heff_str]; exact validRelFilePath_pair hdir_comp hk_comp, htail.1, htail.2.1, htail.2.2.1, htail.2.2.2⟩
      rw [heff_eq]; unfold pathBytes; simp only [List.mem_append, List.mem_singleton]
      rintro ((h1 | h2) | h3) <;> [exact hdir_nul h1; (revert h2; decide); exact hk_nul h3]
    have hdirs1 : ∀ d ∈ storeCommitDirNames, tree1.entries [d] = some .dir := fun d hd => by
      dsimp only [tree1]; rw [he1, hnorm, AtomSep.updateFsEntries_ne _ _ (by simp)]; exact hdirs d hd
    have hndir1 : ∀ q, IsFileQueryPath q → tree1.entries q ≠ some .dir := fun q hq => by
      dsimp only [tree1]; rw [he1]; by_cases hqp : q = normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))
      · subst hqp; simp
      · rw [AtomSep.updateFsEntries_ne _ _ hqp]; exact hndir q hq
    obtain ⟨ih_val, ih_std, ih_ent, ih_flat, ih_dirs, ih_ndir, ih_foe⟩ := ih tree1 ht1 (fun x hx => hch x (List.mem_cons_of_mem _ hx)) hdirs1 hndir1
    refine ⟨⟨hvalid_entry, ih_val⟩, ih_std, by simp only [commitDirTree, commitDirChanges]; rw [ih_ent, he1],
      fun f hf => by simp only [dirChangesToFiles, List.map_cons, List.mem_cons] at hf; exact hf.elim (fun hr => hr ▸ Or.inr ⟨dirStr, hdir_sec, cStringOfBytes k, hnorm⟩) (ih_flat f),
      ih_dirs, ih_ndir, fun q => ?_⟩
    simp only [commitDirTree]; rw [ih_foe q]
    have hrev_cons : revLookup (dirChangesToFiles dirBytes ((k, v) :: rest)) q =
        match revLookup (dirChangesToFiles dirBytes rest) q with | some w => some w | none => if normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)) = q then some v else none := rfl
    rw [hrev_cons]
    by_cases hq : isFileQueryPathB q = true
    · simp only [hq, ↓reduceIte]; cases revLookup (dirChangesToFiles dirBytes rest) q with
      | some _ => rfl
      | none =>
        dsimp only [Option.or, tree1]; rw [he1]; by_cases hqp : normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)) = q
        · subst hqp; simp [fileOfEntry]
        · simp [hqp, AtomSep.updateFsEntries_ne _ _ (Ne.symm hqp)]
    · simp only [Bool.not_eq_true] at hq; simp only [hq, Bool.false_eq_true, ↓reduceIte, tree1]; rw [he1]
      rw [AtomSep.updateFsEntries_ne _ _ (fun he => absurd ((isFileQueryPathB_iff _).mpr hfq_p) (by rw [← hnorm, ← he]; simp [hq]))]

@[expose] def StoresCommitBounded (st : StoresState) : Prop :=
  st.identityOwn = [] ∧ st.signed = [] ∧ st.pubDir = [] ∧ totalStoresEntries st ≤ 6 ∧
  (∀ kv ∈ st.identityPeers, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) ∧
  (∀ kv ∈ st.kyberOneTime, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) ∧
  (∀ kv ∈ st.kyberLastResort, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) ∧
  (∀ kv ∈ st.oneTime, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) ∧
  (∀ kv ∈ st.sessions, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)

theorem commitStoresValid_and_fsView {i : ProcessInputs} {extraDirs : List String} {st : StoresState}
    (hdirs_eq : i.dirs = partyDirs ++ extraDirs) (hextra : ∀ d ∈ extraDirs, d = bundleDir) (hflat : FlatTwoTierFiles i.files) (hbnd : StoresCommitBounded st) :
    CommitStoresValid (initFsState i).tree st ∧
    (commitStoresTree (initFsState i).tree st).entries = commitStoresEntries (initFsState i).entries st ∧
    FlatTwoTierFiles (storesChangesToFiles st) ∧
    fsView ((initFsState i).setTree (commitStoresTree (initFsState i).tree st)) = filesOf (i.files ++ storesChangesToFiles st) := by
  rcases hbnd with ⟨ho0, hs0, hp0, htot, hpeers, hkot, hklr, hot, hsess⟩
  have hstd0 : StdFsTree (initFsState i).tree := StdFsTree.initFsState i
  have he_init : (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := by
    funext q
    change (initFsState i).tree.entries q = (filesFold i.files (dirsFold i.dirs {})).tree.entries q
    rw [CryptoVerification.SignalSession.initFsState_tree]
  obtain ⟨hd_base, _, hnfq_base⟩ := dirsFold_partyDirs_entries extraDirs hextra
  obtain ⟨hf_dirs, _, hf_ndir, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {}) (FsTreeWf.dirsFold FsTreeWf.base i.dirs)
  have hdirs0 : ∀ d ∈ storeCommitDirNames, (initFsState i).tree.entries [d] = some .dir := fun d hd => by
    change (initFsState i).entries [d] = some .dir; rw [he_init]
    have hm : ∀ x ∈ storeCommitDirNames, x ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public"] ∧ x ∈ pqTopDirNames := by decide
    exact hf_dirs d (hm d hd).2 (hdirs_eq ▸ hd_base d (hm d hd).1)
  have hndir0 : ∀ q, IsFileQueryPath q → (initFsState i).tree.entries q ≠ some .dir := fun q hq => by
    change (initFsState i).entries q ≠ some .dir; rw [he_init]
    refine hf_ndir q (fun d hd he => hq.2.1 d hd he) ?_; rw [hdirs_eq, hnfq_base q hq]; simp
  obtain ⟨vc_id, vc_se, _, vc_opk, vc_kot, vc_klr, _⟩ := validComp_storeDirs; have hs_strs := cStringOfBytes_static
  obtain ⟨cv1, std1, ent1, fl1, dr1, nd1, fe1⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.1 vc_id (by decide) st.identityPeers (initFsState i).tree hstd0 hpeers hdirs0 hndir0
  obtain ⟨cv3, std3, ent3, fl3, dr3, nd3, fe3⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.2.2.2.2.1 vc_kot (by decide) st.kyberOneTime _ std1 hkot dr1 nd1
  obtain ⟨cv4, std4, ent4, fl4, dr4, nd4, fe4⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.2.2.2.2.2.1 vc_klr (by decide) st.kyberLastResort _ std3 hklr dr3 nd3
  obtain ⟨cv5, std5, ent5, fl5, dr5, nd5, fe5⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.2.2.2.1 vc_opk (by decide) st.oneTime _ std4 hot dr4 nd4
  obtain ⟨cv6, _, ent6, fl6, _, _, fe6⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.2.1 vc_se (by decide) st.sessions _ std5 hsess dr5 nd5
  have hnil_d : ∀ b, dirChangesToFiles b [] = [] := fun _ => rfl
  have hflat_st : FlatTwoTierFiles (storesChangesToFiles st) := by
    unfold storesChangesToFiles; rw [ho0, hs0, hp0]; simp only [hnil_d, List.nil_append, List.append_nil]
    exact flatTwoTierFiles_append (flatTwoTierFiles_append (flatTwoTierFiles_append (flatTwoTierFiles_append fl1 fl3) fl4) fl5) fl6
  have hent_all : (commitStoresTree (initFsState i).tree st).entries = commitStoresEntries (initFsState i).entries st := by
    unfold commitStoresTree commitStoresEntries; rw [ho0, hs0, hp0]; simp only [commitDirTree, commitDirChanges]
    rw [ent6, ent5, ent4, ent3, ent1]; rfl
  refine ⟨by unfold CommitStoresValid; rw [ho0, hs0, hp0]; simp only [commitDirTree, CommitDirValid]; exact ⟨htot, trivial, cv1, trivial, cv3, cv4, cv5, cv6, trivial⟩, hent_all, hflat_st, ?_⟩
  funext p; rw [filesOf_eq_of_flat (flatTwoTierFiles_append hflat hflat_st) p]; unfold fsView
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hstd]
  · simp only [hstd, ↓reduceIte]
    show fileOfEntry (if (normalizePath p).isEmpty then some .dir else (commitStoresTree (initFsState i).tree st).entries (normalizePath p)) = _
    cases hemp : (normalizePath p).isEmpty with
    | true => rw [List.isEmpty_iff.mp hemp]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; unfold commitStoresTree storesChangesToFiles; rw [ho0, hs0, hp0]
      simp only [commitDirTree, hnil_d, List.nil_append, List.append_nil]
      rw [fe6, fe5, fe4, fe3, fe1,
          show (initFsState i).tree.entries (normalizePath p) = (initFsState i).entries (normalizePath p) from rfl,
          he_init, fileOfEntry_filesFold_flat hflat i.dirs (normalizePath p)]
      by_cases hfq : isFileQueryPathB (normalizePath p) = true
      · simp only [hfq, ↓reduceIte, revLookup_append, Option.or_assoc]
      · simp only [Bool.not_eq_true] at hfq; simp [hfq]

end LibsignalBinary.Proofs.Cli.MainBridge1
