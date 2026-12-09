/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.FastElf
public import LibsignalBinary.Specifications.SignalSession.CliElfRun
public import BugInjection.Proofs.Spec.CliExec.FastElfSymtab
import ProofLib.Pure.Bytes

/-!
# Single-Pass `.symtab` Check for `kyber1024KeyGenSym` (`KeygenSymCheck`)

Proves `lookupUnique_kyber1024KeyGen_of_fastCheck` (`0-sorry`), showing that
`Arm64.Obj.lookupUnique kyber1024KeyGenSym elf.symbols = some va` whenever
`ElfImage.parse elfBytes = .ok elf` and
`fastCheckKyberKeyGenSym elfBytes va = true`.

Reuses the public `SymTrie` / `collectFuncSymsTrie` / `walkSortedStrtab`
definitions from `FastElfSymtab` so `.strtab` is walked once monotonically
without materializing `elf.symbols` in kernel WHNF.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1b.KeygenSymCheck

open Arm64.Process (ElfImage findSymtabShdr listGetByte listReadU16LE
  listReadU32LE listReadU64LE parseSymtab parseSymtabEntries readStrtabCString)
open AtomSep.Process (d64B_eq drop4B drop4B_eq_drop drop8B drop8B_eq_drop
  drop24B_eq_drop fastDropBytes fastDropBytes_eq_drop fastFindSymtabShdr
  fastLenAndDropBytes fastLenAndDropBytes_eq fastTake fastTake_eq_take
  headU16NonZeroB headU32B withList withList_eq withNat withNat_eq)
open AtomSep.Pure (listReadU16LE_take listReadU64LE_take)
open CryptoVerification.SignalSession (kyber1024KeyGenSym)
open Symbolic.BugInjection.Proofs.CliExec.FastElfSymtab (SymTrie asciiNulBytes
  collectFuncSymsTrie fastStartsWith headU64NatB parse_symbols_eq_of_parse
  updateCountsForBucket walkSortedStrtab)

/-- Single-pass kernel checker verifying that `elfBytes`'s `.symtab`/`.strtab`
uniquely binds `kyber1024KeyGenSym` to `va`. -/
def fastCheckKyberKeyGenSym (elfBytes : List (BitVec 8))
    (va : BitVec 64) : Bool :=
  let ehdr := fastTake 64 elfBytes
  withNat (listReadU64LE ehdr 40) fun eShoff =>
  withNat (listReadU16LE ehdr 58) fun eShentsize =>
  withNat (listReadU16LE ehdr 60) fun eShnum =>
  match fastLenAndDropBytes eShoff elfBytes with
  | (fileSize0, shTable0) =>
    withNat fileSize0 fun fileSize =>
    withList shTable0 fun shTable =>
    if fileSize < 64 || eShnum == 0 || eShentsize != 64 ||
       eShoff + eShnum * 64 > fileSize then
      false
    else
      match fastFindSymtabShdr eShnum shTable with
      | none => false
      | some (shOffset, shSize, shLink, shInfo, shEntsize) =>
        if shEntsize != 24 || shOffset + shSize > fileSize ||
           shSize % 24 != 0 then
          false
        else
          withNat (shSize / 24) fun totalEntries =>
          if shInfo > totalEntries || shLink ≥ eShnum then
            false
          else
            withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
            withNat (listReadU32LE strSh 4) fun strType =>
            withNat (listReadU64LE strSh 24) fun strOffset =>
            withNat (listReadU64LE strSh 32) fun strSize =>
            if strType != 3 || strOffset + strSize > fileSize then
              false
            else
              withNat (totalEntries - shInfo) fun nGlob =>
              withNat (shOffset + totalEntries * 24) fun symEnd =>
              withList (fastDropBytes shOffset elfBytes) fun atSym =>
              let depth := if strSize ≤ 1048576 then 20 else 32
              match collectFuncSymsTrie strSize depth shInfo atSym .empty with
              | none => false
              | some (tr1, atGlob) =>
                match collectFuncSymsTrie strSize depth nGlob atGlob tr1 with
                | none => false
                | some (tr, afterSym) =>
                  let atStr :=
                    if symEnd ≤ strOffset then
                      fastDropBytes (strOffset - symEnd) afterSym
                    else
                      fastDropBytes strOffset elfBytes
                  withList atStr fun strBytes =>
                  let targets := [(asciiNulBytes kyber1024KeyGenSym, va)]
                  walkSortedStrtab strSize targets 0 strBytes
                    (tr.toListAux []) [0]

/-! ## Private soundness lemmas (mirroring `FastElfSymtab`) -/

private theorem nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  cases h : Nat.beq a b
  · symm
    rw [beq_eq_false_iff_ne]
    intro heq
    subst heq
    rw [Nat.beq_refl] at h
    cases h
  · symm
    rw [beq_iff_eq]
    exact Nat.eq_of_beq_eq_true h

private theorem headU16NonZeroB_drop6 (sym : List (BitVec 8)) :
    headU16NonZeroB (sym.drop 6) = (listReadU16LE sym 6 != 0) := by
  unfold headU16NonZeroB listReadU16LE
  rcases sym.drop 6 with _ | ⟨b6, _ | ⟨b7, _⟩⟩
  · rfl
  · change (!Nat.beq b6.toFin.val 0) = (!(b6.toNat == 0))
    rw [← nat_beq_eq_beq]; rfl
  · change (!Nat.beq (b6.toFin.val ||| (b7.toFin.val <<< 8)) 0) =
      (!((b6.toNat ||| (b7.toNat <<< 8)) == 0))
    rw [← nat_beq_eq_beq]; rfl

private theorem headU32B_eq (xs : List (BitVec 8)) :
    headU32B xs = listReadU32LE xs 0 := by
  unfold headU32B listReadU32LE listReadU16LE
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _⟩⟩⟩⟩ <;> rfl

private theorem headU64NatB_drop8B (sym : List (BitVec 8)) :
    headU64NatB (drop8B sym) = listReadU64LE sym 8 := by
  unfold headU64NatB
  rw [drop8B_eq_drop, drop4B_eq_drop, headU32B_eq, headU32B_eq]
  unfold listReadU64LE listReadU32LE listReadU16LE
  have hd2 (xs : List (BitVec 8)) (k : Nat) :
      xs.drop (k + 2) = (xs.drop k).drop 2 := by
    rw [List.drop_drop]
  have hd4 (xs : List (BitVec 8)) (k : Nat) :
      xs.drop (k + 4) = (xs.drop k).drop 4 := by
    rw [List.drop_drop]
  simp only [List.drop_zero, hd4 sym 8, hd2 sym 8, hd2 sym 12]
  rcases sym.drop 8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
    _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · dsimp only [List.drop]
    simp only [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_assoc]

private theorem fastFindSymtabShdr_eq :
    ∀ (n : Nat) (sh : List (BitVec 8)),
      fastFindSymtabShdr n sh = findSymtabShdr n sh
  | 0, _ => rfl
  | n + 1, sh => by
    simp only [fastFindSymtabShdr, findSymtabShdr, withNat_eq, withList_eq,
      d64B_eq]
    by_cases h : (listReadU32LE sh 4 == 2) = true
    · simp [h]
    · simp [h, fastFindSymtabShdr_eq n (sh.drop 64)]

private def readStrtabChars : Nat → List (BitVec 8) → Option (List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | rem + 1, b :: bs =>
    if b == 0#8 then some []
    else (readStrtabChars rem bs).map (Char.ofNat b.toNat :: ·)

private theorem readStrtabCString_eq_map_chars :
    ∀ (rem : Nat) (bs : List (BitVec 8)) (acc : List Char),
      readStrtabCString rem bs acc =
        (readStrtabChars rem bs).map fun cs => String.ofList (acc.reverse ++ cs)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | rem + 1, b :: bs, acc => by
    simp only [readStrtabCString, readStrtabChars]
    by_cases hb : (b == 0#8) = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte,
        readStrtabCString_eq_map_chars rem bs (Char.ofNat b.toNat :: acc),
        Option.map_map]
      congr 1; funext cs
      simp [List.reverse_cons, List.append_assoc]

private theorem char_ofNat_bv8_toNat (b : BitVec 8) :
    (Char.ofNat b.toNat).toNat = b.toNat := by
  have hlt : b.toNat < 256 := b.isLt
  have hv : b.toNat.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, Char.ofNatAux, hv, Char.toNat]

private theorem char_ofNat_toNat_of_lt256 {c : Char} (h : c.toNat < 256) :
    Char.ofNat c.toNat = c := by
  cases c with
  | mk val valid =>
    have hlt : val.toNat < 256 := h
    have hv : val.toNat.isValidChar := Or.inl (by omega)
    simp [Char.toNat, Char.ofNat, Char.ofNatAux, hv]

private theorem fastStartsWith_cons (p : BitVec 8) (ps : List (BitVec 8))
    (x : BitVec 8) (xs : List (BitVec 8)) :
    fastStartsWith (p :: ps) (x :: xs) =
      (decide (p.toNat = x.toNat) && fastStartsWith ps xs) := by
  simp only [fastStartsWith]
  cases hb : Nat.beq p.toFin.val x.toFin.val
  · rw [Bool.cond_false]
    have hne : p.toNat ≠ x.toNat := by
      intro heq
      have ht : Nat.beq p.toFin.val x.toFin.val = true := by
        change Nat.beq p.toNat x.toNat = true
        rw [heq, Nat.beq_refl]
      rw [hb] at ht; cases ht
    simp [hne]
  · rw [Bool.cond_true]
    have heq : p.toNat = x.toNat := Nat.eq_of_beq_eq_true hb
    simp [heq]

private theorem fastStartsWith_ascii_of_readStrtabChars :
    ∀ (rem : Nat) (bs : List (BitVec 8)) (cs : List Char),
      readStrtabChars rem bs = some cs →
      cs.length + 1 ≤ rem ∧
      fastStartsWith ((cs.map fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]) bs =
        true
  | 0, _, _, h => nomatch h
  | _ + 1, [], _, h => nomatch h
  | rem + 1, b :: bs, cs, h => by
    simp only [readStrtabChars] at h
    by_cases hb : (b == 0#8) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hb0 : b = 0#8 := beq_iff_eq.mp hb
      subst hb0
      exact ⟨by simp, rfl⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte,
        Option.map_eq_some_iff] at h
      rcases h with ⟨cs', hrec, rfl⟩
      rcases fastStartsWith_ascii_of_readStrtabChars rem bs cs' hrec with
        ⟨hlen, hsw⟩
      refine ⟨by simp; omega, ?_⟩
      simp only [List.map_cons, List.cons_append, fastStartsWith_cons]
      have hbv : (BitVec.ofNat 8 (Char.ofNat b.toNat).toNat).toNat =
          b.toNat := by
        rw [char_ofNat_bv8_toNat, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt b.isLt
      simp [hbv, hsw]

private theorem readStrtabChars_of_fastStartsWith_ascii :
    ∀ (cs : List Char) (rem : Nat) (bs : List (BitVec 8)),
      (∀ c ∈ cs, 0 < c.toNat ∧ c.toNat < 256) →
      cs.length + 1 ≤ rem →
      fastStartsWith ((cs.map fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]) bs =
        true →
      readStrtabChars rem bs = some cs
  | [], 0, _, _, hlen, _ => by simp at hlen
  | [], rem + 1, bs, _, _, hsw => by
    cases bs with
    | nil => simp [fastStartsWith] at hsw
    | cons b bs' =>
      simp only [List.map_nil, List.nil_append, fastStartsWith_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hsw
      have hb0 : (b == 0#8) = true := by
        rw [beq_iff_eq]
        exact BitVec.eq_of_toNat_eq hsw.1.symm
      simp [readStrtabChars, hb0]
  | c :: cs, 0, _, _, hlen, _ => by simp at hlen
  | c :: cs, rem + 1, bs, hcs, hlen, hsw => by
    cases bs with
    | nil => simp [fastStartsWith] at hsw
    | cons b bs' =>
      rcases hcs c List.mem_cons_self with ⟨hc_pos, hc_lt⟩
      simp only [List.map_cons, List.cons_append, fastStartsWith_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hsw
      rcases hsw with ⟨hval0, hsw'⟩
      have hval : c.toNat = b.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt] at hval0
        exact hval0
      have hb_nz : (b == 0#8) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; subst heq; simp at hval; omega
      have hchar : Char.ofNat b.toNat = c := by
        rw [← hval]; exact char_ofNat_toNat_of_lt256 hc_lt
      have hrec := readStrtabChars_of_fastStartsWith_ascii cs rem bs'
        (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
        (by simp at hlen; omega) hsw'
      simp [readStrtabChars, hb_nz, hrec, hchar]

private def matchesAtOff (strtab : List (BitVec 8)) (strSize : Nat)
    (pat : List (BitVec 8)) (off : Nat) : Bool :=
  decide (pat.length ≤ strSize - off) && fastStartsWith pat (strtab.drop off)

private def ValidAsciiSym (s : String) : Prop :=
  ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < 256

private theorem validAscii_kyberKeyGen : ValidAsciiSym kyber1024KeyGenSym := by
  have h : kyber1024KeyGenSym.toList.all
      (fun c => decide (0 < c.toNat ∧ c.toNat < 256)) = true := by decide
  rw [List.all_eq_true] at h
  intro c hc
  exact of_decide_eq_true (h c hc)

private theorem matchesAtOff_ascii_eq_beq {strtab : List (BitVec 8)}
    {strSize off : Nat} {s name : String} (hs : ValidAsciiSym s)
    (hread : readStrtabCString (strSize - off) (strtab.drop off) [] =
      some name) :
    matchesAtOff strtab strSize (asciiNulBytes s) off = (name == s) := by
  rw [readStrtabCString_eq_map_chars, Option.map_eq_some_iff] at hread
  rcases hread with ⟨cs, hchars, hstr⟩
  simp only [List.reverse_nil, List.nil_append] at hstr
  cases hm : matchesAtOff strtab strSize (asciiNulBytes s) off
  · symm
    rw [beq_eq_false_iff_ne]
    intro heq; subst heq
    have hcs_eq : cs = (String.ofList cs).toList := by simp
    rw [hstr] at hcs_eq; subst hcs_eq
    rcases fastStartsWith_ascii_of_readStrtabChars (strSize - off)
        (strtab.drop off) name.toList hchars with ⟨hlen, hsw⟩
    have hm_t : matchesAtOff strtab strSize (asciiNulBytes name) off = true :=
      by simp [matchesAtOff, asciiNulBytes, hlen, hsw]
    rw [hm] at hm_t; cases hm_t
  · symm
    rw [beq_iff_eq]
    simp only [matchesAtOff, asciiNulBytes, List.length_append,
      List.length_map, List.length_singleton, Bool.and_eq_true,
      decide_eq_true_eq] at hm
    rcases hm with ⟨hlen, hsw⟩
    have hchars2 := readStrtabChars_of_fastStartsWith_ascii s.toList
      (strSize - off) (strtab.drop off) hs hlen hsw
    rw [hchars] at hchars2
    injection hchars2 with hcs_eq; subst hcs_eq
    rw [← hstr]; exact String.ofList_toList

private def collectMatchingVals (pred : Nat → Bool) :
    List (Nat × List (BitVec 64)) → List (BitVec 64)
  | [] => []
  | (off, vals) :: rest =>
    if pred off then vals ++ collectMatchingVals pred rest
    else collectMatchingVals pred rest

private theorem collectMatchingVals_append (pred : Nat → Bool)
    (xs ys : List (Nat × List (BitVec 64))) :
    collectMatchingVals pred (xs ++ ys) =
      collectMatchingVals pred xs ++ collectMatchingVals pred ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨off, vals⟩
    simp only [List.cons_append, collectMatchingVals]
    by_cases hp : pred off = true
    · simp [hp, ih, List.append_assoc]
    · simp [hp, ih]

private theorem toListAux_eq_append :
    ∀ (t : SymTrie) (acc : List (Nat × List (BitVec 64))),
      t.toListAux acc = t.toListAux [] ++ acc
  | .empty, _ => rfl
  | .leaf _ _, _ => rfl
  | .branch l r, acc => by
    simp only [SymTrie.toListAux]
    rw [toListAux_eq_append l, toListAux_eq_append r acc,
        toListAux_eq_append l (r.toListAux [])]
    simp [List.append_assoc]

private theorem collectMatchingVals_branch (pred : Nat → Bool)
    (l r : SymTrie) :
    collectMatchingVals pred ((SymTrie.branch l r).toListAux []) =
      collectMatchingVals pred (l.toListAux []) ++
        collectMatchingVals pred (r.toListAux []) := by
  simp only [SymTrie.toListAux]
  rw [toListAux_eq_append l (r.toListAux []), collectMatchingVals_append]

private theorem collectMatchingVals_insertAt_perm (pred : Nat → Bool)
    (off : Nat) (v : BitVec 64) :
    ∀ (bit : Nat) (t t' : SymTrie),
      t.insertAt bit off v = some t' →
      List.Perm (collectMatchingVals pred (t'.toListAux []))
        ((if pred off then [v] else []) ++
          collectMatchingVals pred (t.toListAux []))
  | 0, .empty, t', h => by
    simp only [SymTrie.insertAt, Option.some.injEq] at h; subst h
    simp only [SymTrie.toListAux, collectMatchingVals]
    by_cases hp : pred off = true <;> simp [hp]
  | 0, .leaf k vs, t', h => by
    simp only [SymTrie.insertAt] at h
    cases heq : Nat.beq off k
    · simp [heq] at h
    · simp only [heq, Bool.cond_true, Option.some.injEq] at h; subst h
      have hok : off = k := Nat.eq_of_beq_eq_true heq; subst hok
      simp only [SymTrie.toListAux, collectMatchingVals]
      by_cases hp : pred off = true <;> simp [hp]
  | 0, .branch _ _, _, h => by simp [SymTrie.insertAt] at h
  | _ + 1, .empty, t', h => by
    simp only [SymTrie.insertAt, Option.some.injEq] at h; subst h
    simp only [SymTrie.toListAux, collectMatchingVals]
    by_cases hp : pred off = true <;> simp [hp]
  | bit + 1, .branch l r, t', h => by
    simp only [SymTrie.insertAt] at h
    cases hb : Nat.beq ((off >>> bit) &&& 1) 0
    · simp only [hb, Bool.cond_false, Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      rw [collectMatchingVals_branch, collectMatchingVals_branch]
      have ihr := collectMatchingVals_insertAt_perm pred off v bit r r' hr'
      exact (List.Perm.append_left _ ihr).trans (List.perm_append_comm_assoc _ _ _)
    · simp only [hb, Bool.cond_true, Option.map_eq_some_iff] at h
      rcases h with ⟨l', hl', rfl⟩
      rw [collectMatchingVals_branch, collectMatchingVals_branch]
      have ihl := collectMatchingVals_insertAt_perm pred off v bit l l' hl'
      simpa [List.append_assoc] using List.Perm.append_right _ ihl
  | bit + 1, .leaf k vs, t', h => by
    simp only [SymTrie.insertAt] at h
    cases heq : Nat.beq off k
    · simp only [heq, Bool.cond_false] at h
      set l0 : SymTrie :=
        bif Nat.beq ((k >>> bit) &&& 1) 0 then .leaf k vs else .empty
      set r0 : SymTrie :=
        bif Nat.beq ((k >>> bit) &&& 1) 0 then .empty else .leaf k vs
      have hlr : collectMatchingVals pred (l0.toListAux []) ++
          collectMatchingVals pred (r0.toListAux []) =
          collectMatchingVals pred ((SymTrie.leaf k vs).toListAux []) := by
        dsimp only [l0, r0]
        cases Nat.beq ((k >>> bit) &&& 1) 0 <;>
          simp [SymTrie.toListAux, collectMatchingVals]
      cases hb : Nat.beq ((off >>> bit) &&& 1) 0
      · simp only [hb, Bool.cond_false, Option.map_eq_some_iff] at h
        rcases h with ⟨r', hr', rfl⟩
        rw [collectMatchingVals_branch, ← hlr]
        have ihr := collectMatchingVals_insertAt_perm pred off v bit r0 r' hr'
        exact (List.Perm.append_left _ ihr).trans (List.perm_append_comm_assoc _ _ _)
      · simp only [hb, Bool.cond_true, Option.map_eq_some_iff] at h
        rcases h with ⟨l', hl', rfl⟩
        rw [collectMatchingVals_branch, ← hlr]
        have ihl := collectMatchingVals_insertAt_perm pred off v bit l0 l' hl'
        simpa [List.append_assoc] using List.Perm.append_right _ ihl
    · simp only [heq, Bool.cond_true, Option.some.injEq] at h; subst h
      have hok : off = k := Nat.eq_of_beq_eq_true heq; subst hok
      simp only [SymTrie.toListAux, collectMatchingVals]
      by_cases hp : pred off = true <;> simp [hp]

private theorem collectFuncSymsTrie_cursor_and_perm
    {strtab : List (BitVec 8)} {strSize depth : Nat}
    {s : String} (hs : ValidAsciiSym s) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (tr tr' : SymTrie)
      (afterSym : List (BitVec 8)) (acc syms : List (String × BitVec 64)),
      collectFuncSymsTrie strSize depth n cur tr = some (tr', afterSym) →
      parseSymtabEntries strtab strSize n cur acc = .ok syms →
      List.Perm (collectMatchingVals (matchesAtOff strtab strSize (asciiNulBytes s))
        (tr.toListAux [])) ((acc.filter (·.1 == s)).map Prod.snd) →
      afterSym = cur.drop (n * 24) ∧
      List.Perm (collectMatchingVals (matchesAtOff strtab strSize (asciiNulBytes s))
        (tr'.toListAux [])) ((syms.filter (·.1 == s)).map Prod.snd)
  | 0, cur, tr, tr', afterSym, acc, syms, hcol, hparse, hperm => by
    simp only [collectFuncSymsTrie, Option.some.injEq, Prod.mk.injEq] at hcol
    rcases hcol with ⟨rfl, rfl⟩
    simp only [parseSymtabEntries, Except.ok.injEq] at hparse; subst hparse
    refine ⟨by simp, ?_⟩
    rw [List.filter_reverse, List.map_reverse]
    exact hperm.trans (List.reverse_perm _).symm
  | n + 1, cur, tr, tr', afterSym, acc, syms, hcol, hparse, hperm => by
    simp only [collectFuncSymsTrie, withList_eq, withNat_eq,
      drop24B_eq_drop, drop4B_eq_drop] at hcol
    simp only [parseSymtabEntries] at hparse
    have hdrop_mul : (cur.drop 24).drop (n * 24) = cur.drop ((n + 1) * 24) := by
      rw [List.drop_drop, show 24 + n * 24 = (n + 1) * 24 by omega]
    cases hd4 : cur.drop 4 with
    | nil => simp [hd4] at hcol
    | cons b4 s5 =>
      simp only [hd4] at hcol
      have hgb4 : listGetByte cur 4 = b4.toFin.val := by
        unfold listGetByte; rw [hd4]; rfl
      cases hb4 : Nat.beq (b4.toFin.val &&& 0xf) 2
      · simp only [hb4, Bool.cond_false] at hcol
        have hc : ((listGetByte cur 4 &&& 0xf) == 2 &&
            listReadU16LE cur 6 != 0) = false := by
          rw [hgb4, ← nat_beq_eq_beq, hb4]; rfl
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hparse
        rcases collectFuncSymsTrie_cursor_and_perm hs n (cur.drop 24) tr tr'
            afterSym acc syms hcol hparse hperm with ⟨ha, hp⟩
        exact ⟨ha.trans hdrop_mul, hp⟩
      · simp only [hb4, Bool.cond_true] at hcol
        have hb4_t : ((listGetByte cur 4 &&& 0xf) == 2) = true := by
          rw [hgb4, ← nat_beq_eq_beq, hb4]
        cases hs5 : s5 with
        | nil => simp [hs5] at hcol
        | cons _ s6 =>
          simp only [hs5] at hcol
          have hd6 : s6 = cur.drop 6 := by
            have h : (cur.drop 4).drop 2 = cur.drop 6 := by rw [List.drop_drop]
            rw [hd4, hs5] at h; exact h
          rw [hd6, headU16NonZeroB_drop6] at hcol
          cases hu16 : (listReadU16LE cur 6 != 0)
          · simp only [hu16, Bool.cond_false] at hcol
            simp only [hb4_t, hu16, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte] at hparse
            rcases collectFuncSymsTrie_cursor_and_perm hs n (cur.drop 24) tr tr'
                afterSym acc syms hcol hparse hperm with ⟨ha, hp⟩
            exact ⟨ha.trans hdrop_mul, hp⟩
          · simp only [hu16, Bool.cond_true, headU32B_eq,
              headU64NatB_drop8B] at hcol
            simp only [hb4_t, hu16, Bool.and_self, ↓reduceIte] at hparse
            generalize listReadU32LE cur 0 = stName at hcol hparse
            cases hn0 : Nat.beq stName 0
            · simp only [hn0, Bool.cond_false] at hcol
              have hn0' : (stName == 0) = false := by
                rw [← nat_beq_eq_beq, hn0]
              simp only [hn0', Bool.false_eq_true, ↓reduceIte] at hparse
              cases hlt : Nat.blt stName strSize
              · simp [hlt] at hcol
              · simp only [hlt, Bool.cond_true] at hcol
                have hlt_n : stName < strSize := by
                  have hle := Nat.le_of_ble_eq_true hlt; omega
                have hnot_ge : ¬ stName ≥ strSize := by omega
                simp only [hnot_ge, ↓reduceIte] at hparse
                cases hread : readStrtabCString (strSize - stName)
                    (strtab.drop stName) [] with
                | none => simp [hread] at hparse
                | some name =>
                  simp only [hread] at hparse
                  let stVal := BitVec.ofNat 64 (listReadU64LE cur 8)
                  cases hins : tr.insertAt depth stName stVal with
                  | none => simp [stVal, hins] at hcol
                  | some tr1 =>
                    simp only [stVal, hins] at hcol
                    let pred := matchesAtOff strtab strSize (asciiNulBytes s)
                    have hpred := matchesAtOff_ascii_eq_beq hs hread
                    have hpi := collectMatchingVals_insertAt_perm pred stName
                      stVal depth tr tr1 hins
                    have hpn :
                        List.Perm (collectMatchingVals pred (tr1.toListAux []))
                          ((((name, stVal) :: acc).filter (·.1 == s)).map
                            Prod.snd) := by
                      have hrhs :
                          ((((name, stVal) :: acc).filter (·.1 == s)).map
                            Prod.snd) =
                          (if pred stName then [stVal] else []) ++
                            ((acc.filter (·.1 == s)).map Prod.snd) := by
                        change _ = (if matchesAtOff strtab strSize
                            (asciiNulBytes s) stName then [stVal] else []) ++ _
                        rw [hpred]
                        by_cases hns : (name == s) = true <;> simp [hns]
                      rw [hrhs]
                      exact hpi.trans (List.Perm.append_left _ hperm)
                    rcases collectFuncSymsTrie_cursor_and_perm hs n
                        (cur.drop 24) tr1 tr' afterSym ((name, stVal) :: acc)
                        syms hcol hparse hpn with ⟨ha, hp⟩
                    exact ⟨ha.trans hdrop_mul, hp⟩
            · simp only [hn0, Bool.cond_true] at hcol
              have hn0' : (stName == 0) = true := by
                rw [← nat_beq_eq_beq, hn0]
              simp only [hn0', ↓reduceIte] at hparse
              rcases collectFuncSymsTrie_cursor_and_perm hs n (cur.drop 24)
                  tr tr' afterSym acc syms hcol hparse hperm with ⟨ha, hp⟩
              exact ⟨ha.trans hdrop_mul, hp⟩

private theorem walkSortedStrtab_singleton_sound
    {strtab : List (BitVec 8)} {strSize : Nat}
    {pat : List (BitVec 8)} {expAddr : BitVec 64} :
    ∀ (buckets : List (Nat × List (BitVec 64))) (prevOff c : Nat),
      walkSortedStrtab strSize [(pat, expAddr)] prevOff
        (strtab.drop prevOff) buckets [c] = true →
      (c = 1 → collectMatchingVals (matchesAtOff strtab strSize pat) buckets = []) ∧
      (c = 0 → collectMatchingVals (matchesAtOff strtab strSize pat) buckets = [expAddr])
  | [], _, c, hwalk => by
    simp only [walkSortedStrtab, List.all_cons, List.all_nil, Bool.and_true,
      beq_iff_eq] at hwalk
    exact ⟨fun _ => rfl, fun hc0 => by omega⟩
  | (off, vals) :: rest, prevOff, c, hwalk => by
    simp only [walkSortedStrtab, withList_eq] at hwalk
    by_cases hbad : (decide (off < prevOff) || decide (off ≥ strSize)) = true
    · simp [hbad] at hwalk
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hwalk
      have hge : prevOff ≤ off := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
      have hdrop : fastDropBytes (off - prevOff) (strtab.drop prevOff) =
          strtab.drop off := by
        rw [fastDropBytes_eq_drop, List.drop_drop,
          show prevOff + (off - prevOff) = off by omega]
      rw [hdrop] at hwalk
      simp only [updateCountsForBucket] at hwalk
      simp only [collectMatchingVals]
      cases hm : matchesAtOff strtab strSize pat off
      · have hmf : (decide (pat.length ≤ strSize - off) &&
            fastStartsWith pat (strtab.drop off)) = false := hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, Option.map_some] at hwalk
        exact walkSortedStrtab_singleton_sound rest off c hwalk
      · have hmt : (decide (pat.length ≤ strSize - off) &&
            fastStartsWith pat (strtab.drop off)) = true := hm
        simp only [hmt, ↓reduceIte] at hwalk
        rcases vals with _ | ⟨v, _ | ⟨_, _⟩⟩
        · simp at hwalk
        · by_cases hv : (v == expAddr && c == 0) = true
          · simp only [hv, ↓reduceIte, Option.map_some] at hwalk
            simp only [Bool.and_eq_true, beq_iff_eq] at hv
            rcases hv with ⟨rfl, rfl⟩
            have ih := walkSortedStrtab_singleton_sound rest off 1 hwalk
            exact ⟨fun h01 => by omega, fun _ => by rw [ih.1 rfl]; rfl⟩
          · simp [hv] at hwalk
        · simp at hwalk

private theorem lookupUnique_of_filter_map_snd
    {syms : List (String × BitVec 64)} {s : String} {expAddr : BitVec 64}
    (h : (syms.filter (·.1 == s)).map Prod.snd = [expAddr]) :
    Arm64.Obj.lookupUnique s syms = some expAddr := by
  unfold Arm64.Obj.lookupUnique
  rcases hflt : syms.filter (·.1 == s) with _ | ⟨⟨_, v⟩, _ | ⟨_, _⟩⟩
  · simp [hflt] at h
  · simp only [hflt, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at h
    subst h; rw [hflt]
  · simp [hflt] at h

private theorem parseSymtabEntries_append {strtab : List (BitVec 8)} {strSize : Nat} :
    ∀ (n : Nat) (cur : List (BitVec 8)) (acc0 acc1 syms : List (String × BitVec 64)),
      parseSymtabEntries strtab strSize n cur acc0 = .ok syms →
      parseSymtabEntries strtab strSize n cur (acc0 ++ acc1) = .ok (acc1.reverse ++ syms)
  | 0, _, acc0, acc1, syms, h => by
    simp only [parseSymtabEntries, Except.ok.injEq] at h ⊢
    subst h
    exact List.reverse_append
  | n + 1, cur, acc0, acc1, syms, h => by
    simp only [parseSymtabEntries] at h ⊢
    by_cases hc : ((listGetByte cur 4 &&& 0xf) == 2 && listReadU16LE cur 6 != 0) = true
    · simp only [hc, ↓reduceIte] at h ⊢
      by_cases h0 : (listReadU32LE cur 0 == 0) = true
      · simp only [h0, ↓reduceIte] at h ⊢
        exact parseSymtabEntries_append n _ acc0 acc1 syms h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hge : listReadU32LE cur 0 ≥ strSize
        · simp [hge] at h
        · simp only [hge, ↓reduceIte] at h ⊢
          cases hread : readStrtabCString (strSize - listReadU32LE cur 0)
              (strtab.drop (listReadU32LE cur 0)) [] with
          | none => simp [hread] at h
          | some name =>
            simp only [hread] at h ⊢
            exact parseSymtabEntries_append n _
              ((name, BitVec.ofNat 64 (listReadU64LE cur 8)) :: acc0) acc1 syms h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact parseSymtabEntries_append n _ acc0 acc1 syms h

private theorem filter_filter_comm {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (xs.filter p).filter q = (xs.filter q).filter p
  | [] => rfl
  | x :: xs => by
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, filter_filter_comm p q xs]

private theorem lookupUnique_append_filterUnambiguous {s : String} {expAddr : BitVec 64}
    {globalSyms localSyms : List (String × BitVec 64)}
    (h : ((localSyms ++ globalSyms).filter (·.1 == s)).map Prod.snd = [expAddr]) :
    Arm64.Obj.lookupUnique s (globalSyms ++ Arm64.Process.filterUnambiguousSymbols localSyms) =
      some expAddr := by
  apply lookupUnique_of_filter_map_snd
  rw [List.filter_append, List.map_append] at h ⊢
  unfold Arm64.Process.filterUnambiguousSymbols
  rw [filter_filter_comm]
  cases hl : localSyms.filter (·.1 == s) with
  | nil =>
    rw [hl] at h
    simpa using h
  | cons p rest =>
    rw [hl] at h
    rcases rest with _ | ⟨_, _⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
        List.map_eq_nil_iff] at h
      rcases h with ⟨hp2, hg⟩
      have hmem : p ∈ localSyms.filter (·.1 == s) := by rw [hl]; exact List.mem_cons_self
      have hp1 : (p.1 == s) = true := (List.mem_filter.mp hmem).2
      have hkeep : (localSyms.all fun q => q.1 != p.1 || q.2 == p.2) = true := by
        rw [List.all_eq_true]
        intro q hq
        by_cases hqp : (q.1 == p.1) = true
        · have hqs : (q.1 == s) = true := by
            rw [beq_iff_eq] at hqp hp1 ⊢; exact hqp.trans hp1
          have hqmem : q ∈ localSyms.filter (·.1 == s) := List.mem_filter.mpr ⟨hq, hqs⟩
          rw [hl, List.mem_singleton] at hqmem
          subst hqmem
          simp
        · simp [bne, hqp]
      rw [hg, List.map_nil, List.nil_append, List.filter_cons, hkeep]
      simp [hp2]
    · simp at h

/-- Soundness of `fastCheckKyberKeyGenSym`: proves
`Arm64.Obj.lookupUnique kyber1024KeyGenSym elf.symbols = some va`. -/
theorem lookupUnique_kyber1024KeyGen_of_fastCheck
    {elfBytes : List (BitVec 8)} {elf : ElfImage} {va : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok elf)
    (hfast : fastCheckKyberKeyGenSym elfBytes va = true) :
    Arm64.Obj.lookupUnique kyber1024KeyGenSym elf.symbols = some va := by
  have hsym := parse_symbols_eq_of_parse hparse
  unfold fastCheckKyberKeyGenSym at hfast
  have h40 : listReadU64LE (fastTake 64 elfBytes) 40 =
      listReadU64LE elfBytes 40 := by
    rw [fastTake_eq_take]; exact listReadU64LE_take elfBytes (by omega)
  have h58 : listReadU16LE (fastTake 64 elfBytes) 58 =
      listReadU16LE elfBytes 58 := by
    rw [fastTake_eq_take]; exact listReadU16LE_take elfBytes (by omega)
  have h60 : listReadU16LE (fastTake 64 elfBytes) 60 =
      listReadU16LE elfBytes 60 := by
    rw [fastTake_eq_take]; exact listReadU16LE_take elfBytes (by omega)
  simp only [withNat_eq, withList_eq, h40, h58, h60, fastLenAndDropBytes_eq,
    fastFindSymtabShdr_eq, fastDropBytes_eq_drop] at hfast
  generalize listReadU64LE elfBytes 40 = eShoff at hfast hsym
  generalize listReadU16LE elfBytes 58 = eShentsize at hfast hsym
  generalize listReadU16LE elfBytes 60 = eShnum at hfast hsym
  by_cases hg1 : (decide (elfBytes.length < 64) || eShnum == 0 ||
      eShentsize != 64 || decide (eShoff + eShnum * 64 > elfBytes.length)) = true
  · simp [hg1] at hfast
  · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at hfast
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      not_or, Classical.not_not] at hg1
    rcases hg1 with ⟨⟨⟨_, hshnum_nz⟩, hshent_eq⟩, hsh_end⟩
    unfold parseSymtab at hsym
    have hshnum_b : (eShnum == 0) = false := beq_eq_false_iff_ne.mpr hshnum_nz
    have hshent_b : (eShentsize != 64) = false := by simp [hshent_eq]
    have hsh_end' : ¬ (eShoff + eShnum * 64 > elfBytes.length) := by omega
    simp only [hshnum_b, hshent_b, hsh_end', Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hsym
    cases hfind : findSymtabShdr eShnum (elfBytes.drop eShoff) with
    | none => simp [hfind] at hfast
    | some info =>
      rcases info with ⟨shOffset, shSize, shLink, shInfo, shEntsize⟩
      simp only [hfind] at hfast hsym
      by_cases hg2 : (shEntsize != 24 ||
          decide (shOffset + shSize > elfBytes.length) ||
          shSize % 24 != 0) = true
      · simp [hg2] at hfast
      · simp only [hg2, Bool.false_eq_true, ↓reduceIte] at hfast
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or,
          Classical.not_not] at hg2
        rcases hg2 with ⟨⟨hent_eq, hsh_sz_le⟩, hmod_eq⟩
        by_cases hg3 : (decide (shInfo > shSize / 24) ||
            decide (shLink ≥ eShnum)) = true
        · simp [hg3] at hfast
        · simp only [hg3, Bool.false_eq_true, ↓reduceIte] at hfast
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg3
          rcases hg3 with ⟨hinfo_le, hlink_lt⟩
          generalize (elfBytes.drop eShoff).drop (shLink * 64) = strSh
            at hfast hsym
          generalize listReadU32LE strSh 4 = strType at hfast hsym
          generalize listReadU64LE strSh 24 = strOffset at hfast hsym
          generalize listReadU64LE strSh 32 = strSize at hfast hsym
          by_cases hg4 : (strType != 3 ||
              decide (strOffset + strSize > elfBytes.length)) = true
          · simp [hg4] at hfast
          · simp only [hg4, Bool.false_eq_true, ↓reduceIte] at hfast
            simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or,
              Classical.not_not] at hg4
            rcases hg4 with ⟨hstrType_eq, hstrEnd_le⟩
            have hent_b : (shEntsize != 24) = false := by simp [hent_eq]
            have hsz_b : ¬ (shOffset + shSize > elfBytes.length) := by omega
            have hmod_b : (shSize % 24 != 0) = false := by simp [hmod_eq]
            have hinfo_b : ¬ (shInfo > shSize / 24) := by omega
            have hlink_b : ¬ (shLink ≥ eShnum) := by omega
            have hstype_b : (strType != 3) = false := by simp [hstrType_eq]
            have hsend_b : ¬ (strOffset + strSize > elfBytes.length) := by omega
            simp only [hent_b, hsz_b, hmod_b, hinfo_b, hlink_b, hstype_b,
              hsend_b, Bool.false_eq_true, ↓reduceIte] at hsym
            cases hglob : parseSymtabEntries (elfBytes.drop strOffset) strSize
                (shSize / 24 - shInfo) (elfBytes.drop (shOffset + shInfo * 24)) [] with
            | error _ => simp [hglob] at hsym
            | ok globalSyms =>
              simp only [hglob] at hsym
              cases hloc : parseSymtabEntries (elfBytes.drop strOffset) strSize
                  shInfo (elfBytes.drop shOffset) [] with
              | error _ => simp [hloc] at hsym
              | ok localSyms =>
                simp only [hloc, Except.ok.injEq] at hsym
                have hglob_drop : parseSymtabEntries (elfBytes.drop strOffset) strSize
                    (shSize / 24 - shInfo) ((elfBytes.drop shOffset).drop (shInfo * 24)) [] =
                    .ok globalSyms := by
                  rw [List.drop_drop]; exact hglob
                set depth := if strSize ≤ 1048576 then 20 else 32
                cases hcol1 : collectFuncSymsTrie strSize depth shInfo
                    (elfBytes.drop shOffset) .empty with
                | none => simp [hcol1] at hfast
                | some res1 =>
                  rcases res1 with ⟨tr1, atGlob⟩
                  simp only [hcol1] at hfast
                  cases hcol2 : collectFuncSymsTrie strSize depth
                      (shSize / 24 - shInfo) atGlob tr1 with
                  | none => simp [hcol2] at hfast
                  | some res =>
                    rcases res with ⟨tr, afterSym⟩
                    simp only [hcol2] at hfast
                    have hcp1 := collectFuncSymsTrie_cursor_and_perm
                      validAscii_kyberKeyGen shInfo
                      (elfBytes.drop shOffset) .empty tr1 atGlob
                      [] localSyms hcol1 hloc List.Perm.nil
                    have hglob' : parseSymtabEntries (elfBytes.drop strOffset) strSize
                        (shSize / 24 - shInfo) atGlob localSyms.reverse =
                        .ok (localSyms ++ globalSyms) := by
                      rw [hcp1.1]
                      simpa using parseSymtabEntries_append (shSize / 24 - shInfo)
                        ((elfBytes.drop shOffset).drop (shInfo * 24)) [] localSyms.reverse
                        globalSyms hglob_drop
                    have hp1_rev : List.Perm
                        (collectMatchingVals (matchesAtOff (elfBytes.drop strOffset) strSize
                          (asciiNulBytes kyber1024KeyGenSym)) (tr1.toListAux []))
                        ((localSyms.reverse.filter (·.1 == kyber1024KeyGenSym)).map Prod.snd) := by
                      rw [List.filter_reverse, List.map_reverse]
                      exact hcp1.2.trans (List.reverse_perm _).symm
                    have hcp2 := collectFuncSymsTrie_cursor_and_perm
                      validAscii_kyberKeyGen (shSize / 24 - shInfo)
                      atGlob tr1 tr afterSym
                      localSyms.reverse (localSyms ++ globalSyms) hcol2 hglob' hp1_rev
                    have hatStr :
                        (if shOffset + shSize / 24 * 24 ≤ strOffset then
                          afterSym.drop (strOffset - (shOffset + shSize / 24 * 24))
                        else elfBytes.drop strOffset) =
                        (elfBytes.drop strOffset).drop 0 := by
                      by_cases hle : shOffset + shSize / 24 * 24 ≤ strOffset
                      · simp only [hle, ↓reduceIte, hcp2.1, hcp1.1, List.drop_drop]
                        congr 1
                        have hsplit : shInfo * 24 + (shSize / 24 - shInfo) * 24 =
                            shSize / 24 * 24 := by
                          rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
                        omega
                      · simp only [hle, ↓reduceIte, List.drop_zero]
                    rw [hatStr] at hfast
                    have hvals := (walkSortedStrtab_singleton_sound
                      (tr.toListAux []) 0 0 hfast).2 rfl
                    have hperm := hcp2.2
                    rw [hvals] at hperm
                    rw [← hsym]
                    exact lookupUnique_append_filterUnambiguous
                      (List.perm_singleton.mp hperm.symm)

end BugInjection.Proofs.Computational.Tier1b.KeygenSymCheck
