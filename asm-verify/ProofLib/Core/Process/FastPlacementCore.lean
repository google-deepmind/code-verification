/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Process.FastElfRelocCore
import ProofLib.Core.Object.PlacementTransportCore
public meta import Lean

/-!
# Architecture-Neutral Placement Congruence & `fast_pl` Tactic (`ProofLib.Process.FastPlacementCore`)

- **Layer / Role**: Untrusted, ISA-agnostic static-linking proof infrastructure
  (`ProofLib.Process`, zero ISA-specific imports, 0 TCB).
- **Purpose & Key Exports**:
  1. Self-contained `O(L)` kernel string-byte and comparison lemmas (`FastStrCore`) avoiding
     `O(L²)` `String.ofList → ByteArray.push` kernel reduction on long symbol names.
  2. Architecture-neutral scalar, GOT, `.bss`, and `RelocArch`-generic data-atom congruence
     theorems (`fastPhdrMapsWithLoadsFor_of_addr`, `fastPhdrMapsFileSliceFor_of_addr`,
     `bytesLE8_eq_of_{targetBase,symAddr,atomAddr}`, `atomAddr_eq_of_val`, `targetBase_{sym,atom}_eq`,
     `isUndefWeakTarget_sym_eq`, `gotSlot_eq_of_val`, `veneerAt_eq_of_val`, `relaxTargetEq_of_eq`,
     `fastCheckBssAtomWithLoadsFor_of_addr`, `fastCheckPhdrBssDataAtomFor_of_addr`,
     `DataRelocsSimFor`, `dataAtomRealizesSliceFor_congr`, `fastDataAtomRealizesSliceFor_of_sim`,
     `fastCheckRODataAtomWithLoadsFor_of_sim`, `fastCheckPhdrSliceRODataAtomFor_of_sim`,
     `noDeadSymTarget_sym_of_bytesCore`, `noDeadSymRelocsFor_nil`, `noDeadSymRelocsFor_cons`).
  3. MetaM `O(L)` string proof builders (`mkFastStrBytesEq`, `mkFastStrOfListEq`,
     `evalClosedStringLit?`, `mkFastPlFieldRewrite?`, `mkFastPlFieldEq?`, `rewriteGoalPlFields`,
     `rewriteGoalStrBytes`, `rewriteGoalStrOps`, `unfoldPlFieldsInGoal`) and the `fast_pl` tactic.
-/

set_option autoImplicit false

namespace AtomSep.ObjLink

public section

/-! ## 1. Self-Contained `O(L)` Kernel String-Byte & Comparison Core (`FastStrCore`) -/

namespace FastStrCore

/-- Convert a list of ASCII byte values (`< 128`) into a `List Char`. -/
@[expose] def asciiNatsToChars : List Nat → List Char
  | [] => []
  | n :: ns => Char.ofNat n :: asciiNatsToChars ns

/-- Convert a list of byte values into a `List UInt8`. -/
@[expose] def asciiNatsToUInt8 : List Nat → List UInt8
  | [] => []
  | n :: ns => UInt8.ofNat n :: asciiNatsToUInt8 ns

/-- Computable check that every byte in `ns` is 7-bit ASCII (`< 128`). -/
@[expose] def allAsciiNats : List Nat → Bool
  | [] => true
  | n :: ns => Nat.blt n 128 && allAsciiNats ns

/-- Kernel-fast `List UInt8` boolean equality using `Nat.beq` directly on byte values. -/
@[expose] def u8ListBeq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    bif Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val then u8ListBeq as bs else false
  | _, _ => false

theorem u8ListBeq_eq_beq : ∀ (xs ys : List UInt8), u8ListBeq xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    have hab : Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val = (a == b) := by
      cases hab' : (a == b)
      · have hne : a ≠ b := by
          intro heq; subst heq; simp at hab'
        have hval : a.toBitVec.toFin.val ≠ b.toBitVec.toFin.val := by
          intro h
          apply hne
          cases a with | ofBitVec ab =>
          cases b with | ofBitVec bb =>
          cases ab with | ofFin af =>
          cases bb with | ofFin bf =>
          cases af; cases bf
          simp at h; subst h; rfl
        exact beq_false_of_ne hval
      · have heq : a = b := beq_iff_eq.mp hab'
        subst heq
        exact Nat.beq_refl _
    change (bif Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val then u8ListBeq as bs else false) =
      ((a == b) && (as == bs))
    rw [hab]
    cases (a == b)
    · rfl
    · simp only [Bool.cond_true, Bool.true_and, u8ListBeq_eq_beq as bs]

theorem ofList_toByteArray_toList (cs : List Char) :
    (String.ofList cs).toByteArray.data.toList = cs.flatMap String.utf8EncodeChar := by
  simp [String.toByteArray_ofList, List.utf8Encode_eq_toByteArray]

private theorem utf8EncodeChar_ascii (n : Nat) (hn : n < 128) :
    String.utf8EncodeChar (Char.ofNat n) = [UInt8.ofNat n] := by
  have hv : n.isValidChar := Or.inl (by omega)
  have hval : (Char.ofNat n).toNat = n := by
    simp [Char.ofNat, Char.ofNatAux, hv]
  unfold String.utf8EncodeChar
  simp [hval, show ¬(127 < n) by omega]

theorem ofList_asciiNats_toByteArray_toList (ns : List Nat) (h : allAsciiNats ns = true) :
    (String.ofList (asciiNatsToChars ns)).toByteArray.data.toList = asciiNatsToUInt8 ns := by
  rw [ofList_toByteArray_toList]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [allAsciiNats, Bool.and_eq_true] at h
    have hn : n < 128 := by simpa [Nat.blt_eq] using h.1
    simp only [asciiNatsToChars, List.flatMap_cons, utf8EncodeChar_ascii n hn,
      List.singleton_append, asciiNatsToUInt8, ih h.2]

theorem str_toByteArray_toList_of_asciiNats (s : String) (ns : List Nat)
    (hAscii : allAsciiNats ns = true)
    (hEq : s = String.ofList (asciiNatsToChars ns)) :
    s.toByteArray.data.toList = asciiNatsToUInt8 ns := by
  rw [hEq]
  exact ofList_asciiNats_toByteArray_toList ns hAscii

theorem str_toByteArray_toList_of_chars (s : String) (cs : List Char)
    (hEq : s = String.ofList cs) :
    s.toByteArray.data.toList = cs.flatMap String.utf8EncodeChar := by
  rw [hEq]
  exact ofList_toByteArray_toList cs

theorem str_beq_of_bytes {s₁ s₂ : String} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂) :
    (s₁ == s₂) = u8ListBeq bs₁ bs₂ := by
  rw [u8ListBeq_eq_beq]
  cases h : (bs₁ == bs₂)
  · have hne : s₁ ≠ s₂ := by
      intro heq
      subst heq
      rw [h₁] at h₂
      subst h₂
      simp at h
    exact beq_false_of_ne hne
  · have hbeq : bs₁ = bs₂ := beq_iff_eq.mp h
    have hba : s₁.toByteArray = s₂.toByteArray := by
      cases hb1 : s₁.toByteArray with | mk d1 =>
      cases hb2 : s₂.toByteArray with | mk d2 =>
      cases d1 with | mk l1 =>
      cases d2 with | mk l2 =>
      simp [hb1] at h₁
      simp [hb2] at h₂
      subst h₁; subst h₂; subst hbeq; rfl
    have heq : s₁ = s₂ := by
      cases s₁; cases s₂
      simp only at hba
      subst hba; rfl
    subst heq
    exact beq_self_eq_true s₁

theorem str_ne_of_bytes {s₁ s₂ : String} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂)
    (hne : u8ListBeq bs₁ bs₂ = false) :
    s₁ ≠ s₂ := by
  intro heq
  have hbeq : (s₁ == s₂) = true := beq_iff_eq.mpr heq
  rw [str_beq_of_bytes h₁ h₂, hne] at hbeq
  cases hbeq

theorem str_lt_iff_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂) :
    (s₁ < s₂) ↔ (cs₁ < cs₂) := by
  rw [h₁, h₂]
  rw [← String.toList_lt_toList_iff]
  rw [String.toList_ofList, String.toList_ofList]

theorem str_lt_of_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂)
    (hlt : decide (cs₁ < cs₂) = true) :
    s₁ < s₂ :=
  (str_lt_iff_ofList h₁ h₂).mpr (of_decide_eq_true hlt)

theorem str_le_of_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂)
    (hle : decide (cs₂ < cs₁) = false) :
    s₁ ≤ s₂ := by
  change ¬(s₂ < s₁)
  rw [str_lt_iff_ofList h₂ h₁]
  exact of_decide_eq_false hle

theorem atomId_beq_of_bytes {u₁ u₂ : String} {i₁ i₂ : Nat} {bs₁ bs₂ : List UInt8}
    (h₁ : u₁.toByteArray.data.toList = bs₁)
    (h₂ : u₂.toByteArray.data.toList = bs₂) :
    ((AtomId.mk u₁ i₁) == (AtomId.mk u₂ i₂)) = (u8ListBeq bs₁ bs₂ && Nat.beq i₁ i₂) := by
  change ((u₁ == u₂) && (i₁ == i₂)) = _
  rw [str_beq_of_bytes h₁ h₂]
  rfl

theorem targetRef_beq_sym_of_bytes {s₁ s₂ : String} {w₁ w₂ : Bool} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂) :
    ((TargetRef.sym s₁ w₁) == (TargetRef.sym s₂ w₂)) = (u8ListBeq bs₁ bs₂ && (w₁ == w₂)) := by
  change ((s₁ == s₂) && (w₁ == w₂)) = _
  rw [str_beq_of_bytes h₁ h₂]

theorem targetRef_beq_atom_of_bytes {u₁ u₂ : String} {i₁ i₂ o₁ o₂ : Nat} {bs₁ bs₂ : List UInt8}
    (h₁ : u₁.toByteArray.data.toList = bs₁)
    (h₂ : u₂.toByteArray.data.toList = bs₂) :
    ((TargetRef.atom (AtomId.mk u₁ i₁) o₁) == (TargetRef.atom (AtomId.mk u₂ i₂) o₂)) =
      ((u8ListBeq bs₁ bs₂ && Nat.beq i₁ i₂) && Nat.beq o₁ o₂) := by
  change ((AtomId.mk u₁ i₁ == AtomId.mk u₂ i₂) && (o₁ == o₂)) = _
  rw [atomId_beq_of_bytes h₁ h₂]
  rfl

theorem targetRef_beq_sym_atom (s : String) (w : Bool) (id : AtomId) (o : Nat) :
    ((TargetRef.sym s w) == (TargetRef.atom id o)) = false := rfl

theorem targetRef_beq_atom_sym (id : AtomId) (o : Nat) (s : String) (w : Bool) :
    ((TargetRef.atom id o) == (TargetRef.sym s w)) = false := rfl

theorem ite_bool_eq_true.{u} {α : Sort u} {c : Bool} [Decidable (c = true)] {t e : α}
    (h : c = true) : (if c = true then t else e) = t := by
  simp [h]

theorem ite_bool_eq_false.{u} {α : Sort u} {c : Bool} [Decidable (c = true)] {t e : α}
    (h : c = false) : (if c = true then t else e) = e := by
  simp [h]

theorem cond_eq_true.{u} {α : Sort u} {c : Bool} {t e : α}
    (h : c = true) : (cond c t e) = t := by
  simp [h]

theorem cond_eq_false.{u} {α : Sort u} {c : Bool} {t e : α}
    (h : c = false) : (cond c t e) = e := by
  simp [h]

theorem str_eq_of_bytes {s₁ s₂ : String} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂)
    (heq : u8ListBeq bs₁ bs₂ = true) :
    s₁ = s₂ := by
  have hbeq : (s₁ == s₂) = true := by
    rw [str_beq_of_bytes h₁ h₂, heq]
  exact beq_iff_eq.mp hbeq

theorem ite_eq_true_of_eq.{u} {α : Sort u} {p : Prop} [Decidable p] {t e : α}
    (h : p) : (if p then t else e) = t := by
  simp [h]

theorem ite_eq_false_of_not.{u} {α : Sort u} {p : Prop} [Decidable p] {t e : α}
    (h : ¬ p) : (if p then t else e) = e := by
  simp [h]

theorem dite_eq_true_of_eq.{u} {α : Sort u} {p : Prop} [Decidable p]
    {t : p → α} {e : ¬ p → α} (h : p) : (dite p t e) = t h := by
  simp [h]

theorem dite_eq_false_of_not.{u} {α : Sort u} {p : Prop} [Decidable p]
    {t : p → α} {e : ¬ p → α} (h : ¬ p) : (dite p t e) = e h := by
  simp [h]

theorem ite_eq_of_not_of_eq.{u} {α : Sort u} {p : Prop} [Decidable p]
    {t e res : α} (h : ¬ p) (he : e = res) : (if p then t else e) = res := by
  simp [h, he]

theorem dite_eq_of_not_of_eq.{u} {α : Sort u} {p : Prop} [Decidable p]
    {t : p → α} {e : ¬ p → α} {res : α} (h : ¬ p) (he : e h = res) : (dite p t e) = res := by
  simp [h, he]

theorem ite_bool_eq_of_false_of_eq.{u} {α : Sort u} {c : Bool} [Decidable (c = true)]
    {t e res : α} (h : c = false) (he : e = res) : (if c = true then t else e) = res := by
  simp [h, he]

theorem cond_eq_of_false_of_eq.{u} {α : Sort u} {c : Bool} {t e res : α}
    (h : c = false) (he : e = res) : cond c t e = res := by
  simp [h, he]

/-- Kernel-fast `List UInt8` equality using `Nat.beq` directly on byte values. -/
@[expose] def u8ListEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    bif Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val then u8ListEq as bs else false
  | _, _ => false

theorem u8ListEq_eq_u8ListBeq : ∀ (xs ys : List UInt8), u8ListEq xs ys = u8ListBeq xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold u8ListEq u8ListBeq
    cases Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val
    · rfl
    · exact u8ListEq_eq_u8ListBeq as bs

theorem u8ListEq_eq_beq (xs ys : List UInt8) : u8ListEq xs ys = (xs == ys) := by
  rw [u8ListEq_eq_u8ListBeq, u8ListBeq_eq_beq]

theorem u8ListEq_refl : ∀ (xs : List UInt8), u8ListEq xs xs = true
  | [] => rfl
  | a :: as => by
    simp only [u8ListEq, Nat.beq_refl, Bool.cond_true]
    exact u8ListEq_refl as

/-- Strip a byte prefix `pfx` from `bs` in `O(|pfx|)` kernel steps using `Nat.beq` on byte values,
    returning `some rest` iff `bs = pfx ++ rest`. -/
@[expose] def dropBytesPfx : List UInt8 → List UInt8 → Option (List UInt8)
  | [], bs => some bs
  | p :: ps, b :: bs =>
    bif Nat.beq p.toBitVec.toFin.val b.toBitVec.toFin.val then dropBytesPfx ps bs else none
  | _ :: _, [] => none

theorem dropBytesPfx_nil (bs : List UInt8) : dropBytesPfx [] bs = some bs := rfl

theorem dropBytesPfx_append : ∀ (pfx rest : List UInt8),
    dropBytesPfx pfx (pfx ++ rest) = some rest
  | [], _ => rfl
  | p :: ps, rest => by
    simp only [List.cons_append, dropBytesPfx, Nat.beq_refl, Bool.cond_true]
    exact dropBytesPfx_append ps rest

/-- Linear-scan byte-keyed association lookup returning `default` when absent (`O(L)` kernel
    reduction via `u8ListEq`, zero `String.toByteArray` or `ByteArray.push`). -/
@[expose] def lookupBytes {α : Type} (entries : List (List UInt8 × α)) (default : α)
    (bs : List UInt8) : α :=
  match entries with
  | [] => default
  | (k, v) :: rest => bif u8ListEq bs k then v else lookupBytes rest default bs

theorem lookupBytes_nil {α : Type} (default : α) (bs : List UInt8) :
    lookupBytes ([] : List (List UInt8 × α)) default bs = default := rfl

theorem lookupBytes_cons {α : Type} (k : List UInt8) (v : α)
    (rest : List (List UInt8 × α)) (default : α) (bs : List UInt8) :
    lookupBytes ((k, v) :: rest) default bs =
      bif u8ListEq bs k then v else lookupBytes rest default bs := rfl

@[expose] def u8BytesListContains (bs : List UInt8) : List (List UInt8) → Bool
  | [] => false
  | x :: xs => u8ListBeq bs x || u8BytesListContains bs xs

@[expose] def StrBytesListEq : List String → List (List UInt8) → Prop
  | [], [] => True
  | s :: ss, bs :: bss => s.toByteArray.data.toList = bs ∧ StrBytesListEq ss bss
  | _, _ => False

theorem list_contains_str_of_bytes {s : String} {bs : List UInt8}
    (hs : s.toByteArray.data.toList = bs) :
    ∀ {ss : List String} {bss : List (List UInt8)},
      StrBytesListEq ss bss →
      ss.contains s = u8BytesListContains bs bss
  | [], [], _ => rfl
  | x :: xs, b :: bss, ⟨hx, hxs⟩ => by
    simp only [List.contains_cons, u8BytesListContains, str_beq_of_bytes hs hx,
      list_contains_str_of_bytes hs hxs]

end FastStrCore

/-! ## 2. Scalar, GOT, & `.bss` Address Congruence Wrappers -/

open FastElfCore (ParsedPtLoad fastPhdrMapsWithLoads)

theorem fastPhdrMapsWithLoadsFor_of_addr {eMachine : Nat} {hdrBytes : List (BitVec 8)}
    {ePhnum : Nat} {loads : List ParsedPtLoad}
    (hv : ParsedPhdrValidFor eMachine hdrBytes ePhnum loads)
    {fileOff : Nat} {vaddr v : BitVec 64} {len wantFlags forbidFlags : Nat}
    (haddr : vaddr = v)
    (h : fastPhdrMapsWithLoads loads fileOff v len wantFlags forbidFlags = true) :
    phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true := by
  rw [haddr]
  exact fastPhdrMapsWithLoadsFor_sound hv h

theorem fastPhdrMapsFileSliceFor_of_addr {eMachine : Nat} {hdrBytes : List (BitVec 8)}
    {ePhnum fileOff : Nat} {vaddr v : BitVec 64} {len wantFlags forbidFlags : Nat}
    (haddr : vaddr = v)
    (h : fastPhdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff v len wantFlags forbidFlags = true) :
    phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true := by
  rw [haddr]
  exact fastPhdrMapsFileSliceFor_sound h

theorem bytesLE8_eq_of_targetBase {slice : List (BitVec 8)} {pl : LinkPlacement}
    {tgt : TargetRef} {v : BitVec 64}
    (htgt : pl.targetBase tgt = v)
    (hslice : slice = AsmCore.Obj.bytesLE 8 v) :
    slice = AsmCore.Obj.bytesLE 8 (pl.targetBase tgt) := by
  rw [htgt]
  exact hslice

theorem bytesLE8_eq_of_symAddr {slice : List (BitVec 8)} {pl : LinkPlacement}
    {name : String} {weak : Bool} {v : BitVec 64}
    (hsym : pl.symAddr name = v)
    (hslice : slice = AsmCore.Obj.bytesLE 8 v) :
    slice = AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym name weak)) := by
  rw [LinkPlacement.targetBase, hsym]
  exact hslice

theorem bytesLE8_eq_of_atomAddr {slice : List (BitVec 8)} {pl : LinkPlacement}
    {id : AtomId} {secOff : Nat} {v : BitVec 64}
    (hatom : pl.atomAddr id = v)
    (hslice : slice = AsmCore.Obj.bytesLE 8 (v + BitVec.ofNat 64 secOff)) :
    slice = AsmCore.Obj.bytesLE 8 (pl.targetBase (.atom id secOff)) := by
  rw [LinkPlacement.targetBase, hatom]
  exact hslice

/-! ### Zero-Unfolding Bridge Lemmas for Relocation Simulation -/

theorem atomAddr_eq_of_val {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId} {v : BitVec 64}
    (h₁ : pl₁.atomAddr id₁ = v) (h₂ : pl₂.atomAddr id₂ = v) :
    pl₁.atomAddr id₁ = pl₂.atomAddr id₂ :=
  h₁.trans h₂.symm

theorem targetBase_sym_eq {pl₁ pl₂ : LinkPlacement} {name : String} {weak : Bool}
    {t₂ : TargetRef} {v : BitVec 64}
    (h₁ : pl₁.symAddr name = v) (h₂ : pl₂.targetBase t₂ = v) :
    pl₁.targetBase (.sym name weak) = pl₂.targetBase t₂ :=
  h₁.trans h₂.symm

theorem targetBase_atom_eq {pl₁ pl₂ : LinkPlacement} {id₁ : AtomId} {secOff : Nat}
    {t₂ : TargetRef} {v : BitVec 64}
    (h₁ : pl₁.atomAddr id₁ = v)
    (h₂ : pl₂.targetBase t₂ = v + BitVec.ofNat 64 secOff) :
    pl₁.targetBase (.atom id₁ secOff) = pl₂.targetBase t₂ := by
  rw [LinkPlacement.targetBase, h₁, h₂]

theorem isUndefWeakTarget_sym_eq {pl₁ pl₂ : LinkPlacement} {name : String}
    {t₂ : TargetRef} {b : Bool}
    (h₁ : pl₁.undefWeak name = b) (h₂ : pl₂.isUndefWeakTarget t₂ = b) :
    pl₁.isUndefWeakTarget (.sym name true) = pl₂.isUndefWeakTarget t₂ :=
  h₁.trans h₂.symm

theorem gotSlot_eq_of_val {pl₁ pl₂ : LinkPlacement} {t₁ t₂ : TargetRef} {v : BitVec 64}
    (h₁ : pl₁.gotSlot t₁ = v) (h₂ : pl₂.gotSlot t₂ = v) :
    pl₁.gotSlot t₁ = pl₂.gotSlot t₂ :=
  h₁.trans h₂.symm

theorem veneerAt_eq_of_val {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId} {off₁ off₂ : Nat}
    {v : Option (BitVec 64)}
    (h₁ : pl₁.veneerAt id₁ off₁ = v) (h₂ : pl₂.veneerAt id₂ off₂ = v) :
    pl₁.veneerAt id₁ off₁ = pl₂.veneerAt id₂ off₂ :=
  h₁.trans h₂.symm

theorem relaxTargetEq_of_eq {t₁ t₁' t₂ t₂' : TargetRef} {b : Bool}
    (h₁ : (t₁ == t₁') = b) (h₂ : (t₂ == t₂') = b) :
    (t₁ == t₁') = (t₂ == t₂') :=
  h₁.trans h₂.symm

theorem fastCheckBssAtomWithLoadsFor_of_addr {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValidFor arch.eMachine hdrBytes ePhnum loads)
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hbase : pl.atomAddr (arch.dataId atom) = base)
    (h : fastCheckBssAtomWithLoadsFor arch loads
          (arch.withDataIdRelocs atom ⟨"", 0⟩ (arch.dataRelocs atom))
          { atomAddr := fun _ => base } = true) :
    checkPhdrBssDataAtomFor arch hdrBytes atom pl = true := by
  have h2 := fastCheckBssAtomWithLoadsFor_sound (arch := arch) hv h
  unfold checkPhdrBssDataAtomFor at h2 ⊢
  dsimp only at h2 ⊢
  rw [arch.dataKind_withDataIdRelocs, arch.dataAlign_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs] at h2
  rw [hbase]
  exact h2

theorem fastCheckPhdrBssDataAtomFor_of_addr {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hbase : pl.atomAddr (arch.dataId atom) = base)
    (h : fastCheckPhdrBssDataAtomFor arch hdrBytes
          (arch.withDataIdRelocs atom ⟨"", 0⟩ (arch.dataRelocs atom))
          { atomAddr := fun _ => base } = true) :
    checkPhdrBssDataAtomFor arch hdrBytes atom pl = true := by
  have h2 := fastCheckPhdrBssDataAtomFor_sound h
  unfold checkPhdrBssDataAtomFor at h2 ⊢
  dsimp only at h2 ⊢
  rw [arch.dataKind_withDataIdRelocs, arch.dataAlign_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs] at h2
  rw [hbase]
  exact h2

/-! ## 3. Architecture-Neutral Data-Atom Relocation Simulation & Congruence -/

/-- Pointwise relocation-equivalence between `rs₁` under `pl₁` and `rs₂` under `pl₂` for data
    atoms (offsets, kinds, addends, and resolved target base addresses agree). -/
@[expose] def DataRelocsSimFor {RK : Type} (arch : RelocArch RK) (pl₁ pl₂ : LinkPlacement) :
    List arch.RelocSite → List arch.RelocSite → Prop
  | [], [] => True
  | r₁ :: rs₁, r₂ :: rs₂ =>
    arch.relOffset r₁ = arch.relOffset r₂ ∧
    arch.relKind r₁ = arch.relKind r₂ ∧
    arch.relAddend r₁ = arch.relAddend r₂ ∧
    pl₁.targetBase (arch.relTarget r₁) = pl₂.targetBase (arch.relTarget r₂) ∧
    DataRelocsSimFor arch pl₁ pl₂ rs₁ rs₂
  | _, _ => False

private theorem relocSiteAtFor_dataRelocsSimFor {RK : Type} {arch : RelocArch RK}
    {pl₁ pl₂ : LinkPlacement} (off : Nat) :
    ∀ {rs₁ rs₂ : List arch.RelocSite}, DataRelocsSimFor arch pl₁ pl₂ rs₁ rs₂ →
      match relocSiteAtFor arch rs₁ off, relocSiteAtFor arch rs₂ off with
      | none, none => True
      | some r₁, some r₂ =>
        arch.relOffset r₁ = arch.relOffset r₂ ∧
        arch.relKind r₁ = arch.relKind r₂ ∧
        arch.relAddend r₁ = arch.relAddend r₂ ∧
        pl₁.targetBase (arch.relTarget r₁) = pl₂.targetBase (arch.relTarget r₂)
      | _, _ => False
  | [], [], _ => trivial
  | r₁ :: rs₁, r₂ :: rs₂, ⟨hoff, hkind, hadd, htgt, hrest⟩ => by
    unfold relocSiteAtFor
    simp only [List.find?_cons, hoff]
    cases (arch.relOffset r₂ == off)
    · exact relocSiteAtFor_dataRelocsSimFor off hrest
    · exact ⟨hoff, hkind, hadd, htgt⟩

private theorem dataAtomRealizesBytesFor_congr {RK : Type} (arch : RelocArch RK)
    {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {base : BitVec 64}
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂) :
    ∀ (fuel off : Nat) (ar sr : List (BitVec 8)),
      dataAtomRealizesBytesFor arch atom pl₁ base fuel off ar sr =
        dataAtomRealizesBytesFor arch (arch.withDataIdRelocs atom id₂ rs₂) pl₂ base fuel off ar sr
  | 0, _, _, _ => by
    unfold dataAtomRealizesBytesFor
    rw [arch.dataSize_withDataIdRelocs]
  | fuel + 1, off, ar, sr => by
    unfold dataAtomRealizesBytesFor
    dsimp only
    rw [arch.dataSize_withDataIdRelocs, arch.dataRelocs_withDataIdRelocs]
    split
    · rfl
    · have hsite := relocSiteAtFor_dataRelocsSimFor off hrel
      cases h1 : relocSiteAtFor arch (arch.dataRelocs atom) off with
      | none =>
        cases h2 : relocSiteAtFor arch rs₂ off with
        | none =>
          simp only [dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel fuel (off + 1) ar.tail sr.tail]
        | some _ =>
          rw [h1, h2] at hsite; exact False.elim hsite
      | some r₁ =>
        cases h2 : relocSiteAtFor arch rs₂ off with
        | none =>
          rw [h1, h2] at hsite; exact False.elim hsite
        | some r₂ =>
          rw [h1, h2] at hsite
          rcases hsite with ⟨_, hkind, hadd, htgt⟩
          have hres : pl₁.resolveTarget (arch.relTarget r₁) (arch.relAddend r₁) =
              pl₂.resolveTarget (arch.relTarget r₂) (arch.relAddend r₂) := by
            unfold LinkPlacement.resolveTarget
            rw [htgt, hadd]
          dsimp only
          rw [hres, hkind]
          cases arch.dataRelocClass (arch.relKind r₂) with
          | abs64 =>
            simp only [dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel fuel (off + 8) (ar.drop 8) (sr.drop 8)]
          | abs32 =>
            simp only [dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel fuel (off + 4) (ar.drop 4) (sr.drop 4)]
          | prel32 =>
            simp only [dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel fuel (off + 4) (ar.drop 4) (sr.drop 4)]
          | none => rfl

theorem dataAtomRealizesSliceFor_congr {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr (arch.dataId atom) = pl₂.atomAddr id₂)
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂) :
    dataAtomRealizesSliceFor arch atom pl₁ slice =
      dataAtomRealizesSliceFor arch (arch.withDataIdRelocs atom id₂ rs₂) pl₂ slice := by
  unfold dataAtomRealizesSliceFor
  dsimp only
  rw [arch.dataId_withDataIdRelocs, arch.dataAlign_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs, arch.dataBytes_withDataIdRelocs,
    hbase, dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel]

theorem fastDataAtomRealizesSliceFor_of_sim {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr (arch.dataId atom) = pl₂.atomAddr id₂)
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂)
    (h : fastDataAtomRealizesSliceFor arch (arch.withDataIdRelocs atom id₂ rs₂) pl₂ slice = true) :
    dataAtomRealizesSliceFor arch atom pl₁ slice = true := by
  rw [dataAtomRealizesSliceFor_congr hbase hrel]
  exact fastDataAtomRealizesSliceFor_sound h

theorem fastCheckRODataAtomWithLoadsFor_of_sim {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValidFor arch.eMachine hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr (arch.dataId atom) = pl₂.atomAddr id₂)
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂)
    (h : fastCheckRODataAtomWithLoadsFor arch loads fileOff
          (arch.withDataIdRelocs atom id₂ rs₂) pl₂ slice = true) :
    checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl₁ slice = true := by
  have h2 := fastCheckRODataAtomWithLoadsFor_sound hv h
  unfold checkPhdrSliceRODataAtomFor at h2 ⊢
  dsimp only at h2 ⊢
  rw [arch.dataKind_withDataIdRelocs, arch.dataId_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs] at h2
  rw [hbase, dataAtomRealizesSliceFor_congr hbase hrel]
  exact h2

theorem fastCheckPhdrSliceRODataAtomFor_of_sim {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr (arch.dataId atom) = pl₂.atomAddr id₂)
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂)
    (h : fastCheckPhdrSliceRODataAtomFor arch hdrBytes fileOff
          (arch.withDataIdRelocs atom id₂ rs₂) pl₂ slice = true) :
    checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl₁ slice = true := by
  have h2 := fastCheckPhdrSliceRODataAtomFor_sound h
  unfold checkPhdrSliceRODataAtomFor at h2 ⊢
  dsimp only at h2 ⊢
  rw [arch.dataKind_withDataIdRelocs, arch.dataId_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs] at h2
  rw [hbase, dataAtomRealizesSliceFor_congr hbase hrel]
  exact h2

/-! ## 4. `noDeadSymTarget` / `noDeadSymRelocsFor` Linear-Time Lemmas -/

theorem noDeadSymTarget_sym_of_bytesCore {dead : List String} {deadBytes : List (List UInt8)}
    {s : String} {bs : List UInt8} {weak : Bool}
    (hdead : FastStrCore.StrBytesListEq dead deadBytes)
    (hs : s.toByteArray.data.toList = bs)
    (hnot : FastStrCore.u8BytesListContains bs deadBytes = false) :
    noDeadSymTarget dead (.sym s weak) = true := by
  unfold noDeadSymTarget
  dsimp only
  rw [FastStrCore.list_contains_str_of_bytes hs hdead, hnot]
  rfl

theorem noDeadSymRelocsFor_nil {RK : Type} (arch : RelocArch RK) (dead : List String) :
    noDeadSymRelocsFor arch dead [] = true := rfl

theorem noDeadSymRelocsFor_cons {RK : Type} {arch : RelocArch RK} {dead : List String}
    {r : arch.RelocSite} {rs : List arch.RelocSite}
    (hr : noDeadSymTarget dead (arch.relTarget r) = true)
    (hrs : noDeadSymRelocsFor arch dead rs = true) :
    noDeadSymRelocsFor arch dead (r :: rs) = true := by
  unfold noDeadSymRelocsFor at hrs ⊢
  simp only [List.all_cons, hr, hrs, Bool.and_self]

/-! ## 5. MetaM `O(L)` String Proof Builders & `fast_pl` Tactic -/

section MetaHelpers
open Lean Meta Elab Tactic

/-- Construct a `List Nat` expression for the UTF-8 bytes of `s`. -/
meta def mkNatListExpr (ns : List Nat) : Expr :=
  ns.foldr
    (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkRawNatLit n) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))

/-- Construct a `List Char` expression for `s.toList`. -/
meta def mkCharListExpr (cs : List Char) : Expr :=
  cs.foldr
    (fun c acc =>
      let cExpr := mkApp (mkConst ``Char.ofNat) (mkRawNatLit c.val.toNat)
      mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Char) cExpr acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Char))

/-- Build `(bsExpr, proof)` where `proof : sExpr.toByteArray.data.toList = bsExpr` checks in `O(L)`
    kernel time via `FastStrCore.str_toByteArray_toList_of_asciiNats` (ASCII fast path) or
    `FastStrCore.str_toByteArray_toList_of_chars` (general UTF-8). -/
meta def mkFastStrBytesEq (sExpr : Expr) (s : String) : Expr × Expr :=
  let bytes := s.toUTF8.data.toList
  let isAscii := bytes.all (fun b => b.toNat < 128)
  if isAscii then
    let nsExpr := mkNatListExpr (bytes.map (·.toNat))
    let bsExpr := mkApp (mkConst ``FastStrCore.asciiNatsToUInt8) nsExpr
    let boolTrue := mkConst ``Bool.true
    let reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) boolTrue
    let reflStr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``String) sExpr
    let prf := mkApp4 (mkConst ``FastStrCore.str_toByteArray_toList_of_asciiNats)
      sExpr nsExpr reflTrue reflStr
    (bsExpr, prf)
  else
    let csExpr := mkCharListExpr s.toList
    let bsExpr := mkApp4 (mkConst ``List.flatMap [Level.zero, Level.zero])
      (mkConst ``Char) (mkConst ``UInt8) (mkConst ``String.utf8EncodeChar) csExpr
    let reflStr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``String) sExpr
    let prf := mkApp3 (mkConst ``FastStrCore.str_toByteArray_toList_of_chars) sExpr csExpr reflStr
    (bsExpr, prf)

/-- Build `(csExpr, proof)` where `proof : sExpr = String.ofList csExpr` checks in `O(L)` kernel
    time via `Eq.refl`. -/
meta def mkFastStrOfListEq (sExpr : Expr) (s : String) : Expr × Expr :=
  let csExpr := mkCharListExpr s.toList
  let reflStr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``String) sExpr
  (csExpr, reflStr)

/-- Return `true` if `e` contains an unreduced branch or `BEq`/lookup call that could trigger
    slow `String.toByteArray` reduction if passed blindly to `whnf`. -/
private meta def exprHasUnreducedBranchOrBeq (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub.getAppFn.constName? with
    | some nm =>
      nm == ``ite || nm == ``dite || nm == ``cond || nm == ``BEq.beq ||
      nm == ``List.contains || nm == ``List.elem ||
      nm == `AtomSep.ObjLink.lookupOrId || nm == `AtomSep.ObjLink.lookupOr ||
      nm == `AtomSep.ObjLink.lookupAtomShift
    | none => false).isSome

/-- Return `true` if a closed `Bool` condition still contains a raw `String` operation
    (as opposed to already-rewritten `FastStrCore` byte comparisons). -/
private meta def exprContainsSlowStringOp (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .lit (.strVal _) => true
    | _ =>
      match sub.getAppFn.constName? with
      | some nm =>
        nm == ``String || nm == ``String.toByteArray || nm == ``String.ofList ||
        nm == `String.beq || nm == ``String.decEq || nm == ``BEq.beq
      | none => false).isSome

/-- Extract a concrete `String` value from a literal or closed definition without reducing
    `String.toByteArray`. -/
meta def evalClosedStringLit? (e : Expr) : MetaM (Option String) := do
  match e.cleanupAnnotations with
  | .lit (.strVal s) => return some s
  | _ =>
    if exprHasUnreducedBranchOrBeq e then return none
    let e' ← whnf e
    match e'.cleanupAnnotations with
    | .lit (.strVal s) => return some s
    | _ => return none

/-- Extract the `Array` argument of `Array.toList` or `Expr.proj ``Array 0`. -/
meta def extractArrayToListArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Array.toList 2 then some e.appArg!
  else match e with
    | .proj ``Array 0 arr => some arr
    | _ => none

/-- Extract the `ByteArray` argument of `ByteArray.data` or `Expr.proj ``ByteArray 0`. -/
meta def extractByteArrayDataArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``ByteArray.data 1 then some e.appArg!
  else match e with
    | .proj ``ByteArray 0 ba => some ba
    | _ => none

/-- Extract the `String` argument of `String.toByteArray` or `Expr.proj ``String 0`. -/
meta def extractStringToByteArrayArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``String.toByteArray 1 then some e.appArg!
  else match e with
    | .proj ``String 0 s => some s
    | _ => none

/-- Extract the `String` expression `s` from `s.toByteArray.data.toList` (handling both
    constant applications and `Expr.proj` structure projections). -/
meta def matchStrBytesToList? (e : Expr) : MetaM (Option (Expr × String)) := do
  if let some arr := extractArrayToListArg? e then
    if let some ba := extractByteArrayDataArg? arr then
      if let some sExpr := extractStringToByteArrayArg? ba then
        if let some s ← evalClosedStringLit? sExpr then
          return some (sExpr, s)
  return none

/-- Extract the `LinkPlacement` receiver from `pl.<field> ...` (handling both `Expr.proj`
    and `LinkPlacement.<field>` constant applications). -/
meta def extractLinkPlacementReceiver? (e : Expr) : Option Expr :=
  let fn := e.getAppFn
  match fn with
  | .proj ``LinkPlacement _ pl => some pl
  | _ =>
    if fn.isConstOf ``LinkPlacement.symAddr ||
       fn.isConstOf ``LinkPlacement.atomAddr ||
       fn.isConstOf ``LinkPlacement.undefWeak ||
       fn.isConstOf ``LinkPlacement.gotSlot ||
       fn.isConstOf ``LinkPlacement.veneerAt then
      e.getAppArgs[0]?
    else none

/-- Unfold `constName` inside `e` via `Meta.unfold` (works on `private` and scoped constants). -/
meta def unfoldConstInExpr (e : Expr) (constName : Name) : MetaM Expr := do
  let r ← Meta.unfold e constName
  return r.expr

/-- Strip leading `AtomId.unit` / `CodeAtomFor.id` / `ObjDataAtomFor.id` (and alias) projections
    to locate an underlying atom or `AtomId` constant. -/
private meta def peelAtomUnitProj (sRaw : Expr) : Expr := Id.run do
  let mut s := sRaw
  while s.isApp || s.isProj do
    if s.isAppOfArity ``AtomId.unit 1 ||
       s.isAppOfArity ``CodeAtomFor.id 2 ||
       s.isAppOfArity ``ObjDataAtomFor.id 2 ||
       s.isAppOfArity `AtomSep.ObjLink.CodeAtom.id 1 ||
       s.isAppOfArity `AtomSep.ObjLink.ObjDataAtom.id 1 then
      s := s.appArg!
    else match s with
      | .proj ``AtomId 0 inner => s := inner
      | .proj ``CodeAtomFor 0 inner => s := inner
      | .proj ``ObjDataAtomFor 0 inner => s := inner
      | .proj `AtomSep.ObjLink.CodeAtom 0 inner => s := inner
      | .proj `AtomSep.ObjLink.ObjDataAtom 0 inner => s := inner
      | _ => break
  return s

/-- Replace every syntactic occurrence of `target` in `e` with `replacement`. -/
private meta partial def replaceExactSubexpr (e target replacement : Expr) : Expr × Bool :=
  if e == target then
    (replacement, true)
  else
    match e with
    | .app f a =>
      let (f', bf) := replaceExactSubexpr f target replacement
      let (a', ba) := replaceExactSubexpr a target replacement
      if bf || ba then (mkApp f' a', true) else (e, false)
    | .lam nm ty b bi =>
      let (ty', bt) := replaceExactSubexpr ty target replacement
      let (b', bb) := replaceExactSubexpr b target replacement
      if bt || bb then (.lam nm ty' b' bi, true) else (e, false)
    | .letE nm ty v b nd =>
      let (ty', bt) := replaceExactSubexpr ty target replacement
      let (v', bv) := replaceExactSubexpr v target replacement
      let (b', bb) := replaceExactSubexpr b target replacement
      if bt || bv || bb then (.letE nm ty' v' b' nd, true) else (e, false)
    | .proj tn idx s =>
      let (s', bs) := replaceExactSubexpr s target replacement
      if bs then (.proj tn idx s', true) else (e, false)
    | .mdata m b =>
      let (b', bb) := replaceExactSubexpr b target replacement
      if bb then (.mdata m b', true) else (e, false)
    | _ => (e, false)

/-- Locate the first closed `s.toByteArray.data.toList` subexpression inside `e` (including nested
    inside `dropBytesPfx` / `lookupBytes` / `match` bodies). -/
private meta def findNestedStrBytesToList? (e : Expr) : MetaM (Option (Expr × Expr × String)) := do
  let ref : IO.Ref (Option (Expr × Expr × String)) ← IO.mkRef none
  let _ ← Meta.forEachExpr e fun sub => do
    if (← ref.get).isSome then return
    if !sub.hasLooseBVars then
      if let some (sExpr, s) ← matchStrBytesToList? sub then
        ref.set (some (sub, sExpr, s))
  ref.get

/-- Build an `O(L)` equality proof `e = fnBytes (FastStrCore.asciiNatsToUInt8 ...)` for a concrete
    `LinkPlacement` field application `e` (`pl.symAddr s`, `pl.atomAddr id`, `pl.undefWeak s`,
    `pl.gotSlot t`, `pl.veneerAt id off`) whose unfolded body (through multi-layer non-branching
    wrappers such as `pullPlacement0` / `rebindPlSym` / `{ basePl with ... }`) applies a byte
    function (`fnBytes`, `dropBytesPfx`, `lookupBytes`, etc.) to `s.toByteArray.data.toList`.
    Returns `none` if an unreduced branching wrapper (`ite`/`BEq.beq`/`lookupOrId`) is encountered
    so `unfoldPlFieldsInGoal` rewrites branches explicitly in `O(L)` without kernel
    `String.toByteArray` reduction. -/
meta def mkFastPlFieldRewrite? (e : Expr) : MetaM (Option Expr) := do
  let findBytesApp (cur : Expr) : MetaM (Option (Expr × Expr × String)) := do
    if let .app fn arg := cur then
      if let some (sExpr, s) ← matchStrBytesToList? arg then
        return some (fn, sExpr, s)
      if !exprHasUnreducedBranchOrBeq arg then
        let arg' ← withTransparency .reducible (whnf arg)
        if let some (sExpr, s) ← matchStrBytesToList? arg' then
          return some (fn, sExpr, s)
    return none
  let orig ← instantiateMVars e
  let mut cur := orig
  let mut unfoldedAny := false
  for _ in [0:12] do
    if (← findBytesApp cur).isSome then break
    if exprHasUnreducedBranchOrBeq cur then return none
    let some plE := extractLinkPlacementReceiver? cur | break
    let .const plName _ := plE.getAppFn | break
    let next ← unfoldConstInExpr cur plName
    let next ← withTransparency .reducible (whnf next)
    if next == cur then break
    cur := next
    unfoldedAny := true
    if cur.isApp && (← findBytesApp cur).isNone then
      if let some cName := cur.getAppFn.constName? then
        if cName.componentsRev.head?.any (fun s => s.toString.startsWith "match_") then
          cur ← unfoldConstInExpr cur cName
          cur ← withTransparency .reducible (whnf cur)
  if !unfoldedAny then return none
  if exprHasUnreducedBranchOrBeq cur then return none
  if let .app fn arg := cur then
    if (← findBytesApp cur).isNone then
      if let some sRaw := extractStringToByteArrayArg? arg then
        let s := peelAtomUnitProj sRaw
        if let .const cName _ := s.getAppFn then
          if cName != ``String.ofList && cName != ``String.ofByteArray then
            let arg' ← unfoldConstInExpr arg cName
            cur := mkApp fn arg'
  if let some (fnBytes, sExpr, s) ← findBytesApp cur then
    let (bsExpr, hBytes) := mkFastStrBytesEq sExpr s
    let prf ← mkCongrArg fnBytes hBytes
    let rhs := mkApp fnBytes bsExpr
    let eqTy ← mkEq orig rhs
    return some (mkApp2 (mkConst ``id [Level.zero]) eqTy prf)
  -- Fallback: nested `s.toByteArray.data.toList` inside byte-dispatch bodies (e.g. `dropBytesPfx` + `lookupBytes`)
  if let some (bytesSub, sExpr, s) ← findNestedStrBytesToList? cur then
    let (bsExpr, hBytes) := mkFastStrBytesEq sExpr s
    let listU8Ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``UInt8)
    let valTy ← whnf (← inferType cur)
    let u ← getLevel valTy
    let (fnLam, rhs) ← withLocalDeclD `_bs listU8Ty fun z => do
      let (bodyZ, _) := replaceExactSubexpr cur bytesSub z
      let fnLam ← mkLambdaFVars #[z] bodyZ
      let rhs := bodyZ.replaceFVar z bsExpr
      Pure.pure (fnLam, rhs)
    let prf := mkAppN (mkConst ``congrArg [Level.one, u])
      #[listU8Ty, valTy, bytesSub, bsExpr, fnLam, hBytes]
    let eqTy ← mkEq orig rhs
    return some (mkApp2 (mkConst ``id [Level.zero]) eqTy prf)
  return none

/-- Rewrite concrete `LinkPlacement` field applications in the goal to their string-free
    `fnBytes (FastStrCore.asciiNatsToUInt8 ...)` form without unfolding `pl` inside surrounding
    wrappers. -/
meta def rewriteGoalPlFields (mvarId : MVarId) : MetaM MVarId := do
  let mut cur := mvarId
  for _ in [0:64] do
    let tgt ← instantiateMVars (← cur.getType)
    let found? ← cur.withContext do
      let ref : IO.Ref (Option Expr) ← IO.mkRef none
      let _ ← Meta.forEachExpr tgt fun e => do
        if (← ref.get).isSome then return
        if let some plE := extractLinkPlacementReceiver? e then
          if plE.getAppFn.isConst then
            if let some hEq ← mkFastPlFieldRewrite? e then
              ref.set (some hEq)
      ref.get
    match found? with
    | none => break
    | some hEq =>
      let r ← cur.rewrite tgt hEq
      cur ← cur.replaceTargetEq r.eNew r.eqProof
  return cur

/-- Build an `O(L)` proof of `lhs = rhs` when `lhs` unfolds to `f (s.toByteArray.data.toList)`
    for a concrete string literal `s`. -/
meta def mkFastPlFieldEq? (lhs rhs : Expr) : MetaM (Option Expr) := do
  let some hEq ← mkFastPlFieldRewrite? lhs | return none
  let some (_, _, midRhs) := (← inferType hEq).eq? | return none
  if ← isDefEq midRhs rhs then
    let expected ← mkEq lhs rhs
    return some (mkApp2 (mkConst ``id [Level.zero]) expected hEq)
  return none

/-- Rewrite every occurrence of `s.toByteArray.data.toList` for concrete string literals `s` inside
    the goal using `mkFastStrBytesEq` (`O(L)` kernel time, zero `ByteArray.push` reduction). -/
meta def rewriteGoalStrBytes (mvarId : MVarId) : MetaM MVarId := do
  let mut cur := mvarId
  let mut seen : Std.HashSet String := {}
  for _ in [0:128] do
    let tgt ← instantiateMVars (← cur.getType)
    let found? ← cur.withContext do
      let ref : IO.Ref (Option (Expr × String)) ← IO.mkRef none
      let _ ← Meta.forEachExpr tgt fun e => do
        if (← ref.get).isSome then return
        if let some (sExpr, s) ← matchStrBytesToList? e then
          if !seen.contains s then
            ref.set (some (sExpr, s))
      ref.get
    match found? with
    | none => break
    | some (sExpr, s) =>
      seen := seen.insert s
      let (_bsExpr, hBytes) := mkFastStrBytesEq sExpr s
      let r ← cur.rewrite tgt hBytes
      cur ← cur.replaceTargetEq r.eNew r.eqProof
  return cur

/-- Local proof cache for `s.toByteArray.data.toList = bsExpr` bindings shared across a
    multi-branch `String` `match`/`ite`/`dite`/`cond` chain so each repeated scrutinee string is
    kernel-checked at most ONCE. -/
private meta abbrev StrBytesProofMap := Std.HashMap Expr (Expr × Expr)

private meta def mkStrBytesEqType (sExpr bsExpr : Expr) : Expr :=
  let listU8Ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``UInt8)
  let lhs := mkApp2 (mkConst ``Array.toList [Level.zero]) (mkConst ``UInt8)
    (mkApp (mkConst ``ByteArray.data) (mkApp (mkConst ``String.toByteArray) sExpr))
  mkApp3 (mkConst ``Eq [Level.one]) listU8Ty lhs bsExpr

/-- Evaluate one `ite` / `dite` / `cond` step whose condition compares closed `String`,
    `TargetRef`, or `AtomId` values, short-circuiting immediately to the taken branch (`O(L)`
    kernel proof via `FastStrCore`, zero `String.toByteArray` reduction). -/
private meta def reduceSingleStrBranchStep? (e : Expr) (cache : StrBytesProofMap) :
    MetaM (Option (Expr × Expr)) := do
  let getBytes (sE : Expr) (s : String) : Expr × Expr :=
    match cache.get? sE with
    | some pair => pair
    | none => mkFastStrBytesEq sE s
  let mkBoolRefl (b : Bool) : Expr :=
    let rhs := if b then mkConst ``Bool.true else mkConst ``Bool.false
    mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) rhs
  let mkBoolBeqEq (beqExpr : Expr) (b : Bool) (hStep : Expr) : Expr :=
    let rhs := if b then mkConst ``Bool.true else mkConst ``Bool.false
    let eqTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) beqExpr rhs
    mkApp2 (mkConst ``id [Level.zero]) eqTy hStep
  -- Helper: evaluate a `BEq.beq` condition on `String` / `TargetRef` / `AtomId` into `(bVal, hCond : beqExpr = bVal)`.
  let evalStrBeq? (beqE : Expr) : MetaM (Option (Bool × Expr)) := do
    let c := beqE.cleanupAnnotations
    unless c.isAppOfArity ``BEq.beq 4 do return none
    let args := c.getAppArgs
    if args[0]!.cleanupAnnotations.isConstOf ``String then
      if let (some s1, some s2) := (← evalClosedStringLit? args[2]!, ← evalClosedStringLit? args[3]!) then
        let bVal := s1 == s2
        if args[2]! == args[3]! then
          let h := ← mkAppOptM ``beq_self_eq_true #[some (mkConst ``String), none, none, some args[2]!]
          return some (true, h)
        let (bs1, h1) := getBytes args[2]! s1
        let (bs2, h2) := getBytes args[3]! s2
        let hRaw := mkAppN (mkConst ``FastStrCore.str_beq_of_bytes) #[args[2]!, args[3]!, bs1, bs2, h1, h2]
        return some (bVal, mkBoolBeqEq c bVal hRaw)
    else if args[0]!.cleanupAnnotations.isConstOf ``TargetRef then
      if !exprHasUnreducedBranchOrBeq args[2]! && !exprHasUnreducedBranchOrBeq args[3]! then
        let lhsW ← whnf args[2]!
        let rhsW ← whnf args[3]!
        if lhsW.isAppOfArity ``TargetRef.sym 2 && rhsW.isAppOfArity ``TargetRef.sym 2 then
          let s1E := lhsW.appFn!.appArg!; let w1E := lhsW.appArg!
          let s2E := rhsW.appFn!.appArg!; let w2E := rhsW.appArg!
          if let (some s1, some s2) := (← evalClosedStringLit? s1E, ← evalClosedStringLit? s2E) then
            let w1W ← whnf w1E; let w2W ← whnf w2E
            let w1? := if w1W.isConstOf ``Bool.true then some true else if w1W.isConstOf ``Bool.false then some false else none
            let w2? := if w2W.isConstOf ``Bool.true then some true else if w2W.isConstOf ``Bool.false then some false else none
            if let (some b1, some b2) := (w1?, w2?) then
              let bVal := (s1 == s2) && (b1 == b2)
              let (bs1, h1) := getBytes s1E s1
              let (bs2, h2) := getBytes s2E s2
              let hRaw := mkAppN (mkConst ``FastStrCore.targetRef_beq_sym_of_bytes)
                #[s1E, s2E, w1E, w2E, bs1, bs2, h1, h2]
              return some (bVal, mkBoolBeqEq c bVal hRaw)
        else if lhsW.isAppOfArity ``TargetRef.atom 2 && rhsW.isAppOfArity ``TargetRef.atom 2 then
          let id1W ← whnf lhsW.appFn!.appArg!; let o1W ← whnf lhsW.appArg!
          let id2W ← whnf rhsW.appFn!.appArg!; let o2W ← whnf rhsW.appArg!
          if id1W.isAppOfArity ``AtomId.mk 2 && id2W.isAppOfArity ``AtomId.mk 2 then
            let u1E := id1W.appFn!.appArg!; let i1W ← whnf id1W.appArg!
            let u2E := id2W.appFn!.appArg!; let i2W ← whnf id2W.appArg!
            if let (some u1, some u2, some i1, some i2, some o1, some o2) :=
                (← evalClosedStringLit? u1E, ← evalClosedStringLit? u2E,
                 i1W.rawNatLit?, i2W.rawNatLit?, o1W.rawNatLit?, o2W.rawNatLit?) then
              let bVal := (u1 == u2) && (i1 == i2) && (o1 == o2)
              let (bs1, h1) := getBytes u1E u1
              let (bs2, h2) := getBytes u2E u2
              let hRaw := mkAppN (mkConst ``FastStrCore.targetRef_beq_atom_of_bytes)
                #[u1E, u2E, id1W.appArg!, id2W.appArg!, lhsW.appArg!, rhsW.appArg!, bs1, bs2, h1, h2]
              return some (bVal, mkBoolBeqEq c bVal hRaw)
        else if lhsW.isAppOfArity ``TargetRef.sym 2 && rhsW.isAppOfArity ``TargetRef.atom 2 then
          let hRaw := mkApp4 (mkConst ``FastStrCore.targetRef_beq_sym_atom)
            lhsW.appFn!.appArg! lhsW.appArg! rhsW.appFn!.appArg! rhsW.appArg!
          return some (false, mkBoolBeqEq c false hRaw)
        else if lhsW.isAppOfArity ``TargetRef.atom 2 && rhsW.isAppOfArity ``TargetRef.sym 2 then
          let hRaw := mkApp4 (mkConst ``FastStrCore.targetRef_beq_atom_sym)
            lhsW.appFn!.appArg! lhsW.appArg! rhsW.appFn!.appArg! rhsW.appArg!
          return some (false, mkBoolBeqEq c false hRaw)
    else if args[0]!.cleanupAnnotations.isConstOf ``AtomId then
      if !exprHasUnreducedBranchOrBeq args[2]! && !exprHasUnreducedBranchOrBeq args[3]! then
        let lhsW ← whnf args[2]!
        let rhsW ← whnf args[3]!
        if lhsW.isAppOfArity ``AtomId.mk 2 && rhsW.isAppOfArity ``AtomId.mk 2 then
          let u1E := lhsW.appFn!.appArg!; let i1W ← whnf lhsW.appArg!
          let u2E := rhsW.appFn!.appArg!; let i2W ← whnf rhsW.appArg!
          if let (some u1, some u2, some i1, some i2) :=
              (← evalClosedStringLit? u1E, ← evalClosedStringLit? u2E, i1W.rawNatLit?, i2W.rawNatLit?) then
            let bVal := (u1 == u2) && (i1 == i2)
            let (bs1, h1) := getBytes u1E u1
            let (bs2, h2) := getBytes u2E u2
            let hRaw := mkAppN (mkConst ``FastStrCore.atomId_beq_of_bytes)
              #[u1E, u2E, lhsW.appArg!, rhsW.appArg!, bs1, bs2, h1, h2]
            return some (bVal, mkBoolBeqEq c bVal hRaw)
    return none
  let c := e.cleanupAnnotations
  if c.hasLooseBVars then return none
  if c.isAppOfArity ``ite 5 then
    let args := c.getAppArgs
    let prop := args[1]!.cleanupAnnotations
    if let some (eqTy, lhs, rhs) := prop.eq? then
      if eqTy.cleanupAnnotations.isConstOf ``String then
        if let (some s1, some s2) := (← evalClosedStringLit? lhs, ← evalClosedStringLit? rhs) then
          let u ← getLevel args[0]!
          if s1 == s2 then
            let hEq ←
              if lhs == rhs then
                Pure.pure (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``String) lhs)
              else
                let (bs1, h1) := getBytes lhs s1
                let (bs2, h2) := getBytes rhs s2
                Pure.pure (mkAppN (mkConst ``FastStrCore.str_eq_of_bytes)
                  #[lhs, rhs, bs1, bs2, h1, h2, mkBoolRefl true])
            let prf := mkAppN (mkConst ``FastStrCore.ite_eq_true_of_eq [u])
              #[args[0]!, prop, args[2]!, args[3]!, args[4]!, hEq]
            return some (args[3]!, prf)
          else
            let (bs1, h1) := getBytes lhs s1
            let (bs2, h2) := getBytes rhs s2
            let hNe := mkAppN (mkConst ``FastStrCore.str_ne_of_bytes)
              #[lhs, rhs, bs1, bs2, h1, h2, mkBoolRefl false]
            let prf := mkAppN (mkConst ``FastStrCore.ite_eq_false_of_not [u])
              #[args[0]!, prop, args[2]!, args[3]!, args[4]!, hNe]
            return some (args[4]!, prf)
      else if eqTy.cleanupAnnotations.isConstOf ``Bool && rhs.cleanupAnnotations.isConstOf ``Bool.true then
        if let some (bVal, hCond) ← evalStrBeq? lhs then
          let u ← getLevel args[0]!
          let lem := if bVal then ``FastStrCore.ite_bool_eq_true else ``FastStrCore.ite_bool_eq_false
          let prf := mkAppN (mkConst lem [u]) #[args[0]!, lhs, args[2]!, args[3]!, args[4]!, hCond]
          return some (if bVal then args[3]! else args[4]!, prf)
  else if c.isAppOfArity ``dite 5 then
    let args := c.getAppArgs
    let prop := args[1]!.cleanupAnnotations
    if let some (eqTy, lhs, rhs) := prop.eq? then
      if eqTy.cleanupAnnotations.isConstOf ``String then
        if let (some s1, some s2) := (← evalClosedStringLit? lhs, ← evalClosedStringLit? rhs) then
          let u ← getLevel args[0]!
          if s1 == s2 then
            let hEq ←
              if lhs == rhs then
                Pure.pure (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``String) lhs)
              else
                let (bs1, h1) := getBytes lhs s1
                let (bs2, h2) := getBytes rhs s2
                Pure.pure (mkAppN (mkConst ``FastStrCore.str_eq_of_bytes)
                  #[lhs, rhs, bs1, bs2, h1, h2, mkBoolRefl true])
            let prf := mkAppN (mkConst ``FastStrCore.dite_eq_true_of_eq [u])
              #[args[0]!, prop, args[2]!, args[3]!, args[4]!, hEq]
            return some (args[3]!.beta #[hEq], prf)
          else
            let (bs1, h1) := getBytes lhs s1
            let (bs2, h2) := getBytes rhs s2
            let hNe := mkAppN (mkConst ``FastStrCore.str_ne_of_bytes)
              #[lhs, rhs, bs1, bs2, h1, h2, mkBoolRefl false]
            let prf := mkAppN (mkConst ``FastStrCore.dite_eq_false_of_not [u])
              #[args[0]!, prop, args[2]!, args[3]!, args[4]!, hNe]
            return some (args[4]!.beta #[hNe], prf)
  else if c.isAppOfArity ``cond 4 then
    let args := c.getAppArgs
    if let some (bVal, hCond) ← evalStrBeq? args[1]! then
      let u ← getLevel args[0]!
      let lem := if bVal then ``FastStrCore.cond_eq_true else ``FastStrCore.cond_eq_false
      let prf := mkAppN (mkConst lem [u]) #[args[0]!, args[1]!, args[2]!, args[3]!, hCond]
      return some (if bVal then args[2]! else args[3]!, prf)
  return none

/-- Extract the scrutinee string `(sExpr, s)` from the head of a `String` `ite`/`dite`/`cond`
    branch so a multi-branch `match` chain can hoist ONE shared `let` for its byte-list proof. -/
private meta def extractBranchScrutineeStr? (e : Expr) : MetaM (Option (Expr × String)) := do
  let c := e.cleanupAnnotations
  let checkPair (lhs rhs : Expr) : MetaM (Option (Expr × String)) := do
    if let some s ← evalClosedStringLit? lhs then return some (lhs, s)
    if let some s ← evalClosedStringLit? rhs then return some (rhs, s)
    return none
  if c.isAppOfArity ``ite 5 || c.isAppOfArity ``dite 5 then
    let prop := (c.getArg! 1).cleanupAnnotations
    if let some (eqTy, lhs, rhs) := prop.eq? then
      if eqTy.cleanupAnnotations.isConstOf ``String then
        return (← checkPair lhs rhs)
      else if eqTy.cleanupAnnotations.isConstOf ``Bool && rhs.cleanupAnnotations.isConstOf ``Bool.true then
        let bc := lhs.cleanupAnnotations
        if bc.isAppOfArity ``BEq.beq 4 && (bc.getArg! 0).cleanupAnnotations.isConstOf ``String then
          return (← checkPair (bc.getArg! 2) (bc.getArg! 3))
  else if c.isAppOfArity ``cond 4 then
    let bc := (c.getArg! 1).cleanupAnnotations
    if bc.isAppOfArity ``BEq.beq 4 && (bc.getArg! 0).cleanupAnnotations.isConstOf ``String then
      return (← checkPair (bc.getArg! 2) (bc.getArg! 3))
  return none

/-- Collapse an entire multi-branch `String` `match` / `ite` / `dite` / `cond` decision chain in
    ONE short-circuiting pass without intermediate `Eq.trans` chains (using direct `*_of_not_of_eq`
    continuation lemmas for negative branches), hoisting a single shared `let`-bound
    `mkFastStrBytesEq` proof for the scrutinee string and discarding all branches past the first
    matching branch. -/
private meta partial def reduceStrBranchChainRec? (e : Expr) (cache : StrBytesProofMap)
    (fuel : Nat) : MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  let getBytes (sE : Expr) (s : String) : Expr × Expr :=
    match cache.get? sE with
    | some pair => pair
    | none => mkFastStrBytesEq sE s
  let mkBoolRefl (b : Bool) : Expr :=
    let rhs := if b then mkConst ``Bool.true else mkConst ``Bool.false
    mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) rhs
  let c := e.cleanupAnnotations
  if c.hasLooseBVars then return none
  -- Fast negative-branch continuation (avoids O(N²) Eq.trans middle types on deep `match` chains!)
  if c.isAppOfArity ``dite 5 then
    let args := c.getAppArgs
    let prop := args[1]!.cleanupAnnotations
    if let some (eqTy, lhs, rhs) := prop.eq? then
      if eqTy.cleanupAnnotations.isConstOf ``String then
        if let (some s1, some s2) := (← evalClosedStringLit? lhs, ← evalClosedStringLit? rhs) then
          if s1 != s2 then
            let u ← getLevel args[0]!
            let (bs1, h1) := getBytes lhs s1
            let (bs2, h2) := getBytes rhs s2
            let hNe := mkAppN (mkConst ``FastStrCore.str_ne_of_bytes)
              #[lhs, rhs, bs1, bs2, h1, h2, mkBoolRefl false]
            let next := args[4]!.beta #[hNe]
            match ← reduceStrBranchChainRec? next cache (fuel - 1) with
            | some (res, hRest) =>
              let prf := mkAppN (mkConst ``FastStrCore.dite_eq_of_not_of_eq [u])
                #[args[0]!, prop, args[2]!, args[3]!, args[4]!, res, hNe, hRest]
              return some (res, prf)
            | none =>
              let prf := mkAppN (mkConst ``FastStrCore.dite_eq_false_of_not [u])
                #[args[0]!, prop, args[2]!, args[3]!, args[4]!, hNe]
              return some (next, prf)
  else if c.isAppOfArity ``ite 5 then
    let args := c.getAppArgs
    let prop := args[1]!.cleanupAnnotations
    if let some (eqTy, lhs, rhs) := prop.eq? then
      if eqTy.cleanupAnnotations.isConstOf ``String then
        if let (some s1, some s2) := (← evalClosedStringLit? lhs, ← evalClosedStringLit? rhs) then
          if s1 != s2 then
            let u ← getLevel args[0]!
            let (bs1, h1) := getBytes lhs s1
            let (bs2, h2) := getBytes rhs s2
            let hNe := mkAppN (mkConst ``FastStrCore.str_ne_of_bytes)
              #[lhs, rhs, bs1, bs2, h1, h2, mkBoolRefl false]
            let next := args[4]!
            match ← reduceStrBranchChainRec? next cache (fuel - 1) with
            | some (res, hRest) =>
              let prf := mkAppN (mkConst ``FastStrCore.ite_eq_of_not_of_eq [u])
                #[args[0]!, prop, args[2]!, args[3]!, args[4]!, res, hNe, hRest]
              return some (res, prf)
            | none =>
              let prf := mkAppN (mkConst ``FastStrCore.ite_eq_false_of_not [u])
                #[args[0]!, prop, args[2]!, args[3]!, args[4]!, hNe]
              return some (next, prf)
      else if eqTy.cleanupAnnotations.isConstOf ``Bool && rhs.cleanupAnnotations.isConstOf ``Bool.true then
        let bc := lhs.cleanupAnnotations
        if bc.isAppOfArity ``BEq.beq 4 && (bc.getArg! 0).cleanupAnnotations.isConstOf ``String then
          if let (some s1, some s2) := (← evalClosedStringLit? (bc.getArg! 2), ← evalClosedStringLit? (bc.getArg! 3)) then
            if s1 != s2 then
              let u ← getLevel args[0]!
              let (bs1, h1) := getBytes (bc.getArg! 2) s1
              let (bs2, h2) := getBytes (bc.getArg! 3) s2
              let hRaw := mkAppN (mkConst ``FastStrCore.str_beq_of_bytes)
                #[bc.getArg! 2, bc.getArg! 3, bs1, bs2, h1, h2]
              let eqTyF := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs (mkConst ``Bool.false)
              let hFalse := mkApp2 (mkConst ``id [Level.zero]) eqTyF hRaw
              let next := args[4]!
              match ← reduceStrBranchChainRec? next cache (fuel - 1) with
              | some (res, hRest) =>
                let prf := mkAppN (mkConst ``FastStrCore.ite_bool_eq_of_false_of_eq [u])
                  #[args[0]!, lhs, args[2]!, args[3]!, args[4]!, res, hFalse, hRest]
                return some (res, prf)
              | none =>
                let prf := mkAppN (mkConst ``FastStrCore.ite_bool_eq_false [u])
                  #[args[0]!, lhs, args[2]!, args[3]!, args[4]!, hFalse]
                return some (next, prf)
  else if c.isAppOfArity ``cond 4 then
    let args := c.getAppArgs
    let bc := args[1]!.cleanupAnnotations
    if bc.isAppOfArity ``BEq.beq 4 && (bc.getArg! 0).cleanupAnnotations.isConstOf ``String then
      if let (some s1, some s2) := (← evalClosedStringLit? (bc.getArg! 2), ← evalClosedStringLit? (bc.getArg! 3)) then
        if s1 != s2 then
          let u ← getLevel args[0]!
          let (bs1, h1) := getBytes (bc.getArg! 2) s1
          let (bs2, h2) := getBytes (bc.getArg! 3) s2
          let hRaw := mkAppN (mkConst ``FastStrCore.str_beq_of_bytes)
            #[bc.getArg! 2, bc.getArg! 3, bs1, bs2, h1, h2]
          let eqTyF := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) args[1]! (mkConst ``Bool.false)
          let hFalse := mkApp2 (mkConst ``id [Level.zero]) eqTyF hRaw
          let next := args[3]!
          match ← reduceStrBranchChainRec? next cache (fuel - 1) with
          | some (res, hRest) =>
            let prf := mkAppN (mkConst ``FastStrCore.cond_eq_of_false_of_eq [u])
              #[args[0]!, args[1]!, args[2]!, args[3]!, res, hFalse, hRest]
            return some (res, prf)
          | none =>
            let prf := mkAppN (mkConst ``FastStrCore.cond_eq_false [u])
              #[args[0]!, args[1]!, args[2]!, args[3]!, hFalse]
            return some (next, prf)
  let some (next, hStep) ← reduceSingleStrBranchStep? e cache | return none
  match ← reduceStrBranchChainRec? next cache (fuel - 1) with
  | none => return some (next, hStep)
  | some (res, hRest) => return some (res, ← mkEqTrans hStep hRest)

meta def reduceStrBranchChain? (e0 : Expr) (maxSteps : Nat := 4096) :
    MetaM (Option (Expr × Expr)) := do
  let c0 := e0.cleanupAnnotations
  unless !c0.hasLooseBVars &&
      (c0.isAppOfArity ``ite 5 || c0.isAppOfArity ``dite 5 || c0.isAppOfArity ``cond 4) do
    return none
  if let some (scrutE, scrutS) ← extractBranchScrutineeStr? c0 then
    let (bsExpr, hBytes) := mkFastStrBytesEq scrutE scrutS
    let hTy := mkStrBytesEqType scrutE bsExpr
    withLetDecl `_hscrut hTy hBytes fun fv => do
      let cache : StrBytesProofMap := ({} : StrBytesProofMap).insert scrutE (bsExpr, fv)
      match ← reduceStrBranchChainRec? e0 cache maxSteps with
      | none => return none
      | some (res, prf) =>
        if res.containsFVar fv.fvarId! then
          let resClosed := res.replaceFVar fv hBytes
          let eqTy ← mkEq e0 resClosed
          let wrapped ← mkLetFVars #[fv] (mkApp2 (mkConst ``id [Level.zero]) eqTy prf) (usedLetOnly := true)
          return some (resClosed, wrapped)
        let wrapped ← mkLetFVars #[fv] prf (usedLetOnly := true)
        return some (res, wrapped)
  else
    reduceStrBranchChainRec? e0 {} maxSteps

/-- Rewrite concrete `String` `match`/`ite`/`dite`/`cond` chains (with short-circuiting and shared
    scrutinee byte-list caching) and `==` / `≠` / `<` / `≤` / `List.contains` subexpressions in the
    goal to their `O(L)` `FastStrCore` equivalents. -/
meta def rewriteGoalStrOps (mvarId : MVarId) : MetaM MVarId := do
  let mut cur := mvarId
  let tgt ← instantiateMVars (← cur.getType)
  if tgt.isAppOfArity ``LT.lt 4 then
    let args := tgt.getAppArgs
    if args[0]!.isConstOf ``String then
      if let (some s1, some s2) := (← evalClosedStringLit? args[2]!, ← evalClosedStringLit? args[3]!) then
        let (cs1, h1) := mkFastStrOfListEq args[2]! s1
        let (cs2, h2) := mkFastStrOfListEq args[3]! s2
        let reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
        let prf := mkAppN (mkConst ``FastStrCore.str_lt_of_ofList)
          #[args[2]!, args[3]!, cs1, cs2, h1, h2, reflTrue]
        if ← isDefEq (← inferType prf) tgt then
          cur.assign prf
          return cur
  if tgt.isAppOfArity ``LE.le 4 then
    let args := tgt.getAppArgs
    if args[0]!.isConstOf ``String then
      if let (some s1, some s2) := (← evalClosedStringLit? args[2]!, ← evalClosedStringLit? args[3]!) then
        let (cs1, h1) := mkFastStrOfListEq args[2]! s1
        let (cs2, h2) := mkFastStrOfListEq args[3]! s2
        let reflFalse := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
        let prf := mkAppN (mkConst ``FastStrCore.str_le_of_ofList)
          #[args[2]!, args[3]!, cs1, cs2, h1, h2, reflFalse]
        if ← isDefEq (← inferType prf) tgt then
          cur.assign prf
          return cur
  let nePair? : Option (Expr × Expr × Expr) :=
    match tgt.ne? with
    | some r => some r
    | none =>
      match tgt.not? with
      | some eqExpr => eqExpr.eq?
      | none => none
  if let some (ty, lhs, rhs) := nePair? then
    if ty.isConstOf ``String then
      if let (some s1, some s2) := (← evalClosedStringLit? lhs, ← evalClosedStringLit? rhs) then
        let (bs1, h1) := mkFastStrBytesEq lhs s1
        let (bs2, h2) := mkFastStrBytesEq rhs s2
        let reflFalse := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
        let prf := mkAppN (mkConst ``FastStrCore.str_ne_of_bytes)
          #[lhs, rhs, bs1, bs2, h1, h2, reflFalse]
        if ← isDefEq (← inferType prf) tgt then
          cur.assign prf
          return cur
  -- Fast short-circuiting collapse of outermost multi-branch `String` `match`/`ite`/`dite`/`cond` chains.
  for _ in [0:64] do
    let t ← instantiateMVars (← cur.getType)
    let foundChain? ← cur.withContext do
      let ref : IO.Ref (Option Expr) ← IO.mkRef none
      let _ ← Meta.forEachExpr t fun e => do
        if (← ref.get).isSome then return
        let c := e.cleanupAnnotations
        if !c.hasLooseBVars &&
            (c.isAppOfArity ``ite 5 || c.isAppOfArity ``dite 5 || c.isAppOfArity ``cond 4) then
          if let some (_, hChain) ← reduceStrBranchChain? e then
            ref.set (some hChain)
      ref.get
    match foundChain? with
    | none => break
    | some hChain =>
      let r ← cur.rewrite t hChain
      cur ← cur.replaceTargetEq r.eNew r.eqProof
  for _ in [0:256] do
    let t ← instantiateMVars (← cur.getType)
    let found? ← cur.withContext do
      let ref : IO.Ref (Option (Expr × Expr)) ← IO.mkRef none
      let _ ← Meta.forEachExpr t fun e => do
        if (← ref.get).isSome then return
        if e.isAppOfArity ``BEq.beq 4 then
          let args := e.getAppArgs
          if args[0]!.isConstOf ``String then
            if let (some s1, some s2) := (← evalClosedStringLit? args[2]!, ← evalClosedStringLit? args[3]!) then
              let heq ←
                if args[2]! == args[3]! then
                  mkAppOptM ``beq_self_eq_true #[some (mkConst ``String), none, none, some args[2]!]
                else
                  let (bs1, h1) := mkFastStrBytesEq args[2]! s1
                  let (bs2, h2) := mkFastStrBytesEq args[3]! s2
                  Pure.pure (mkAppN (mkConst ``FastStrCore.str_beq_of_bytes)
                    #[args[2]!, args[3]!, bs1, bs2, h1, h2])
              ref.set (some (e, heq))
          else if args[0]!.isConstOf ``TargetRef then
            if !exprHasUnreducedBranchOrBeq args[2]! && !exprHasUnreducedBranchOrBeq args[3]! then
              let lhsW ← whnf args[2]!
              let rhsW ← whnf args[3]!
              if lhsW.isAppOfArity ``TargetRef.sym 2 && rhsW.isAppOfArity ``TargetRef.sym 2 then
                let s1E := lhsW.appFn!.appArg!
                let w1E := lhsW.appArg!
                let s2E := rhsW.appFn!.appArg!
                let w2E := rhsW.appArg!
                if let (some s1, some s2) := (← evalClosedStringLit? s1E, ← evalClosedStringLit? s2E) then
                  let (bs1, h1) := mkFastStrBytesEq s1E s1
                  let (bs2, h2) := mkFastStrBytesEq s2E s2
                  let heq := mkAppN (mkConst ``FastStrCore.targetRef_beq_sym_of_bytes)
                    #[s1E, s2E, w1E, w2E, bs1, bs2, h1, h2]
                  ref.set (some (e, heq))
              else if lhsW.isAppOfArity ``TargetRef.atom 2 && rhsW.isAppOfArity ``TargetRef.atom 2 then
                let id1W ← whnf lhsW.appFn!.appArg!
                let o1E := lhsW.appArg!
                let id2W ← whnf rhsW.appFn!.appArg!
                let o2E := rhsW.appArg!
                if id1W.isAppOfArity ``AtomId.mk 2 && id2W.isAppOfArity ``AtomId.mk 2 then
                  let u1E := id1W.appFn!.appArg!
                  let i1E := id1W.appArg!
                  let u2E := id2W.appFn!.appArg!
                  let i2E := id2W.appArg!
                  if let (some u1, some u2) := (← evalClosedStringLit? u1E, ← evalClosedStringLit? u2E) then
                    let (bs1, h1) := mkFastStrBytesEq u1E u1
                    let (bs2, h2) := mkFastStrBytesEq u2E u2
                    let heq := mkAppN (mkConst ``FastStrCore.targetRef_beq_atom_of_bytes)
                      #[u1E, u2E, i1E, i2E, o1E, o2E, bs1, bs2, h1, h2]
                    ref.set (some (e, heq))
              else if lhsW.isAppOfArity ``TargetRef.sym 2 && rhsW.isAppOfArity ``TargetRef.atom 2 then
                let heq := mkApp4 (mkConst ``FastStrCore.targetRef_beq_sym_atom)
                  lhsW.appFn!.appArg! lhsW.appArg! rhsW.appFn!.appArg! rhsW.appArg!
                ref.set (some (e, heq))
              else if lhsW.isAppOfArity ``TargetRef.atom 2 && rhsW.isAppOfArity ``TargetRef.sym 2 then
                let heq := mkApp4 (mkConst ``FastStrCore.targetRef_beq_atom_sym)
                  lhsW.appFn!.appArg! lhsW.appArg! rhsW.appFn!.appArg! rhsW.appArg!
                ref.set (some (e, heq))
          else if args[0]!.isConstOf ``AtomId then
            if !exprHasUnreducedBranchOrBeq args[2]! && !exprHasUnreducedBranchOrBeq args[3]! then
              let lhsW ← whnf args[2]!
              let rhsW ← whnf args[3]!
              if lhsW.isAppOfArity ``AtomId.mk 2 && rhsW.isAppOfArity ``AtomId.mk 2 then
                let u1E := lhsW.appFn!.appArg!
                let i1E := lhsW.appArg!
                let u2E := rhsW.appFn!.appArg!
                let i2E := rhsW.appArg!
                if let (some u1, some u2) := (← evalClosedStringLit? u1E, ← evalClosedStringLit? u2E) then
                  let (bs1, h1) := mkFastStrBytesEq u1E u1
                  let (bs2, h2) := mkFastStrBytesEq u2E u2
                  let heq := mkAppN (mkConst ``FastStrCore.atomId_beq_of_bytes)
                    #[u1E, u2E, i1E, i2E, bs1, bs2, h1, h2]
                  ref.set (some (e, heq))
      ref.get
    match found? with
    | none => break
    | some (_e, heq) =>
      let r ← cur.rewrite t heq
      cur ← cur.replaceTargetEq r.eNew r.eqProof
  return cur

/-- Extract a `List Nat` literal from an `Expr` without invoking `whnf`. -/
private meta def extractNatListExpr? (e : Expr) : Option (Array Nat) := Id.run do
  let mut cur := e.cleanupAnnotations
  let mut out : Array Nat := #[]
  while true do
    if cur.isAppOfArity ``List.nil 1 then
      return some out
    else if cur.isAppOfArity ``List.cons 3 then
      let hd := cur.appFn!.appArg!.cleanupAnnotations
      let n? : Option Nat :=
        match hd with
        | .lit (.natVal n) => some n
        | .const ``Nat.zero _ => some 0
        | _ =>
          if hd.isAppOfArity ``OfNat.ofNat 3 then
            match hd.getAppArgs[1]!.cleanupAnnotations with
            | .lit (.natVal n) => some n
            | _ => none
          else none
      let some n := n? | return none
      out := out.push n
      cur := cur.appArg!.cleanupAnnotations
    else
      return none
  return none

/-- Extract concrete `UInt8` byte values from `FastStrCore.asciiNatsToUInt8 [...]` or
    `List.flatMap String.utf8EncodeChar [...]` without `MetaM` `whnf` recursion. -/
private meta def evalFastU8BytesExpr? (e : Expr) : Option (Array UInt8) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``FastStrCore.asciiNatsToUInt8 1 then
    (extractNatListExpr? e.appArg!).map (·.map UInt8.ofNat)
  else none

/-- Extract a small concrete `Nat` literal from an `Expr` without `whnf`. -/
private meta def extractNatLitExpr? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getAppArgs[1]!.cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- Evaluate a closed string-free `Bool` expression (built from `FastStrCore.u8ListBeq`,
    `Nat.beq`, `and`, `or`, `not`, `Bool.true`, `Bool.false`) directly on its `Expr` AST in
    `O(L)` without hitting `MetaM`'s `maxRecDepth` in `whnf`. -/
private meta partial def evalFastBoolExpr? (e : Expr) : MetaM (Option Bool) := do
  let e := e.cleanupAnnotations
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  if e.isAppOfArity ``and 2 then
    match ← evalFastBoolExpr? e.appFn!.appArg!, ← evalFastBoolExpr? e.appArg! with
    | some a, some b => return some (a && b)
    | _, _ => return none
  if e.isAppOfArity ``or 2 then
    match ← evalFastBoolExpr? e.appFn!.appArg!, ← evalFastBoolExpr? e.appArg! with
    | some a, some b => return some (a || b)
    | _, _ => return none
  if e.isAppOfArity ``not 1 then
    return (!·) <$> (← evalFastBoolExpr? e.appArg!)
  if e.isAppOfArity ``Nat.beq 2 then
    match extractNatLitExpr? e.appFn!.appArg!, extractNatLitExpr? e.appArg! with
    | some a, some b => return some (a == b)
    | _, _ => return none
  if e.isAppOfArity ``FastStrCore.u8ListBeq 2 || e.isAppOfArity ``FastStrCore.u8ListEq 2 then
    match evalFastU8BytesExpr? e.appFn!.appArg!, evalFastU8BytesExpr? e.appArg! with
    | some a, some b => return some (a == b)
    | _, _ => return none
  if e.isAppOfArity ``BEq.beq 4 then
    let args := e.getAppArgs
    if args[0]!.cleanupAnnotations.isConstOf ``Bool then
      match ← evalFastBoolExpr? args[2]!, ← evalFastBoolExpr? args[3]! with
      | some a, some b => return some (a == b)
      | _, _ => return none
  -- Fallback to `whnf` only for small expressions (protected against `maxRecDepth`).
  try
    let v ← whnf e
    if v.cleanupAnnotations.isConstOf ``Bool.true then return some true
    if v.cleanupAnnotations.isConstOf ``Bool.false then return some false
    return none
  catch _ =>
    return none

/-- Build a kernel-verified proof `cExpr = Bool.true` (when `b = true`) or `cExpr = Bool.false`
    using `of_decide_eq_true` / `Lean.ofReduceBool`? No: uses kernel `Eq.refl` via
    `decide +kernel` (kernel-reduced `of_decide_eq_true rfl`, zero `ofReduceBool`, zero `MetaM`
    `maxRecDepth` limit!). -/
private meta def mkKernelBoolEqProof? (cExpr : Expr) (b : Bool) : MetaM (Option Expr) := do
  let rhs := if b then mkConst ``Bool.true else mkConst ``Bool.false
  let eqTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) cExpr rhs
  let reflPrf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) rhs
  -- Wrap with `id eqTy reflPrf` so the kernel reduces `cExpr` directly in C++ without `MetaM`
  -- `whnf` hitting default `maxRecDepth` (512) on 250-char `asciiNatsToUInt8` lists!
  return some (mkApp2 (mkConst ``id [Level.zero]) eqTy reflPrf)

/-- Reduce concrete string-free `if c = true then t else e` and `cond c t e` (`bif`) subexpressions
    in the goal using `FastStrCore.{ite_bool,cond}_eq_{true,false}` in `O(L)` kernel time. -/
meta def reduceGoalFastIte (mvarId : MVarId) : MetaM MVarId := do
  let mut cur := mvarId
  for _ in [0:128] do
    let t ← instantiateMVars (← cur.getType)
    let found? ← cur.withContext do
      let ref : IO.Ref (Option Expr) ← IO.mkRef none
      let _ ← Meta.forEachExpr t fun e => do
        if (← ref.get).isSome then return
        if !e.hasLooseBVars && e.isAppOfArity ``ite 5 then
          let args := e.getAppArgs
          let prop := args[1]!.cleanupAnnotations
          if let some (eqTy, cExpr, rhs) := prop.eq? then
            if eqTy.cleanupAnnotations.isConstOf ``Bool &&
               rhs.cleanupAnnotations.isConstOf ``Bool.true &&
               !cExpr.hasFVar && !exprContainsSlowStringOp cExpr then
              if let some bVal ← evalFastBoolExpr? cExpr then
                if let some hCond ← mkKernelBoolEqProof? cExpr bVal then
                  let u ← getLevel args[0]!
                  let lem := if bVal then ``FastStrCore.ite_bool_eq_true else ``FastStrCore.ite_bool_eq_false
                  let heq := mkAppN (mkConst lem [u])
                    #[args[0]!, cExpr, args[2]!, args[3]!, args[4]!, hCond]
                  ref.set (some heq)
        else if !e.hasLooseBVars && e.isAppOfArity ``cond 4 then
          let args := e.getAppArgs
          let cExpr := args[1]!
          if !cExpr.hasFVar && !exprContainsSlowStringOp cExpr then
            if let some bVal ← evalFastBoolExpr? cExpr then
              if let some hCond ← mkKernelBoolEqProof? cExpr bVal then
                let u ← getLevel args[0]!
                let lem := if bVal then ``FastStrCore.cond_eq_true else ``FastStrCore.cond_eq_false
                let heq := mkAppN (mkConst lem [u])
                  #[args[0]!, cExpr, args[2]!, args[3]!, hCond]
                ref.set (some heq)
      ref.get
    match found? with
    | none => break
    | some heq =>
      let r ← cur.rewrite t heq
      cur ← cur.replaceTargetEq r.eNew r.eqProof
  return cur

/-- Check whether `nm` is a helper definition (such as a user `idMap` / `symMap` / pair list)
    safe to unfold inside placement arguments without unfolding constructors or slow string ops. -/
private meta def isUnfoldablePlArgHead (env : Environment) (nm : Name) : Bool :=
  if nm == ``AtomId.mk || nm == ``TargetRef.sym || nm == ``TargetRef.atom ||
     nm == ``List.cons || nm == ``List.nil || nm == ``Prod.mk ||
     nm == ``Option.some || nm == ``Option.none ||
     nm == ``String.ofList || nm == ``String.ofByteArray || nm == ``String.toByteArray ||
     nm == ``ite || nm == ``dite || nm == ``cond || nm == ``BEq.beq ||
     nm == ``FastStrCore.asciiNatsToUInt8 || nm == ``FastStrCore.u8ListBeq ||
     nm == ``FastStrCore.u8ListEq || nm == ``FastStrCore.dropBytesPfx ||
     nm == ``FastStrCore.lookupBytes then
    false
  else
    match env.find? nm with
    | some (.defnInfo _) =>
      match nm.getRoot with
      | `String | `ByteArray | `Array | `BitVec | `Nat | `Int | `UInt8 => false
      | _ => true
    | _ => false

/-- Iteratively unfold multi-layer `LinkPlacement` wrappers (`pullPlacement`, `pullPlacement0`,
    `pullPlacementOff`, `{ basePl with ... }`, `maskDeadSyms`, `rebindPlSym`, `rebindPlAtom1`,
    custom `idMap`/`symMap` helpers, `lookupOrId`/`lookupOr`, `if-then-else` over `String` /
    `AtomId` / `TargetRef` `==`) in the goal without triggering `O(L²)` `String.toByteArray`
    kernel reduction. -/
meta def unfoldPlFieldsInGoal : TacticM Unit := do
  for _ in [0:16] do
    let gStart ← getMainGoal
    if ← gStart.isAssigned then return
    let tgtBefore ← instantiateMVars (← gStart.getType)
    let _ ← tryTactic do
      evalTactic (← `(tactic|
        dsimp only [
          AtomSep.ObjLink.LinkPlacement.targetBase,
          AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
          AtomSep.ObjLink.LinkPlacement.symAddr,
          AtomSep.ObjLink.LinkPlacement.atomAddr,
          AtomSep.ObjLink.LinkPlacement.undefWeak,
          AtomSep.ObjLink.LinkPlacement.gotSlot,
          AtomSep.ObjLink.LinkPlacement.veneerAt,
          AtomSep.ObjLink.maskDeadSyms,
          AtomSep.ObjLink.rebindPlSym,
          AtomSep.ObjLink.rebindPlAtom1,
          AtomSep.ObjLink.noDeadSymTarget,
          AtomSep.ObjLink.noDeadSymRelocsFor,
          AtomSep.ObjLink.pullPlacement,
          AtomSep.ObjLink.pullPlacement0,
          AtomSep.ObjLink.pullPlacementOff,
          AtomSep.ObjLink.remapTarget,
          AtomSep.ObjLink.remapTargetOff,
          AtomSep.ObjLink.targetAddrShift,
          AtomSep.ObjLink.lookupOrId,
          AtomSep.ObjLink.lookupOr,
          AtomSep.ObjLink.lookupAtomShift,
          AtomSep.ObjLink.AtomId.unit,
          AtomSep.ObjLink.AtomId.idx,
          AtomSep.ObjLink.CodeAtomFor.id,
          AtomSep.ObjLink.ObjDataAtomFor.id,
          Prod.fst,
          Prod.snd,
          id,
          List.contains_cons,
          List.contains_nil
        ]))
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let env ← getEnv
    let plHeads ← g.withContext do
      let ref : IO.Ref (Array Name) ← IO.mkRef #[]
      let pushName (nm : Name) : MetaM Unit := do
        let cur ← ref.get
        if !cur.contains nm then ref.set (cur.push nm)
      let _ ← Meta.forEachExpr tgt fun e => do
        if let some plE := extractLinkPlacementReceiver? e then
          if let .const plName _ := plE.getAppFn then
            pushName plName
          -- Also unfold custom `idMap`/`symMap`/`target` helpers passed directly as the
          -- lookup argument to a `LinkPlacement` field.
          let args := e.getAppArgs
          if h : 1 < args.size then
            let arg1 := args[1]
            if let some argNm := arg1.getAppFn.constName? then
              if isUnfoldablePlArgHead env argNm then
                pushName argNm
        -- Unfold custom list/pair definitions passed as the first argument to `lookupOrId` / `lookupOr`.
        if e.isAppOf ``AtomSep.ObjLink.lookupOrId || e.isAppOf ``AtomSep.ObjLink.lookupOr ||
           e.isAppOf ``AtomSep.ObjLink.lookupAtomShift then
          let args := e.getAppArgs
          for arg in args do
            if let some argNm := arg.getAppFn.constName? then
              if isUnfoldablePlArgHead env argNm then
                pushName argNm
        -- Unfold custom `idMap`/`symMap` helpers inside `remapTarget` / `remapTargetOff`.
        if e.isAppOf ``AtomSep.ObjLink.remapTarget || e.isAppOf ``AtomSep.ObjLink.remapTargetOff then
          let args := e.getAppArgs
          for i in [0:min args.size 2] do
            if let some argNm := args[i]!.getAppFn.constName? then
              if isUnfoldablePlArgHead env argNm then
                pushName argNm
      ref.get
    let mut curGoal := g
    for plName in plHeads do
      curGoal ← try
        Meta.unfoldTarget curGoal plName
      catch _ =>
        Pure.pure curGoal
    replaceMainGoal [curGoal]
    let _ ← tryTactic do
      evalTactic (← `(tactic|
        dsimp only [
          AtomSep.ObjLink.LinkPlacement.symAddr,
          AtomSep.ObjLink.LinkPlacement.atomAddr,
          AtomSep.ObjLink.LinkPlacement.undefWeak,
          AtomSep.ObjLink.LinkPlacement.gotSlot,
          AtomSep.ObjLink.LinkPlacement.veneerAt,
          AtomSep.ObjLink.pullPlacement,
          AtomSep.ObjLink.pullPlacement0,
          AtomSep.ObjLink.pullPlacementOff,
          AtomSep.ObjLink.remapTarget,
          AtomSep.ObjLink.remapTargetOff,
          AtomSep.ObjLink.lookupOrId,
          AtomSep.ObjLink.lookupOr,
          AtomSep.ObjLink.lookupAtomShift,
          AtomSep.ObjLink.AtomId.unit,
          AtomSep.ObjLink.AtomId.idx,
          AtomSep.ObjLink.CodeAtomFor.id,
          AtomSep.ObjLink.ObjDataAtomFor.id,
          Prod.fst,
          Prod.snd,
          id,
          List.contains_cons,
          List.contains_nil
        ]))
    let gMatch ← getMainGoal
    let tgtMatch ← instantiateMVars (← gMatch.getType)
    let matchHeads ← gMatch.withContext do
      let ref : IO.Ref (Array Name) ← IO.mkRef #[]
      let _ ← Meta.forEachExpr tgtMatch fun e => do
        if let some cName := e.getAppFn.constName? then
          if cName.componentsRev.head?.any (fun s => s.toString.startsWith "match_") then
            let cur ← ref.get
            if !cur.contains cName then
              ref.set (cur.push cName)
      ref.get
    let mut curGoalM := gMatch
    for cName in matchHeads do
      curGoalM ← try
        Meta.unfoldTarget curGoalM cName
      catch _ =>
        Pure.pure curGoalM
    replaceMainGoal [curGoalM]
    if !matchHeads.isEmpty then
      let _ ← tryTactic (evalTactic (← `(tactic| dsimp only [])))
    let gOps ← getMainGoal
    let gOps1 ← rewriteGoalStrOps gOps
    if ← gOps1.isAssigned then
      replaceMainGoal []
      return
    let gOps2 ← reduceGoalFastIte gOps1
    replaceMainGoal [gOps2]
    let g2 ← getMainGoal
    let tgt2 ← instantiateMVars (← g2.getType)
    let atomArgHeads ← g2.withContext do
      let ref : IO.Ref (Array Name) ← IO.mkRef #[]
      let _ ← Meta.forEachExpr tgt2 fun e => do
        if let some sRaw := extractStringToByteArrayArg? e then
          let s := peelAtomUnitProj sRaw
          if let .const cName _ := s.getAppFn then
            if cName != ``String.ofList && cName != ``String.ofByteArray then
              let cur ← ref.get
              if !cur.contains cName then
                ref.set (cur.push cName)
      ref.get
    let mut curGoal2 := g2
    for cName in atomArgHeads do
      curGoal2 ← try
        Meta.unfoldTarget curGoal2 cName
      catch _ =>
        Pure.pure curGoal2
    replaceMainGoal [curGoal2]
    let _ ← tryTactic do
      evalTactic (← `(tactic|
        dsimp only [
          AtomSep.ObjLink.AtomId.unit,
          AtomSep.ObjLink.AtomId.idx,
          AtomSep.ObjLink.CodeAtomFor.id,
          AtomSep.ObjLink.ObjDataAtomFor.id
        ]))
    let _ ← tryTactic do
      evalTactic (← `(tactic| simp only [List.contains_cons, List.contains_nil]))
    let gBytes ← getMainGoal
    let gBytes1 ← rewriteGoalStrBytes gBytes
    replaceMainGoal [gBytes1]
    if ← gBytes1.isAssigned then return
    let tgtAfter ← instantiateMVars (← gBytes1.getType)
    if tgtAfter == tgtBefore then break

/-- Discharge concrete `LinkPlacement` equalities, alignment checks, placement structures, `∀`
    trivial `rfl` veneer fields, and `String` `==` / `≠` / `<` / `≤` / `List.contains` goals in
    `O(L)` kernel time without triggering `O(L²)` `String.toByteArray` / `ByteArray.push` reduction. -/
syntax (name := fastPlTac) "fast_pl" : tactic

meta def solveSingleFastPlGoal : TacticM Unit := do
  let _ ← tryTactic do
    evalTactic (← `(tactic|
      dsimp only [
        AtomSep.ObjLink.LinkPlacement.targetBase,
        AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
        AtomSep.ObjLink.maskDeadSyms,
        AtomSep.ObjLink.rebindPlSym,
        AtomSep.ObjLink.rebindPlAtom1,
        AtomSep.ObjLink.noDeadSymTarget,
        AtomSep.ObjLink.noDeadSymRelocsFor,
        List.contains_cons,
        List.contains_nil
      ]))
  let _ ← tryTactic do
    evalTactic (← `(tactic| simp only [List.contains_cons, List.contains_nil]))
  let g ← getMainGoal
  let g1 ← rewriteGoalStrOps g
  if ← g1.isAssigned then
    replaceMainGoal []
    return
  let g2 ← rewriteGoalPlFields g1
  replaceMainGoal [g2]
  if ← tryTactic (evalTactic (← `(tactic| rfl))) then
    return
  unfoldPlFieldsInGoal
  let g3 ← getMainGoal
  if ← g3.isAssigned then
    replaceMainGoal []
    return
  let g4 ← rewriteGoalStrOps g3
  if ← g4.isAssigned then
    replaceMainGoal []
    return
  let g4b ← reduceGoalFastIte g4
  let g5 ← rewriteGoalStrBytes g4b
  replaceMainGoal [g5]
  if ← tryTactic (evalTactic (← `(tactic| rfl))) then
    return
  evalTactic (← `(tactic| decide +kernel))

meta partial def solveFastPlRec (depth : Nat := 0) : TacticM Unit := do
  if depth > 16 then
    solveSingleFastPlGoal
    return
  let g ← getMainGoal
  let tgt ← g.withContext do whnfR (← g.getType)
  if tgt.isForall && tgt.not?.isNone && tgt.ne?.isNone then
    if ← tryTactic (evalTactic (← `(tactic| intros; rfl))) then
      return
    if !tgt.isArrow then
      if ← tryTactic do
          evalTactic (← `(tactic| intros))
          unfoldPlFieldsInGoal
          evalTactic (← `(tactic| first | rfl | simp only [ite_self] | decide +kernel)) then
        return
  let isStructProp ← g.withContext do
    let fn := tgt.getAppFn
    if let .const cName _ := fn then
      if cName == ``And then return true
      let env ← getEnv
      if let some (.inductInfo ind) := env.find? cName then
        if ind.ctors.length == 1 && (← isProp tgt) && cName != ``Eq && cName != ``Exists then
          return true
    return false
  if isStructProp then
    evalTactic (← `(tactic| constructor))
    let goals ← getGoals
    let mut rem : List MVarId := []
    for sub in goals do
      setGoals [sub]
      solveFastPlRec (depth + 1)
      rem := rem ++ (← getGoals)
    setGoals rem
  else
    solveSingleFastPlGoal

@[tactic fastPlTac]
meta def evalFastPl : Tactic := fun _ => do
  withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := max ctx.maxRecDepth 8192 }) do
    solveFastPlRec 0

/-! ### 5.1 Cached Batch `CodeRelocsSim` / `CodeAtomLoaded` Placement-Transfer Engine -/

/-- Shared per-batch cache of `let`-bound `O(L)` string-byte proofs (`s.toByteArray.data.toList = bs`)
    and `LinkPlacement` field value/equality proofs, hoisted onto the active goal `MVarId` so each
    unique symbol and atom ID is proved and kernel-checked at most ONCE across an entire batch. -/
private meta structure FastPlTransferState where
  mvarId : MVarId
  strBytes : Std.HashMap Expr (Expr × FVarId) := {}
  fieldVals : Std.HashMap (Expr × Name × Expr) (Expr × FVarId) := {}
  fieldEqs : Std.HashMap (Expr × Expr × Name × Expr × Expr) FVarId := {}
  nextIdx : Nat := 0

private meta abbrev FastPlTransferM := StateRefT FastPlTransferState MetaM

private meta def transferDefineLet (prefixStr : String) (ty val : Expr) : FastPlTransferM FVarId := do
  let st ← get
  let nm := Name.mkSimple s!"{prefixStr}_{st.nextIdx}"
  let (fid, gNext) ← st.mvarId.withContext do
    let lctx ← getLCtx
    let freshNm := lctx.getUnusedName nm
    let gDef ← st.mvarId.define freshNm ty val
    gDef.intro1P
  set { st with mvarId := gNext, nextIdx := st.nextIdx + 1 }
  return fid

private meta def getOrCacheStrBytes (sExpr : Expr) (s : String) : FastPlTransferM (Expr × Expr) := do
  let key := sExpr.cleanupAnnotations
  let st ← get
  if let some (bsExpr, fid) := st.strBytes.get? key then
    return (bsExpr, mkFVar fid)
  let (bsExpr, hBytes) := mkFastStrBytesEq key s
  let eqTy := mkStrBytesEqType key bsExpr
  let fid ← transferDefineLet "_hb" eqTy hBytes
  modify fun st' => { st' with strBytes := st'.strBytes.insert key (bsExpr, fid) }
  return (bsExpr, mkFVar fid)

private meta def getStrBytesProofMap : FastPlTransferM StrBytesProofMap := do
  let st ← get
  let mut m : StrBytesProofMap := {}
  for (k, (bsE, fid)) in st.strBytes.toList do
    m := m.insert k (bsE, mkFVar fid)
  return m

/-- Unfold a concrete `LinkPlacement` field application (`pl.symAddr s`, `pl.atomAddr id`,
    `pl.undefWeak s`, `pl.gotSlot t`, `pl.veneerAt id off`) through wrapper placements without
    triggering `String.toByteArray` reduction. -/
private meta def unfoldPlFieldAppExpr (e0 : Expr) : MetaM Expr := do
  let mut cur ← instantiateMVars e0
  for _ in [0:16] do
    let prev := cur
    if let some plE := extractLinkPlacementReceiver? cur then
      if let .const plName _ := plE.getAppFn then
        cur ← try unfoldConstInExpr cur plName catch _ => Pure.pure cur
    for projNm in #[``LinkPlacement.symAddr, ``LinkPlacement.atomAddr, ``LinkPlacement.undefWeak,
        ``LinkPlacement.gotSlot, ``LinkPlacement.veneerAt, ``LinkPlacement.targetBase,
        ``LinkPlacement.isUndefWeakTarget, ``maskDeadSyms, ``rebindPlSym, ``rebindPlAtom1,
        ``pullPlacement, ``pullPlacement0, ``pullPlacementOff, ``remapTarget, ``remapTargetOff,
        ``AtomId.unit, ``AtomId.idx, ``CodeAtomFor.id, ``ObjDataAtomFor.id,
        `AtomSep.ObjLink.CodeAtom.id, `AtomSep.ObjLink.ObjDataAtom.id] do
      if (cur.find? fun sub => sub.isConstOf projNm).isSome then
        cur ← try unfoldConstInExpr cur projNm catch _ => Pure.pure cur
    if !exprHasUnreducedBranchOrBeq cur then
      cur ← withTransparency .reducible (whnf cur)
    if let some cName := cur.getAppFn.constName? then
      if cName.componentsRev.head?.any (fun s => s.toString.startsWith "match_") then
        cur ← try unfoldConstInExpr cur cName catch _ => Pure.pure cur
        if !exprHasUnreducedBranchOrBeq cur then
          cur ← withTransparency .reducible (whnf cur)
    if cur == prev then break
  return cur

/-- Collect closed `String` literals appearing in the heads of a `String` `ite`/`dite`/`cond`
    chain so a batch transfer hoists each branch literal's `mkFastStrBytesEq` proof ONCE across
    all symbols instead of re-proving branch `0..i-1` on every symbol lookup. -/
private meta partial def collectBranchHeadStrings (e : Expr) (fuel : Nat := 512)
    (acc : Array (Expr × String) := #[]) : MetaM (Array (Expr × String)) := do
  if fuel == 0 then return acc
  let c := e.cleanupAnnotations
  let addIfStr (x : Expr) (a : Array (Expr × String)) : MetaM (Array (Expr × String)) := do
    if let some s ← evalClosedStringLit? x then return a.push (x, s)
    return a
  if c.isAppOfArity ``ite 5 || c.isAppOfArity ``dite 5 then
    let args := c.getAppArgs
    let prop := args[1]!.cleanupAnnotations
    if let some (eqTy, lhs, rhs) := prop.eq? then
      if eqTy.cleanupAnnotations.isConstOf ``String then
        let acc ← addIfStr lhs acc
        let acc ← addIfStr rhs acc
        if c.isAppOfArity ``ite 5 then
          return ← collectBranchHeadStrings args[4]! (fuel - 1) acc
        else if let .lam _ _ body _ := args[4]! then
          if !body.hasLooseBVars then
            return ← collectBranchHeadStrings body (fuel - 1) acc
        return acc
      else if eqTy.cleanupAnnotations.isConstOf ``Bool && rhs.cleanupAnnotations.isConstOf ``Bool.true then
        let bc := lhs.cleanupAnnotations
        if bc.isAppOfArity ``BEq.beq 4 && (bc.getArg! 0).cleanupAnnotations.isConstOf ``String then
          let acc ← addIfStr (bc.getArg! 2) acc
          let acc ← addIfStr (bc.getArg! 3) acc
          return ← collectBranchHeadStrings args[4]! (fuel - 1) acc
  else if c.isAppOfArity ``cond 4 then
    let args := c.getAppArgs
    let bc := args[1]!.cleanupAnnotations
    if bc.isAppOfArity ``BEq.beq 4 && (bc.getArg! 0).cleanupAnnotations.isConstOf ``String then
      let acc ← addIfStr (bc.getArg! 2) acc
      let acc ← addIfStr (bc.getArg! 3) acc
      return ← collectBranchHeadStrings args[3]! (fuel - 1) acc
  return acc

/-- Collapse a `String` `ite`/`dite`/`cond` chain using the shared `FastPlTransferM` byte-list
    cache so every unique scrutinee and branch literal string is `let`-bound ONCE across the entire
    batch. -/
private meta def reduceStrBranchChainCached? (e0 : Expr) (maxSteps : Nat := 4096) :
    FastPlTransferM (Option (Expr × Expr)) := do
  let c0 := e0.cleanupAnnotations
  unless !c0.hasLooseBVars &&
      (c0.isAppOfArity ``ite 5 || c0.isAppOfArity ``dite 5 || c0.isAppOfArity ``cond 4) do
    return none
  let mvarId := (← get).mvarId
  let headStrs ← mvarId.withContext (collectBranchHeadStrings c0)
  for (sE, s) in headStrs do
    let _ ← getOrCacheStrBytes sE s
  let cache ← getStrBytesProofMap
  let mvarId2 := (← get).mvarId
  mvarId2.withContext (reduceStrBranchChainRec? e0 cache maxSteps)

/-- Evaluate a concrete `LinkPlacement` field application `lhs` to its concrete value `valExpr` and
    return a cached `let`-bound proof `lhs = valExpr` (`O(L)` kernel time, zero `String.toByteArray`
    reduction). -/
private meta def evalPlFieldValCached (plE : Expr) (fieldNm : Name) (argE : Expr)
    (extraArg? : Option Expr := none) : FastPlTransferM (Expr × Expr) := do
  let keyArg := match extraArg? with
    | none => argE.cleanupAnnotations
    | some a2 => mkApp argE.cleanupAnnotations a2.cleanupAnnotations
  let key := (plE.cleanupAnnotations, fieldNm, keyArg)
  let st0 ← get
  if let some (valE, fid) := st0.fieldVals.get? key then
    return (valE, mkFVar fid)
  let lhs := match extraArg? with
    | none => mkApp2 (mkConst fieldNm) plE argE
    | some a2 => mkApp3 (mkConst fieldNm) plE argE a2
  let mut cur ← (← get).mvarId.withContext (unfoldPlFieldAppExpr lhs)
  let mut hAcc? : Option Expr := none
  -- Phase 1: short-circuit any `String` `match`/`ite`/`dite`/`cond` chains via cached bytes.
  for _ in [0:16] do
    if let some (next, hStep) ← reduceStrBranchChainCached? cur then
      hAcc? ← match hAcc? with
        | none => Pure.pure (some hStep)
        | some prev => (← get).mvarId.withContext do some <$> mkEqTrans prev hStep
      cur ← (← get).mvarId.withContext (unfoldPlFieldAppExpr next)
    else
      break
  -- Phase 2: rewrite any remaining `s.toByteArray.data.toList` (byte-dispatch placements using
  -- `dropBytesPfx`/`lookupBytes`/strided tries) using cached `let` proofs.
  let listU8Ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``UInt8)
  for _ in [0:16] do
    let found? ← (← get).mvarId.withContext (findNestedStrBytesToList? cur)
    let some (bytesSub, sExpr, s) := found? | break
    let (bsExpr, hBytes) ← getOrCacheStrBytes sExpr s
    let (curNext, hStep) ← (← get).mvarId.withContext do
      let valTy ← whnf (← inferType cur)
      let u ← getLevel valTy
      withLocalDeclD `_bs listU8Ty fun z => do
        let (bodyZ, _) := replaceExactSubexpr cur bytesSub z
        let fnLam ← mkLambdaFVars #[z] bodyZ
        let rhs := bodyZ.replaceFVar z bsExpr
        let hCongr := mkAppN (mkConst ``congrArg [Level.one, u])
          #[listU8Ty, valTy, bytesSub, bsExpr, fnLam, hBytes]
        Pure.pure (rhs, hCongr)
    hAcc? ← match hAcc? with
      | none => Pure.pure (some hStep)
      | some prev => (← get).mvarId.withContext do some <$> mkEqTrans prev hStep
    cur := curNext
  -- Phase 3: reduce the string-free `cur` to its closed concrete value (BitVec 64 / Bool / Option).
  let (valExpr, eqTy, prfFinal) ← (← get).mvarId.withContext do
    let valExpr ← withTheReader Core.Context
      (fun ctx => { ctx with maxRecDepth := max ctx.maxRecDepth 65536 }) do
      let w ← whnf cur
      if w.isAppOfArity ``BitVec.ofFin 2 || w.isAppOfArity ``BitVec.ofNat 2 then
        let nW ← whnf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) w)
        if let some n := nW.rawNatLit? then
          return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkRawNatLit n)
      if w.isAppOfArity ``Option.some 2 then
        let inner := w.getArg! 1
        let nW ← whnf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) inner)
        if let some n := nW.rawNatLit? then
          let bv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkRawNatLit n)
          return mkApp2 (mkConst ``Option.some [Level.zero])
            (mkApp (mkConst ``BitVec) (mkNatLit 64)) bv
      return w
    let eqTy ← mkEq lhs valExpr
    let prf ← match hAcc? with
      | none =>
        let tyVal ← inferType valExpr
        let u ← getLevel tyVal
        Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy
          (mkApp2 (mkConst ``Eq.refl [u]) tyVal valExpr))
      | some hAcc =>
        Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy hAcc)
    Pure.pure (valExpr, eqTy, prf)
  let fid ← transferDefineLet "_hpl" eqTy prfFinal
  modify fun st' => { st' with fieldVals := st'.fieldVals.insert key (valExpr, fid) }
  return (valExpr, mkFVar fid)

/-- Prove `pl₁.<field> arg₁ = pl₂.<field> arg₂` via cached `let`-bound `O(L)` proofs. -/
private meta def provePlFieldEqCached (pl₁ pl₂ : Expr) (fieldNm : Name)
    (arg₁ arg₂ : Expr) (extra₁? : Option Expr := none) (extra₂? : Option Expr := none) :
    FastPlTransferM Expr := do
  let kArg₁ := match extra₁? with | none => arg₁.cleanupAnnotations | some e => mkApp arg₁.cleanupAnnotations e.cleanupAnnotations
  let kArg₂ := match extra₂? with | none => arg₂.cleanupAnnotations | some e => mkApp arg₂.cleanupAnnotations e.cleanupAnnotations
  if pl₁.cleanupAnnotations == pl₂.cleanupAnnotations && kArg₁ == kArg₂ then
    return ← (← get).mvarId.withContext do
      let lhs := match extra₁? with
        | none => mkApp2 (mkConst fieldNm) pl₁ arg₁
        | some e => mkApp3 (mkConst fieldNm) pl₁ arg₁ e
      mkEqRefl lhs
  let eqKey := (pl₁.cleanupAnnotations, pl₂.cleanupAnnotations, fieldNm, kArg₁, kArg₂)
  if let some fid := (← get).fieldEqs.get? eqKey then
    return mkFVar fid
  -- Fast path: if both sides unfold directly to the exact same expression (e.g. `veneerAt := none`
  -- or identical `symAddr`/`gotSlot` implementations), return `rfl` with zero `let`-bindings.
  let directRefl? ← (← get).mvarId.withContext do
    let lhs := match extra₁? with
      | none => mkApp2 (mkConst fieldNm) pl₁ arg₁
      | some e => mkApp3 (mkConst fieldNm) pl₁ arg₁ e
    let rhs := match extra₂? with
      | none => mkApp2 (mkConst fieldNm) pl₂ arg₂
      | some e => mkApp3 (mkConst fieldNm) pl₂ arg₂ e
    let u1 ← unfoldPlFieldAppExpr lhs
    let u2 ← unfoldPlFieldAppExpr rhs
    if u1 == u2 then
      let eqTy ← mkEq lhs rhs
      let tyVal ← inferType lhs
      let u ← getLevel tyVal
      return some (mkApp2 (mkConst ``id [Level.zero]) eqTy (mkApp2 (mkConst ``Eq.refl [u]) tyVal lhs))
    return none
  if let some hRefl := directRefl? then
    return hRefl
  let (v1, h1) ← evalPlFieldValCached pl₁ fieldNm arg₁ extra₁?
  let (v2, h2) ← evalPlFieldValCached pl₂ fieldNm arg₂ extra₂?
  let (eqTy, hEq) ← (← get).mvarId.withContext do
    unless v1 == v2 || (← isDefEq v1 v2) do
      throwError "fast_pl_code_transfer: placement mismatch for `{fieldNm}`: `{v1}` ≠ `{v2}`"
    let lhs := match extra₁? with
      | none => mkApp2 (mkConst fieldNm) pl₁ arg₁
      | some e => mkApp3 (mkConst fieldNm) pl₁ arg₁ e
    let rhs := match extra₂? with
      | none => mkApp2 (mkConst fieldNm) pl₂ arg₂
      | some e => mkApp3 (mkConst fieldNm) pl₂ arg₂ e
    let hTrans ← mkEqTrans h1 (← mkEqSymm h2)
    let eqTy ← mkEq lhs rhs
    Pure.pure (eqTy, mkApp2 (mkConst ``id [Level.zero]) eqTy hTrans)
  let fid ← transferDefineLet "_heq" eqTy hEq
  modify fun st' => { st' with fieldEqs := st'.fieldEqs.insert eqKey fid }
  return mkFVar fid

/-- Prove `pl₁.targetBase t₁ = pl₂.targetBase t₂` in `O(L)` using cached `symAddr`/`atomAddr` proofs. -/
private meta def proveTargetBaseEqCached (pl₁ pl₂ t₁ t₂ : Expr) : FastPlTransferM Expr := do
  let (t1W, t2W) ← (← get).mvarId.withContext do Pure.pure (← whnf t₁, ← whnf t₂)
  if t1W.isAppOfArity ``TargetRef.sym 2 then
    let s1 := t1W.appFn!.appArg!
    let w1 := t1W.appArg!
    if t2W.isAppOfArity ``TargetRef.sym 2 then
      let s2 := t2W.appFn!.appArg!
      let hSym ← provePlFieldEqCached pl₁ pl₂ ``LinkPlacement.symAddr s1 s2
      return ← (← get).mvarId.withContext do
        let eqTy ← mkEq (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₁ t₁)
          (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₂ t₂)
        Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy hSym)
    else
      let (v1, h1) ← evalPlFieldValCached pl₁ ``LinkPlacement.symAddr s1
      let (v2, h2) ← evalPlFieldValCached pl₂ ``LinkPlacement.targetBase t₂
      return ← (← get).mvarId.withContext do
        unless v1 == v2 || (← isDefEq v1 v2) do
          throwError "fast_pl_code_transfer: targetBase mismatch `{v1}` ≠ `{v2}`"
        let prf := mkAppN (mkConst ``targetBase_sym_eq) #[pl₁, pl₂, s1, w1, t₂, v1, h1, h2]
        let eqTy ← mkEq (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₁ t₁)
          (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₂ t₂)
        Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy prf)
  else if t1W.isAppOfArity ``TargetRef.atom 2 then
    let id1 := t1W.appFn!.appArg!
    let off1 := t1W.appArg!
    if t2W.isAppOfArity ``TargetRef.atom 2 && off1 == t2W.appArg! then
      let id2 := t2W.appFn!.appArg!
      let hAtom ← provePlFieldEqCached pl₁ pl₂ ``LinkPlacement.atomAddr id1 id2
      return ← (← get).mvarId.withContext do
        let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
        let offBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) off1
        let fnLam ← withLocalDeclD `_a bv64 fun a => do
          mkLambdaFVars #[a] (← mkAppM ``HAdd.hAdd #[a, offBv])
        let hAdd ← mkCongrArg fnLam hAtom
        let eqTy ← mkEq (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₁ t₁)
          (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₂ t₂)
        Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy hAdd)
    else
      let (v1, h1) ← evalPlFieldValCached pl₁ ``LinkPlacement.atomAddr id1
      let (v2, h2) ← evalPlFieldValCached pl₂ ``LinkPlacement.targetBase t₂
      return ← (← get).mvarId.withContext do
        let offBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) off1
        let expected ← mkAppM ``HAdd.hAdd #[v1, offBv]
        unless ← isDefEq expected v2 do
          throwError "fast_pl_code_transfer: atom targetBase mismatch `{expected}` ≠ `{v2}`"
        let h2b := mkApp2 (mkConst ``id [Level.zero])
          (← mkEq (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₂ t₂) expected) h2
        let prf := mkAppN (mkConst ``targetBase_atom_eq) #[pl₁, pl₂, id1, off1, t₂, v1, h1, h2b]
        let eqTy ← mkEq (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₁ t₁)
          (mkApp2 (mkConst ``LinkPlacement.targetBase) pl₂ t₂)
        Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy prf)
  else
    provePlFieldEqCached pl₁ pl₂ ``LinkPlacement.targetBase t₁ t₂

/-- Prove `pl₁.isUndefWeakTarget t₁ = pl₂.isUndefWeakTarget t₂` in `O(L)` using cached proofs. -/
private meta def proveIsUndefWeakEqCached (pl₁ pl₂ t₁ t₂ : Expr) : FastPlTransferM Expr := do
  let (t1W, t2W) ← (← get).mvarId.withContext do Pure.pure (← whnf t₁, ← whnf t₂)
  let isWeakSym (tW : Expr) : MetaM (Option Expr) := do
    if tW.isAppOfArity ``TargetRef.sym 2 then
      let wW ← whnf tW.appArg!
      if wW.isConstOf ``Bool.true then return some tW.appFn!.appArg!
    return none
  let w1? ← (← get).mvarId.withContext (isWeakSym t1W)
  let w2? ← (← get).mvarId.withContext (isWeakSym t2W)
  match w1?, w2? with
  | none, none =>
    return ← (← get).mvarId.withContext do
      let eqTy ← mkEq (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₁ t₁)
        (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₂ t₂)
      Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)))
  | some s1, some s2 =>
    let hW ← provePlFieldEqCached pl₁ pl₂ ``LinkPlacement.undefWeak s1 s2
    return ← (← get).mvarId.withContext do
      let eqTy ← mkEq (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₁ t₁)
        (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₂ t₂)
      Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy hW)
  | some s1, none =>
    let (v1, h1) ← evalPlFieldValCached pl₁ ``LinkPlacement.undefWeak s1
    return ← (← get).mvarId.withContext do
      let h2 := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
      let h2t := mkApp2 (mkConst ``id [Level.zero])
        (← mkEq (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₂ t₂) v1) h2
      let prf := mkAppN (mkConst ``isUndefWeakTarget_sym_eq) #[pl₁, pl₂, s1, t₂, v1, h1, h2t]
      let eqTy ← mkEq (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₁ t₁)
        (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₂ t₂)
      Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy prf)
  | none, some s2 =>
    let (v2, h2) ← evalPlFieldValCached pl₂ ``LinkPlacement.undefWeak s2
    return ← (← get).mvarId.withContext do
      let h1 := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
      let h1t := mkApp2 (mkConst ``id [Level.zero])
        (← mkEq (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₁ t₁) v2) h1
      let hSym ← mkEqSymm (mkAppN (mkConst ``isUndefWeakTarget_sym_eq) #[pl₂, pl₁, s2, t₁, v2, h2, h1t])
      let eqTy ← mkEq (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₁ t₁)
        (mkApp2 (mkConst ``LinkPlacement.isUndefWeakTarget) pl₂ t₂)
      Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy hSym)

/-- Extract the elements of a concrete `List α` expression via `whnf`. -/
private meta def extractConcreteListElems (e : Expr) : MetaM (Array Expr) := do
  let mut cur ← whnf e
  let mut out : Array Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    out := out.push cur.appFn!.appArg!
    cur ← whnf cur.appArg!
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "fast_pl_code_transfer: expected concrete list, stuck at:\n  {cur}"
  return out

/-- Evaluate a closed `Bool` expression (such as `isBranch26Kind r.kind`) via `whnf`. -/
private meta def evalSmallBool (e : Expr) : MetaM Bool := do
  let w ← whnf e
  if w.isConstOf ``Bool.true then return true
  if w.isConstOf ``Bool.false then return false
  throwError "fast_pl_code_transfer: expected closed Bool, got `{w}`"

/-- Prove `(t₁ == t₁') = (t₂ == t₂')` in `O(L)` using cached string byte-list proofs. -/
private meta def proveTargetBeqAgreeCached (t₁ t₁' t₂ t₂' : Expr) : FastPlTransferM Expr := do
  if t₁ == t₂ && t₁' == t₂' then
    return ← (← get).mvarId.withContext do
      let lhs ← mkAppM ``BEq.beq #[t₁, t₁']
      mkEqRefl lhs
  let evalTargetBeq (a b : Expr) : FastPlTransferM (Bool × Expr) := do
    if a == b then
      let h ← (← get).mvarId.withContext do
        mkAppOptM ``beq_self_eq_true #[some (mkConst ``TargetRef), none, none, some a]
      return (true, h)
    let (aW, bW) ← (← get).mvarId.withContext do Pure.pure (← whnf a, ← whnf b)
    if aW.isAppOfArity ``TargetRef.sym 2 && bW.isAppOfArity ``TargetRef.sym 2 then
      let s1E := aW.appFn!.appArg!; let w1E := aW.appArg!
      let s2E := bW.appFn!.appArg!; let w2E := bW.appArg!
      let (s1?, s2?, w1B, w2B) ← (← get).mvarId.withContext do
        Pure.pure (← evalClosedStringLit? s1E, ← evalClosedStringLit? s2E,
          ← evalSmallBool w1E, ← evalSmallBool w2E)
      if let (some s1, some s2) := (s1?, s2?) then
        let (bs1, h1) ← getOrCacheStrBytes s1E s1
        let (bs2, h2) ← getOrCacheStrBytes s2E s2
        let bVal := (s1 == s2) && (w1B == w2B)
        let h ← (← get).mvarId.withContext do
          let hRaw := mkAppN (mkConst ``FastStrCore.targetRef_beq_sym_of_bytes)
            #[s1E, s2E, w1E, w2E, bs1, bs2, h1, h2]
          let eqTy ← mkEq (← mkAppM ``BEq.beq #[a, b]) (if bVal then mkConst ``Bool.true else mkConst ``Bool.false)
          Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy hRaw)
        return (bVal, h)
    else if aW.isAppOfArity ``TargetRef.sym 2 && bW.isAppOfArity ``TargetRef.atom 2 then
      let h ← (← get).mvarId.withContext do
        let hRaw := mkApp4 (mkConst ``FastStrCore.targetRef_beq_sym_atom)
          aW.appFn!.appArg! aW.appArg! bW.appFn!.appArg! bW.appArg!
        let eqTy ← mkEq (← mkAppM ``BEq.beq #[a, b]) (mkConst ``Bool.false)
        Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy hRaw)
      return (false, h)
    else if aW.isAppOfArity ``TargetRef.atom 2 && bW.isAppOfArity ``TargetRef.sym 2 then
      let h ← (← get).mvarId.withContext do
        let hRaw := mkApp4 (mkConst ``FastStrCore.targetRef_beq_atom_sym)
          aW.appFn!.appArg! aW.appArg! bW.appFn!.appArg! bW.appArg!
        let eqTy ← mkEq (← mkAppM ``BEq.beq #[a, b]) (mkConst ``Bool.false)
        Pure.pure (mkApp2 (mkConst ``id [Level.zero]) eqTy hRaw)
      return (false, h)
    -- Fallback for short `.atom` targets (e.g. `⟨"", 1⟩`)
    let (bVal, h) ← (← get).mvarId.withContext do
      let beqE ← mkAppM ``BEq.beq #[a, b]
      let bVal ← evalSmallBool beqE
      let rhs := if bVal then mkConst ``Bool.true else mkConst ``Bool.false
      let eqTy ← mkEq beqE rhs
      Pure.pure (bVal, mkApp2 (mkConst ``id [Level.zero]) eqTy
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) rhs))
    return (bVal, h)
  let (b1, h1) ← evalTargetBeq t₁ t₁'
  let (b2, h2) ← evalTargetBeq t₂ t₂'
  if b1 != b2 then
    throwError "fast_pl_code_transfer: relax pair target-equality disagreement"
  return ← (← get).mvarId.withContext do
    let bExpr := if b1 then mkConst ``Bool.true else mkConst ``Bool.false
    Pure.pure (mkAppN (mkConst ``relaxTargetEq_of_eq) #[t₁, t₁', t₂, t₂', bExpr, h1, h2])

/-- Build a proof of `CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂` inside `FastPlTransferM`,
    sharing `let`-bound `O(L)` byte-list and placement-equality proofs across all relocation sites. -/
private meta def proveCodeRelocsSimCached
    (id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂ : Expr) : FastPlTransferM Expr := do
  let (sites₁, sites₂) ← (← get).mvarId.withContext do
    Pure.pure (← extractConcreteListElems rs₁, ← extractConcreteListElems rs₂)
  unless sites₁.size == sites₂.size do
    throwError "fast_pl_code_transfer: relocation list length mismatch ({sites₁.size} vs {sites₂.size})"
  -- Pre-extract concrete `(offset, kind, target, addend)` for each site without touching `atom.bytes`
  let extractSite (r : Expr) : MetaM (Expr × Expr × Expr × Expr × Nat) := do
    let rw ← whnf r
    let (offE, kindE, tgtE, addE) ←
      if rw.isAppOfArity `AtomSep.ObjLink.RelocSite.mk 4 then
        let args := rw.getAppArgs
        Pure.pure (args[0]!, args[1]!, args[2]!, args[3]!)
      else if rw.isAppOfArity ``RelocSiteFor.mk 5 then
        let args := rw.getAppArgs
        Pure.pure (args[1]!, args[2]!, args[3]!, args[4]!)
      else
        throwError "fast_pl_code_transfer: expected RelocSite.mk / RelocSiteFor.mk, got `{rw}`"
    let offW ← whnf offE
    let some offNat := offW.rawNatLit?
      | throwError "fast_pl_code_transfer: expected concrete Nat offset, got `{offW}`"
    return (offE, kindE, tgtE, addE, offNat)
  let (info₁, info₂) ← (← get).mvarId.withContext (n := MetaM) do
    let i1 ← sites₁.mapM extractSite
    let i2 ← sites₂.mapM extractSite
    Pure.pure (i1, i2)
  let sameAll := all₁ == all₂ && rs₁ == rs₂
  -- For `relaxNextTargetEq`, build offset → site map on `all₁`/`all₂` only if `!sameAll`
  let mut allMap₁ : Std.HashMap Nat Expr := {}
  let mut allMap₂ : Std.HashMap Nat Expr := {}
  if !sameAll then
    let (allS₁, allS₂) ← (← get).mvarId.withContext do
      Pure.pure (← extractConcreteListElems all₁, ← extractConcreteListElems all₂)
    for r in allS₁ do
      let (_, _, t, _, off) ← (← get).mvarId.withContext (extractSite r)
      if !allMap₁.contains off then allMap₁ := allMap₁.insert off t
    for r in allS₂ do
      let (_, _, t, _, off) ← (← get).mvarId.withContext (extractSite r)
      if !allMap₂.contains off then allMap₂ := allMap₂.insert off t
  let mut prf := mkConst ``True.intro
  let n := sites₁.size
  for kRev in [0:n] do
    let i := n - 1 - kRev
    let r₁ := sites₁[i]!
    let (off₁, kind₁, tgt₁, add₁, offNat₁) := info₁[i]!
    let (off₂, kind₂, tgt₂, add₂, _) := info₂[i]!
    let (isBr26, isGot, isRelaxHead, hOff, hKind, hAdd) ← (← get).mvarId.withContext do
      let isBr ← evalSmallBool (mkApp (mkConst `AtomSep.ObjLink.isBranch26Kind) kind₁)
      let isG ← evalSmallBool (mkApp (mkConst `AtomSep.ObjLink.isGotRelocKind) kind₁)
      let isRh ← evalSmallBool (mkApp (mkConst `AtomSep.ObjLink.isRelaxPairHeadKind) kind₁)
      let hO ← mkEqRefl off₁
      let hK ← mkEqRefl kind₁
      let hA ← mkEqRefl add₁
      let _ := (off₂, kind₂, add₂)
      Pure.pure (isBr, isG, isRh, hO, hK, hA)
    let hTgt ← proveTargetBaseEqCached pl₁ pl₂ tgt₁ tgt₂
    let hWeak ←
      if isBr26 then proveIsUndefWeakEqCached pl₁ pl₂ tgt₁ tgt₂
      else Pure.pure (mkConst ``True.intro)
    let hGot ←
      if isGot then provePlFieldEqCached pl₁ pl₂ ``LinkPlacement.gotSlot tgt₁ tgt₂
      else Pure.pure (mkConst ``True.intro)
    let hVen ←
      if isBr26 then provePlFieldEqCached pl₁ pl₂ ``LinkPlacement.veneerAt id₁ id₂ (some off₁) (some off₂)
      else Pure.pure (mkConst ``True.intro)
    let hRelax ←
      if !isRelaxHead then
        Pure.pure (mkConst ``True.intro)
      else if sameAll then
        Pure.pure (mkApp2 (mkConst `AtomSep.ObjLink.relaxNextTargetEq_refl) all₁ r₁)
      else
        match allMap₁.get? (offNat₁ + 4), allMap₂.get? (offNat₁ + 4) with
        | some t₁', some t₂' => proveTargetBeqAgreeCached tgt₁ t₁' tgt₂ t₂'
        | none, none => Pure.pure (mkConst ``True.intro)
        | _, _ => throwError "fast_pl_code_transfer: mismatched +4 relax partner at offset {offNat₁}"
    prf ← (← get).mvarId.withContext do
      let p7 ← mkAppM ``And.intro #[hRelax, prf]
      let p6 ← mkAppM ``And.intro #[hVen, p7]
      let p5 ← mkAppM ``And.intro #[hGot, p6]
      let p4 ← mkAppM ``And.intro #[hWeak, p5]
      let p3 ← mkAppM ``And.intro #[hTgt, p4]
      let p2 ← mkAppM ``And.intro #[hAdd, p3]
      let p1 ← mkAppM ``And.intro #[hKind, p2]
      mkAppM ``And.intro #[hOff, p1]
  return prf

/-- Build a proof of `DataRelocsSimFor arch pl₁ pl₂ rs₁ rs₂` inside `FastPlTransferM`. -/
private meta def proveDataRelocsSimCached (pl₁ pl₂ rs₁ rs₂ : Expr) : FastPlTransferM Expr := do
  let (sites₁, sites₂) ← (← get).mvarId.withContext do
    Pure.pure (← extractConcreteListElems rs₁, ← extractConcreteListElems rs₂)
  unless sites₁.size == sites₂.size do
    throwError "fast_pl_code_transfer: data relocation list length mismatch ({sites₁.size} vs {sites₂.size})"
  let extractSite (r : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
    let rw ← whnf r
    if rw.isAppOfArity `AtomSep.ObjLink.RelocSite.mk 4 then
      let args := rw.getAppArgs
      return (args[0]!, args[1]!, args[2]!, args[3]!)
    else if rw.isAppOfArity ``RelocSiteFor.mk 5 then
      let args := rw.getAppArgs
      return (args[1]!, args[2]!, args[3]!, args[4]!)
    else
      throwError "fast_pl_code_transfer: expected RelocSite.mk / RelocSiteFor.mk, got `{rw}`"
  let mut prf := mkConst ``True.intro
  let n := sites₁.size
  for kRev in [0:n] do
    let i := n - 1 - kRev
    let (off₁, kind₁, tgt₁, add₁) ← (← get).mvarId.withContext (extractSite sites₁[i]!)
    let (_, _, tgt₂, _) ← (← get).mvarId.withContext (extractSite sites₂[i]!)
    let (hOff, hKind, hAdd) ← (← get).mvarId.withContext do
      Pure.pure (← mkEqRefl off₁, ← mkEqRefl kind₁, ← mkEqRefl add₁)
    let hTgt ← proveTargetBaseEqCached pl₁ pl₂ tgt₁ tgt₂
    prf ← (← get).mvarId.withContext do
      let p3 ← mkAppM ``And.intro #[hTgt, prf]
      let p2 ← mkAppM ``And.intro #[hAdd, p3]
      let p1 ← mkAppM ``And.intro #[hKind, p2]
      mkAppM ``And.intro #[hOff, p1]
  return prf

/-- Build a self-contained `O(L)` proof term of `CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂`,
    hoisting `let`-bound `mkFastStrBytesEq` and per-symbol equality proofs once per unique string
    (zero `String.beq` / `List.contains` / `String.toByteArray` kernel reduction). -/
meta def mkFastCodeRelocsSim (id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂ : Expr) : MetaM Expr := do
  withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := max ctx.maxRecDepth 65536 }) do
    let tgt := mkAppN (mkConst `AtomSep.ObjLink.CodeRelocsSim) #[id₁, pl₁, id₂, pl₂, all₁, all₂, rs₁, rs₂]
    let m ← mkFreshExprSyntheticOpaqueMVar tgt
    let (body, stFinal) ← (proveCodeRelocsSimCached id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂).run { mvarId := m.mvarId! }
    stFinal.mvarId.withContext do
      let prf := mkApp2 (mkConst ``id [Level.zero]) tgt body
      stFinal.mvarId.assign prf
    instantiateMVars m

/-- Recursively solve a batch placement-transfer goal (`CodeRelocsSim`, `DataRelocsSim`,
    `CodeAtomLoaded` / `RODataAtomLoaded` equality or entailment, `sepConj` / `sepCodeList` trees,
    conjunctions `∧`, or placement field equalities) sharing ONE `FastPlTransferState` cache. -/
private meta partial def proveTransferGoalCached (goalTy : Expr) : FastPlTransferM Expr := do
  let tgt := goalTy.cleanupAnnotations
  -- 1. Direct `CodeRelocsSim`
  if tgt.isAppOfArity `AtomSep.ObjLink.CodeRelocsSim 8 then
    let args := tgt.getAppArgs
    let prf ← proveCodeRelocsSimCached args[0]! args[1]! args[2]! args[3]! args[4]! args[5]! args[6]! args[7]!
    return mkApp2 (mkConst ``id [Level.zero]) tgt prf
  -- 2. Direct `DataRelocsSim` / `DataRelocsSimFor`
  if tgt.isAppOfArity `AtomSep.ObjLink.DataRelocsSim 4 then
    let args := tgt.getAppArgs
    let prf ← proveDataRelocsSimCached args[0]! args[1]! args[2]! args[3]!
    return mkApp2 (mkConst ``id [Level.zero]) tgt prf
  if tgt.isAppOfArity ``DataRelocsSimFor 6 then
    let args := tgt.getAppArgs
    let prf ← proveDataRelocsSimCached args[2]! args[3]! args[4]! args[5]!
    return mkApp2 (mkConst ``id [Level.zero]) tgt prf
  -- 3. Conjunction `P ∧ Q`
  if tgt.isAppOfArity ``And 2 then
    let p1 ← proveTransferGoalCached (tgt.getArg! 0)
    let p2 ← proveTransferGoalCached (tgt.getArg! 1)
    return ← (← get).mvarId.withContext do mkAppM ``And.intro #[p1, p2]
  -- 4. Equality `lhs = rhs`
  if let some (eqTy, lhs, rhs) := tgt.eq? then
    let lhsC := lhs.cleanupAnnotations
    let rhsC := rhs.cleanupAnnotations
    if lhsC == rhsC then
      return ← (← get).mvarId.withContext (mkEqRefl lhs)
    -- 4a. `CodeAtomLoaded atom pl₁ = CodeAtomLoaded atom pl₂`
    if lhsC.isAppOfArity `AtomSep.ObjLink.CodeAtomLoaded 2 &&
       rhsC.isAppOfArity `AtomSep.ObjLink.CodeAtomLoaded 2 &&
       lhsC.getArg! 0 == rhsC.getArg! 0 then
      let atom := lhsC.getArg! 0
      let pl₁ := lhsC.getArg! 1
      let pl₂ := rhsC.getArg! 1
      let idE := mkApp (mkConst `AtomSep.ObjLink.CodeAtom.id) atom
      let relocsE := mkApp (mkConst `AtomSep.ObjLink.CodeAtom.relocs) atom
      let hBase ← provePlFieldEqCached pl₁ pl₂ ``LinkPlacement.atomAddr idE idE
      let hSim ← proveCodeRelocsSimCached idE pl₁ idE pl₂ relocsE relocsE relocsE relocsE
      return mkAppN (mkConst `AtomSep.ObjLink.codeAtomLoaded_eq_of_sim) #[atom, pl₁, pl₂, hBase, hSim]
    -- 4b. `RODataAtomLoaded atom pl₁ = RODataAtomLoaded atom pl₂`
    if lhsC.isAppOfArity `AtomSep.ObjLink.RODataAtomLoaded 2 &&
       rhsC.isAppOfArity `AtomSep.ObjLink.RODataAtomLoaded 2 &&
       lhsC.getArg! 0 == rhsC.getArg! 0 then
      let atom := lhsC.getArg! 0
      let pl₁ := lhsC.getArg! 1
      let pl₂ := rhsC.getArg! 1
      let idE := mkApp (mkConst `AtomSep.ObjLink.ObjDataAtom.id) atom
      let relocsE := mkApp (mkConst `AtomSep.ObjLink.ObjDataAtom.relocs) atom
      let hBase ← provePlFieldEqCached pl₁ pl₂ ``LinkPlacement.atomAddr idE idE
      let hSim ← proveDataRelocsSimCached pl₁ pl₂ relocsE relocsE
      return mkAppN (mkConst `AtomSep.ObjLink.roDataAtomLoaded_eq_of_sim) #[atom, pl₁, pl₂, hBase, hSim]
    -- 4c. `sepConj P1 P2 = sepConj Q1 Q2`
    if lhsC.isAppOfArity `AtomSep.sepConj 2 && rhsC.isAppOfArity `AtomSep.sepConj 2 then
      let p1 ← proveTransferGoalCached (← (← get).mvarId.withContext (mkEq (lhsC.getArg! 0) (rhsC.getArg! 0)))
      let p2 ← proveTransferGoalCached (← (← get).mvarId.withContext (mkEq (lhsC.getArg! 1) (rhsC.getArg! 1)))
      return ← (← get).mvarId.withContext do
        mkCongr (← mkCongrArg (mkConst `AtomSep.sepConj) p1) p2
    -- 4d. Direct `LinkPlacement` field equality (`pl₁.symAddr s = pl₂.symAddr s`, etc.)
    if let (some pl₁, some pl₂) := (extractLinkPlacementReceiver? lhsC, extractLinkPlacementReceiver? rhsC) then
      if let some fnNm := lhsC.getAppFn.constName? then
        if rhsC.getAppFn.constName? == some fnNm then
          let a1 := lhsC.getAppArgs; let a2 := rhsC.getAppArgs
          if fnNm == ``LinkPlacement.veneerAt && a1.size == 3 && a2.size == 3 then
            return ← provePlFieldEqCached pl₁ pl₂ fnNm a1[1]! a2[1]! (some a1[2]!) (some a2[2]!)
          else if a1.size == 2 && a2.size == 2 then
            return ← provePlFieldEqCached pl₁ pl₂ fnNm a1[1]! a2[1]!
    -- 4e. Unfold matching user-defined `SepProp` wrapper (e.g., `sepCodeList atoms pl₁ = sepCodeList atoms pl₂`)
    if eqTy.cleanupAnnotations.isConstOf `AtomSep.SepProp then
      let (lhsU, rhsU) ← (← get).mvarId.withContext do
        let u1 ← whnfD lhsC
        let u2 ← whnfD rhsC
        Pure.pure (u1, u2)
      if lhsU != lhsC || rhsU != rhsC then
        let subTy ← (← get).mvarId.withContext (mkEq lhsU rhsU)
        let prf ← proveTransferGoalCached subTy
        return mkApp2 (mkConst ``id [Level.zero]) tgt prf
  -- 5. Entailment `P ⊢ Q`
  if tgt.isAppOfArity `AtomSep.Entails 2 then
    let lhsC := (tgt.getArg! 0).cleanupAnnotations
    let rhsC := (tgt.getArg! 1).cleanupAnnotations
    if lhsC == rhsC then
      return mkApp (mkConst `AtomSep.Entails.rfl) lhsC
    if lhsC.isAppOfArity `AtomSep.ObjLink.CodeAtomLoaded 2 &&
       rhsC.isAppOfArity `AtomSep.ObjLink.CodeAtomLoaded 2 &&
       lhsC.getArg! 0 == rhsC.getArg! 0 then
      let hEq ← proveTransferGoalCached (← (← get).mvarId.withContext (mkEq lhsC rhsC))
      return mkApp3 (mkConst `AtomSep.Entails.of_eq) lhsC rhsC hEq
    if lhsC.isAppOfArity `AtomSep.ObjLink.RODataAtomLoaded 2 &&
       rhsC.isAppOfArity `AtomSep.ObjLink.RODataAtomLoaded 2 &&
       lhsC.getArg! 0 == rhsC.getArg! 0 then
      let hEq ← proveTransferGoalCached (← (← get).mvarId.withContext (mkEq lhsC rhsC))
      return mkApp3 (mkConst `AtomSep.Entails.of_eq) lhsC rhsC hEq
    if lhsC.isAppOfArity `AtomSep.sepConj 2 && rhsC.isAppOfArity `AtomSep.sepConj 2 then
      let p1 ← proveTransferGoalCached (mkApp2 (mkConst `AtomSep.Entails) (lhsC.getArg! 0) (rhsC.getArg! 0))
      let p2 ← proveTransferGoalCached (mkApp2 (mkConst `AtomSep.Entails) (lhsC.getArg! 1) (rhsC.getArg! 1))
      return mkAppN (mkConst `AtomSep.sepConj_mono)
        #[lhsC.getArg! 0, rhsC.getArg! 0, lhsC.getArg! 1, rhsC.getArg! 1, p1, p2]
    -- Unfold user-defined `SepProp` wrapper (e.g., `sepCodeList atoms pl₁ ⊢ sepCodeList atoms pl₂`)
    let (lhsU, rhsU) ← (← get).mvarId.withContext do
      Pure.pure (← whnfD lhsC, ← whnfD rhsC)
    if lhsU != lhsC || rhsU != rhsC then
      let prf ← proveTransferGoalCached (mkApp2 (mkConst `AtomSep.Entails) lhsU rhsU)
      return mkApp2 (mkConst ``id [Level.zero]) tgt prf
  throwError "fast_pl_code_transfer: unsupported goal shape:\n  {tgt}"

/-- Reusable `O(L)` batch placement-transfer tactic discharging `CodeRelocsSim`, `DataRelocsSim`,
    `CodeAtomLoaded` / `RODataAtomLoaded` equality or entailment, `sepConj` / `sepCodeList` trees,
    and conjunctions thereof by caching `mkFastStrBytesEq` and per-symbol equality proofs ONCE per
    unique symbol in `let`-bindings (zero `String.beq`, `List.contains`, or `String.toByteArray`
    kernel reduction). -/
syntax (name := fastPlCodeTransferTac) "fast_pl_code_transfer" : tactic

@[tactic fastPlCodeTransferTac]
meta def evalFastPlCodeTransfer : Tactic := fun _ => do
  withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := max ctx.maxRecDepth 65536 }) do
    let g ← getMainGoal
    let tgt ← g.withContext do instantiateMVars (← g.getType)
    let (prf, stFinal) ← (proveTransferGoalCached tgt).run { mvarId := g }
    stFinal.mvarId.withContext do
      stFinal.mvarId.assign (mkApp2 (mkConst ``id [Level.zero]) tgt prf)
    replaceMainGoal []

end MetaHelpers

end

end AtomSep.ObjLink
