/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import LawfulBitCodec lemmas in exported codec theorems
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import SmallP appears in exported code-size statements
public import Computational.Proofs.WordRAM.Native.DesCost  -- proof-setup: allow-public-import Lay, TagLay, NDesI, ndes, nwCode, layK, layWB appear in public signatures
public import Computational.Proofs.WordRAM.Native.SerI  -- proof-setup: allow-public-import wrConst, wrConstSeq, nwSerPre, nwSerPost appear in public code generators
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav

/-!
# Declarative Wire-Codec Schema ADT, Functional Codecs & Word-RAM Compiler (`CodecSchema/Schema`)

**Not trusted.** Strictly layered above `RamLib/`, `Native/{Layout,Code,Des*,SerI}`,
`Compile/MacroWord/`, and `Compile/CodeSizeCompile` — zero upward imports of `Templates/*`,
`Touched/*`, `Session/*`, or `Form1/*`.

Defines the unified bidirectional wire-codec schema `WireSchema S t` (and tagged-branch chain
`TagSchema S t`) covering all ten wire-format constructors:
`unit | bool | nat | fixed k | bytes b | blob b fr | prod | opt | sum | list | tagged`.

## Contents
1. **Base codecs & `WireSchema` / `TagSchema` ADT (§1):**
   `BaseCodec S`, `WireSchema S t`, `TagSchema S t`, and `WireView S α t` (bijective view
   connecting arbitrary Lean wire types `α` to `t.denote`).
2. **Exact functional `encode` / `decode`, `Valid`, `WF`, `toLay`, and `LawfulBitCodec` (§2):**
   Computable `encode` / `decode`, exact agreement `encode_eq_layEnc` with `Native.Layout.layEnc`,
   structural prefix round-trip `decode_encode` across all constructors, synthesized
   `LawfulBitCodec` instances (both on valid subtypes and unconditionally on `fixed`-free schemas),
   and static bit-length lower/upper bounds (`minBits`, `fixedBitLen`).
3. **Static code-size, stack, constant, and linear-cost metrics (§3):**
   Offset- and `w`-independent metrics for both directions (`desLen`, `desMaxK`, `desK`,
   `desSlope`, `desConst`, `desTD`, `desSlopeTD`; `serStk`, `serLen`, `serMaxK`, `serConst`,
   `serSlope`, `serTD`).
4. **Direct Word-RAM code compilation (§4):**
   * Deserializer: `compileDesNode`, `compileDesCode` (`nwCode`), `compileDesPhaseCode`
     (`desPrologueN ++ nwCode`).
   * Serializer: `compileSerCode`, `compileTagSerCode`, `compileSerBlock` (`nwSerCodeS`, reducing
     to `nwSerCode` when `serStk = 0`), covering ALL constructors including `fixed k` (`wrFix`),
     `bytes`/`blob` (`wrBlob`), stack-buffered `list`, and `tagged` multi-constructor chains.
5. **Structural `code_length`, `QFree`, and `SmallP N` theorems (§5):**
   One structural theorem per direction covering ALL constructors (including `list` for both
   deserializers and serializers, closing the `NoListLay` restriction of `Native/DesSlope`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Schema

open _root_.MainSecurity (BitCodec LawfulBitCodec RAMInstr RAMCond RAMBinOp Fits wordsFor
  packBits bitsToNat natToBits)
open _root_.ReductionDsl (Sig Ty SigCodec)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_ofFn_testBit
  take_append_of_eq_length drop_append_of_eq_length lawfulBitCodec_nat)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT regX regOut regLen)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree QFree.cons QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  navStep navSteps navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit qfree_navCode qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desProdP1 desProdP2 desRestoreR
  desOptArmP desSumArmP)
open Computational.Proofs.WordRAM.Native.Layout (Frame encList Lay TagLay fixBits fixBits_length
  layEnc layEncList tagPay LayOK LayOKList TagOK)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.Code (loopC rdBit maxCode rdNatBody rdNat rdFix
  putBit putD cpBit cpN cpFrame cpFrameLen baseFin rdBase wrConst wrNat wrFix blobLen wrBlob
  putBit_length wrConst_length wrNat_length wrFix_length wrBlob_length rdFix_length rdNat_length
  cpBit_length cpN_length cpFrame_length rdBase_length loopC_length)
open Computational.Proofs.WordRAM.Native.DesI (NDesI ndesUnit ndesBool ndesNat ndesFix ndesBase
  qfree_rdFix qfree_rdNat qfree_rdBase)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOpt ndesOptCode ndesSum ndesSumCode)
open Computational.Proofs.WordRAM.Native.DesList (ndesList ndesListCode nlPre nlB1 nlB2)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth NTagI ntagOne ntagP ntagCons
  ntagConsCode ndesTag ndesTagCode)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP nwP_length qfree_nwP nwCode nwCode_length
  qfree_nwCode)
open Computational.Proofs.WordRAM.Native.DesCost (layK tagK layWB tagWB layW_of_le)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq wrConstSeq_length qfree_wrConst
  qfree_wrConstSeq nwSerPre nwSerPost nwSerPre_length nwSerPost_length)

/-! ## §1. Base Codecs, `WireSchema` / `TagSchema` ADT, and `WireView` -/

/-- A lawful bit-level codec family for every abstract base sort of signature `S`. -/
structure BaseCodec (S : Sig) where
  enc : (b : S.Base) → S.den b → List Bool
  dec : (b : S.Base) → List Bool → Option (S.den b × List Bool)
  lawful : ∀ (b : S.Base) (v : S.den b) (rest : List Bool),
    dec b (enc b v ++ rest) = some (v, rest)

/-- Build a `BaseCodec S` from any `SigCodec S` whose base-sort `BitCodec`s are lawful. -/
@[expose] def BaseCodec.ofSigCodec (S : Sig) [C : SigCodec S]
    (hlaw : ∀ b : S.Base, @LawfulBitCodec (S.den b) (C.codec b)) : BaseCodec S where
  enc := sEnc
  dec b := (C.codec b).decode
  lawful b v rest := hlaw b v rest

mutual

/-- **Declarative bidirectional wire-codec schema** for DSL type `t : Ty S`.

Covers all ten canonical wire-format constructors (`unit`, `bool`, `nat`, `fixed k`, `bytes b`,
general framed `blob b fr`, `prod`, `opt`, `sum`, `list`, and `tagged` multi-constructor chains).
Compiles directly to both Word-RAM deserializers (`Native.Des.ndes` + `nwCode`) and Word-RAM
serializers (`compileSerCode` + `compileSerBlock`), while simultaneously inducing exact functional
`encode`/`decode` with a structural `LawfulBitCodec` round-trip proof. -/
inductive WireSchema (S : Sig) : Ty S → Type where
  | unit : WireSchema S .unit
  | bool : WireSchema S .bool
  /-- Self-delimiting framed `ℕ` (`[true, b]` per LSB bit, terminated by `[false, false]`). -/
  | nat : WireSchema S .nat
  /-- Fixed-width `k`-bit unsigned integer (LSB first; valid on `n < 2 ^ k`). -/
  | fixed (k : Nat) : WireSchema S .nat
  /-- Byte-string base sort (`Frame.listFixed 8`, `9 * n + 1` bits). -/
  | bytes (b : S.Base) : WireSchema S (.base b)
  /-- General self-delimiting framed base sort (`fixed k`, `listFixed k`, or `seq`). -/
  | blob (b : S.Base) (fr : Frame) : WireSchema S (.base b)
  | prod {t u : Ty S} : WireSchema S t → WireSchema S u → WireSchema S (.prod t u)
  | opt {t : Ty S} : WireSchema S t → WireSchema S (.opt t)
  | sum {t u : Ty S} : WireSchema S t → WireSchema S u → WireSchema S (.sum t u)
  | list {t : Ty S} : WireSchema S t → WireSchema S (.list t)
  /-- Multi-constructor tagged sum: framed `ℕ` constructor index followed by branch payload. -/
  | tagged {t : Ty S} : TagSchema S t → WireSchema S t

/-- Non-empty chain of constructor payload schemas for `WireSchema.tagged`. -/
inductive TagSchema (S : Sig) : Ty S → Type where
  | one {t : Ty S} : WireSchema S t → TagSchema S t
  | cons {t u : Ty S} : WireSchema S t → TagSchema S u → TagSchema S (.sum t u)

end

/-- Bijective bridge between an arbitrary Lean wire type `α` and a DSL carrier `t.denote`. -/
structure WireView (S : Sig) (α : Type) (t : Ty S) where
  toDsl : α → t.denote
  ofDsl : t.denote → α
  left_inv : ∀ x : α, ofDsl (toDsl x) = x
  right_inv : ∀ v : t.denote, toDsl (ofDsl v) = v

/-! ## §2. Layout Translation, Functional `encode`/`decode`, Validity, and `LawfulBitCodec` -/

section Functional

variable {S : Sig}

mutual

/-- Translate a `WireSchema S t` into the corresponding `Native.Layout.Lay t`. -/
@[expose] def WireSchema.toLay : {t : Ty S} → WireSchema S t → Lay t
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .fixed k => .natFix k
  | _, .bytes b => .base b (.listFixed 8)
  | _, .blob b fr => .base b fr
  | _, .prod A B => .prod A.toLay B.toLay
  | _, .opt A => .opt A.toLay
  | _, .sum A B => .sum A.toLay B.toLay
  | _, .list A => .list A.toLay
  | _, .tagged T => .tag T.toLay

/-- Translate a `TagSchema S t` into the corresponding `Native.Layout.TagLay t`. -/
@[expose] def TagSchema.toLay : {t : Ty S} → TagSchema S t → TagLay t
  | _, .one A => .one A.toLay
  | _, .cons A T => .cons A.toLay T.toLay

end

/-- Number of `cons` steps in a `TagSchema` (largest constructor index). -/
@[expose] def TagSchema.depth : {t : Ty S} → TagSchema S t → Nat
  | _, .one _ => 0
  | _, .cons _ T => T.depth + 1

theorem TagSchema.depth_eq_toLay : ∀ {t : Ty S} (T : TagSchema S t),
    T.depth = TagLay.depth T.toLay
  | _, .one _ => rfl
  | _, .cons _ T => by simp [TagSchema.depth, TagSchema.toLay, TagLay.depth, T.depth_eq_toLay]

/-- Constructor index of `v : t.denote` in a `TagSchema`. -/
@[expose] def TagSchema.idx : {t : Ty S} → TagSchema S t → t.denote → Nat
  | _, .one _, _ => 0
  | _, .cons _ _, .inl _ => 0
  | _, .cons _ T, .inr b => T.idx b + 1

theorem TagSchema.idx_eq_toLay : ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote),
    T.idx v = T.toLay.idx v
  | _, .one _, _ => rfl
  | _, .cons _ _, .inl _ => rfl
  | _, .cons _ T, .inr b => by
      simp [TagSchema.idx, TagSchema.toLay, TagLay.idx, T.idx_eq_toLay b]

theorem TagSchema.idx_le_depth : ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote),
    T.idx v ≤ T.depth
  | _, .one _, _ => Nat.le_refl 0
  | _, .cons _ _, .inl _ => Nat.zero_le _
  | _, .cons _ T, .inr b => Nat.succ_le_succ (T.idx_le_depth b)

/-- Prefix list decoder matching `MainSecurity.instBitCodecList.decodeList`. -/
@[expose] def decodeListWith {α : Type} (dec : List Bool → Option (α × List Bool)) :
    Nat → List Bool → Option (List α × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
      match dec rest with
      | none => none
      | some (a, r1) =>
          match decodeListWith dec fuel r1 with
          | none => none
          | some (l, r2) => some (a :: l, r2)
  | _ + 1, [] => none

/-- Fixed-width `k`-bit unsigned integer decoder (LSB first). -/
@[expose] def decodeFixBits (k : Nat) (bs : List Bool) : Option (Nat × List Bool) :=
  if bs.length < k then none else some (bitsToNat (bs.take k), bs.drop k)

theorem decodeFixBits_encode {k n : Nat} (hn : n < 2 ^ k) (rest : List Bool) :
    decodeFixBits k (fixBits k n ++ rest) = some (n, rest) := by
  have hlen : (fixBits k n).length = k := fixBits_length k n
  unfold decodeFixBits
  have hnotlt : ¬ (fixBits k n ++ rest).length < k := by simp [hlen]
  simp only [hnotlt, ↓reduceIte]
  rw [take_append_of_eq_length hlen, drop_append_of_eq_length hlen]
  unfold fixBits
  rw [bitsToNat_ofFn_testBit, Nat.mod_eq_of_lt hn]

theorem decodeListWith_encList {α : Type} {enc : α → List Bool}
    {dec : List Bool → Option (α × List Bool)} {P : α → Prop}
    (hlaw : ∀ a rest, P a → dec (enc a ++ rest) = some (a, rest)) :
    ∀ (l : List α) (fuel : Nat) (rest : List Bool),
      (∀ a ∈ l, P a) → l.length + 1 ≤ fuel →
      decodeListWith dec fuel (encList enc l ++ rest) = some (l, rest)
  | [], 0, _, _, hf => by omega
  | [], _ + 1, rest, _, _ => rfl
  | a :: l, 0, _, _, hf => by omega
  | a :: l, fuel + 1, rest, hp, hf => by
      have ha : P a := hp a (List.mem_cons_self)
      have hl : ∀ x ∈ l, P x := fun x hx => hp x (List.mem_cons_of_mem a hx)
      have hcons : encList enc (a :: l) ++ rest = true :: (enc a ++ (encList enc l ++ rest)) := by
        simp [encList, List.append_assoc]
      rw [hcons, decodeListWith, hlaw a (encList enc l ++ rest) ha]
      simp only
      rw [decodeListWith_encList hlaw l fuel rest hl (by simp at hf; omega)]

theorem encList_length_ge {α : Type} (enc : α → List Bool) :
    ∀ l : List α, l.length + 1 ≤ (encList enc l).length
  | [] => le_rfl
  | a :: l => by
      have ih := encList_length_ge enc l
      simp only [encList, List.length_cons, List.length_append]
      omega

mutual

/-- **Functional bit encoder** for a `WireSchema S t`. -/
@[expose] def WireSchema.encode (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → WireSchema S t → t.denote → List Bool
  | _, .unit, _ => []
  | _, .bool, b => [b]
  | _, .nat, n => BitCodec.encode n
  | _, .fixed k, n => fixBits k n
  | _, .bytes b, v => enc b v
  | _, .blob b _, v => enc b v
  | _, .prod A B, v => A.encode enc v.1 ++ B.encode enc v.2
  | _, .opt _, none => [false]
  | _, .opt A, some a => true :: A.encode enc a
  | _, .sum A _, .inl a => false :: A.encode enc a
  | _, .sum _ B, .inr b => true :: B.encode enc b
  | _, .list A, l => encList (A.encode enc) l
  | _, .tagged T, v => BitCodec.encode (T.idx v) ++ T.encodePay enc v

/-- Payload encoder for a `TagSchema S t`. -/
@[expose] def TagSchema.encodePay (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → TagSchema S t → t.denote → List Bool
  | _, .one A, v => A.encode enc v
  | _, .cons A _, .inl a => A.encode enc a
  | _, .cons _ T, .inr b => T.encodePay enc b

end

mutual

/-- **Functional prefix bit decoder** for a `WireSchema S t`. -/
@[expose] def WireSchema.decode (dec : (b : S.Base) → List Bool → Option (S.den b × List Bool)) :
    {t : Ty S} → WireSchema S t → List Bool → Option (t.denote × List Bool)
  | _, .unit, bs => some ((), bs)
  | _, .bool, b :: rest => some (b, rest)
  | _, .bool, [] => none
  | _, .nat, bs => BitCodec.decode bs
  | _, .fixed k, bs => decodeFixBits k bs
  | _, .bytes b, bs => dec b bs
  | _, .blob b _, bs => dec b bs
  | _, .prod A B, bs =>
      match A.decode dec bs with
      | none => none
      | some (a, r1) =>
          match B.decode dec r1 with
          | none => none
          | some (b, r2) => some ((a, b), r2)
  | _, .opt _, false :: rest => some (none, rest)
  | _, .opt A, true :: rest => (A.decode dec rest).map fun (a, r) => (some a, r)
  | _, .opt _, [] => none
  | _, .sum A _, false :: rest => (A.decode dec rest).map fun (a, r) => (.inl a, r)
  | _, .sum _ B, true :: rest => (B.decode dec rest).map fun (b, r) => (.inr b, r)
  | _, .sum _ _, [] => none
  | _, .list A, bs => decodeListWith (A.decode dec) bs.length bs
  | _, .tagged T, bs =>
      match BitCodec.decode (α := Nat) bs with
      | none => none
      | some (idx, r1) => T.decodeAt dec idx r1

/-- Branch decoder for a `TagSchema S t` given the decoded constructor index `idx`. -/
@[expose] def TagSchema.decodeAt (dec : (b : S.Base) → List Bool → Option (S.den b × List Bool)) :
    {t : Ty S} → TagSchema S t → Nat → List Bool → Option (t.denote × List Bool)
  | _, .one A, 0, bs => A.decode dec bs
  | _, .one _, _ + 1, _ => none
  | _, .cons A _, 0, bs => (A.decode dec bs).map fun (a, r) => (.inl a, r)
  | _, .cons _ T, i + 1, bs => (T.decodeAt dec i bs).map fun (b, r) => (.inr b, r)

end

mutual

/-- Exact equivalence between `WireSchema.encode` and `Native.Layout.layEnc`. -/
theorem WireSchema.encode_eq_layEnc (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (s : WireSchema S t) (v : t.denote),
      s.encode enc v = layEnc enc s.toLay v
  | _, .unit, _ => by simp [WireSchema.encode, WireSchema.toLay, layEnc]
  | _, .bool, _ => by simp [WireSchema.encode, WireSchema.toLay, layEnc]
  | _, .nat, _ => by simp [WireSchema.encode, WireSchema.toLay, layEnc]
  | _, .fixed _, _ => by simp [WireSchema.encode, WireSchema.toLay, layEnc]
  | _, .bytes _, _ => by simp [WireSchema.encode, WireSchema.toLay, layEnc]
  | _, .blob _ _, _ => by simp [WireSchema.encode, WireSchema.toLay, layEnc]
  | _, .prod A B, v => by
      simp only [WireSchema.encode, WireSchema.toLay, layEnc,
        A.encode_eq_layEnc enc v.1, B.encode_eq_layEnc enc v.2]
  | _, .opt _, none => by simp [WireSchema.encode, WireSchema.toLay, layEnc]
  | _, .opt A, some a => by
      simp only [WireSchema.encode, WireSchema.toLay, layEnc, A.encode_eq_layEnc enc a]
  | _, .sum A _, .inl a => by
      simp only [WireSchema.encode, WireSchema.toLay, layEnc, A.encode_eq_layEnc enc a]
  | _, .sum _ B, .inr b => by
      simp only [WireSchema.encode, WireSchema.toLay, layEnc, B.encode_eq_layEnc enc b]
  | _, .list A, l => by
      simp only [WireSchema.encode, WireSchema.toLay, layEnc]
      rw [Computational.Proofs.WordRAM.Native.Layout.layEncList_eq]
      induction l with
      | nil => rfl
      | cons a tl ih => simp only [encList, A.encode_eq_layEnc enc a, ih]
  | _, .tagged T, v => by
      simp only [WireSchema.encode, WireSchema.toLay, layEnc,
        T.idx_eq_toLay v, T.encodePay_eq_tagPay enc v]

/-- Exact equivalence between `TagSchema.encodePay` and `Native.Layout.tagPay`. -/
theorem TagSchema.encodePay_eq_tagPay (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote),
      T.encodePay enc v = tagPay enc T.toLay v
  | _, .one A, v => by
      simp only [TagSchema.encodePay, TagSchema.toLay, tagPay]
      exact A.encode_eq_layEnc enc v
  | _, .cons A _, .inl a => by
      simp only [TagSchema.encodePay, TagSchema.toLay, tagPay]
      exact A.encode_eq_layEnc enc a
  | _, .cons _ T, .inr b => by
      simp only [TagSchema.encodePay, TagSchema.toLay, tagPay]
      exact T.encodePay_eq_tagPay enc b

end

mutual

/-- Value validity for a schema: fixed-width naturals fit `k` bits and base sorts satisfy their
declared self-delimiting frame (`Frame.listFixed 8` for `bytes`). -/
@[expose] def WireSchema.Valid (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → WireSchema S t → t.denote → Prop
  | _, .unit, _ => True
  | _, .bool, _ => True
  | _, .nat, _ => True
  | _, .fixed k, n => n < 2 ^ k
  | _, .bytes b, v => (Frame.listFixed 8).OK (enc b v)
  | _, .blob b fr, v => fr.OK (enc b v)
  | _, .prod A B, v => A.Valid enc v.1 ∧ B.Valid enc v.2
  | _, .opt _, none => True
  | _, .opt A, some a => A.Valid enc a
  | _, .sum A _, .inl a => A.Valid enc a
  | _, .sum _ B, .inr b => B.Valid enc b
  | _, .list A, l => ∀ a ∈ l, A.Valid enc a
  | _, .tagged T, v => T.Valid enc v

/-- Value validity on a `TagSchema`. -/
@[expose] def TagSchema.Valid (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → TagSchema S t → t.denote → Prop
  | _, .one A, v => A.Valid enc v
  | _, .cons A _, .inl a => A.Valid enc a
  | _, .cons _ T, .inr b => T.Valid enc b

end

private theorem layOKList_iff_forall (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (L : Lay t) :
    ∀ l : List t.denote, LayOKList enc L l ↔ ∀ a ∈ l, LayOK enc L a
  | [] => by simp [LayOKList]
  | a :: tl => by simp [LayOKList, layOKList_iff_forall enc L tl]

mutual

/-- Exact equivalence between `WireSchema.Valid` and `Native.Layout.LayOK`. -/
theorem WireSchema.valid_iff_layOK (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (s : WireSchema S t) (v : t.denote),
      s.Valid enc v ↔ LayOK enc s.toLay v
  | _, .unit, _ => by simp [WireSchema.Valid, WireSchema.toLay, LayOK]
  | _, .bool, _ => by simp [WireSchema.Valid, WireSchema.toLay, LayOK]
  | _, .nat, _ => by simp [WireSchema.Valid, WireSchema.toLay, LayOK]
  | _, .fixed _, _ => by simp [WireSchema.Valid, WireSchema.toLay, LayOK]
  | _, .bytes _, _ => by simp [WireSchema.Valid, WireSchema.toLay, LayOK]
  | _, .blob _ _, _ => by simp [WireSchema.Valid, WireSchema.toLay, LayOK]
  | _, .prod A B, v => by
      simp only [WireSchema.Valid, WireSchema.toLay, LayOK]
      exact and_congr (A.valid_iff_layOK enc v.1) (B.valid_iff_layOK enc v.2)
  | _, .opt _, none => by simp [WireSchema.Valid, WireSchema.toLay, LayOK]
  | _, .opt A, some a => by
      simp only [WireSchema.Valid, WireSchema.toLay, LayOK]
      exact A.valid_iff_layOK enc a
  | _, .sum A _, .inl a => by
      simp only [WireSchema.Valid, WireSchema.toLay, LayOK]
      exact A.valid_iff_layOK enc a
  | _, .sum _ B, .inr b => by
      simp only [WireSchema.Valid, WireSchema.toLay, LayOK]
      exact B.valid_iff_layOK enc b
  | _, .list A, l => by
      simp only [WireSchema.Valid, WireSchema.toLay, LayOK, layOKList_iff_forall]
      exact ⟨fun h a ha => (A.valid_iff_layOK enc a).1 (h a ha),
        fun h a ha => (A.valid_iff_layOK enc a).2 (h a ha)⟩
  | _, .tagged T, v => by
      simp only [WireSchema.Valid, WireSchema.toLay, LayOK]
      exact T.valid_iff_tagOK enc v

/-- Exact equivalence between `TagSchema.Valid` and `Native.Layout.TagOK`. -/
theorem TagSchema.valid_iff_tagOK (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote),
      T.Valid enc v ↔ TagOK enc T.toLay v
  | _, .one A, v => by
      simp only [TagSchema.Valid, TagSchema.toLay, TagOK]
      exact A.valid_iff_layOK enc v
  | _, .cons A _, .inl a => by
      simp only [TagSchema.Valid, TagSchema.toLay, TagOK]
      exact A.valid_iff_layOK enc a
  | _, .cons _ T, .inr b => by
      simp only [TagSchema.Valid, TagSchema.toLay, TagOK]
      exact T.valid_iff_tagOK enc b

end

mutual

/-- **Unified structural prefix round-trip theorem** for `WireSchema`: for any lawful `BaseCodec`,
every schema `s`, every valid value `v`, and every trailing suffix `rest`, decoding
`s.encode bc.enc v ++ rest` returns `some (v, rest)`. -/
theorem WireSchema.decode_encode (bc : BaseCodec S) :
    ∀ {t : Ty S} (s : WireSchema S t) (v : t.denote) (rest : List Bool),
      s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)
  | _, .unit, (), _rest, _ => rfl
  | _, .bool, _b, _rest, _ => rfl
  | _, .nat, n, rest, _ => lawfulBitCodec_nat n rest
  | _, .fixed _, _n, rest, hv => decodeFixBits_encode hv rest
  | _, .bytes b, v, rest, _ => bc.lawful b v rest
  | _, .blob b _, v, rest, _ => bc.lawful b v rest
  | _, .prod A B, v, rest, hv => by
      simp only [WireSchema.encode, WireSchema.decode, List.append_assoc]
      rw [A.decode_encode bc v.1 (B.encode bc.enc v.2 ++ rest) hv.1]
      simp only
      rw [B.decode_encode bc v.2 rest hv.2]
  | _, .opt _, none, _rest, _ => rfl
  | _, .opt A, some a, rest, hv => by
      simp only [WireSchema.encode, List.cons_append, WireSchema.decode]
      rw [A.decode_encode bc a rest hv]; rfl
  | _, .sum A _, .inl a, rest, hv => by
      simp only [WireSchema.encode, List.cons_append, WireSchema.decode]
      rw [A.decode_encode bc a rest hv]; rfl
  | _, .sum _ B, .inr b, rest, hv => by
      simp only [WireSchema.encode, List.cons_append, WireSchema.decode]
      rw [B.decode_encode bc b rest hv]; rfl
  | _, .list A, l, rest, hv => by
      simp only [WireSchema.encode, WireSchema.decode]
      have hlen : l.length + 1 ≤ (encList (A.encode bc.enc) l ++ rest).length := by
        rw [List.length_append]
        exact le_trans (encList_length_ge (A.encode bc.enc) l) (Nat.le_add_right _ _)
      exact decodeListWith_encList (fun a r ha => A.decode_encode bc a r ha) l _ rest hv hlen
  | _, .tagged T, v, rest, hv => by
      simp only [WireSchema.encode, WireSchema.decode, List.append_assoc]
      rw [lawfulBitCodec_nat (T.idx v) (T.encodePay bc.enc v ++ rest)]
      simp only
      exact T.decodeAt_encodePay bc v rest hv

/-- Structural branch round-trip helper for `TagSchema`. -/
theorem TagSchema.decodeAt_encodePay (bc : BaseCodec S) :
    ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote) (rest : List Bool),
      T.Valid bc.enc v → T.decodeAt bc.dec (T.idx v) (T.encodePay bc.enc v ++ rest) = some (v, rest)
  | _, .one A, v, rest, hv => A.decode_encode bc v rest hv
  | _, .cons A _, .inl a, rest, hv => by
      simp only [TagSchema.idx, TagSchema.encodePay, TagSchema.decodeAt]
      rw [A.decode_encode bc a rest hv]; rfl
  | _, .cons _ T, .inr b, rest, hv => by
      simp only [TagSchema.idx, TagSchema.encodePay, TagSchema.decodeAt]
      rw [T.decodeAt_encodePay bc b rest hv]; rfl

end

/-- Synthesized `BitCodec` on `t.denote` from a `WireSchema S t` and `BaseCodec S`. -/
@[instance_reducible, expose] def WireSchema.toBitCodec (bc : BaseCodec S) {t : Ty S}
    (s : WireSchema S t) : BitCodec t.denote where
  encode := s.encode bc.enc
  decode := s.decode bc.dec

/-- Synthesized `LawfulBitCodec` on `t.denote` whenever every value of `t.denote` is valid under `s`
(e.g., all `fixed`-free schemas with frame-valid base codecs). -/
theorem WireSchema.lawfulBitCodec (bc : BaseCodec S) {t : Ty S} (s : WireSchema S t)
    (hall : ∀ v : t.denote, s.Valid bc.enc v) :
    @LawfulBitCodec t.denote (s.toBitCodec bc) :=
  fun v rest => s.decode_encode bc v rest (hall v)

/-- Synthesized `BitCodec` on the subtype `{v : t.denote // s.Valid bc.enc v}` (works even when
`fixed k` bounds restrict valid values). -/
@[instance_reducible, expose] def WireSchema.subtypeBitCodec (bc : BaseCodec S) {t : Ty S}
    (s : WireSchema S t) (decValid : ∀ v, Decidable (s.Valid bc.enc v)) :
    BitCodec {v : t.denote // s.Valid bc.enc v} where
  encode x := s.encode bc.enc x.1
  decode bs :=
    match s.decode bc.dec bs with
    | none => none
    | some (v, rest) =>
        match decValid v with
        | isTrue hv => some (⟨v, hv⟩, rest)
        | isFalse _ => none

/-- Unconditional `LawfulBitCodec` on `{v : t.denote // s.Valid bc.enc v}`. -/
theorem WireSchema.lawfulBitCodec_subtype (bc : BaseCodec S) {t : Ty S}
    (s : WireSchema S t) (decValid : ∀ v, Decidable (s.Valid bc.enc v)) :
    @LawfulBitCodec {v : t.denote // s.Valid bc.enc v} (s.subtypeBitCodec bc decValid) := by
  intro ⟨v, hv⟩ rest
  change (match s.decode bc.dec (s.encode bc.enc v ++ rest) with
    | none => none
    | some (v', r) =>
        match decValid v' with
        | isTrue hv' => some ((⟨v', hv'⟩ : {x : t.denote // s.Valid bc.enc x}), r)
        | isFalse _ => none) = some ((⟨v, hv⟩ : {x : t.denote // s.Valid bc.enc x}), rest)
  rw [s.decode_encode bc v rest hv]
  dsimp only
  cases h : decValid v with
  | isTrue hv' => rfl
  | isFalse hnf => exact (hnf hv).elim

/-- Synthesize a `BitCodec α` on any Lean wire type `α` equipped with a `WireView S α t`. -/
@[instance_reducible, expose] def WireView.toBitCodec {α : Type} {t : Ty S} (V : WireView S α t)
    (bc : BaseCodec S) (s : WireSchema S t) : BitCodec α where
  encode x := s.encode bc.enc (V.toDsl x)
  decode bs := (s.decode bc.dec bs).map fun (v, rest) => (V.ofDsl v, rest)

/-- Synthesize `LawfulBitCodec α` on any Lean wire type `α` equipped with a `WireView S α t` whose
images are schema-valid. -/
theorem WireView.lawfulBitCodec {α : Type} {t : Ty S} (V : WireView S α t)
    (bc : BaseCodec S) (s : WireSchema S t) (hval : ∀ x : α, s.Valid bc.enc (V.toDsl x)) :
    @LawfulBitCodec α (V.toBitCodec bc s) := by
  intro x rest
  change (s.decode bc.dec (s.encode bc.enc (V.toDsl x) ++ rest)).map
    (fun (v, r) => (V.ofDsl v, r)) = some (x, rest)
  rw [s.decode_encode bc (V.toDsl x) rest (hval x)]
  simp [V.left_inv x]

/-- Exact injectivity of `WireSchema.encode` on valid values. -/
theorem WireSchema.encode_inj (bc : BaseCodec S) {t : Ty S} (s : WireSchema S t)
    {v₁ v₂ : t.denote} (h₁ : s.Valid bc.enc v₁) (h₂ : s.Valid bc.enc v₂)
    (heq : s.encode bc.enc v₁ = s.encode bc.enc v₂) : v₁ = v₂ := by
  have d1 := s.decode_encode bc v₁ [] h₁
  have d2 := s.decode_encode bc v₂ [] h₂
  rw [List.append_nil] at d1 d2
  rw [heq, d2] at d1
  exact (Prod.mk.inj (Option.some.inj d1)).1.symm

/-! ### Bit-length bounds -/

/-- Exact static bit-length of a fixed-size frame (`none` if the frame contains `listFixed`). -/
@[expose] def frameFixedBits? : Frame → Option Nat
  | .fixed k => some k
  | .listFixed _ => none
  | .seq f g =>
      match frameFixedBits? f, frameFixedBits? g with
      | some a, some b => some (a + b)
      | _, _ => none

theorem frame_ok_length_of_fixedBits {fr : Frame} {bs : List Bool} {k : Nat}
    (hok : fr.OK bs) (hf : frameFixedBits? fr = some k) : bs.length = k := by
  induction fr generalizing bs k with
  | fixed m =>
      simp only [frameFixedBits?, Option.some.injEq] at hf
      subst hf; exact hok
  | listFixed _ => simp [frameFixedBits?] at hf
  | seq f g ihf ihg =>
      obtain ⟨b₁, b₂, rfl, h1, h2⟩ := hok
      simp only [frameFixedBits?] at hf
      cases hfb : frameFixedBits? f with
      | none => simp [hfb] at hf
      | some a =>
          cases hgb : frameFixedBits? g with
          | none => simp [hfb, hgb] at hf
          | some b =>
              simp only [hfb, hgb, Option.some.injEq] at hf
              subst hf
              rw [List.length_append, ihf h1 hfb, ihg h2 hgb]

/-- Minimum possible encoded bit length of a frame. -/
@[expose] def frameMinBits : Frame → Nat
  | .fixed k => k
  | .listFixed _ => 1
  | .seq f g => frameMinBits f + frameMinBits g

theorem frameMinBits_le_of_ok : ∀ {fr : Frame} {bs : List Bool}, fr.OK bs → frameMinBits fr ≤ bs.length
  | .fixed _, _, hok => le_of_eq hok.symm
  | .listFixed _, _, ⟨cs, _, rfl⟩ => by
      have := encList_length_ge id cs
      simp only [frameMinBits]; omega
  | .seq f g, _, ⟨b₁, b₂, rfl, h1, h2⟩ => by
      have i1 := frameMinBits_le_of_ok h1
      have i2 := frameMinBits_le_of_ok h2
      simp only [frameMinBits, List.length_append]; omega

mutual

/-- Guaranteed minimum bit length of `s.encode enc v` on valid values. -/
@[expose] def WireSchema.minBits : {t : Ty S} → WireSchema S t → Nat
  | _, .unit => 0
  | _, .bool => 1
  | _, .nat => 2
  | _, .fixed k => k
  | _, .bytes _ => 1
  | _, .blob _ fr => frameMinBits fr
  | _, .prod A B => A.minBits + B.minBits
  | _, .opt _ => 1
  | _, .sum A B => 1 + min A.minBits B.minBits
  | _, .list _ => 1
  | _, .tagged T => 2 + T.minBits

/-- Guaranteed minimum payload bit length across all branches of a `TagSchema`. -/
@[expose] def TagSchema.minBits : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.minBits
  | _, .cons A T => min A.minBits T.minBits

end

private theorem encode_nat_length_ge_two (n : Nat) : 2 ≤ (BitCodec.encode n).length := by
  change 2 ≤ (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

mutual

/-- Lower bit-length bound: `s.minBits ≤ (s.encode enc v).length` for every valid value `v`. -/
theorem WireSchema.minBits_le_encode (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (s : WireSchema S t) (v : t.denote),
      s.Valid enc v → s.minBits ≤ (s.encode enc v).length
  | _, .unit, _, _ => le_rfl
  | _, .bool, _, _ => le_rfl
  | _, .nat, n, _ => encode_nat_length_ge_two n
  | _, .fixed k, n, _ => by simp [WireSchema.minBits, WireSchema.encode]
  | _, .bytes _, _, hv => frameMinBits_le_of_ok hv
  | _, .blob _ _, _, hv => frameMinBits_le_of_ok hv
  | _, .prod A B, v, hv => by
      have h1 := A.minBits_le_encode enc v.1 hv.1
      have h2 := B.minBits_le_encode enc v.2 hv.2
      simp only [WireSchema.minBits, WireSchema.encode, List.length_append]; omega
  | _, .opt _, none, _ => le_rfl
  | _, .opt _, some _, _ => by simp [WireSchema.minBits, WireSchema.encode]
  | _, .sum A B, .inl a, hv => by
      have h1 := A.minBits_le_encode enc a hv
      simp only [WireSchema.minBits, WireSchema.encode, List.length_cons]; omega
  | _, .sum A B, .inr b, hv => by
      have h2 := B.minBits_le_encode enc b hv
      simp only [WireSchema.minBits, WireSchema.encode, List.length_cons]; omega
  | _, .list A, l, _ => by
      have h := encList_length_ge (A.encode enc) l
      simp only [WireSchema.minBits, WireSchema.encode]; omega
  | _, .tagged T, v, hv => by
      have h1 := encode_nat_length_ge_two (T.idx v)
      have h2 := T.minBits_le_encodePay enc v hv
      simp only [WireSchema.minBits, WireSchema.encode, List.length_append]; omega

/-- Lower payload bit-length bound for `TagSchema`. -/
theorem TagSchema.minBits_le_encodePay (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote),
      T.Valid enc v → T.minBits ≤ (T.encodePay enc v).length
  | _, .one A, v, hv => A.minBits_le_encode enc v hv
  | _, .cons A T, .inl a, hv => by
      have h1 := A.minBits_le_encode enc a hv
      simp only [TagSchema.minBits, TagSchema.encodePay]; omega
  | _, .cons A T, .inr b, hv => by
      have h2 := T.minBits_le_encodePay enc b hv
      simp only [TagSchema.minBits, TagSchema.encodePay]; omega

end

mutual

/-- Exact static bit-length upper bound when `s` contains no variable-length fields (`nat`, `bytes`,
`list`, or variable-length `blob`). Returns `none` if the schema is variable-length. -/
@[expose] def WireSchema.maxFixedBits? : {t : Ty S} → WireSchema S t → Option Nat
  | _, .unit => some 0
  | _, .bool => some 1
  | _, .nat => none
  | _, .fixed k => some k
  | _, .bytes _ => none
  | _, .blob _ fr => frameFixedBits? fr
  | _, .prod A B =>
      match A.maxFixedBits?, B.maxFixedBits? with
      | some a, some b => some (a + b)
      | _, _ => none
  | _, .opt A => A.maxFixedBits?.map (· + 1)
  | _, .sum A B =>
      match A.maxFixedBits?, B.maxFixedBits? with
      | some a, some b => some (1 + max a b)
      | _, _ => none
  | _, .list _ => none
  | _, .tagged T =>
      (T.maxFixedBits? 0)

/-- Static bit-length upper bound for a `TagSchema` starting at constructor index `idx`. -/
@[expose] def TagSchema.maxFixedBits? : {t : Ty S} → TagSchema S t → Nat → Option Nat
  | _, .one A, idx => A.maxFixedBits?.map (fun a => (BitCodec.encode idx).length + a)
  | _, .cons A T, idx =>
      match A.maxFixedBits?, T.maxFixedBits? (idx + 1) with
      | some a, some b => some (max ((BitCodec.encode idx).length + a) b)
      | _, _ => none

end

mutual

/-- Upper bit-length bound for fixed-cap schemas (`maxFixedBits? = some m`). -/
theorem WireSchema.encode_length_le_of_maxFixed (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (s : WireSchema S t) (v : t.denote) (m : Nat),
      s.Valid enc v → s.maxFixedBits? = some m → (s.encode enc v).length ≤ m
  | _, .unit, _, m, _, hm => by
      simp only [WireSchema.maxFixedBits?, Option.some.injEq] at hm; subst hm; exact le_rfl
  | _, .bool, _, m, _, hm => by
      simp only [WireSchema.maxFixedBits?, Option.some.injEq] at hm; subst hm; exact le_rfl
  | _, .nat, _, _, _, hm => by simp [WireSchema.maxFixedBits?] at hm
  | _, .fixed k, _, m, _, hm => by
      simp only [WireSchema.maxFixedBits?, Option.some.injEq] at hm
      subst hm; simp [WireSchema.encode]
  | _, .bytes _, _, _, _, hm => by simp [WireSchema.maxFixedBits?] at hm
  | _, .blob _ fr, v, m, hv, hm => by
      simp only [WireSchema.maxFixedBits?] at hm
      exact le_of_eq (frame_ok_length_of_fixedBits hv hm)
  | _, .prod A B, v, m, hv, hm => by
      simp only [WireSchema.maxFixedBits?] at hm
      cases h1 : A.maxFixedBits? with
      | none => simp [h1] at hm
      | some a =>
          cases h2 : B.maxFixedBits? with
          | none => simp [h1, h2] at hm
          | some b =>
              simp only [h1, h2, Option.some.injEq] at hm; subst hm
              have i1 := A.encode_length_le_of_maxFixed enc v.1 a hv.1 h1
              have i2 := B.encode_length_le_of_maxFixed enc v.2 b hv.2 h2
              simp only [WireSchema.encode, List.length_append]; omega
  | _, .opt A, none, m, _, hm => by
      simp only [WireSchema.maxFixedBits?] at hm
      cases h1 : A.maxFixedBits? with
      | none => simp [h1] at hm
      | some a => simp only [h1, Option.map_some, Option.some.injEq] at hm; subst hm; simp [WireSchema.encode]
  | _, .opt A, some a, m, hv, hm => by
      simp only [WireSchema.maxFixedBits?] at hm
      cases h1 : A.maxFixedBits? with
      | none => simp [h1] at hm
      | some k =>
          simp only [h1, Option.map_some, Option.some.injEq] at hm; subst hm
          have i1 := A.encode_length_le_of_maxFixed enc a k hv h1
          simp only [WireSchema.encode, List.length_cons]; omega
  | _, .sum A B, .inl a, m, hv, hm => by
      simp only [WireSchema.maxFixedBits?] at hm
      cases h1 : A.maxFixedBits? with
      | none => simp [h1] at hm
      | some ka =>
          cases h2 : B.maxFixedBits? with
          | none => simp [h1, h2] at hm
          | some kb =>
              simp only [h1, h2, Option.some.injEq] at hm; subst hm
              have i1 := A.encode_length_le_of_maxFixed enc a ka hv h1
              simp only [WireSchema.encode, List.length_cons]; omega
  | _, .sum A B, .inr b, m, hv, hm => by
      simp only [WireSchema.maxFixedBits?] at hm
      cases h1 : A.maxFixedBits? with
      | none => simp [h1] at hm
      | some ka =>
          cases h2 : B.maxFixedBits? with
          | none => simp [h1, h2] at hm
          | some kb =>
              simp only [h1, h2, Option.some.injEq] at hm; subst hm
              have i2 := B.encode_length_le_of_maxFixed enc b kb hv h2
              simp only [WireSchema.encode, List.length_cons]; omega
  | _, .list _, _, _, _, hm => by simp [WireSchema.maxFixedBits?] at hm
  | _, .tagged T, v, m, hv, hm => by
      simp only [WireSchema.maxFixedBits?] at hm
      have h := T.encodePay_length_le_of_maxFixed enc 0 v m hv hm
      simpa only [Nat.zero_add, WireSchema.encode, List.length_append] using h

/-- Upper bit-length bound for fixed-cap `TagSchema`. -/
theorem TagSchema.encodePay_length_le_of_maxFixed (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (v : t.denote) (m : Nat),
      T.Valid enc v → T.maxFixedBits? idx = some m →
      (BitCodec.encode (idx + T.idx v)).length + (T.encodePay enc v).length ≤ m
  | _, .one A, idx, v, m, hv, hm => by
      simp only [TagSchema.maxFixedBits?] at hm
      cases h1 : A.maxFixedBits? with
      | none => simp [h1] at hm
      | some a =>
          simp only [h1, Option.map_some, Option.some.injEq] at hm; subst hm
          have i1 := A.encode_length_le_of_maxFixed enc v a hv h1
          simp only [TagSchema.idx, TagSchema.encodePay, Nat.add_zero]; omega
  | _, .cons A T, idx, .inl a, m, hv, hm => by
      simp only [TagSchema.maxFixedBits?] at hm
      cases h1 : A.maxFixedBits? with
      | none => simp [h1] at hm
      | some ka =>
          cases h2 : T.maxFixedBits? (idx + 1) with
          | none => simp [h1, h2] at hm
          | some kb =>
              simp only [h1, h2, Option.some.injEq] at hm; subst hm
              have i1 := A.encode_length_le_of_maxFixed enc a ka hv h1
              simp only [TagSchema.idx, TagSchema.encodePay, Nat.add_zero]; omega
  | _, .cons A T, idx, .inr b, m, hv, hm => by
      simp only [TagSchema.maxFixedBits?] at hm
      cases h1 : A.maxFixedBits? with
      | none => simp [h1] at hm
      | some ka =>
          cases h2 : T.maxFixedBits? (idx + 1) with
          | none => simp [h1, h2] at hm
          | some kb =>
              simp only [h1, h2, Option.some.injEq] at hm; subst hm
              have i2 := T.encodePay_length_le_of_maxFixed enc (idx + 1) b kb hv h2
              have hidx : idx + (T.idx b + 1) = idx + 1 + T.idx b := by omega
              simp only [TagSchema.idx, TagSchema.encodePay, hidx]; omega

end

/-! ## §3. Word-Size Well-Formedness & Static Code/Cost/Stack Metrics -/

mutual

/-- Word-size well-formedness of a schema: fixed widths `k ≤ w` and tag depths `< 2 ^ w`. -/
@[expose] def WireSchema.WF (w : Nat) : {t : Ty S} → WireSchema S t → Prop
  | _, .unit => True
  | _, .bool => True
  | _, .nat => True
  | _, .fixed k => k ≤ w
  | _, .bytes _ => True
  | _, .blob _ _ => True
  | _, .prod A B => A.WF w ∧ B.WF w
  | _, .opt A => A.WF w
  | _, .sum A B => A.WF w ∧ B.WF w
  | _, .list A => A.WF w
  | _, .tagged T => T.depth < 2 ^ w ∧ T.WF w

/-- Word-size well-formedness of a `TagSchema`. -/
@[expose] def TagSchema.WF (w : Nat) : {t : Ty S} → TagSchema S t → Prop
  | _, .one A => A.WF w
  | _, .cons A T => A.WF w ∧ T.WF w

end

mutual

theorem WireSchema.wf_iff_layW (w : Nat) : ∀ {t : Ty S} (s : WireSchema S t),
    s.WF w ↔ LayW w s.toLay
  | _, .unit => Iff.rfl
  | _, .bool => Iff.rfl
  | _, .nat => Iff.rfl
  | _, .fixed _ => Iff.rfl
  | _, .bytes _ => Iff.rfl
  | _, .blob _ _ => Iff.rfl
  | _, .prod A B => and_congr (A.wf_iff_layW w) (B.wf_iff_layW w)
  | _, .opt A => A.wf_iff_layW w
  | _, .sum A B => and_congr (A.wf_iff_layW w) (B.wf_iff_layW w)
  | _, .list A => A.wf_iff_layW w
  | _, .tagged T => by
      simp only [WireSchema.WF, WireSchema.toLay, LayW, T.depth_eq_toLay]
      exact and_congr Iff.rfl (T.wf_iff_tagW w)

theorem TagSchema.wf_iff_tagW (w : Nat) : ∀ {t : Ty S} (T : TagSchema S t),
    T.WF w ↔ TagW w T.toLay
  | _, .one A => A.wf_iff_layW w
  | _, .cons A T => and_congr (A.wf_iff_layW w) (T.wf_iff_tagW w)

end

/-- Computable word-size lower bound `wordBits s`: `s.wordBits ≤ w → s.WF w`. -/
@[expose] def WireSchema.wordBits {t : Ty S} (s : WireSchema S t) : Nat := layWB s.toLay

theorem WireSchema.wf_of_wordBits_le {w : Nat} {t : Ty S} (s : WireSchema S t)
    (h : s.wordBits ≤ w) : s.WF w :=
  (s.wf_iff_layW w).2 (layW_of_le s.toLay h)

mutual

/-- Boolean test that a schema contains no `.list` constructor. -/
@[expose] def WireSchema.noList : {t : Ty S} → WireSchema S t → Bool
  | _, .unit | _, .bool | _, .nat | _, .fixed _ | _, .bytes _ | _, .blob _ _ => true
  | _, .prod A B => A.noList && B.noList
  | _, .opt A => A.noList
  | _, .sum A B => A.noList && B.noList
  | _, .list _ => false
  | _, .tagged T => T.noList

/-- Boolean test that a `TagSchema` contains no `.list` constructor. -/
@[expose] def TagSchema.noList : {t : Ty S} → TagSchema S t → Bool
  | _, .one A => A.noList
  | _, .cons A T => A.noList && T.noList

end

mutual

/-- Boolean test that a schema contains no `.fixed k` constructor (so every value of `t.denote`
meets the numeric validity side condition for serialization). -/
@[expose] def WireSchema.noFixed : {t : Ty S} → WireSchema S t → Bool
  | _, .unit | _, .bool | _, .nat | _, .bytes _ | _, .blob _ _ => true
  | _, .fixed _ => false
  | _, .prod A B => A.noFixed && B.noFixed
  | _, .opt A => A.noFixed
  | _, .sum A B => A.noFixed && B.noFixed
  | _, .list A => A.noFixed
  | _, .tagged T => T.noFixed

/-- Boolean test that a `TagSchema` contains no `.fixed k` constructor. -/
@[expose] def TagSchema.noFixed : {t : Ty S} → TagSchema S t → Bool
  | _, .one A => A.noFixed
  | _, .cons A T => A.noFixed && T.noFixed

end

/-! ### Deserializer static metrics (for ALL constructors, including `.list`) -/

/-- Largest fixed-width constant occurring inside a `Frame`. -/
@[expose] def frameMaxK : Frame → Nat
  | .fixed k => k
  | .listFixed k => k
  | .seq f g => max (frameMaxK f) (frameMaxK g)

mutual

/-- Static instruction count of the compiled deserializer node for `s` (for ALL constructors,
including `.list`, independent of `w`). -/
@[expose] def WireSchema.desLen : {t : Ty S} → WireSchema S t → Nat
  | _, .unit => 1
  | _, .bool => 17
  | _, .nat => 49
  | _, .fixed _ => 17
  | _, .bytes _ => (cpFrameLen (.listFixed 8) + 8) + 1
  | _, .blob _ fr => (cpFrameLen fr + 8) + 1
  | _, .prod A B => 6 + (A.desLen + (1 + (B.desLen + 2)))
  | _, .opt A => 16 + ((5 + (A.desLen + 2)) + 2 + 1)
  | _, .sum A B => 16 + ((7 + (B.desLen + 2)) + 2 + (7 + (A.desLen + 2)))
  | _, .list A => 9 + (16 + ((15 + (A.desLen + (3 + 16)) + 2) + 3))
  | _, .tagged T => 48 + 1 + T.desLen

/-- Static instruction count of a `TagSchema` deserializer chain. -/
@[expose] def TagSchema.desLen : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.desLen
  | _, .cons A T => (8 + (T.desLen + 2)) + 2 + (7 + (A.desLen + 2))

end

/-- Static instruction count of the `DesFOKN`/`DesFOKNT` wrapped deserializer (`8 + s.desLen + 1`). -/
@[expose] def WireSchema.desCodeLen {t : Ty S} (s : WireSchema S t) : Nat := 8 + s.desLen + 1

/-- Static instruction count of the `Phase.DesOK` wrapped deserializer (`13 + s.desLen`). -/
@[expose] def WireSchema.desPhaseLen {t : Ty S} (s : WireSchema S t) : Nat := 13 + s.desLen

mutual

/-- Largest immediate constant emitted inside the deserializer node for `s`. -/
@[expose] def WireSchema.desMaxK : {t : Ty S} → WireSchema S t → Nat
  | _, .unit => 0
  | _, .bool => 1
  | _, .nat => 0
  | _, .fixed k => k
  | _, .bytes _ => 8
  | _, .blob _ fr => frameMaxK fr
  | _, .prod A B => max A.desMaxK B.desMaxK
  | _, .opt A => max 1 A.desMaxK
  | _, .sum A B => max 1 (max A.desMaxK B.desMaxK)
  | _, .list A => max 1 A.desMaxK
  | _, .tagged T => T.desMaxK

/-- Largest immediate constant emitted inside a `TagSchema` deserializer chain. -/
@[expose] def TagSchema.desMaxK : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.desMaxK
  | _, .cons A T => max A.desMaxK T.desMaxK

end

/-- General linear cost factor `desK s` (`alloc v + time v ≤ desK s * (|encode v| + 1)`), valid
for ALL schemas including `.list`. -/
@[expose] def WireSchema.desK {t : Ty S} (s : WireSchema S t) : Nat := layK s.toLay

/-- Monotone `DesFOKN`/`DesFOKNT` time & heap budget for arbitrary schemas (including `.list`). -/
@[expose] def WireSchema.desTD {t : Ty S} (s : WireSchema S t) (w n : Nat) : Nat :=
  (s.desK + 1) * (n + 1) + w + 16

theorem WireSchema.desTD_mono {t : Ty S} (s : WireSchema S t) (w : Nat) :
    Monotone (s.desTD w) := by
  intro a b hab
  unfold WireSchema.desTD
  have := Nat.mul_le_mul_left (s.desK + 1) (Nat.add_le_add_right hab 1)
  omega

mutual

/-- Tight per-bit deserializer slope (`max` across branches & products) for list-free schemas. -/
@[expose] def WireSchema.desSlope : {t : Ty S} → WireSchema S t → Nat
  | _, .unit => 0
  | _, .bool => 0
  | _, .nat => 33
  | _, .fixed _ => 0
  | _, .bytes _ => 65
  | _, .blob _ _ => 65
  | _, .prod A B => max A.desSlope B.desSlope
  | _, .opt A => A.desSlope
  | _, .sum A B => max A.desSlope B.desSlope
  | _, .list A => A.desSlope
  | _, .tagged T => max 33 T.desSlope

/-- Tight per-bit deserializer slope for a `TagSchema`. -/
@[expose] def TagSchema.desSlope : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.desSlope
  | _, .cons A T => max A.desSlope T.desSlope

end

mutual

/-- Tight additive deserializer overhead constant for list-free schemas. -/
@[expose] def WireSchema.desConst : {t : Ty S} → WireSchema S t → Nat
  | _, .unit => 1
  | _, .bool => 25
  | _, .nat => 33
  | _, .fixed k => 16 * k + 9
  | _, .bytes _ => 64 * Frame.size (.listFixed 8) + 83
  | _, .blob _ fr => 64 * Frame.size fr + 83
  | _, .prod A B => A.desConst + B.desConst + 12
  | _, .opt A => A.desConst + 35
  | _, .sum A B => max A.desConst B.desConst + 38
  | _, .list A => A.desConst + 47
  | _, .tagged T => T.desConst + 33

/-- Tight additive deserializer overhead constant for a `TagSchema`. -/
@[expose] def TagSchema.desConst : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.desConst
  | _, .cons A T => max A.desConst T.desConst + 15

end

/-- Tight monotone `DesFOKN`/`DesFOKNT` budget for list-free schemas. -/
@[expose] def WireSchema.desSlopeTD {t : Ty S} (s : WireSchema S t) (w n : Nat) : Nat :=
  (s.desSlope + 2) * n + s.desConst + w + 16

theorem WireSchema.desSlopeTD_mono {t : Ty S} (s : WireSchema S t) (w : Nat) :
    Monotone (s.desSlopeTD w) := by
  intro a b hab
  unfold WireSchema.desSlopeTD
  have := Nat.mul_le_mul_left (s.desSlope + 2) hab
  omega

/-! ### Serializer static metrics (for ALL constructors, including `.fixed`, `.list`, `.tagged`) -/

mutual

/-- Scratch-stack word budget below `rC` needed by `compileSerCode s` (`0` on all list-free
schemas, `+ 3` per nested `.list`). -/
@[expose] def WireSchema.serStk : {t : Ty S} → WireSchema S t → Nat
  | _, .unit | _, .bool | _, .nat | _, .fixed _ | _, .bytes _ | _, .blob _ _ => 0
  | _, .prod A B => max A.serStk B.serStk
  | _, .opt A => A.serStk
  | _, .sum A B => max A.serStk B.serStk
  | _, .list A => A.serStk + 3
  | _, .tagged T => T.serStk

/-- Scratch-stack word budget for a `TagSchema`. -/
@[expose] def TagSchema.serStk : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.serStk
  | _, .cons A T => max A.serStk T.serStk

end

mutual

theorem WireSchema.serStk_eq_zero_of_noList : ∀ {t : Ty S} (s : WireSchema S t),
    s.noList = true → s.serStk = 0
  | _, .unit, _ | _, .bool, _ | _, .nat, _ | _, .fixed _, _
  | _, .bytes _, _ | _, .blob _ _, _ => rfl
  | _, .prod A B, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      simp [WireSchema.serStk, A.serStk_eq_zero_of_noList h1, B.serStk_eq_zero_of_noList h2]
  | _, .opt A, h => A.serStk_eq_zero_of_noList h
  | _, .sum A B, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      simp [WireSchema.serStk, A.serStk_eq_zero_of_noList h1, B.serStk_eq_zero_of_noList h2]
  | _, .list _, h => Bool.noConfusion h
  | _, .tagged T, h => T.serStk_eq_zero_of_noList h

theorem TagSchema.serStk_eq_zero_of_noList : ∀ {t : Ty S} (T : TagSchema S t),
    T.noList = true → T.serStk = 0
  | _, .one A, h => A.serStk_eq_zero_of_noList h
  | _, .cons A T, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      simp [TagSchema.serStk, A.serStk_eq_zero_of_noList h1, T.serStk_eq_zero_of_noList h2]

end

mutual

/-- Static instruction count of `compileSerCode lenR s π o` (independent of `w`, `lenR`, `o`). -/
@[expose] def WireSchema.serLen : {t : Ty S} → WireSchema S t → List Bool → Nat
  | _, .unit, _ => 0
  | _, .bool, π => (navCode π).length + 12
  | _, .nat, π => (navCode π).length + 52
  | _, .fixed _, π => (navCode π).length + 18
  | _, .bytes _, π => (navCode π).length + 28
  | _, .blob _ _, π => (navCode π).length + 28
  | _, .prod A B, π => A.serLen (π ++ [false]) + B.serLen (π ++ [true])
  | _, .opt A, π => (navCode π).length + ((12 + A.serLen (π ++ [false])) + 2 + 12)
  | _, .sum A B, π =>
      (navCode π).length + (1 + ((12 + B.serLen (π ++ [true])) + 2 +
        (12 + A.serLen (π ++ [true]))))
  | _, .list A, π => (navCode π).length + (6 + ((A.serLen [] + 26 + 2) + (3 + 12)))
  | _, .tagged T, π => T.serLen 0 π

/-- Static instruction count of `compileTagSerCode lenR T idx π o`. -/
@[expose] def TagSchema.serLen : {t : Ty S} → TagSchema S t → Nat → List Bool → Nat
  | _, .one A, idx, π => 12 * (BitCodec.encode idx).length + A.serLen π
  | _, .cons A T, idx, π =>
      (navCode π).length + (1 + (T.serLen (idx + 1) (π ++ [true]) + 2 +
        (12 * (BitCodec.encode idx).length + A.serLen (π ++ [true]))))

end

/-- Static instruction count of `compileSerBlock`: `5 + s.serLen [] + 5`. -/
@[expose] def WireSchema.serBlockLen {t : Ty S} (s : WireSchema S t) : Nat :=
  5 + s.serLen [] + 5

mutual

/-- Largest immediate constant emitted inside `compileSerCode lenR s π o`. -/
@[expose] def WireSchema.serMaxK : {t : Ty S} → WireSchema S t → Nat
  | _, .unit | _, .bool | _, .nat | _, .bytes _ | _, .blob _ _ => 0
  | _, .fixed k => k
  | _, .prod A B => max A.serMaxK B.serMaxK
  | _, .opt A => A.serMaxK
  | _, .sum A B => max A.serMaxK B.serMaxK
  | _, .list A => max (A.serStk + 3) A.serMaxK
  | _, .tagged T => T.serMaxK

/-- Largest immediate constant emitted inside `compileTagSerCode`. -/
@[expose] def TagSchema.serMaxK : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.serMaxK
  | _, .cons A T => max A.serMaxK T.serMaxK

end

mutual

/-- Static additive step overhead of `compileSerCode s π`. -/
@[expose] def WireSchema.serConst : {t : Ty S} → WireSchema S t → List Bool → Nat
  | _, .unit, _ => 0
  | _, .bool, π => (navCode π).length + 12
  | _, .nat, π => (navCode π).length + 41
  | _, .fixed _, π => (navCode π).length + 9
  | _, .bytes _, π => (navCode π).length + 17
  | _, .blob _ _, π => (navCode π).length + 17
  | _, .prod A B, π => A.serConst (π ++ [false]) + B.serConst (π ++ [true])
  | _, .opt A, π => (navCode π).length + 18 + A.serConst (π ++ [false])
  | _, .sum A B, π =>
      (navCode π).length + 19 + max (A.serConst (π ++ [true])) (B.serConst (π ++ [true]))
  | _, .list _, π => (navCode π).length + 26
  | _, .tagged T, π => T.serConst π

/-- Static additive step overhead of `compileTagSerCode T idx π` (independent of `idx`). -/
@[expose] def TagSchema.serConst : {t : Ty S} → TagSchema S t → List Bool → Nat
  | _, .one A, π => A.serConst π
  | _, .cons A T, π =>
      (navCode π).length + 3 + max (A.serConst (π ++ [true])) (T.serConst (π ++ [true]))

end

mutual

/-- Bit-linear time slope of `compileSerCode s` (`time v ≤ serSlope s * |encode v| + serConst s π`). -/
@[expose] def WireSchema.serSlope : {t : Ty S} → WireSchema S t → Nat
  | _, .unit | _, .bool => 1
  | _, .nat => 32
  | _, .fixed _ | _, .bytes _ | _, .blob _ _ => 24
  | _, .prod A B => max A.serSlope B.serSlope
  | _, .opt A => max 1 A.serSlope
  | _, .sum A B => max 1 (max A.serSlope B.serSlope)
  | _, .list A => max A.serSlope (A.serConst [] + 32)
  | _, .tagged T => T.serSlope

/-- Bit-linear time slope of `compileTagSerCode T`. -/
@[expose] def TagSchema.serSlope : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => max 16 A.serSlope
  | _, .cons A T => max (max 16 A.serSlope) T.serSlope

end

mutual

/-- Exact step-count function of `compileSerCode` for value `v` at path `π`. -/
@[expose] def WireSchema.serTime (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → WireSchema S t → List Bool → t.denote → Nat
  | _, .unit, _, _ => 0
  | _, .bool, π, _ => (navCode π).length + 12
  | _, .nat, π, n => (navCode π).length + 1 + (32 * (BitCodec.encode n).length + 40)
  | _, .fixed k, π, _ => (navCode π).length + 1 + (24 * k + 8)
  | _, .bytes b, π, v => (navCode π).length + 1 + (24 * (enc b v).length + 16)
  | _, .blob b _, π, v => (navCode π).length + 1 + (24 * (enc b v).length + 16)
  | _, .prod A B, π, v => A.serTime enc (π ++ [false]) v.1 + B.serTime enc (π ++ [true]) v.2
  | _, .opt _, π, none => (navCode π).length + 18
  | _, .opt A, π, some a => (navCode π).length + 18 + A.serTime enc (π ++ [false]) a
  | _, .sum A _, π, .inl a => (navCode π).length + 19 + A.serTime enc (π ++ [true]) a
  | _, .sum _ B, π, .inr b => (navCode π).length + 19 + B.serTime enc (π ++ [true]) b
  | _, .list A, π, l =>
      (navCode π).length + 26 + (l.map fun a => A.serTime enc [] a + 32).sum
  | _, .tagged T, π, v => T.serTime enc 0 π v

/-- Exact step-count function of `compileTagSerCode` at constructor index `idx` and path `π`. -/
@[expose] def TagSchema.serTime (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → TagSchema S t → Nat → List Bool → t.denote → Nat
  | _, .one A, idx, π, v => 16 * (BitCodec.encode idx).length + A.serTime enc π v
  | _, .cons A _, idx, π, .inl a =>
      (navCode π).length + 3 + (16 * (BitCodec.encode idx).length + A.serTime enc (π ++ [true]) a)
  | _, .cons _ T, idx, π, .inr b =>
      (navCode π).length + 3 + T.serTime enc (idx + 1) (π ++ [true]) b

end

/-- Linear bit-length budget for `compileSerBlock`: `5 + (s.serSlope * n + s.serConst []) + 5`. -/
@[expose] def WireSchema.serTD {t : Ty S} (s : WireSchema S t) (n : Nat) : Nat :=
  s.serSlope * n + s.serConst [] + 10

theorem WireSchema.serTD_mono {t : Ty S} (s : WireSchema S t) : Monotone s.serTD := by
  intro a b hab
  unfold WireSchema.serTD
  have := Nat.mul_le_mul_left s.serSlope hab
  omega

private theorem encList_sum_le {α : Type} (bits : α → List Bool) (time : α → Nat) (slope c : Nat)
    (h : ∀ a, time a ≤ slope * (bits a).length + c) :
    ∀ l : List α,
      (l.map fun a => time a + 32).sum ≤ max slope (c + 32) * (encList bits l).length
  | [] => by simp [encList]
  | a :: tl => by
      have ha := h a
      have ih := encList_sum_le bits time slope c h tl
      have hs : slope ≤ max slope (c + 32) := le_max_left _ _
      have hc : c + 32 ≤ max slope (c + 32) := le_max_right _ _
      simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
      nlinarith

mutual

/-- **Linear serializer step bound**: `s.serTime enc π v ≤ s.serSlope * |s.encode enc v| + s.serConst π`
for EVERY schema `s` (including `fixed`, `bytes`, `list`, and `tagged`)! -/
theorem WireSchema.serTime_le (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (v : t.denote),
      s.serTime enc π v ≤ s.serSlope * (s.encode enc v).length + s.serConst π
  | _, .unit, _, _ => by simp [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst]
  | _, .bool, π, _ => by
      simp [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode]
  | _, .nat, π, n => by
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode]
      omega
  | _, .fixed k, π, n => by
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst,
        WireSchema.encode, fixBits_length]
      omega
  | _, .bytes b, π, v => by
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode]
      omega
  | _, .blob b _, π, v => by
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode]
      omega
  | _, .prod A B, π, v => by
      have h1 := A.serTime_le enc (π ++ [false]) v.1
      have h2 := B.serTime_le enc (π ++ [true]) v.2
      have hs1 : A.serSlope ≤ max A.serSlope B.serSlope := le_max_left _ _
      have hs2 : B.serSlope ≤ max A.serSlope B.serSlope := le_max_right _ _
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst,
        WireSchema.encode, List.length_append]
      nlinarith
  | _, .opt A, π, none => by
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst,
        WireSchema.encode, List.length_singleton]
      omega
  | _, .opt A, π, some a => by
      have h1 := A.serTime_le enc (π ++ [false]) a
      have hs1 : A.serSlope ≤ max 1 A.serSlope := le_max_right _ _
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst,
        WireSchema.encode, List.length_cons]
      nlinarith
  | _, .sum A B, π, .inl a => by
      have h1 := A.serTime_le enc (π ++ [true]) a
      have hs1 : A.serSlope ≤ max 1 (max A.serSlope B.serSlope) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hc1 : A.serConst (π ++ [true]) ≤
          max (A.serConst (π ++ [true])) (B.serConst (π ++ [true])) := le_max_left _ _
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst,
        WireSchema.encode, List.length_cons]
      nlinarith
  | _, .sum A B, π, .inr b => by
      have h2 := B.serTime_le enc (π ++ [true]) b
      have hs2 : B.serSlope ≤ max 1 (max A.serSlope B.serSlope) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hc2 : B.serConst (π ++ [true]) ≤
          max (A.serConst (π ++ [true])) (B.serConst (π ++ [true])) := le_max_right _ _
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst,
        WireSchema.encode, List.length_cons]
      nlinarith
  | _, .list A, π, l => by
      have h := encList_sum_le (A.encode enc) (A.serTime enc []) A.serSlope (A.serConst [])
        (fun a => A.serTime_le enc [] a) l
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode]
      omega
  | _, .tagged T, π, v => by
      have h := T.serTime_le enc 0 π v
      simpa only [Nat.zero_add, WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst,
        WireSchema.encode, List.length_append] using h

/-- Linear serializer step bound for `TagSchema`. -/
theorem TagSchema.serTime_le (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (v : t.denote),
      T.serTime enc idx π v ≤
        T.serSlope * ((BitCodec.encode (idx + T.idx v)).length + (T.encodePay enc v).length) +
          T.serConst π
  | _, .one A, idx, π, v => by
      have h1 := A.serTime_le enc π v
      have hs1 : 16 ≤ max 16 A.serSlope := le_max_left _ _
      have hs2 : A.serSlope ≤ max 16 A.serSlope := le_max_right _ _
      simp only [TagSchema.serTime, TagSchema.serSlope, TagSchema.serConst, TagSchema.idx,
        TagSchema.encodePay, Nat.add_zero]
      nlinarith
  | _, .cons A T, idx, π, .inl a => by
      have h1 := A.serTime_le enc (π ++ [true]) a
      have hs0 : 16 ≤ max (max 16 A.serSlope) T.serSlope :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hs1 : A.serSlope ≤ max (max 16 A.serSlope) T.serSlope :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hc1 : A.serConst (π ++ [true]) ≤
          max (A.serConst (π ++ [true])) (T.serConst (π ++ [true])) := le_max_left _ _
      simp only [TagSchema.serTime, TagSchema.serSlope, TagSchema.serConst, TagSchema.idx,
        TagSchema.encodePay, Nat.add_zero]
      nlinarith
  | _, .cons A T, idx, π, .inr b => by
      have h2 := T.serTime_le enc (idx + 1) (π ++ [true]) b
      have hs2 : T.serSlope ≤ max (max 16 A.serSlope) T.serSlope := le_max_right _ _
      have hc2 : T.serConst (π ++ [true]) ≤
          max (A.serConst (π ++ [true])) (T.serConst (π ++ [true])) := le_max_right _ _
      have hidx : idx + (T.idx b + 1) = idx + 1 + T.idx b := by omega
      simp only [TagSchema.serTime, TagSchema.serSlope, TagSchema.serConst, TagSchema.idx,
        TagSchema.encodePay, hidx]
      nlinarith

end

mutual

/-- Encoded bit length never exceeds `serTime`. -/
theorem WireSchema.encode_length_le_serTime (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (v : t.denote),
      (s.encode enc v).length ≤ s.serTime enc π v
  | _, .unit, _, _ => le_rfl
  | _, .bool, π, _ => by simp [WireSchema.encode, WireSchema.serTime]
  | _, .nat, π, _ => by simp only [WireSchema.encode, WireSchema.serTime]; omega
  | _, .fixed _, π, _ => by simp only [WireSchema.encode, WireSchema.serTime, fixBits_length]; omega
  | _, .bytes _, π, _ => by simp only [WireSchema.encode, WireSchema.serTime]; omega
  | _, .blob _ _, π, _ => by simp only [WireSchema.encode, WireSchema.serTime]; omega
  | _, .prod A B, π, v => by
      have h1 := A.encode_length_le_serTime enc (π ++ [false]) v.1
      have h2 := B.encode_length_le_serTime enc (π ++ [true]) v.2
      simp only [WireSchema.encode, WireSchema.serTime, List.length_append]; omega
  | _, .opt _, π, none => by simp [WireSchema.encode, WireSchema.serTime]
  | _, .opt A, π, some a => by
      have h1 := A.encode_length_le_serTime enc (π ++ [false]) a
      simp only [WireSchema.encode, WireSchema.serTime, List.length_cons]; omega
  | _, .sum A _, π, .inl a => by
      have h1 := A.encode_length_le_serTime enc (π ++ [true]) a
      simp only [WireSchema.encode, WireSchema.serTime, List.length_cons]; omega
  | _, .sum _ B, π, .inr b => by
      have h2 := B.encode_length_le_serTime enc (π ++ [true]) b
      simp only [WireSchema.encode, WireSchema.serTime, List.length_cons]; omega
  | _, .list A, π, l => by
      simp only [WireSchema.encode, WireSchema.serTime]
      have hsum : (encList (A.encode enc) l).length ≤
          1 + (l.map fun a => A.serTime enc [] a + 32).sum := by
        induction l with
        | nil => simp [encList]
        | cons a tl ih =>
            have ha := A.encode_length_le_serTime enc [] a
            simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
            omega
      omega
  | _, .tagged T, π, v => by
      have h := T.encode_length_le_serTime enc 0 π v
      simpa only [Nat.zero_add, WireSchema.encode, WireSchema.serTime, List.length_append] using h

/-- Encoded tag+payload bit length never exceeds `TagSchema.serTime`. -/
theorem TagSchema.encode_length_le_serTime (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (v : t.denote),
      (BitCodec.encode (idx + T.idx v)).length + (T.encodePay enc v).length ≤
        T.serTime enc idx π v
  | _, .one A, idx, π, v => by
      have h1 := A.encode_length_le_serTime enc π v
      simp only [TagSchema.idx, TagSchema.encodePay, TagSchema.serTime, Nat.add_zero]; omega
  | _, .cons A _, idx, π, .inl a => by
      have h1 := A.encode_length_le_serTime enc (π ++ [true]) a
      simp only [TagSchema.idx, TagSchema.encodePay, TagSchema.serTime, Nat.add_zero]; omega
  | _, .cons _ T, idx, π, .inr b => by
      have h2 := T.encode_length_le_serTime enc (idx + 1) (π ++ [true]) b
      have hidx : idx + (T.idx b + 1) = idx + 1 + T.idx b := by omega
      simp only [TagSchema.idx, TagSchema.encodePay, TagSchema.serTime, hidx]; omega

end

/-! ## §4. Direct Word-RAM Code Compilation (`compileDes` & `compileSer`) -/

/-! ### 4.1 Deserializer code generation -/

/-- Compile a well-formed `WireSchema S t` into a `Native.DesI.NDesI` deserializer node. -/
@[expose] def compileDesNode (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) : NDesI w enc s.toLay :=
  ndes w enc hw s.toLay ((s.wf_iff_layW w).1 hW)

/-- Compile a `TagSchema S t` into a `Native.DesTag.NTagI` tag-chain deserializer node. -/
@[expose] def compileTagDesNode (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (T : TagSchema S t) (hW : T.WF w) : NTagI w enc T.toLay :=
  ntag w enc hw T.toLay ((T.wf_iff_tagW w).1 hW)

/-- Compile a `WireSchema S t` into a `DesFOKN`/`DesFOKNT` Word-RAM deserializer block. -/
@[expose] def compileDesCode (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (inp off dstR : Fin numRegs) (o : Nat) :
    List (RAMInstr numRegs) :=
  nwCode (compileDesNode w enc hw s hW) inp off dstR o

/-- 4-instruction phase deserializer prologue (`regC := 1`, `regT := mem[0]`, `rZ := 0`). -/
@[expose] def phaseDesPrologue : List (RAMInstr numRegs) :=
  [.const regC 1, .const regT 0, .load regT regT, .const rZ 0]

theorem phaseDesPrologue_length : phaseDesPrologue.length = 4 := rfl

theorem qfree_phaseDesPrologue : QFree phaseDesPrologue := qfree_lit rfl

/-- Compile a `WireSchema S t` into a `Phase.DesOK` Word-RAM deserializer block. -/
@[expose] def compileDesPhaseCode (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (o : Nat) : List (RAMInstr numRegs) :=
  phaseDesPrologue ++ compileDesCode w enc hw s hW regC rZ regX (o + 4)

/-! ### 4.2 Serializer code generation (stack-free & stack-buffered, ALL 10 constructors) -/

/-- List-serializer prologue (6 instructions): save caller root `rR` at `rC - (stkA + 3)`, load
list length into `rN` and first cons-cell pointer into `rT`. -/
@[expose] def serListPre (stkA : Nat) : List (RAMInstr numRegs) :=
  [.const rD (stkA + 3), .bin .sub rD rC rD, .store rD rR,
   .load rN rX, .bin .add rT rX rONE, .load rT rT]

/-- List-serializer loop body prefix (7 instructions): save cons cell `rT` at `rC - (stkA + 2)`
and remaining count `rN - 1` at `rC - (stkA + 1)`, load head word into `rR`. -/
@[expose] def serListB1 (stkA : Nat) : List (RAMInstr numRegs) :=
  [.const rD (stkA + 2), .bin .sub rD rC rD, .store rD rT,
   .bin .add rD rD rONE, .bin .sub rN rN rONE, .store rD rN,
   .load rR rT]

/-- List-serializer loop body suffix (7 instructions): restore cons cell `rT` and remaining count
`rN`, advance `rT := mem[rT + 1]`. -/
@[expose] def serListB2 (stkA : Nat) : List (RAMInstr numRegs) :=
  [.const rD (stkA + 2), .bin .sub rD rC rD, .load rT rD,
   .bin .add rD rD rONE, .load rN rD,
   .bin .add rT rT rONE, .load rT rT]

/-- List-serializer epilogue root restore (3 instructions): `rR := mem[rC - (stkA + 3)]`. -/
@[expose] def serListPostR (stkA : Nat) : List (RAMInstr numRegs) :=
  [.const rD (stkA + 3), .bin .sub rD rC rD, .load rR rD]

mutual

/-- **Direct Word-RAM serializer code compiler** for any `WireSchema S t` at navigation path `π`
and code offset `o` (independent of word size `w`). -/
@[expose] def compileSerCode (lenR : Fin numRegs) :
    {t : Ty S} → WireSchema S t → List Bool → Nat → List (RAMInstr numRegs)
  | _, .unit, _, _ => []
  | _, .bool, π, o =>
      navCode π ++ (.copy rT rX :: putBit rC lenR false (o + (navCode π).length + 1))
  | _, .nat, π, o =>
      navCode π ++ (.copy rN rX :: wrNat lenR (o + (navCode π).length + 1))
  | _, .fixed k, π, o =>
      navCode π ++ (.copy rN rX :: wrFix lenR k (o + (navCode π).length + 1))
  | _, .bytes _, π, o =>
      navCode π ++ (.copy rN rX :: wrBlob lenR (o + (navCode π).length + 1))
  | _, .blob _ _, π, o =>
      navCode π ++ (.copy rN rX :: wrBlob lenR (o + (navCode π).length + 1))
  | _, .prod A B, π, o =>
      compileSerCode lenR A (π ++ [false]) o ++
        compileSerCode lenR B (π ++ [true]) (o + A.serLen (π ++ [false]))
  | _, .opt A, π, o =>
      navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
        (fun o' => wrConst lenR true o' ++ compileSerCode lenR A (π ++ [false]) (o' + 12))
        (fun o' => wrConst lenR false o')
  | _, .sum A B, π, o =>
      navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => wrConst lenR true o' ++ compileSerCode lenR B (π ++ [true]) (o' + 12))
        (fun o' => wrConst lenR false o' ++ compileSerCode lenR A (π ++ [true]) (o' + 12)))
  | _, .list A, π, o =>
      let o1 := o + (navCode π).length
      let oL := o1 + 6
      let oP := oL + (A.serLen [] + 26 + 2)
      navCode π ++ (serListPre A.serStk ++
        (loopC (.eq rN rZ) oL (fun o' =>
          serListB1 A.serStk ++ (wrConst lenR true (o' + 7) ++
            (compileSerCode lenR A [] (o' + 19) ++ serListB2 A.serStk))) ++
        (serListPostR A.serStk ++ wrConst lenR false (oP + 3))))
  | _, .tagged T, π, o => compileTagSerCode lenR T 0 π o

/-- Direct Word-RAM serializer code compiler for a `TagSchema S t` at constructor index `idx`. -/
@[expose] def compileTagSerCode (lenR : Fin numRegs) :
    {t : Ty S} → TagSchema S t → Nat → List Bool → Nat → List (RAMInstr numRegs)
  | _, .one A, idx, π, o =>
      let pre := BitCodec.encode idx
      wrConstSeq lenR pre o ++ compileSerCode lenR A π (o + 12 * pre.length)
  | _, .cons A T, idx, π, o =>
      let pre := BitCodec.encode idx
      navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => compileTagSerCode lenR T (idx + 1) (π ++ [true]) o')
        (fun o' => wrConstSeq lenR pre o' ++
          compileSerCode lenR A (π ++ [true]) (o' + 12 * pre.length)))

end

/-- Wrapped `SerFOK`/`SerFSOK` Word-RAM serializer block around `compileSerCode lenR s []`.
Matches `Native.SerI.nwSerCode` instruction-for-instruction! -/
@[expose] def compileSerBlock (w : Nat) (src lenR : Fin numRegs) {t : Ty S}
    (s : WireSchema S t) (o : Nat) : List (RAMInstr numRegs) :=
  nwSerPre w src lenR ++ (compileSerCode lenR s [] (o + 5) ++ nwSerPost lenR)

/-! ## §5. Structural `code_length`, `QFree`, and `SmallP N` Theorems (ALL Constructors) -/

/-! ### 5.1 Deserializer `code_length`, `QFree`, and `SmallP N` -/

mutual

/-- Exact static length of `compileDesNode` for ALL schemas (including `.list`). -/
theorem compileDesNode_len (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (s : WireSchema S t) (hW : s.WF w),
      (compileDesNode w enc hw s hW).len = s.desLen
  | _, .unit, _ => rfl
  | _, .bool, _ => rfl
  | _, .nat, _ => rfl
  | _, .fixed _, _ => rfl
  | _, .bytes _, _ => rfl
  | _, .blob _ _, _ => rfl
  | _, .prod A B, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesProd, WireSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW.1, ← compileDesNode_len w enc hw B hW.2]
      rfl
  | _, .opt A, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesOpt, WireSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW]; rfl
  | _, .sum A B, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesSum, WireSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW.1, ← compileDesNode_len w enc hw B hW.2]
      rfl
  | _, .list A, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesList, WireSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW]; rfl
  | _, .tagged T, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesTag, WireSchema.desLen]
      rw [← compileTagDesNode_len w enc hw T hW.2]; rfl

/-- Exact static length of `compileTagDesNode`. -/
theorem compileTagDesNode_len (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagSchema S t) (hW : T.WF w),
      (compileTagDesNode w enc hw T hW).len = T.desLen
  | _, .one A, hW => compileDesNode_len w enc hw A hW
  | _, .cons A T, hW => by
      simp only [compileTagDesNode, TagSchema.toLay, ntag, ntagCons, TagSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW.1, ← compileTagDesNode_len w enc hw T hW.2]
      rfl

end

theorem compileDesCode_length (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (inp off dstR : Fin numRegs) (o : Nat) :
    (compileDesCode w enc hw s hW inp off dstR o).length = s.desCodeLen := by
  rw [compileDesCode, nwCode_length, compileDesNode_len]; rfl

theorem compileDesPhaseCode_length (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (o : Nat) :
    (compileDesPhaseCode w enc hw s hW o).length = s.desPhaseLen := by
  simp only [compileDesPhaseCode, List.length_append, phaseDesPrologue_length,
    compileDesCode_length, WireSchema.desCodeLen, WireSchema.desPhaseLen]
  omega

theorem qfree_compileDesCode (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (inp off dstR : Fin numRegs) (o : Nat) :
    QFree (compileDesCode w enc hw s hW inp off dstR o) :=
  qfree_nwCode (compileDesNode w enc hw s hW) inp off dstR o

theorem qfree_compileDesPhaseCode (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (o : Nat) :
    QFree (compileDesPhaseCode w enc hw s hW o) :=
  qfree_phaseDesPrologue.append (qfree_compileDesCode w enc hw s hW regC rZ regX (o + 4))

/-! ### Shared `SmallP N` helpers for control & bit primitives -/

theorem sp_iteC {N o lE lT : Nat} {cnd : RAMCond numRegs}
    {E T : Nat → List (RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N)
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  refine ⟨by simp [SmallF]; omega, ?_⟩
  rw [smallP_append]
  exact ⟨hE, by simp [SmallF]; omega, hT⟩

theorem sp_loopC {N o lB : Nat} {cnd : RAMCond numRegs} {B : Nat → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N)
    (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) := by
  unfold loopC
  rw [hBl]
  simp only [SmallP, SmallF, smallP_append, and_true]
  exact ⟨by omega, hB, by omega⟩

theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) := by
  unfold navCode
  refine ⟨trivial, ?_⟩
  induction π with
  | nil => trivial
  | cons b tl ih =>
      cases b <;> simp only [navSteps, List.flatMap_cons, navStep, smallP_append]
      · exact ⟨by simp [SmallP, SmallF], ih⟩
      · exact ⟨by simp [SmallP, SmallF], ih⟩

theorem sp_rdBit (N : Nat) (rb rc : Fin numRegs) : SmallP N (rdBit rb rc) := by
  simp [rdBit, SmallP, SmallF]

theorem sp_putBit {N o : Nat} (rb rk : Fin numRegs) (e : Bool)
    (ho : o + ((if e then 1 else 0) + 11) ≤ N) : SmallP N (putBit rb rk e o) := by
  cases e <;> { simp [putBit, iteC, SmallP, SmallF] at ho ⊢; omega }

theorem sp_rdFix {N k o : Nat} (hk : k ≤ N) (ho : o + 16 ≤ N) : SmallP N (rdFix k o) := by
  unfold rdFix
  rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_loopC (lB := 11) (by simp) (by omega) ?_
  rw [smallP_append]
  exact ⟨sp_rdBit N rC rSB, by simp [SmallP, SmallF]⟩

theorem sp_rdNat {N o : Nat} (ho : o + 48 ≤ N) : SmallP N (rdNat o) := by
  unfold rdNat
  simp only [smallP_append]
  refine ⟨⟨⟨by simp [maxCode, SmallP, SmallF], by simp [SmallP, SmallF]⟩,
    sp_rdBit N rC rSB⟩, ?_, sp_rdBit N rC rSB⟩
  have hbodyL : ∀ o', (rdNatBody o').length = 24 := fun o' => by simp [rdNatBody, iteC]
  refine sp_loopC (lB := 24) (hbodyL _) (by omega) ?_
  unfold rdNatBody
  simp only [smallP_append]
  refine ⟨sp_rdBit N rC rSB, ?_, by simp [SmallF], sp_rdBit N rC rSB⟩
  refine sp_iteC (lE := 3) (lT := 2) (by simp [iteC]) rfl (by omega) ?_
    (by simp [SmallP, SmallF])
  exact sp_iteC (lE := 1) (lT := 0) rfl rfl (by omega) (by simp [SmallP, SmallF]) trivial

theorem sp_cpN {N o : Nat} (ho : o + 23 ≤ N) : SmallP N (cpN o) := by
  unfold cpN
  refine sp_loopC (lB := 21) (by simp [cpBit_length]) (by omega) ?_
  simp only [smallP_append, cpBit]
  exact ⟨⟨sp_rdBit N rC rSB, sp_putBit regHp rI true (by simpa using by omega)⟩,
    by simp [SmallP, SmallF]⟩

theorem sp_cpFrame {N : Nat} : ∀ (fr : Frame) (o : Nat),
    frameMaxK fr ≤ N → o + cpFrameLen fr ≤ N → SmallP N (cpFrame fr o)
  | .fixed k, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho
      exact ⟨by simp [SmallF]; omega, sp_cpN (by omega)⟩
  | .listFixed k, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho
      have hflag : ∀ o', o' + 21 ≤ N →
          SmallP N (rdBit rC rSB ++ (RAMInstr.copy rN rT :: putD (o' + 9))) := fun o' ho' => by
        rw [smallP_append]
        exact ⟨sp_rdBit N rC rSB, trivial, sp_putBit regHp rI true (by simpa using by omega)⟩
      have hflL : ∀ o', (rdBit rC rSB ++ (RAMInstr.copy rN rT :: putD (o' + 9))).length = 21 :=
        fun o' => by simp [putD, putBit_length]
      unfold cpFrame
      dsimp only
      rw [smallP_append]
      refine ⟨hflag o (by omega), ?_⟩
      rw [hflL o]
      refine sp_loopC (lB := 45) (by simp [cpN_length, putD, putBit_length]) (by omega) ?_
      rw [smallP_append]
      refine ⟨⟨by simp [SmallF]; omega, sp_cpN (by omega)⟩, ?_⟩
      rw [cpN_length]
      exact hflag _ (by omega)
  | .seq f g, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho
      unfold cpFrame
      rw [smallP_append, cpFrame_length]
      exact ⟨sp_cpFrame f o (le_of_max_le_left hk) (by omega),
        sp_cpFrame g (o + cpFrameLen f) (le_of_max_le_right hk) (by omega)⟩

theorem sp_rdBase {N : Nat} (fr : Frame) (o : Nat) (hk : frameMaxK fr ≤ N)
    (ho : o + (cpFrameLen fr + 8) ≤ N) : SmallP N (rdBase fr o) := by
  unfold rdBase
  refine ⟨by simp [SmallF], ?_⟩
  rw [smallP_append]
  exact ⟨sp_cpFrame fr (o + 1) hk (by omega), by simp [baseFin, SmallP, SmallF]⟩

theorem sp_wrConst {N o : Nat} (lenR : Fin numRegs) (b : Bool) (ho : o + 12 ≤ N) :
    SmallP N (wrConst lenR b o) :=
  ⟨trivial, sp_putBit rC lenR false (by simpa using by omega)⟩

theorem sp_wrConstSeq {N : Nat} (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 12 * bs.length ≤ N → SmallP N (wrConstSeq lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [wrConstSeq, smallP_append, List.length_cons] at ho ⊢
      exact ⟨sp_wrConst lenR b (by omega), sp_wrConstSeq lenR bs (o + 12) (by omega)⟩

theorem sp_wrNat {N o : Nat} (lenR : Fin numRegs) (ho : o + 51 ≤ N) :
    SmallP N (wrNat lenR o) := by
  unfold wrNat
  have hbl : ∀ o', (wrConst lenR true o' ++
      (.bin .and rT rN rONE :: putBit rC lenR false (o' + 13)) ++
      [RAMInstr.bin .shiftRight rN rN rONE]).length = 25 := fun o' => by
    simp [wrConst_length, putBit_length]
  rw [smallP_append, smallP_append]
  refine ⟨sp_loopC (lB := 25) (hbl _) (by omega) ?_, ?_, ?_⟩
  · simp only [smallP_append]
    exact ⟨⟨sp_wrConst lenR true (by omega), trivial,
      sp_putBit rC lenR false (by simpa using by omega)⟩, by simp [SmallP, SmallF]⟩
  · rw [hbl _]; exact sp_wrConst lenR false (by omega)
  · rw [hbl _]; exact sp_wrConst lenR false (by omega)

theorem sp_wrFix {N k o : Nat} (lenR : Fin numRegs) (hk : k ≤ N) (ho : o + 17 ≤ N) :
    SmallP N (wrFix lenR k o) := by
  unfold wrFix
  refine ⟨by simp [SmallF]; omega, ?_⟩
  refine sp_loopC (lB := 14) (by simp [putBit_length]) (by omega) ?_
  rw [smallP_append]
  exact ⟨⟨trivial, sp_putBit rC lenR false (by simpa using by omega)⟩, by simp [SmallP, SmallF]⟩

theorem sp_wrBlob {N o : Nat} (lenR : Fin numRegs) (ho : o + 27 ≤ N) :
    SmallP N (wrBlob lenR o) := by
  unfold wrBlob
  simp only [smallP_append]
  refine ⟨⟨by simp [SmallP, SmallF], by simp [blobLen, SmallP, SmallF]⟩, ?_⟩
  refine sp_loopC (lB := 21) (by simp [putBit_length, blobLen]) (by omega) ?_
  simp only [smallP_append]
  exact ⟨⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega)⟩,
    by simp [blobLen, SmallP, SmallF]⟩

mutual

/-- **`SmallP N` for `compileDesNode` across ALL 10 constructors (including `.list`)!** -/
theorem sp_compileDesNode {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (s : WireSchema S t) (hW : s.WF w),
      s.desMaxK ≤ N → ∀ o, o + s.desLen ≤ N →
        SmallP N ((compileDesNode w enc hw s hW).code o)
  | _, .unit, _, _, _, _ => by
      simp [compileDesNode, WireSchema.toLay, ndes, ndesUnit, SmallP, SmallF]
  | _, .bool, _, hk, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBool, WireSchema.desMaxK,
        WireSchema.desLen, smallP_append] at hk ho ⊢
      exact ⟨sp_rdFix hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .nat, _, _, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesNat, WireSchema.desLen,
        smallP_append] at ho ⊢
      exact ⟨sp_rdNat (by omega), by simp [SmallP, SmallF]⟩
  | _, .fixed k, _, hk, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesFix, WireSchema.desMaxK,
        WireSchema.desLen, smallP_append] at hk ho ⊢
      exact ⟨sp_rdFix hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .bytes b, _, hk, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBase, WireSchema.desMaxK,
        WireSchema.desLen, smallP_append] at hk ho ⊢
      exact ⟨sp_rdBase (.listFixed 8) o hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .blob b fr, _, hk, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBase, WireSchema.desMaxK,
        WireSchema.desLen, smallP_append] at hk ho ⊢
      exact ⟨sp_rdBase fr o hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .prod A B, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW.1
      have hlB := compileDesNode_len w enc hw B hW.2
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      change SmallP N (desProdP1 ++
        ((compileDesNode w enc hw A hW.1).code (o + 6) ++
          (desProdP2 ++ ((compileDesNode w enc hw B hW.2).code
            (o + 6 + (compileDesNode w enc hw A hW.1).len + 1) ++ desRestoreR))))
      simp only [smallP_append, hlA]
      exact ⟨by simp [desProdP1, SmallP, SmallF],
        sp_compileDesNode enc hw A hW.1 (le_of_max_le_left hk) (o + 6) (by omega),
        by simp [desProdP2, SmallP, SmallF],
        sp_compileDesNode enc hw B hW.2 (le_of_max_le_right hk) _ (by omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .opt A, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      change SmallP N (ndesOptCode (compileDesNode w enc hw A hW) o)
      unfold ndesOptCode
      rw [smallP_append]
      refine ⟨sp_rdFix (le_of_max_le_left hk) (by omega),
        sp_iteC (lE := 5 + (A.desLen + 2)) (lT := 1)
          (by simp [desOptArmP, desRestoreR, (compileDesNode w enc hw A hW).code_length, hlA]; omega)
          rfl (by omega) ?_ (by simp [SmallP, SmallF])⟩
      simp only [smallP_append]
      exact ⟨by simp [desOptArmP, SmallP, SmallF],
        sp_compileDesNode enc hw A hW (le_of_max_le_right hk) _ (by omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .sum A B, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW.1
      have hlB := compileDesNode_len w enc hw B hW.2
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      have hkAB := le_of_max_le_right hk
      change SmallP N (ndesSumCode (compileDesNode w enc hw A hW.1)
        (compileDesNode w enc hw B hW.2) o)
      unfold ndesSumCode
      rw [smallP_append]
      refine ⟨sp_rdFix (le_of_max_le_left hk) (by omega),
        sp_iteC (lE := 7 + (B.desLen + 2)) (lT := 7 + (A.desLen + 2))
          (by simp [desSumArmP, desRestoreR, (compileDesNode w enc hw B hW.2).code_length, hlB]; omega)
          (by simp [desSumArmP, desRestoreR, (compileDesNode w enc hw A hW.1).code_length, hlA]; omega)
          (by omega) ?_ ?_⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_compileDesNode enc hw B hW.2 (le_of_max_le_right hkAB) _ (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_compileDesNode enc hw A hW.1 (le_of_max_le_left hkAB) _ (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .list A, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      change SmallP N (ndesListCode (compileDesNode w enc hw A hW) o)
      unfold ndesListCode
      simp only [smallP_append, SmallP, SmallF, hlA]
      refine ⟨by simp [nlPre, SmallP, SmallF], sp_rdFix (le_of_max_le_left hk) (by omega),
        by omega, by simp [nlB1, SmallP, SmallF],
        sp_compileDesNode enc hw A hW (le_of_max_le_right hk) _ (by omega),
        by simp [nlB2, SmallP, SmallF], sp_rdFix (le_of_max_le_left hk) (by omega),
        by omega, by simp [nlB2, SmallP, SmallF]⟩
  | _, .tagged T, hW, hk, o, ho => by
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      change SmallP N (ndesTagCode (compileTagDesNode w enc hw T hW.2) o)
      unfold ndesTagCode
      simp only [smallP_append]
      exact ⟨sp_rdNat (by omega), by simp [SmallP, SmallF],
        sp_compileTagDesNode enc hw T hW.2 hk _ (by omega)⟩

/-- `SmallP N` for `compileTagDesNode`. -/
theorem sp_compileTagDesNode {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagSchema S t) (hW : T.WF w),
      T.desMaxK ≤ N → ∀ o, o + T.desLen ≤ N →
        SmallP N ((compileTagDesNode w enc hw T hW).code o)
  | _, .one A, hW, hk, o, ho => sp_compileDesNode enc hw A hW hk o ho
  | _, .cons A T, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW.1
      have hlT := compileTagDesNode_len w enc hw T hW.2
      simp only [TagSchema.desMaxK, TagSchema.desLen] at hk ho
      change SmallP N (ntagConsCode (compileDesNode w enc hw A hW.1)
        (compileTagDesNode w enc hw T hW.2) o)
      unfold ntagConsCode
      refine sp_iteC (lE := 8 + (T.desLen + 2)) (lT := 7 + (A.desLen + 2))
        (by simp [ntagP, desSumArmP, desRestoreR, (compileTagDesNode w enc hw T hW.2).code_length,
          hlT]; omega)
        (by simp [desSumArmP, desRestoreR, (compileDesNode w enc hw A hW.1).code_length, hlA]; omega)
        (by omega) ?_ ?_
      · simp only [smallP_append]
        exact ⟨by simp [ntagP, desSumArmP, SmallP, SmallF],
          sp_compileTagDesNode enc hw T hW.2 (le_of_max_le_right hk) _ (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_compileDesNode enc hw A hW.1 (le_of_max_le_left hk) _ (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩

end

/-- **`SmallP N` for `compileDesCode` across ALL schemas (including `.list`).** -/
theorem sp_compileDesCode {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (hwN : w ≤ N) {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (hk : s.desMaxK ≤ N)
    (inp off dstR : Fin numRegs) (o : Nat) (ho : o + s.desCodeLen ≤ N) :
    SmallP N (compileDesCode w enc hw s hW inp off dstR o) := by
  unfold compileDesCode nwCode
  simp only [smallP_append]
  refine ⟨?_, sp_compileDesNode enc hw s hW hk (o + 8) (by unfold WireSchema.desCodeLen at ho; omega),
    by simp [SmallP, SmallF]⟩
  simp only [nwP, SmallP, SmallF, and_true, true_and]
  omega

/-- **`SmallP N` for `compileDesPhaseCode` across ALL schemas (including `.list`).** -/
theorem sp_compileDesPhaseCode {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (hwN : w ≤ N) {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (hk : s.desMaxK ≤ N)
    (o : Nat) (ho : o + s.desPhaseLen ≤ N) :
    SmallP N (compileDesPhaseCode w enc hw s hW o) := by
  unfold compileDesPhaseCode
  rw [smallP_append]
  refine ⟨by simp [phaseDesPrologue, SmallP, SmallF]; omega, ?_⟩
  exact sp_compileDesCode enc hw hwN s hW hk regC rZ regX (o + 4)
    (by unfold WireSchema.desPhaseLen at ho; unfold WireSchema.desCodeLen; omega)

/-! ### 5.2 Serializer `code_length`, `QFree`, and `SmallP N` -/

mutual

/-- Exact static length of `compileSerCode` across ALL 10 constructors. -/
theorem compileSerCode_length (lenR : Fin numRegs) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (o : Nat),
      (compileSerCode lenR s π o).length = s.serLen π
  | _, .unit, _, _ => rfl
  | _, .bool, π, _ => by simp [compileSerCode, WireSchema.serLen, putBit_length]
  | _, .nat, π, _ => by simp [compileSerCode, WireSchema.serLen, wrNat_length]
  | _, .fixed k, π, _ => by simp [compileSerCode, WireSchema.serLen, wrFix_length]
  | _, .bytes _, π, _ => by simp [compileSerCode, WireSchema.serLen, wrBlob_length]
  | _, .blob _ _, π, _ => by simp [compileSerCode, WireSchema.serLen, wrBlob_length]
  | _, .prod A B, π, o => by
      simp only [compileSerCode, WireSchema.serLen, List.length_append,
        compileSerCode_length lenR A, compileSerCode_length lenR B]
  | _, .opt A, π, o => by
      simp only [compileSerCode, WireSchema.serLen, iteC, List.length_append, List.length_cons,
        wrConst_length, compileSerCode_length lenR A]
  | _, .sum A B, π, o => by
      simp only [compileSerCode, WireSchema.serLen, iteC, List.length_append, List.length_cons,
        wrConst_length, compileSerCode_length lenR A, compileSerCode_length lenR B]
      omega
  | _, .list A, π, o => by
      simp only [compileSerCode, WireSchema.serLen, loopC, serListPre, serListB1, serListB2,
        serListPostR, List.length_append, List.length_cons, List.length_nil, wrConst_length,
        compileSerCode_length lenR A]
      omega
  | _, .tagged T, π, o => compileTagSerCode_length lenR T 0 π o

/-- Exact static length of `compileTagSerCode`. -/
theorem compileTagSerCode_length (lenR : Fin numRegs) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (o : Nat),
      (compileTagSerCode lenR T idx π o).length = T.serLen idx π
  | _, .one A, idx, π, o => by
      simp only [compileTagSerCode, TagSchema.serLen, List.length_append, wrConstSeq_length,
        compileSerCode_length lenR A]
  | _, .cons A T, idx, π, o => by
      simp only [compileTagSerCode, TagSchema.serLen, iteC, List.length_append, List.length_cons,
        wrConstSeq_length, compileSerCode_length lenR A, compileTagSerCode_length lenR T]
      omega

end

theorem compileSerBlock_length (w : Nat) (src lenR : Fin numRegs) {t : Ty S}
    (s : WireSchema S t) (o : Nat) :
    (compileSerBlock w src lenR s o).length = s.serBlockLen := by
  simp only [compileSerBlock, WireSchema.serBlockLen, List.length_append, nwSerPre_length,
    nwSerPost_length, compileSerCode_length]
  omega

mutual

/-- **`QFree` for `compileSerCode` across ALL 10 constructors.** -/
theorem qfree_compileSerCode (lenR : Fin numRegs) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (o : Nat),
      QFree (compileSerCode lenR s π o)
  | _, .unit, _, _ => QFree.nil
  | _, .bool, π, _ => (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  | _, .nat, π, _ => (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  | _, .fixed _, π, _ => (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  | _, .bytes _, π, _ => (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  | _, .blob _ _, π, _ => (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  | _, .prod A B, π, o =>
      (qfree_compileSerCode lenR A (π ++ [false]) o).append
        (qfree_compileSerCode lenR B (π ++ [true]) _)
  | _, .opt A, π, _ =>
      (qfree_navCode π).append (qfree_iteC _ _ _ _
        (fun _ => (qfree_wrConst lenR true _).append (qfree_compileSerCode lenR A _ _))
        (fun _ => qfree_wrConst lenR false _))
  | _, .sum A B, π, _ =>
      (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
        (fun _ => (qfree_wrConst lenR true _).append (qfree_compileSerCode lenR B _ _))
        (fun _ => (qfree_wrConst lenR false _).append (qfree_compileSerCode lenR A _ _))))
  | _, .list A, π, _ => by
      unfold compileSerCode loopC
      exact (qfree_navCode π).append ((qfree_lit rfl).append
        ((QFree.cons rfl (((qfree_lit rfl).append ((qfree_wrConst lenR true _).append
          ((qfree_compileSerCode lenR A [] _).append (qfree_lit rfl)))).append (qfree_lit rfl))).append
          ((qfree_lit rfl).append (qfree_wrConst lenR false _))))
  | _, .tagged T, π, o => qfree_compileTagSerCode lenR T 0 π o

/-- `QFree` for `compileTagSerCode`. -/
theorem qfree_compileTagSerCode (lenR : Fin numRegs) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (o : Nat),
      QFree (compileTagSerCode lenR T idx π o)
  | _, .one A, idx, π, o =>
      (qfree_wrConstSeq lenR (BitCodec.encode idx) o).append (qfree_compileSerCode lenR A π _)
  | _, .cons A T, idx, π, _ =>
      (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
        (fun _ => qfree_compileTagSerCode lenR T (idx + 1) (π ++ [true]) _)
        (fun _ => (qfree_wrConstSeq lenR (BitCodec.encode idx) _).append
          (qfree_compileSerCode lenR A (π ++ [true]) _))))

end

theorem qfree_compileSerBlock (w : Nat) (src lenR : Fin numRegs) {t : Ty S}
    (s : WireSchema S t) (o : Nat) : QFree (compileSerBlock w src lenR s o) :=
  (qfree_lit rfl).append ((qfree_compileSerCode lenR s [] (o + 5)).append (qfree_lit rfl))

mutual

/-- **`SmallP N` for `compileSerCode` across ALL 10 constructors (including `fixed`, `list`, `tagged`)!** -/
theorem sp_compileSerCode {N : Nat} (lenR : Fin numRegs) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (o : Nat),
      s.serMaxK ≤ N → o + s.serLen π ≤ N → SmallP N (compileSerCode lenR s π o)
  | _, .unit, _, _, _, _ => trivial
  | _, .bool, π, o, _, ho => by
      simp only [compileSerCode, WireSchema.serLen, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  | _, .nat, π, o, _, ho => by
      simp only [compileSerCode, WireSchema.serLen, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrNat lenR (by omega)⟩
  | _, .fixed k, π, o, hk, ho => by
      simp only [compileSerCode, WireSchema.serMaxK, WireSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrFix lenR hk (by omega)⟩
  | _, .bytes _, π, o, _, ho => by
      simp only [compileSerCode, WireSchema.serLen, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by omega)⟩
  | _, .blob _ _, π, o, _, ho => by
      simp only [compileSerCode, WireSchema.serLen, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by omega)⟩
  | _, .prod A B, π, o, hk, ho => by
      simp only [compileSerCode, WireSchema.serMaxK, WireSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_compileSerCode lenR A (π ++ [false]) o (le_of_max_le_left hk) (by omega),
        sp_compileSerCode lenR B (π ++ [true]) _ (le_of_max_le_right hk) (by omega)⟩
  | _, .opt A, π, o, hk, ho => by
      simp only [compileSerCode, WireSchema.serMaxK, WireSchema.serLen, smallP_append] at hk ho ⊢
      refine ⟨sp_navCode N π, sp_iteC (lE := 12 + A.serLen (π ++ [false])) (lT := 12)
        (by simp [wrConst_length, compileSerCode_length]) (wrConst_length lenR false _)
        (by omega) ?_ (sp_wrConst lenR false (by omega))⟩
      rw [smallP_append]
      exact ⟨sp_wrConst lenR true (by omega),
        sp_compileSerCode lenR A (π ++ [false]) _ hk (by omega)⟩
  | _, .sum A B, π, o, hk, ho => by
      simp only [compileSerCode, WireSchema.serMaxK, WireSchema.serLen, smallP_append] at hk ho ⊢
      refine ⟨sp_navCode N π, trivial,
        sp_iteC (lE := 12 + B.serLen (π ++ [true])) (lT := 12 + A.serLen (π ++ [true]))
          (by simp [wrConst_length, compileSerCode_length])
          (by simp [wrConst_length, compileSerCode_length]) (by omega) ?_ ?_⟩
      · rw [smallP_append]
        exact ⟨sp_wrConst lenR true (by omega),
          sp_compileSerCode lenR B (π ++ [true]) _ (le_of_max_le_right hk) (by omega)⟩
      · rw [smallP_append]
        exact ⟨sp_wrConst lenR false (by omega),
          sp_compileSerCode lenR A (π ++ [true]) _ (le_of_max_le_left hk) (by omega)⟩
  | _, .list A, π, o, hk, ho => by
      simp only [WireSchema.serMaxK, WireSchema.serLen] at hk ho
      have hstk : A.serStk + 3 ≤ N := le_of_max_le_left hk
      have hkA : A.serMaxK ≤ N := le_of_max_le_right hk
      unfold compileSerCode
      dsimp only
      simp only [smallP_append]
      refine ⟨sp_navCode N π, ?_, ?_, ?_, sp_wrConst lenR false (by omega)⟩
      · simp [serListPre, SmallP, SmallF]; omega
      · refine sp_loopC (lB := A.serLen [] + 26)
          (by simp [serListB1, serListB2, wrConst_length, compileSerCode_length]; omega)
          (by omega) ?_
        simp only [smallP_append]
        exact ⟨by simp [serListB1, SmallP, SmallF]; omega,
          sp_wrConst lenR true (by omega),
          sp_compileSerCode lenR A [] _ hkA (by omega),
          by simp [serListB2, SmallP, SmallF]; omega⟩
      · simp [serListPostR, SmallP, SmallF]; omega
  | _, .tagged T, π, o, hk, ho => sp_compileTagSerCode lenR T 0 π o hk ho

/-- `SmallP N` for `compileTagSerCode`. -/
theorem sp_compileTagSerCode {N : Nat} (lenR : Fin numRegs) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (o : Nat),
      T.serMaxK ≤ N → o + T.serLen idx π ≤ N → SmallP N (compileTagSerCode lenR T idx π o)
  | _, .one A, idx, π, o, hk, ho => by
      simp only [compileTagSerCode, TagSchema.serMaxK, TagSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_wrConstSeq lenR (BitCodec.encode idx) o (by omega),
        sp_compileSerCode lenR A π _ hk (by omega)⟩
  | _, .cons A T, idx, π, o, hk, ho => by
      simp only [compileTagSerCode, TagSchema.serMaxK, TagSchema.serLen, smallP_append] at hk ho ⊢
      refine ⟨sp_navCode N π, trivial,
        sp_iteC (lE := T.serLen (idx + 1) (π ++ [true]))
          (lT := 12 * (BitCodec.encode idx).length + A.serLen (π ++ [true]))
          (compileTagSerCode_length lenR T (idx + 1) (π ++ [true]) _)
          (by simp [wrConstSeq_length, compileSerCode_length]) (by omega) ?_ ?_⟩
      · exact sp_compileTagSerCode lenR T (idx + 1) (π ++ [true]) _
          (le_of_max_le_right hk) (by omega)
      · rw [smallP_append]
        exact ⟨sp_wrConstSeq lenR (BitCodec.encode idx) _ (by omega),
          sp_compileSerCode lenR A (π ++ [true]) _ (le_of_max_le_left hk) (by omega)⟩

end

/-- **`SmallP N` for `compileSerBlock` across ALL schemas (including `fixed`, `list`, `tagged`).** -/
theorem sp_compileSerBlock {w N : Nat} (hw : 0 < w) (hwN : w ≤ N) (src lenR : Fin numRegs)
    {t : Ty S} (s : WireSchema S t) (hk : s.serMaxK ≤ N) (o : Nat)
    (ho : o + s.serBlockLen ≤ N) : SmallP N (compileSerBlock w src lenR s o) := by
  unfold compileSerBlock
  simp only [smallP_append]
  refine ⟨?_, sp_compileSerCode lenR s [] (o + 5) hk (by unfold WireSchema.serBlockLen at ho; omega),
    by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]
  omega

/-- Phase-level serializer prologue (`3` instructions): sets `regOut := regHp + off; regC := regOut`
while preserving `regHp`, `regFp`, `regSt`, `regX`, and memory. Reserves `off = extra + s.serStk`
words above `regHp` so both `s.serStk = 0` and stack-buffered `s.serStk > 0` schemas execute
without clobbering `[0, regHp + extra)`. -/
@[expose] def phaseSerPrologue (off : Nat) : List (RAMInstr numRegs) :=
  [.const rD off, .bin .add regOut regHp rD, .copy regC regOut]

@[simp] theorem phaseSerPrologue_length (off : Nat) : (phaseSerPrologue off).length = 3 := rfl

theorem qfree_phaseSerPrologue (off : Nat) : QFree (phaseSerPrologue off) := qfree_lit rfl

theorem sp_phaseSerPrologue {N off : Nat} (hoff : off ≤ N) : SmallP N (phaseSerPrologue off) := by
  simp only [phaseSerPrologue, SmallP, SmallF, and_true]; exact hoff

/-- Static instruction length of `compileSerPhaseCode`: `3 + s.serBlockLen`. -/
@[expose] def WireSchema.serPhaseLen {t : Ty S} (s : WireSchema S t) : Nat :=
  3 + s.serBlockLen

/-- Phase-level serializer wrapper (`phaseSerPrologue (extra + s.serStk) ++ compileSerBlock ...`):
handles BOTH `s.serStk = 0` AND stack-buffered `s.serStk > 0` schemas uniformly, leaving exact-bit
wire output at `[regOut, regOut + wordsFor w regLen)` with `regLen = (s.encode enc v).length` and
`regHp`, `regFp`, `regSt`, and all memory `< regHp + extra` preserved. -/
@[expose] def compileSerPhaseCode (w : Nat) {t : Ty S} (s : WireSchema S t) (extra o : Nat) :
    List (RAMInstr numRegs) :=
  phaseSerPrologue (extra + s.serStk) ++ compileSerBlock w regX regLen s (o + 3)

theorem compileSerPhaseCode_length (w : Nat) {t : Ty S} (s : WireSchema S t) (extra o : Nat) :
    (compileSerPhaseCode w s extra o).length = s.serPhaseLen := by
  simp [compileSerPhaseCode, WireSchema.serPhaseLen, compileSerBlock_length]

theorem qfree_compileSerPhaseCode (w : Nat) {t : Ty S} (s : WireSchema S t) (extra o : Nat) :
    QFree (compileSerPhaseCode w s extra o) :=
  (qfree_phaseSerPrologue _).append (qfree_compileSerBlock w regX regLen s (o + 3))

/-- `SmallP N` for `compileSerPhaseCode` across ALL schemas (both `serStk = 0` and `serStk > 0`). -/
theorem sp_compileSerPhaseCode {w N : Nat} (hw : 0 < w) (hwN : w ≤ N) {t : Ty S}
    (s : WireSchema S t) (extra : Nat) (hoff : extra + s.serStk ≤ N) (hk : s.serMaxK ≤ N)
    (o : Nat) (ho : o + s.serPhaseLen ≤ N) :
    SmallP N (compileSerPhaseCode w s extra o) := by
  unfold compileSerPhaseCode
  rw [smallP_append]
  exact ⟨sp_phaseSerPrologue hoff,
    sp_compileSerBlock hw hwN regX regLen s hk (o + 3)
      (by unfold WireSchema.serPhaseLen at ho; omega)⟩

end Functional

end Computational.Proofs.WordRAM.Compile.CodecSchema.Schema
