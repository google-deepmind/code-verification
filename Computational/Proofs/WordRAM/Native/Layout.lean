/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core  -- proof-setup: allow-public-import
public import Computational.Specifications.MainSecurity.BitCodec  -- proof-setup: allow-public-import

/-!
# Native bit layouts of DSL values (NativeDes, spec side)

**Not trusted.**

The word-RAM statements fix *native* `BitCodec`s at their boundaries: framed `ℕ`
(`[true, b]` per LSB bit, then `[false, false]`), fixed-width `BitVec`, 1-bit option and sum
tags, concatenated products, `encodeList` lists, `9k + 1` `Bytes`, and inductive types as a framed
`ℕ` constructor index followed by the constructor's fields. A compiled reduction sees these
values as DSL values (`Ty S`, through `qenc`). A **layout** `L : Lay t` says how the native bits
of a value spell out the DSL value `v : t.denote`. `layEnc enc L v` is the spec, and the
compiled deserializer and serializer (`Native/Des`, `Native/Ser`) are proved against it.

* `Lay t`: `unit` (no bits), `bool` (1 bit), `nat` (framed `ℕ`; the deserializer saturates at
  `2 ^ w - 1`, decision D-13 (B)), `natFix k` (`k` bits, LSB first), `base b fr` (the bits
  `enc b v`, which must have the self-delimiting shape `fr`), `opt`/`sum` (1-bit tag),
  `prod` (concatenation), `list` (`encodeList`), and `tag T` (a framed `ℕ` index, then the
  payload of the selected branch of the chain `T`).
* `TagLay t`: `one L` (a single branch, index `0`), and `cons L T : TagLay (.sum t u)`
  (index `0` is `inl` with layout `L`, index `i + 1` is `inr` with index `i` in `T`).
* `Frame`: self-delimiting shapes of base payloads. `fixed k` (`k` bits), `listFixed k`
  (`encodeList` of `k`-bit chunks: `Bytes` is `listFixed 8`), and `seq f g`.

The per-game obligation is `BitCodec.encode x = layEnc enc L (qenc x)`, discharged from the
lawfulness lemmas of the native codecs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Native.Layout

open _root_.MainSecurity (BitCodec natToBits bitsToNat)
open _root_.ReductionDsl (Sig Ty)

variable {S : Sig}

/-! ## 1. Frames of base payloads -/

/-- Self-delimiting shapes of base payloads. -/
inductive Frame where
  /-- Exactly `k` bits. -/
  | fixed (k : Nat)
  /-- `encodeList` of `k`-bit chunks: `true :: chunk` per element, then `false`. -/
  | listFixed (k : Nat)
  /-- Concatenation. -/
  | seq (f g : Frame)
  deriving DecidableEq

/-- `encodeList` with element encoder `f`. -/
@[expose] def encList {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: l => true :: (f a ++ encList f l)

/-- `bs` has shape `fr`. -/
@[expose] def Frame.OK : Frame → List Bool → Prop
  | .fixed k, bs => bs.length = k
  | .listFixed k, bs => ∃ cs : List (List Bool), (∀ c ∈ cs, c.length = k) ∧ bs = encList id cs
  | .seq f g, bs => ∃ b₁ b₂, bs = b₁ ++ b₂ ∧ f.OK b₁ ∧ g.OK b₂

/-! ## 2. Layouts -/

mutual

/-- **Native layout** of the DSL type `t`. -/
inductive Lay : Ty S → Type where
  | unit : Lay .unit
  | bool : Lay .bool
  /-- Framed `ℕ` (saturating in the deserializer). -/
  | nat : Lay .nat
  /-- `k` bits, LSB first (`BitVec k`, `UInt32`, ... viewed as `ℕ`). -/
  | natFix (k : Nat) : Lay .nat
  /-- The payload `enc b v`, of shape `fr`, copied to a blob. -/
  | base (b : S.Base) (fr : Frame) : Lay (.base b)
  | opt {t : Ty S} : Lay t → Lay (.opt t)
  | sum {t u : Ty S} : Lay t → Lay u → Lay (.sum t u)
  | prod {t u : Ty S} : Lay t → Lay u → Lay (.prod t u)
  | list {t : Ty S} : Lay t → Lay (.list t)
  /-- Framed `ℕ` constructor index, then the selected branch's payload. -/
  | tag {t : Ty S} : TagLay t → Lay t

/-- A chain of tagged branches. -/
inductive TagLay : Ty S → Type where
  | one {t : Ty S} : Lay t → TagLay t
  | cons {t u : Ty S} : Lay t → TagLay u → TagLay (.sum t u)

end

/-! ## 3. The spec encoding -/

/-- `n` as `k` bits, LSB first (`BitVec.ofNat k n`'s native encoding). -/
@[expose] def fixBits (k n : Nat) : List Bool := List.ofFn fun (i : Fin k) => n.testBit i.val

/-- The constructor index of `v` in the chain `T`. -/
@[expose] def TagLay.idx : {t : Ty S} → TagLay t → t.denote → Nat
  | _, .one _, _ => 0
  | _, .cons _ _, .inl _ => 0
  | _, .cons _ T, .inr b => T.idx b + 1

mutual

/-- **Native bits** of `v : t.denote` under layout `L` (`enc` encodes base payloads). -/
@[expose] def layEnc (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → Lay t → t.denote → List Bool
  | _, .unit, _ => []
  | _, .bool, b => [b]
  | _, .nat, n => BitCodec.encode n
  | _, .natFix k, n => fixBits k n
  | _, .base b _, v => enc b v
  | _, .opt _, none => [false]
  | _, .opt L, some a => true :: layEnc enc L a
  | _, .sum L _, .inl a => false :: layEnc enc L a
  | _, .sum _ M, .inr b => true :: layEnc enc M b
  | _, .prod L M, v => layEnc enc L v.1 ++ layEnc enc M v.2
  | _, .list L, l => layEncList enc L l
  | _, .tag T, v => BitCodec.encode (T.idx v) ++ tagPay enc T v

/-- `encodeList` under the element layout `L`. -/
@[expose] def layEncList (enc : (b : S.Base) → S.den b → List Bool) {t : Ty S} (L : Lay t) :
    List t.denote → List Bool
  | [] => [false]
  | a :: l => true :: (layEnc enc L a ++ layEncList enc L l)

/-- The payload of the selected branch of a tag chain. -/
@[expose] def tagPay (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → TagLay t → t.denote → List Bool
  | _, .one L, v => layEnc enc L v
  | _, .cons L _, .inl a => layEnc enc L a
  | _, .cons _ T, .inr b => tagPay enc T b

end

/-! ## 4. Well-formedness -/

mutual

/-- **Layout validity** for the values it is used at: `natFix k` values fit `k` bits, base payloads
have their declared frame. -/
@[expose] def LayOK (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → Lay t → t.denote → Prop
  | _, .unit, _ => True
  | _, .bool, _ => True
  | _, .nat, _ => True
  | _, .natFix k, n => n < 2 ^ k
  | _, .base b fr, v => fr.OK (enc b v)
  | _, .opt _, none => True
  | _, .opt L, some a => LayOK enc L a
  | _, .sum L _, .inl a => LayOK enc L a
  | _, .sum _ M, .inr b => LayOK enc M b
  | _, .prod L M, v => LayOK enc L v.1 ∧ LayOK enc M v.2
  | _, .list L, l => LayOKList enc L l
  | _, .tag T, v => TagOK enc T v

@[expose] def LayOKList (enc : (b : S.Base) → S.den b → List Bool) {t : Ty S} (L : Lay t) :
    List t.denote → Prop
  | [] => True
  | a :: l => LayOK enc L a ∧ LayOKList enc L l

@[expose] def TagOK (enc : (b : S.Base) → S.den b → List Bool) :
    {t : Ty S} → TagLay t → t.denote → Prop
  | _, .one L, v => LayOK enc L v
  | _, .cons L _, .inl a => LayOK enc L a
  | _, .cons _ T, .inr b => TagOK enc T b

end

/-! ## 5. Basic lemmas -/

@[simp] theorem fixBits_length (k n : Nat) : (fixBits k n).length = k := by
  simp [fixBits]

theorem encList_cons {α : Type} (f : α → List Bool) (a : α) (l : List α) :
    encList f (a :: l) = true :: (f a ++ encList f l) := rfl

theorem layEncList_eq (enc : (b : S.Base) → S.den b → List Bool) {t : Ty S} (L : Lay t) :
    ∀ l : List t.denote, layEncList enc L l = encList (layEnc enc L) l
  | [] => by simp only [layEncList, encList]
  | a :: l => by simp only [layEncList, encList, layEncList_eq enc L l]

end Computational.Proofs.WordRAM.Native.Layout
