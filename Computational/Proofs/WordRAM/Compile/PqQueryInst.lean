/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqHqc  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Mathlib.Data.Nat.Pairing

/-!
# PQXDH query-tag codes, interface shape facts, and `hqc` / `QueryCodeOKOn` instances

Untrusted, proof-side only.

* `TagCode τ`: an injective tag code (`dec (enc g) = some g`), with `sum` / `pnat` / `unit`
  combinators; `ptagCode` (`PTag`), `fmTagCode` (`FirstMsgPTag`, multi-parameter tags through
  `Nat.pair`), `authPTagCode`.
* Tag codes for the six PQXDH reduction interfaces: `pqPrimIface`, `pqSigAndDdhIface`,
  `pqAuthPrimIface`, `pqAuthSigAndDdhIface`, `pqPrfMkIface`, `pqPrfHmacIface`.
* `PqShape I`: every domain is `pbTy` with a `pbytes` leaf, every codomain is `pbTy`, and both have
  at most `9` type nodes; proved for the six interfaces.
* `PqShape.hqc` / `PqShape.queryCodeOKOn`: the `hqc` premise and `QueryCodeOKOn (TagSmall w enc)`
  for `concreteTagExtCodeC sc (pqQueryTagCode I w B enc)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqQueryInst

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth)

open _root_.MainSecurity (BitCodec RAMMacros Fits)
open _root_.ReductionDsl (Sig Ty Ops Iface SigCodec AtomicSort pqAtomicSig PTag pqPrimIface
  pqSigAndDdhIface wordSigmaCodec wordAnsCodec)
open _root_.SignalPqxdh.Costed (FirstMsgPTag AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface
  pqPrfMkIface pqPrfHmacIface)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes tyFlat)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode concreteTagExtCodeC QueryCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqQueryTagCode TagSmall pqQueryCodeOKOn_wire)
open Computational.Proofs.WordRAM.Compile.PqHqc (pbTy hasPB pq_hqc)
open Computational.Proofs.WordRAM.Compile.MacroE2E (kappa54)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA)
open OracleSpec

/-! ## 1. Injective tag codes -/

/-- An injective natural-number code on a tag type. -/
structure TagCode (τ : Type) where
  enc : τ → Nat
  dec : Nat → Option τ
  dec_enc : ∀ g, dec (enc g) = some g

namespace TagCode

/-- Even codes for `inl`, odd codes for `inr`. -/
@[expose] def sum {α β : Type} (a : TagCode α) (b : TagCode β) : TagCode (α ⊕ β) where
  enc
    | .inl x => 2 * a.enc x
    | .inr y => 2 * b.enc y + 1
  dec n := if n % 2 = 0 then (a.dec (n / 2)).map Sum.inl else (b.dec (n / 2)).map Sum.inr
  dec_enc
    | .inl x => by
      have h1 : 2 * a.enc x % 2 = 0 := by omega
      have h2 : 2 * a.enc x / 2 = a.enc x := by omega
      simp only [h1, h2, ite_true, a.dec_enc, Option.map_some]
    | .inr y => by
      have h1 : (2 * b.enc y + 1) % 2 = 1 := by omega
      have h2 : (2 * b.enc y + 1) / 2 = b.enc y := by omega
      simp only [h1, h2, b.dec_enc, Option.map_some, one_ne_zero, ite_false]

@[expose] def unit : TagCode Unit := ⟨fun _ => 0, fun _ => some (), fun _ => rfl⟩

/-- Positive-natural decoder. -/
@[expose] def pnatDec (n : Nat) : Option ℕ+ := if h : 0 < n then some ⟨n, h⟩ else none

theorem pnatDec_val (m : ℕ+) : pnatDec m.val = some m := by
  unfold pnatDec
  split
  · rfl
  · exact absurd m.pos ‹_›

@[expose] def pnat : TagCode ℕ+ := ⟨fun m => m.val, pnatDec, pnatDec_val⟩

/-- Pair decoder through `Nat.unpair`. -/
@[expose] def pairDec (n : Nat) : Option (ℕ+ × ℕ+) :=
  match pnatDec (Nat.unpair n).1, pnatDec (Nat.unpair n).2 with
  | some a, some b => some (a, b)
  | _, _ => none

theorem pairDec_pair (a b : ℕ+) : pairDec (Nat.pair a.val b.val) = some (a, b) := by
  simp [pairDec, Nat.unpair_pair, pnatDec_val]

/-- Triple decoder `n ↦ (a, (b, c))` through nested `Nat.unpair`. -/
@[expose] def tripleDec (n : Nat) : Option (ℕ+ × ℕ+ × ℕ+) :=
  match pnatDec (Nat.unpair n).1, pairDec (Nat.unpair n).2 with
  | some a, some bc => some (a, bc)
  | _, _ => none

theorem tripleDec_pair (a b c : ℕ+) :
    tripleDec (Nat.pair a.val (Nat.pair b.val c.val)) = some (a, b, c) := by
  simp [tripleDec, Nat.unpair_pair, pnatDec_val, pairDec_pair]

end TagCode

open TagCode (pnatDec pnatDec_val pairDec pairDec_pair tripleDec tripleDec_pair)

theorem mod_of_lt {k m K : Nat} (hk : k < K) : (k + K * m) % K = k := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

theorem div_of_lt {k m K : Nat} (hk : k < K) : (k + K * m) / K = m := by
  have hK : 0 < K := by omega
  rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hk, Nat.zero_add]

/-! ### `PTag` -/

@[expose] def ptagEnc : PTag → Nat
  | .x25519 => 0 | .x25519Base => 1 | .isCanonical => 2 | .pow8 => 3 | .sigPkGen => 4
  | .kemKeyGen => 5 | .kemEncaps => 6 | .kemDecaps => 7
  | .sigSign m => 8 + 16 * m.val
  | .sigVerify m => 9 + 16 * m.val
  | .hkdfDerive96 w => 10 + 16 * w.val

@[expose] def ptagDec (n : Nat) : Option PTag :=
  match n % 16 with
  | 0 => some .x25519 | 1 => some .x25519Base | 2 => some .isCanonical | 3 => some .pow8
  | 4 => some .sigPkGen | 5 => some .kemKeyGen | 6 => some .kemEncaps | 7 => some .kemDecaps
  | 8 => (pnatDec (n / 16)).map .sigSign
  | 9 => (pnatDec (n / 16)).map .sigVerify
  | 10 => (pnatDec (n / 16)).map .hkdfDerive96
  | _ => none

theorem ptagDec_enc : ∀ g, ptagDec (ptagEnc g) = some g
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .kemKeyGen | .kemEncaps | .kemDecaps => rfl
  | .sigSign m => by
    simp only [ptagEnc, ptagDec, mod_of_lt (show 8 < 16 by decide),
      div_of_lt (show 8 < 16 by decide), pnatDec_val, Option.map_some]
  | .sigVerify m => by
    simp only [ptagEnc, ptagDec, mod_of_lt (show 9 < 16 by decide),
      div_of_lt (show 9 < 16 by decide), pnatDec_val, Option.map_some]
  | .hkdfDerive96 m => by
    simp only [ptagEnc, ptagDec, mod_of_lt (show 10 < 16 by decide),
      div_of_lt (show 10 < 16 by decide), pnatDec_val, Option.map_some]

@[expose] def ptagCode : TagCode PTag := ⟨ptagEnc, ptagDec, ptagDec_enc⟩

/-! ### `FirstMsgPTag` -/

@[expose] def fmTagEnc : FirstMsgPTag → Nat
  | .rootCreateChain => 0 | .chainKdfSeed => 1 | .chainKdfNext => 2
  | .spqrInitSend p c => 3 + 8 * Nat.pair p.val c.val
  | .spqrInitRecv p c => 4 + 8 * Nat.pair p.val c.val
  | .deriveMsgKeys s => 5 + 8 * s.val
  | .aeadEnc a m c => 6 + 8 * Nat.pair a.val (Nat.pair m.val c.val)
  | .aeadDec a c m => 7 + 8 * Nat.pair a.val (Nat.pair c.val m.val)

@[expose] def fmTagDec (n : Nat) : Option FirstMsgPTag :=
  match n % 8 with
  | 0 => some .rootCreateChain | 1 => some .chainKdfSeed | 2 => some .chainKdfNext
  | 3 => (pairDec (n / 8)).map fun pc => .spqrInitSend pc.1 pc.2
  | 4 => (pairDec (n / 8)).map fun pc => .spqrInitRecv pc.1 pc.2
  | 5 => (pnatDec (n / 8)).map .deriveMsgKeys
  | 6 => (tripleDec (n / 8)).map fun t => .aeadEnc t.1 t.2.1 t.2.2
  | 7 => (tripleDec (n / 8)).map fun t => .aeadDec t.1 t.2.1 t.2.2
  | _ => none

theorem fmTagDec_enc : ∀ g, fmTagDec (fmTagEnc g) = some g
  | .rootCreateChain | .chainKdfSeed | .chainKdfNext => rfl
  | .spqrInitSend p c => by
    simp only [fmTagEnc, fmTagDec, mod_of_lt (show 3 < 8 by decide),
      div_of_lt (show 3 < 8 by decide), pairDec_pair, Option.map_some]
  | .spqrInitRecv p c => by
    simp only [fmTagEnc, fmTagDec, mod_of_lt (show 4 < 8 by decide),
      div_of_lt (show 4 < 8 by decide), pairDec_pair, Option.map_some]
  | .deriveMsgKeys s => by
    simp only [fmTagEnc, fmTagDec, mod_of_lt (show 5 < 8 by decide),
      div_of_lt (show 5 < 8 by decide), pnatDec_val, Option.map_some]
  | .aeadEnc a m c => by
    simp only [fmTagEnc, fmTagDec, mod_of_lt (show 6 < 8 by decide),
      div_of_lt (show 6 < 8 by decide), tripleDec_pair, Option.map_some]
  | .aeadDec a c m => by
    simp only [fmTagEnc, fmTagDec, mod_of_lt (show 7 < 8 by decide),
      div_of_lt (show 7 < 8 by decide), tripleDec_pair, Option.map_some]

@[expose] def fmTagCode : TagCode FirstMsgPTag := ⟨fmTagEnc, fmTagDec, fmTagDec_enc⟩

@[expose] def authPTagCode : TagCode AuthPTag := TagCode.sum ptagCode fmTagCode

/-! ### The six interfaces -/

@[expose] def pqPrimTC : TagCode pqPrimIface.Tag := ptagCode
@[expose] def pqSigAndDdhTC : TagCode pqSigAndDdhIface.Tag :=
  TagCode.sum ptagCode (TagCode.sum TagCode.pnat TagCode.unit)
@[expose] def pqAuthPrimTC : TagCode pqAuthPrimIface.Tag := authPTagCode
@[expose] def pqAuthSigAndDdhTC : TagCode pqAuthSigAndDdhIface.Tag :=
  TagCode.sum authPTagCode (TagCode.sum TagCode.pnat TagCode.unit)
@[expose] def pqPrfMkTC : TagCode pqPrfMkIface.Tag := TagCode.sum authPTagCode TagCode.pnat
@[expose] def pqPrfHmacTC : TagCode pqPrfHmacIface.Tag := TagCode.sum authPTagCode TagCode.pnat

/-! ## 2. Interface shape -/

theorem tyFlat_of_pbTy : ∀ (t : Ty pqAtomicSig), pbTy t = true → tyFlat t
  | .base _, _ | .unit, _ | .bool, _ => trivial
  | .opt t, h => tyFlat_of_pbTy t h
  | .prod t u, h => by
    simp only [pbTy, Bool.and_eq_true] at h
    exact ⟨tyFlat_of_pbTy t h.1, tyFlat_of_pbTy u h.2⟩
  | .nat, h | .sum _ _, h | .list _, h | .tbl _, h => by simp [pbTy] at h

theorem noNatTbl_of_pbTy : ∀ (t : Ty pqAtomicSig), pbTy t = true → NoNatTbl t
  | .base _, _ | .unit, _ | .bool, _ => trivial
  | .opt t, h => noNatTbl_of_pbTy t h
  | .prod t u, h => by
    simp only [pbTy, Bool.and_eq_true] at h
    exact ⟨noNatTbl_of_pbTy t h.1, noNatTbl_of_pbTy u h.2⟩
  | .nat, h | .sum _ _, h | .list _, h | .tbl _, h => by simp [pbTy] at h

/-- Shape facts for the PQ query code on an interface. -/
structure PqShape {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) : Prop where
  dom : ∀ g, pbTy (I.dom g) = true
  cod : ∀ g, pbTy (I.cod g) = true
  has : ∀ g, hasPB (I.dom g) = true
  nd : ∀ g, tyNodes (I.dom g) ≤ 9
  nc : ∀ g, tyNodes (I.cod g) ≤ 9

/-- Per-tag shape facts in one Boolean (`rfl`-checkable even with symbolic `ℕ+` parameters). -/
@[expose] def shapeB (d c : Ty pqAtomicSig) : Bool :=
  pbTy d && pbTy c && hasPB d && Nat.ble (tyNodes d) 9 && Nat.ble (tyNodes c) 9

theorem PqShape.of_shapeB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (h : ∀ g, shapeB (I.dom g) (I.cod g) = true) : PqShape I := by
  have h' : ∀ g, pbTy (I.dom g) = true ∧ pbTy (I.cod g) = true ∧ hasPB (I.dom g) = true ∧
      tyNodes (I.dom g) ≤ 9 ∧ tyNodes (I.cod g) ≤ 9 := by
    intro g
    have := h g
    simp only [shapeB, Bool.and_eq_true, Nat.ble_eq] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  exact ⟨fun g => (h' g).1, fun g => (h' g).2.1, fun g => (h' g).2.2.1, fun g => (h' g).2.2.2.1,
    fun g => (h' g).2.2.2.2⟩

theorem ptag_shapeB : ∀ t : PTag,
    shapeB (t.dom (ℓ := 0) (Pt := Empty)) (t.cod (ℓ := 0) (Pt := Empty)) = true
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .kemKeyGen | .kemEncaps | .kemDecaps => rfl
  | .sigSign _ | .sigVerify _ | .hkdfDerive96 _ => rfl

theorem fm_shapeB : ∀ t : FirstMsgPTag, shapeB t.dom t.cod = true
  | .rootCreateChain | .chainKdfSeed | .chainKdfNext => rfl
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .deriveMsgKeys _ | .aeadEnc _ _ _ | .aeadDec _ _ _ => rfl

theorem authP_shapeB : ∀ t : AuthPTag, shapeB t.dom t.cod = true
  | .inl t => ptag_shapeB t
  | .inr t => fm_shapeB t

theorem pqPrimIface_shape : PqShape pqPrimIface := PqShape.of_shapeB ptag_shapeB

theorem pqSigAndDdhIface_shape : PqShape pqSigAndDdhIface :=
  PqShape.of_shapeB fun
    | .inl t => ptag_shapeB t
    | .inr (.inl _) => rfl
    | .inr (.inr ()) => rfl

theorem pqAuthPrimIface_shape : PqShape pqAuthPrimIface := PqShape.of_shapeB authP_shapeB

theorem pqAuthSigAndDdhIface_shape : PqShape pqAuthSigAndDdhIface :=
  PqShape.of_shapeB fun
    | .inl t => authP_shapeB t
    | .inr (.inl _) => rfl
    | .inr (.inr ()) => rfl

theorem pqPrfMkIface_shape : PqShape pqPrfMkIface :=
  PqShape.of_shapeB fun
    | .inl t => authP_shapeB t
    | .inr _ => rfl

theorem pqPrfHmacIface_shape : PqShape pqPrfHmacIface :=
  PqShape.of_shapeB fun
    | .inl t => authP_shapeB t
    | .inr _ => rfl

/-! ## 3. `hqc` and `QueryCodeOKOn` from the shape -/

section FromShape

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

/-- **`hqc`** for `concreteTagExtCodeC sc (pqQueryTagCode I w B tc.enc)` on a `PqShape` interface,
for every `0 < w ≤ 192`, `B`, `c`, `q`, and sampler code `sc`. -/
theorem PqShape.hqc (hI : PqShape I) (O : Ops pqAtomicSig) {w : Nat} (hw0 : 0 < w)
    (hw : w ≤ 192) (B : Nat) (tc : TagCode I.Tag) (sc : SampCode I) (c q : Nat) :
    ∀ g x, (I.dom g).Fits (runWidth c q (2 * B + 1)) x →
      (concreteTagExtCodeC (O := O) sc (pqQueryTagCode I w B tc.enc)).queryX g x ≤
        (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B + 1))).q g :=
  pq_hqc O I hw0 hw B tc.enc sc c q hI.dom hI.has (fun g => tyFlat_of_pbTy _ (hI.dom g))
    (fun g => noNatTbl_of_pbTy _ (hI.dom g)) hI.nd hI.nc

/-- **`QueryCodeOKOn (TagSmall w tc.enc)`** for the PQ query code on a `PqShape` interface, under
the (unclamped) word codecs `wordSigmaCodec w I.dom tc.enc tc.dec` / `wordAnsCodec …`. -/
theorem PqShape.queryCodeOKOn (hI : PqShape I) {O : Ops pqAtomicSig} {w B Bm : Nat}
    {M : RAMMacros} (hw : 0 < w)
    (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful pqAtomicSig)
    (tc : TagCode I.Tag) (hB : Fits w B) :
    @QueryCodeOKOn pqAtomicSig O ι T I
      (wordSigmaCodec w I.dom tc.enc tc.dec)
      (wordAnsCodec w I.dom I.cod tc.enc tc.dec)
      w M sEnc (fsWordA w B I) Bm (TagSmall w tc.enc)
      (QueryCode.ofTagCode (pqQueryTagCode I w B tc.enc)) :=
  pqQueryCodeOKOn_wire hw hS_law tc.enc tc.dec tc.dec_enc
    (fun g => tyFlat_of_pbTy _ (hI.dom g)) (fun g => noNatTbl_of_pbTy _ (hI.dom g))
    (fun g => tyFlat_of_pbTy _ (hI.cod g)) (fun g => noNatTbl_of_pbTy _ (hI.cod g)) hB

end FromShape

end Computational.Proofs.WordRAM.Compile.PqQueryInst
