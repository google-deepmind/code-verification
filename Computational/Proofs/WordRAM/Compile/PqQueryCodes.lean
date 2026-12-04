/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ValFlatQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LenGuard  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import

/-!
# Generic word-capped query code with a global answer-length guard

Untrusted, proof-side only (HEAD port of `bf4`'s `PqQueryCodes` §1/§3, generic over any `Iface`).

* `capTag w tagEnc g := min (tagEnc g) (wordCap w)`: the emitted tag word (always fits a word).
* `pqLenGuardBlk B`: the 5-instruction `LenGuard.lenGuardBlk` answer guard at bit cap `B`.
* `pqQueryTagCode I w B tagEnc g := valFlatQueryTagCode I w (capTag w tagEnc) g …`.
* `pqLenGuardOK`: the guard is `AGuardOK` for `fsWordA w B I` under the word codecs.
* `fsWordA_valFits`: admissible answers on flat `NoNatTbl` codomains are `ValFitsW` and `ValFlat`.
* `pqQueryTagOKLoose` (clamped codecs) / `pqQueryTagOKLoose_wire` (unclamped codecs): per-tag
  `QueryTagOKLoose` on word-sized tags; `pqQueryCodeOKOn[_wire]`: `QueryCodeOKOn U`.
* `pqQueryXQ_le`: the per-node extra time of a query.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqQueryCodes

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Ops Iface SigCodec wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp AnsPred ValFitsW wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl ValFlat valFlat_of_tyFlat)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.DslWordCodecProofs (encode_length le_wordsFor_mul packBits_length)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryTagCode QueryTagSmall QueryCode)
open Computational.Proofs.WordRAM.Compile.ValFlatQuery (QueryTagOKLoose valFlatQueryTagCode
  valFlatQueryXQ_le valFlatQueryTagOKLoose)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn
  queryCodeOKOn_ofTagCode_loose)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk lenGuardOK)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open OracleSpec

/-! ## 0. Word helpers -/

theorem wordCap_lt_two_pow (w : Nat) : wordCap w < 2 ^ w := by
  unfold wordCap
  have := Nat.two_pow_pos w
  omega

/-- **A word encoding shorter than `2 ^ w` bits fits** on any `NoNatTbl` value satisfying
`ValFlat`. -/
theorem valFitsW_of_wordEnc_lt {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) :
    ∀ (t : Ty S), NoNatTbl t → ∀ (y : t.denote), ValFlat t y →
      (t.wordEnc w y).length * w < 2 ^ w → ValFitsW w sEnc t y
  | .base b, _, y, _, hy => by
      have hlen : ((Ty.base b : Ty S).wordEnc w y).length =
          wordsFor w ((SigCodec.codec b).encode y).length + 1 := by
        simp only [ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length hw]
      have hmul := le_wordsFor_mul hw ((SigCodec.codec b).encode y).length
      rw [hlen, Nat.add_mul, Nat.one_mul] at hy
      show ((SigCodec.codec b).encode y).length < 2 ^ w
      omega
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, _ => trivial
  | .nat, h, _, _, _ => h.elim
  | .tbl _, h, _, _, _ => h.elim
  | .list _, _, _, hvf, _ => hvf.elim
  | .opt _, _, none, _, _ => trivial
  | .opt t, h, some a, hvf, hy =>
      valFitsW_of_wordEnc_lt hw t h a hvf (by
        simp only [ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul] at hy
        omega)
  | .prod t u, h, y, hvf, hy => by
      simp only [ReductionDsl.Ty.wordEnc, List.length_append, Nat.add_mul] at hy
      exact ⟨valFitsW_of_wordEnc_lt hw t h.1 y.1 hvf.1 (by omega),
        valFitsW_of_wordEnc_lt hw u h.2 y.2 hvf.2 (by omega)⟩
  | .sum t _, h, .inl a, hvf, hy =>
      valFitsW_of_wordEnc_lt hw t h.1 a hvf (by
        simp only [ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul] at hy
        omega)
  | .sum _ u, h, .inr b, hvf, hy =>
      valFitsW_of_wordEnc_lt hw u h.2 b hvf (by
        simp only [ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul] at hy
        omega)

/-! ## 1. Generic word-capped query code -/

section Generic

variable {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}

/-- Emitted tag word: `tagEnc g` clamped to `wordCap w`. -/
@[expose] def capTag (w : Nat) {τ : Type} (tagEnc : τ → Nat) (g : τ) : Nat := min (tagEnc g) (wordCap w)

theorem capTag_le (w : Nat) {τ : Type} (tagEnc : τ → Nat) (g : τ) :
    capTag w tagEnc g ≤ wordCap w := Nat.min_le_right _ _

theorem capTag_of_le {w : Nat} {τ : Type} {tagEnc : τ → Nat} {g : τ} (h : tagEnc g ≤ wordCap w) :
    capTag w tagEnc g = tagEnc g := Nat.min_eq_left h

/-- Guard scratch register `d` (`r2`). -/
@[expose] def pqGuardD : Fin numRegs := ⟨2, by decide⟩

/-- Guard scratch register `k` (`r9`). -/
@[expose] def pqGuardK : Fin numRegs := ⟨9, by decide⟩

/-- Answer guard: `LenGuard.lenGuardBlk` at answer-bit cap `B` (5 instructions, 4 steps). -/
@[expose] def pqLenGuardBlk (B o : Nat) : List (RAMInstr numRegs) :=
  lenGuardBlk o B regQ regT pqGuardD pqGuardK

theorem pqLenGuardBlk_length (B o : Nat) : (pqLenGuardBlk B o).length = 5 := rfl

theorem sp_pqLenGuardBlk {N B o : Nat} (hB : B ≤ N) (ho : o + 5 ≤ N) :
    (pqLenGuardBlk B o).length = 5 ∧ SmallP N (pqLenGuardBlk B o) := by
  refine ⟨rfl, ?_⟩
  simp only [pqLenGuardBlk, lenGuardBlk, SmallP,
    Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallF, true_and, and_true]
  omega

/-- Per-tag `QueryTagCode`: flat serializer with the clamped tag word, `pqLenGuardBlk B` guard,
flat deserializer, answer cap `B` bits. -/
@[expose] def pqQueryTagCode (I : Iface S T) (w B : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag) :
    QueryTagCode I g :=
  valFlatQueryTagCode I w (capTag w tagEnc) g (pqLenGuardBlk B) 5 (fun _ => 4) B

/-- **Per-step cost of a query node** (`(pqQueryTagCode …).XQ`-shaped bound): linear in the query
word length and the answer cap `B`. -/
theorem pqQueryXQ_le (I : Iface S T) {w : Nat} (hw : 0 < w) (B : Nat) (tagEnc : I.Tag → Nat)
    (g : I.Tag) (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (x : (I.dom g).denote) :
    let q := pqQueryTagCode I w B tagEnc g
    2 * q.tS x + q.L x + q.tG (q.L x) + q.tD (q.L x) + 12 ≤
      24 * (1 + ((I.dom g).wordEnc w x).length) * w + 8 * B + 4 +
        2 * tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) +
        tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 44 :=
  valFlatQueryXQ_le I hw (capTag w tagEnc) g hdomFlat hdomNo (pqLenGuardBlk B) 5 (cG := 4)
    (fun _ => le_rfl) B x

/-- The assembled `XQ` of `QueryCode.ofTagCode (pqQueryTagCode I w B tagEnc)`. -/
theorem pqQueryCode_XQ_le (I : Iface S T) {w : Nat} (hw : 0 < w) (B : Nat) (tagEnc : I.Tag → Nat)
    (g : I.Tag) (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (x : (I.dom g).denote) :
    (QueryCode.ofTagCode (pqQueryTagCode I w B tagEnc)).XQ g x ≤
      24 * (1 + ((I.dom g).wordEnc w x).length) * w + 8 * B + 4 +
        2 * tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) +
        tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 44 :=
  pqQueryXQ_le I hw B tagEnc g hdomFlat hdomNo x

end Generic

/-! ## 2. Per-tag `QueryTagOKLoose` on word-sized tags, answer predicate `fsWordA` -/

section TagOK

variable {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}

/-- `pqLenGuardBlk` is `AGuardOK` for `fsWordA w B I` under any query / answer codecs whose answer
bits follow the query bits with the `wordCodec w` answer encoding (`hsplit`). -/
theorem pqLenGuardOK_gen {I : Iface S T} {w B : Nat} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hsplit : ∀ g x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length +
        (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length)
    (hB : Fits w B) {p : RAMProgram numRegs} {o : Nat} (hblk : BlockAt p o (pqLenGuardBlk B o)) :
    AGuardOK w M (fsWordA w B I) p o 5 regQ regC regT (fun _ => 4) :=
  lenGuardOK (fun g _ y => (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length)
    (fun _ _ _ => Iff.rfl) hsplit hB hblk (by decide) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

/-- `pqLenGuardBlk` is `AGuardOK` for `fsWordA w B I` under `wordSigmaCodec` / `wordAnsCodec`. -/
theorem pqLenGuardOK {I : Iface S T} {w B : Nat} {M : RAMMacros}
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (hB : Fits w B)
    {p : RAMProgram numRegs} {o : Nat} (hblk : BlockAt p o (pqLenGuardBlk B o)) :
    @AGuardOK _ _ _ I w M (fsWordA w B I)
      (wordSigmaCodec w I.dom tagEnc tagDec) (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      p o 5 regQ regC regT (fun _ => 4) :=
  @pqLenGuardOK_gen S _ ι T I w B M
    (wordSigmaCodec w I.dom tagEnc tagDec) (wordAnsCodec w I.dom I.cod tagEnc tagDec)
    (fun _ _ _ => List.length_append) hB p o hblk

/-- Every `fsWordA w B I` answer on a flat `NoNatTbl` codomain is `ValFitsW` and `ValFlat`. -/
theorem fsWordA_valFits {I : Iface S T} {w B : Nat} (hw : 0 < w) (hB : Fits w B) (g : I.Tag)
    (hcodFlat : tyFlat (I.cod g)) (hcodNo : NoNatTbl (I.cod g))
    (x : (I.dom g).denote) (y : (I.cod g).denote) (hy : fsWordA w B I g x y) :
    ValFitsW w sEnc (I.cod g) y ∧ ValFlat (I.cod g) y := by
  have hflat := valFlat_of_tyFlat (I.cod g) hcodFlat y
  refine ⟨valFitsW_of_wordEnc_lt hw (I.cod g) hcodNo y hflat ?_, hflat⟩
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have he := encode_length w (I.cod g) y
  rw [hmax] at he
  unfold fsWordA at hy
  unfold Fits at hB
  omega

theorem pqQueryTagCode_eq_unclamped {I : Iface S T} {w B : Nat} (tagEnc : I.Tag → Nat) (g : I.Tag)
    (hsmall : tagEnc g ≤ wordCap w) :
    pqQueryTagCode I w B tagEnc g =
      valFlatQueryTagCode I w tagEnc g (pqLenGuardBlk B) 5 (fun _ => 4) B := by
  simp only [pqQueryTagCode, valFlatQueryTagCode, capTag_of_le hsmall]

/-- **Per-tag OK (unclamped codecs)**: on every word-sized tag, `pqQueryTagCode I w B tagEnc g`
satisfies `QueryTagOKLoose` under `wordSigmaCodec w I.dom tagEnc tagDec` / `wordAnsCodec …`. -/
theorem pqQueryTagOKLoose_wire {I : Iface S T} {w B : Nat} {M : RAMMacros}
    (hw : 0 < w) (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (hdec : tagDec (tagEnc g) = some g) (hsmall : tagEnc g ≤ wordCap w)
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hcodFlat : tyFlat (I.cod g)) (hcodNo : NoNatTbl (I.cod g)) (hB : Fits w B) :
    @QueryTagOKLoose S ι T I
      (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      w M sEnc (fsWordA w B I) g (pqQueryTagCode I w B tagEnc g) := by
  rw [pqQueryTagCode_eq_unclamped tagEnc g hsmall]
  exact valFlatQueryTagOKLoose (A := fsWordA w B I) hw hS_law tagEnc tagDec g
    hdec (lt_of_le_of_lt hsmall (wordCap_lt_two_pow w))
    hdomFlat hdomNo hcodNo.noTbl (pqLenGuardBlk_length B)
    (fun _ _ hblk => pqLenGuardOK tagEnc tagDec hB hblk)
    (fun _ _ _ => le_rfl)
    (fun x y hy => ⟨hy, fsWordA_valFits hw hB g hcodFlat hcodNo x y hy⟩)

/-- Word-sized tags. -/
@[expose] def TagSmall (w : Nat) {τ : Type} (tagEnc : τ → Nat) (g : τ) : Prop := tagEnc g ≤ wordCap w

/-- **`QueryCodeOKOn (TagSmall w tagEnc)` (unclamped codecs)** for `pqQueryTagCode`. -/
theorem pqQueryCodeOKOn_wire {O : Ops S} {I : Iface S T} {w B Bm : Nat} {M : RAMMacros}
    (hw : 0 < w) (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag)
    (hdec : ∀ g, tagDec (tagEnc g) = some g)
    (hdomFlat : ∀ g, tyFlat (I.dom g)) (hdomNo : ∀ g, NoNatTbl (I.dom g))
    (hcodFlat : ∀ g, tyFlat (I.cod g)) (hcodNo : ∀ g, NoNatTbl (I.cod g)) (hB : Fits w B) :
    @QueryCodeOKOn S O ι T I
      (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      w M sEnc (fsWordA w B I) Bm (TagSmall w tagEnc)
      (QueryCode.ofTagCode (pqQueryTagCode I w B tagEnc)) :=
  @queryCodeOKOn_ofTagCode_loose S O ι T I
    (wordSigmaCodec w I.dom tagEnc tagDec) (wordAnsCodec w I.dom I.cod tagEnc tagDec)
    w M sEnc (fsWordA w B I) Bm hw (TagSmall w tagEnc) _
    (fun g hg => pqQueryTagOKLoose_wire hw hS_law tagEnc tagDec g (hdec g) hg
      (hdomFlat g) (hdomNo g) (hcodFlat g) (hcodNo g) hB)

end TagOK

end Computational.Proofs.WordRAM.Compile.PqQueryCodes
