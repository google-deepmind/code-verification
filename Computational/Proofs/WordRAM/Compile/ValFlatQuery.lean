/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryCodec  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs

/-!
# Generic loose-image query code for flat-domain / `ValFlat`-codomain tags (`ValFlatQuery`)

Untrusted. Port of the generic §1 of bf4's `KeyIndQuery` onto the current core:

* `QueryTagOKLoose`: `queryPrimOK_loose` counterpart of `ExtAssembleC.QueryTagOK`, giving
  `queryPrimOK_ofTagOKLoose`, `queryCodeOK_ofTagCode_loose`, `extCodeC_ok_loose` /
  `extCodeC_ok35_loose`.
* `valFlatQueryTagCode`: canonical `QueryTagCode` for any tag `g` with `tyFlat (I.dom g)`,
  `NoNatTbl (I.dom g)`, `(I.cod g).NoTbl`, and admissible answers bounded by `B_ans` bits, proved
  `QueryTagOKLoose` (`valFlatQueryTagOKLoose`), `QueryTagSmall N` (`valFlatQueryTagSmall`), and
  linear in the query word length (`valFlatQueryXQ_le`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.WordRAM.Compile.ValFlatQuery

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr Fits packBits wordBits wordsFor)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Env Iface SigCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp wireSpec AnsPred ValFitsW
  exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK DesFOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode GenOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtOKC compileComp compLen compReq
  CompXB)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC QueryOK genC_query)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ codeQuery queryPrimOK_loose
  PrimOKC.mono_time)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl looseWordEnc_length SerKeep DesKeep
  serWrapTagCode serWrapTagCode_length serWrapTagTime SerWrapTagOut SerI.toSerFOK_tag ValFlat
  desWrapCode desWrapCode_length desValFlatTD monotone_desValFlatTD DesValFlatIn desValFlat_toDesFOK
  sp_desWrap_flat)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK CompMapCfmCode
  CompMapCfmOK QueryCode QueryCodeOK QueryW QueryL QueryR QueryTagCode QueryTagSmall
  queryR_ofTagCode asmExtCodeC extCodeC asmExtOKC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serCode serSz serCode_length
  serLen serTime serTime_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length serSz_le
  desSz_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (serFlat)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length wordBits_length
  flatMap_wordBits_length wordSigma_decode_loose wFits_of_valFitsW encode_length)
open _root_.ReductionDsl (wordSigmaCodec wordAnsCodec)
open OracleComp OracleSpec

/-- Packing `ws.flatMap (wordBits W)` reduces each word modulo `2 ^ W` without requiring `WFits`. -/
theorem packBits_flatMap_mod {W : Nat} (hW : 0 < W) (ws : List Nat) :
    packBits W (ws.flatMap (wordBits W)) = ws.map (· % 2 ^ W) := by
  have heq : (ws.map (· % 2 ^ W)).flatMap (wordBits W) = ws.flatMap (wordBits W) := by
    rw [List.flatMap_map]
    congr 1; funext x
    apply List.ext_getElem (by simp [wordBits])
    intro i h1 _
    simp [wordBits, Nat.testBit_mod_two_pow]
  rw [← heq]
  exact Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_flatMap hW _ (fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact Nat.mod_lt x (Nat.two_pow_pos W))

/-! ## 1. Loose-image `QueryTagOKLoose` and generic `valFlatQueryTagCode` -/

/-- Per-tag simulation hypotheses feeding `QueryG.queryPrimOK_loose` (counterpart of
`ExtAssembleC.QueryTagOK` for loose word-image serializers such as `SerI.toSerFOK_tag`). -/
structure QueryTagOKLoose {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : I.Tag) (q : QueryTagCode I g) : Prop where
  hlS : ∀ o, (q.serC o).length = q.lS
  hlG : ∀ o, (q.guardC o).length = q.lG
  hlD : ∀ o, (q.desC o).length = q.lD
  ser_ok : ∃ (KeepS : Fin numRegs → Prop) (OutS : Nat → List Nat → (I.dom g).denote → Prop),
    KeepS regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.serC o) →
      SerFOK (spec := wireSpec I) w M enc p o q.lS hb regX regC regQ KeepS (I.dom g) q.tS OutS) ∧
    (∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
  guard_ok : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (q.guardC o) →
    AGuardOK w M A p o q.lG regQ regC regT q.tG
  des_ok : ∃ (KeepD : Fin numRegs → Prop) (In : List Bool → (I.cod g).denote → Prop),
    KeepD regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.desC o) →
      DesFOK (spec := wireSpec I) w M enc p o q.lD hb regC regT regX KeepD (I.cod g) q.tD In) ∧
    (∀ x y, A g x y → ∃ bs, In bs y ∧
      packBits w (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)) =
        packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ++ packBits w bs ∧
      (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length =
        (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + bs.length)
  len_le : ∀ x y, A g x y → (BitCodec.encode
      (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length ≤ q.L x
  mono_tG : Monotone q.tG
  mono_tD : Monotone q.tD

/-- `QueryTagOKLoose` discharges `PrimOKC` via `QueryG.queryPrimOK_loose`. -/
theorem queryPrimOK_ofTagOKLoose {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hw : 0 < w) {g : I.Tag} {q : QueryTagCode I g}
    (hq : QueryTagOKLoose w M enc A g q) :
    PrimOKC (O := O) w M enc A (codeQuery q.serC q.guardC q.desC q.lS q.lG)
      (q.lS + q.lG + q.lD + 12) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * q.tS x + q.L x + q.tG (q.L x) + q.tD (q.L x) + 12) := by
  obtain ⟨hlS, hlG, hlD, ⟨KeepS, OutS, hKS, hS, hOut⟩, hG, ⟨KeepD, In, hKD, hD, hsplit⟩,
    hL, hmG, hmD⟩ := hq
  exact queryPrimOK_loose (O := O) hw g hlS hlG hlD hKS hKD hS hOut hG hD hsplit hL hmG hmD

/-- On a `NoNatTbl` flat type, `Ser.serLen w t x` equals `(t.wordEnc w x).length`. -/
theorem serLen_eq_wordEnc_length {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) :
    ∀ (t : Ty S), NoNatTbl t → tyFlat t → ∀ x : t.denote,
      serLen w t x = (t.wordEnc w x).length
  | .base _, _, _, x => by
      simp only [serLen, sEnc, ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length hw]
      omega
  | .unit, _, _, _ => rfl
  | .bool, _, _, b => by cases b <;> rfl
  | .nat, hno, _, _ => hno.elim
  | .tbl _, hno, _, _ => hno.elim
  | .list _, _, ht, _ => ht.elim
  | .opt _, _, _, none => rfl
  | .opt t, hno, ht, some a => by
      have ih := serLen_eq_wordEnc_length hw t hno ht a
      simp only [serLen, Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons, ih]
      omega
  | .prod t u, hno, ht, x => by
      simp [serLen, Ty.wordEnc, ReductionDsl.Ty.wordEnc, serLen_eq_wordEnc_length hw t hno.1 ht.1 x.1,
        serLen_eq_wordEnc_length hw u hno.2 ht.2 x.2]
  | .sum t _, hno, ht, .inl a => by
      have ih := serLen_eq_wordEnc_length hw t hno.1 ht.1 a
      simp only [serLen, Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons, ih]
      omega
  | .sum _ u, hno, ht, .inr b => by
      have ih := serLen_eq_wordEnc_length hw u hno.2 ht.2 b
      simp only [serLen, Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons, ih]
      omega

/-- Generic `QueryTagCode I g` for any tag with flat domain (`serCode`) and `ValFlat` codomain
(`desCode`), parameterized by the answer guard `(guardC, lG, tG)` and answer bit-length cap `B_ans`
(defined with zero proof arguments). -/
@[expose] def valFlatQueryTagCode {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (w : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (guardC : Nat → List (RAMInstr numRegs)) (lG : Nat) (tG : Nat → Nat) (B_ans : Nat) :
    QueryTagCode I g where
  serC := serWrapTagCode w (tagEnc g) (fun o' => serCode (I.dom g) o' [])
  guardC := guardC
  desC := desWrapCode w (fun o' => desCode (I.cod g) o' [] false)
  lS := serSz (I.dom g) [] + 11
  lG := lG
  lD := desSz (I.cod g) [] false + 7
  tS x := (1 + serLen w (I.dom g) x) * w + serTime w (I.dom g) x [] + 11
  L x := (1 + ((I.dom g).wordEnc (max w 1) x).length) * max w 1 + B_ans
  tG := tG
  tD := desValFlatTD (I.cod g)

/-- Shared `hOut` obligation for `valFlatQueryTagOKLoose` and `QueryTight.valFlatQueryTagOKTight*`. -/
theorem valFlatQuery_hOut {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : Nat} (hw : 0 < w)
    (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (htagDec : tagDec (tagEnc g) = some g) (htagFit : Fits w (tagEnc g))
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g)) :
    let : BitCodec (Σ g : I.Tag, (I.dom g).denote) := wordSigmaCodec w I.dom tagEnc tagDec
    ∀ n wsFull x, SerWrapTagOut w (tagEnc g) (serFlat w hw (I.dom g) hdomFlat) n wsFull x →
      wsFull.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((wsFull.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
  intro _
  have hmax : max w 1 = w := Nat.max_eq_left hw
  rintro n wsFull x ⟨ws, rfl, hl, -, hn, hvf⟩
  have hwlen : ws.length = ((I.dom g).wordEnc w x).length :=
    looseWordEnc_length hw (I.dom g) hdomNo x ws hl
  let uQ : List Nat := tagEnc g :: (I.dom g).wordEnc w x
  have heQ : BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) = uQ.flatMap (wordBits w) := by
    change wordBits (max w 1) (tagEnc g) ++
      ((I.dom g).wordEnc (max w 1) x).flatMap (wordBits (max w 1)) = _
    rw [hmax, List.flatMap_cons]
  have hpkQ : (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length =
      1 + ((I.dom g).wordEnc w x).length := by
    rw [heQ, packBits_flatMap_mod hw, List.length_map]; simp only [uQ, List.length_cons]; omega
  have helenQ : (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length =
      (1 + ((I.dom g).wordEnc w x).length) * w := by
    rw [heQ, flatMap_wordBits_length]; simp only [uQ, List.length_cons]; ring
  have hwsFullLen : (tagEnc g :: ws).length = 1 + ((I.dom g).wordEnc w x).length := by simp [hwlen]; omega
  have hn_eq : n = (1 + ((I.dom g).wordEnc w x).length) * w := by rw [hn, hwsFullLen]
  refine ⟨by rw [hwsFullLen, hpkQ], by rw [hn_eq, helenQ], ⟨[], ?_⟩⟩
  have htake : (((tagEnc g :: ws).flatMap (wordBits w)).take n) =
      wordBits (max w 1) (tagEnc g) ++ ws.flatMap (wordBits (max w 1)) ++ [] := by
    have hfl : ((tagEnc g :: ws).flatMap (wordBits w)).length = n := by
      rw [flatMap_wordBits_length, hwsFullLen, hn_eq]
    rw [List.take_of_length_le hfl.le, List.append_nil, hmax, List.flatMap_cons]
  rw [htake]
  exact wordSigma_decode_loose w hS_law I.dom tagEnc tagDec g x ws [] htagDec
    (by rw [hmax]; exact htagFit) hdomNo.noTbl (by rw [hmax]; exact wFits_of_valFitsW hw (I.dom g) x hvf)
    (by rwa [hmax])

/-- Shared `hsplit` obligation for `valFlatQueryTagOKLoose` and `QueryTight.valFlatQueryTagOKTight*`. -/
theorem valFlatQuery_hsplit {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : Nat} (hw : 0 < w) (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (x : (I.dom g).denote) (y : (I.cod g).denote)
    (hvfY : ValFitsW w sEnc (I.cod g) y) (hflatY : ValFlat (I.cod g) y) :
    let : BitCodec (Σ g : I.Tag, (I.dom g).denote) := wordSigmaCodec w I.dom tagEnc tagDec
    let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
      wordAnsCodec w I.dom I.cod tagEnc tagDec
    ∃ bs, DesValFlatIn w (I.cod g) bs y ∧
      packBits w (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)) =
        packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ++ packBits w bs ∧
      (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length =
        (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + bs.length := by
  intro _ _
  have hmax : max w 1 = w := Nat.max_eq_left hw
  let bs := @BitCodec.encode _ ((I.cod g).wordCodec w) y
  refine ⟨bs, ⟨rfl, hvfY, hflatY⟩, ?_, List.length_append⟩
  let uQ : List Nat := tagEnc g :: (I.dom g).wordEnc w x
  let uA : List Nat := (I.cod g).wordEnc w y
  have heQ : BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) = uQ.flatMap (wordBits w) := by
    change wordBits (max w 1) (tagEnc g) ++
      ((I.dom g).wordEnc (max w 1) x).flatMap (wordBits (max w 1)) = _
    rw [hmax, List.flatMap_cons]
  have hbs : bs = uA.flatMap (wordBits w) := by
    change ((I.cod g).wordEnc (max w 1) y).flatMap (wordBits (max w 1)) = _; rw [hmax]
  have heQA : BitCodec.encode
      (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r) =
      BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs := rfl
  rw [heQA, heQ, hbs, ← List.flatMap_append, packBits_flatMap_mod hw,
    packBits_flatMap_mod hw, packBits_flatMap_mod hw, List.map_append]

/-- Bit length of a `wordSigmaCodec`-encoded query `⟨g, x⟩`. -/
theorem valFlatQuery_qLen {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : Nat) (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (x : (I.dom g).denote) :
    (@BitCodec.encode _ (wordSigmaCodec w I.dom tagEnc tagDec) ⟨g, x⟩).length =
      (1 + ((I.dom g).wordEnc (max w 1) x).length) * max w 1 := by
  change (wordBits (max w 1) (tagEnc g) ++
    ((I.dom g).wordEnc (max w 1) x).flatMap (wordBits (max w 1))).length = _
  rw [List.length_append, wordBits_length, flatMap_wordBits_length]; ring

/-- **`valFlatQueryTagCode` satisfies `QueryTagOKLoose`** under `wordSigmaCodec` and `wordAnsCodec`
whenever `0 < w`, `S` is lawful, `I.dom g` is `tyFlat` + `NoNatTbl`, `I.cod g` is `NoTbl`, `tagDec`
inverts `tagEnc g` with `Fits w (tagEnc g)`, `guardC` is `AGuardOK`, and admissible answers fit
within `B_ans` bits while satisfying `ValFitsW` and `ValFlat`. -/
theorem valFlatQueryTagOKLoose {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : Nat} {M : RAMMacros} {A : AnsPred I}
    (hw : 0 < w) (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (htagDec : tagDec (tagEnc g) = some g) (htagFit : Fits w (tagEnc g))
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hcodNo : (I.cod g).NoTbl)
    {guardC : Nat → List (RAMInstr numRegs)} {lG : Nat} {tG : Nat → Nat} {B_ans : Nat}
    (hlG : ∀ o, (guardC o).length = lG)
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      @AGuardOK _ _ _ I w M A
        (wordSigmaCodec w I.dom tagEnc tagDec)
        (wordAnsCodec w I.dom I.cod tagEnc tagDec)
        p o lG regQ regC regT tG)
    (hmG : Monotone tG)
    (hA : ∀ x y, A g x y →
      (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ B_ans ∧
        ValFitsW w sEnc (I.cod g) y ∧ ValFlat (I.cod g) y) :
    @QueryTagOKLoose S ι T I
      (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      w M sEnc A g (valFlatQueryTagCode I w tagEnc g guardC lG tG B_ans) := by
  let : BitCodec (Σ g : I.Tag, (I.dom g).denote) := wordSigmaCodec w I.dom tagEnc tagDec
  let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tagEnc tagDec
  let S0 := serFlat w hw (I.dom g) hdomFlat
  exact
    { hlS := fun o => serWrapTagCode_length (fun o' => serCode_length (I.dom g) o' []) o
      hlG := hlG
      hlD := fun o => desWrapCode_length (fun o' => desCode_length (I.cod g) o' [] false) o
      ser_ok := ⟨SerKeep, SerWrapTagOut w (tagEnc g) S0, Or.inl rfl,
        fun p o hb hblk => SerI.toSerFOK_tag (spec := wireSpec I) hw htagFit S0 rfl M p o hb hblk,
        valFlatQuery_hOut hw hS_law tagEnc tagDec g htagDec htagFit hdomFlat hdomNo⟩
      guard_ok := hG
      des_ok := ⟨DesKeep, DesValFlatIn w (I.cod g), Or.inl rfl,
        fun p o hb hblk => desValFlat_toDesFOK (spec := wireSpec I) hw hcodNo M p o hb hblk,
        fun x y hy => let ⟨_, hvfY, hflatY⟩ := hA x y hy
          valFlatQuery_hsplit hw tagEnc tagDec g x y hvfY hflatY⟩
      len_le := fun x y hy => by
        have hlenY := (hA x y hy).1
        have heQA : (BitCodec.encode
            (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length =
            (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length +
              (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length := List.length_append
        have heQ := valFlatQuery_qLen (I := I) w tagEnc tagDec g x
        dsimp only [valFlatQueryTagCode]; omega
      mono_tG := hmG
      mono_tD := monotone_desValFlatTD (I.cod g) }

/-- Closed-form linear upper bound on the extra-time function `XQ` of `valFlatQueryTagCode` in terms
of `((I.dom g).wordEnc w x).length`, `B_ans`, and `tG`. -/
theorem valFlatQueryXQ_le {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) {w : Nat} (hw : 0 < w) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (guardC : Nat → List (RAMInstr numRegs)) (lG : Nat) {tG : Nat → Nat} {cG : Nat}
    (htG : ∀ n, tG n ≤ cG) (B_ans : Nat) (x : (I.dom g).denote) :
    let q := valFlatQueryTagCode I w tagEnc g guardC lG tG B_ans
    2 * q.tS x + q.L x + q.tG (q.L x) + q.tD (q.L x) + 12 ≤
      24 * (1 + ((I.dom g).wordEnc w x).length) * w + 8 * B_ans + cG +
        2 * tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) +
        tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 44 := by
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have hsl := serLen_eq_wordEnc_length hw (I.dom g) hdomNo hdomFlat x
  have hst := serTime_le w (I.dom g) x []
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, hsl] at hst
  let nw := ((I.dom g).wordEnc w x).length
  have hnw_le : nw ≤ (1 + nw) * w := by
    have h1 : 1 + nw ≤ (1 + nw) * w := Nat.le_mul_of_pos_right _ hw
    omega
  have hg := htG ((1 + nw) * w + B_ans)
  dsimp only [valFlatQueryTagCode, desValFlatTD]
  rw [hmax, hsl]
  change 2 * ((1 + nw) * w + serTime w (I.dom g) x [] + 11) + ((1 + nw) * w + B_ans) +
      tG ((1 + nw) * w + B_ans) +
      (tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 7 * ((1 + nw) * w + B_ans) + 10) + 12 ≤
    24 * (1 + nw) * w + 8 * B_ans + cG +
      2 * tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) +
      tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 44
  nlinarith

end Computational.Proofs.WordRAM.Compile.ValFlatQuery
