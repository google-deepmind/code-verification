/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ValFlatQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs

/-!
# Tight loose-image query primitives (`QueryTight`)

Untrusted, proof-side only. Replaces the bit-linear query glue of `ValFlatQuery` with a tight
headroom/word-count bound (`SerFHOK`, `desValFlatTDW`, `AGuardTagOK`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Computational.Proofs.WordRAM.Compile.QueryTight

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits packBits wordsFor)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface SigCodec wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr wireSpec AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK AnsBits)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPost DesFOK)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ regD qSeg3 qSeg3_length codeQuery
  TailPre TailPost qEnc aEnc queryTail_qSeg3 queryPrimOK_gen)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl SerKeep DesKeep serWrapTagCode
  serWrapTagCode_length SerWrapTagOut ValFlat desWrapCode desWrapCode_length DesValFlatIn
  SerI.toSerFHOK_tag_gen desValFlat_toDesFOK_gen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serCode serSz serCode_length
  serLen serTime serTime_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length serSz_le desSz_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI serFlat)
open Computational.Proofs.WordRAM.Compile.ValFlatQuery (serLen_eq_wordEnc_length
  valFlatQuery_hOut valFlatQuery_hsplit valFlatQuery_qLen)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)

/-! ## 0. Per-tag answer guard (`AGuardTagOK`) -/

open Classical in
/-- **Per-tag answer-guard contract** (multi-tag refinement of `SpecG.AGuardOK` at tag `g`). -/
@[expose] def AGuardTagOK {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (w : Nat) (M : RAMMacros) (A : AnsPred I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (g : I.Tag) (p : RAMProgram numRegs) (o len : Nat) (qlen out outLen : Fin numRegs)
    (tG : Nat → Nat) : Prop :=
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
  ∃ gG : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len
      (fun c => AnsBits w out outLen c
          (BitCodec.encode
            (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)) ∧
        c.data.regs qlen = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
      (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs out = c.data.regs out ∧ c'.data.regs outLen = c.data.regs outLen ∧
        c'.data.regs qlen = c.data.regs qlen)
      (tG (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length)
      (fun c => pure (if A g x y then some (gG c) else none))

theorem AGuardOK.atTag {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {p : RAMProgram numRegs} {o len : Nat} {qlen out outLen : Fin numRegs} {tG : Nat → Nat}
    (h : AGuardOK w M A p o len qlen out outLen tG) (g : I.Tag) :
    AGuardTagOK w M A g p o len qlen out outLen tG :=
  h g

/-! ## 1. Tight multi-tag loose-image query primitives -/

/-- Serializer entry with explicit address headroom `hS` decoupled from step execution time. -/
@[expose] def SerFHPre {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb : Nat)
    (src cur : Fin numRegs) (hS : Nat) (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.regs src) ∧
  c.data.regs regHp ≤ c.data.regs cur ∧ Fits w (c.data.regs cur + hS)

/-- Serializer block contract with address headroom `hS v` and execution time `tS v`. -/
@[expose] def SerFHOK {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (src cur lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (hS tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (SerFHPre w enc hb src cur (hS v) t v)
      (SerFPost cur lenR Keep (hS v) Out v) (tS v) (fun c => pure (some (g c)))

/-- Word/bit headroom `(1 + S0.words v) * w` required at `regC` by `serWrapTagCode`. -/
@[expose] def serWrapTagHeadroom {S : Sig} [SigCodec S] (w : Nat) {t : Ty S} (S0 : SerI w t)
    (v : t.denote) : Nat :=
  (1 + S0.words v) * w

/-- Tight step-time bound `S0.time v + 11` of `serWrapTagCode`. -/
@[expose] def serWrapTagStepTime {S : Sig} [SigCodec S] {w : Nat} {t : Ty S} (S0 : SerI w t)
    (v : t.denote) : Nat :=
  S0.time v + 11

/-- **Tight tagged `SerI` → `SerFHOK` wrapper** (`stk = 0`). -/
theorem SerI.toSerFHOK_tag {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w tag : Nat} (hw : 0 < w) (htag : Fits w tag) {t : Ty S}
    (S0 : SerI w t) (hstk : S0.stk = 0) (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (serWrapTagCode w tag S0.code o)) :
    SerFHOK (spec := spec) w M sEnc p o (S0.len + 11) hb regX regC regQ SerKeep t
      (serWrapTagHeadroom w S0) (serWrapTagStepTime S0) (SerWrapTagOut w tag S0) :=
  SerI.toSerFHOK_tag_gen hw htag S0 hstk M p o hb hblk (serWrapTagHeadroom w S0)
    (serWrapTagStepTime S0) (fun _ => le_rfl) (fun _ => le_rfl)

/-- Tight monotone time budget for `desWrapCode w (fun o' => desCode t o' [] false)` scaling with
input word count `n / w` rather than bit count `n`. -/
@[expose] def desValFlatTDW {S : Sig} (w : Nat) (t : Ty S) (n : Nat) : Nat :=
  tyNodes t * (2 * tyNodes t + 28) + 7 * (n / w) + 10

theorem monotone_desValFlatTDW {S : Sig} (w : Nat) (t : Ty S) :
    Monotone (desValFlatTDW w t) := fun _ _ hab => by
  have := Nat.div_le_div_right (c := w) hab; simp only [desValFlatTDW]; omega

/-- **`desValFlat` → `Codec.DesFOK`** with tight word-count time `desValFlatTDW w t`. -/
theorem desValFlat_toDesFOK_tight {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {t : Ty S} (hno : t.NoTbl)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (desWrapCode w (fun o' => desCode t o' [] false) o)) :
    DesFOK (spec := spec) w M sEnc p o (desSz t [] false + 7) hb regC regT regX DesKeep t
      (desValFlatTDW w t) (DesValFlatIn w t) :=
  desValFlat_toDesFOK_gen hw hno M p o hb hblk (desValFlatTDW w t) (fun _ => le_rfl)

/-- `wordsFor w n ≤ n / w + 1` for every `0 < w` and `n : Nat`. -/
theorem wordsFor_le_div_add_one {w : Nat} (hw : 0 < w) (n : Nat) :
    wordsFor w n ≤ n / w + 1 := by
  unfold wordsFor; rw [ite_eq_right (by omega)]
  have hdm : w * (n / w) + n % w = n := Nat.div_add_mod n w
  have hmod : n % w < w := Nat.mod_lt n hw
  have hmul : (n / w + 2) * w = w * (n / w) + w + w := by ring
  have hlt : n + w - 1 < (n / w + 2) * w := by omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).2 hlt)

theorem packBits_length_le_div_add_one {w : Nat} (hw : 0 < w) (bs : List Bool) :
    (packBits w bs).length ≤ bs.length / w + 1 := by
  rw [packBits_length hw]; exact wordsFor_le_div_add_one hw bs.length

section TailAndPrim

variable {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Per-tag `AGuardTagOK` counterpart of `QueryG.queryTail`. -/
theorem queryTail_tag {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : Nat} {tG tD : Nat → Nat}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (hA : A g x a)
    (hG : AGuardTagOK w M A g p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOK (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs a)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : packBits w eP = packBits w eQ ++ packBits w bs)
    (hlen : eP.length = eQ.length + bs.length) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  obtain ⟨gG, hGB⟩ := hG x a (spec := wireSpec I); rw [← heP, ← heQ] at hGB
  exact queryTail_qSeg3 hw g x a hA hGB hS3 hKfp hD hS4 hIn hsplit hlen

open Classical in
/-- **Tight multi-tag loose-image `queryPrimOK`:** uses `SerFHOK`, `AGuardTagOK`, and word-count
packing bounds to execute `codeQuery` within `tS x + L x + 2 * (L x / w) + tG (L x) + tD (L x) + 14`. -/
theorem queryPrimOK_loose_tightV {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {hS tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hSer : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFHOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) hS tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardTagOK w M A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOK (spec := wireSpec I) w M enc p o lD hb regC regT regX KeepD (I.cod g) tD In)
    (hsplit : ∀ x y, A g x y → ValFitsW w enc (I.cod g) y → ∃ bs, In bs y ∧
      packBits w (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)) =
        packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ++ packBits w bs ∧
      (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length =
        (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + bs.length)
    (hhL : ∀ x, hS x ≤ L x)
    (hqL : ∀ x, (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ≤ L x)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQuery serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => tS x + L x + 2 * (L x / w) + tG (L x) + tD (L x) + 14) := by
  have hpkQ : ∀ x, (packBits w (qEnc I g x)).length ≤ L x / w + 1 := fun x => by
    have h1 := packBits_length_le_div_add_one hw (qEnc I g x)
    have h2 : (qEnc I g x).length / w ≤ L x / w := Nat.div_le_div_right (c := w) (hqL x); omega
  have hpkA : ∀ x a, A g x a → (packBits w (aEnc I g x a)).length ≤ L x / w + 1 := fun x a ha => by
    have h1 := packBits_length_le_div_add_one hw (aEnc I g x a)
    have h2 : (aEnc I g x a).length / w ≤ L x / w := Nat.div_le_div_right (c := w) (hL x a ha); omega
  refine queryPrimOK_gen (O := O) hw g hlS hlG hlD qSeg3_length
    (hS := hS) (tS := tS) (L := L) (tD_cap := fun x => tD (L x))
    (Qtime := fun x => 2 * (L x / w) + (tG (L x) + tD (L x) + 10))
    (Y := fun x => tS x + L x + 2 * (L x / w) + tG (L x) + tD (L x) + 14)
    hKS2 hSer hOut (fun p o hblk x y => hG p o hblk x y)
    (fun p o hb dst x a hBG hB3 hBD hB4 ha hV => by
      obtain ⟨bs, hIn, hsp, hln⟩ := hsplit x a ha (hV a ha)
      obtain ⟨gK, hK⟩ := queryTail_tag hw g x a ha (hG p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp hln
      have hLa := hL x a ha; have := hmG hLa; have hDle := hmD (show bs.length ≤ L x by omega)
      exact ⟨gK, tD bs.length, hDle, hK.mono (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩)
    hL (fun x => by have := hhL x; omega) (fun x _ => by have := hpkQ x; omega)
    (fun x a _ ha => by have := hpkQ x; have := hpkA x a ha; omega)
    (fun x _ => by have := hpkQ x; omega) (fun _ => by omega)

open Classical in
/-- **Tight multi-tag loose-image `queryPrimOK`** (unconditional-`ValFitsW` `hsplit` form). -/
theorem queryPrimOK_loose_tight {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {hS tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hSer : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFHOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) hS tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardTagOK w M A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOK (spec := wireSpec I) w M enc p o lD hb regC regT regX KeepD (I.cod g) tD In)
    (hsplit : ∀ x y, A g x y → ∃ bs, In bs y ∧
      packBits w (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)) =
        packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ++ packBits w bs ∧
      (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length =
        (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + bs.length)
    (hhL : ∀ x, hS x ≤ L x)
    (hqL : ∀ x, (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ≤ L x)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQuery serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => tS x + L x + 2 * (L x / w) + tG (L x) + tD (L x) + 14) :=
  queryPrimOK_loose_tightV hw g hlS hlG hlD hKS2 hKD hSer hOut hG hD
    (fun x y hy _ => hsplit x y hy) hhL hqL hL hmG hmD

end TailAndPrim

/-- Tight per-tag `QueryG.codeQuery` implementation data separating serializer headroom `hS` from
step execution time `tS`. -/
structure QueryTagCodeTight {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (g : I.Tag) where
  serC : Nat → List (RAMInstr numRegs)
  guardC : Nat → List (RAMInstr numRegs)
  desC : Nat → List (RAMInstr numRegs)
  lS : Nat
  lG : Nat
  lD : Nat
  hS : (I.dom g).denote → Nat
  tS : (I.dom g).denote → Nat
  L : (I.dom g).denote → Nat
  tG : Nat → Nat
  tD : Nat → Nat

/-- Canonical tight `QueryCode I` built from per-tag `QueryTagCodeTight`. -/
@[expose] def QueryCode.ofTagCodeTight {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : Nat) (qi : (g : I.Tag) → QueryTagCodeTight I g) : QueryCode I where
  gQ g := codeQuery (qi g).serC (qi g).guardC (qi g).desC (qi g).lS (qi g).lG
  lQ g := (qi g).lS + (qi g).lG + (qi g).lD + 12
  rQ _ := 1
  XQ g x := (qi g).tS x + (qi g).L x + 2 * ((qi g).L x / w) +
    (qi g).tG ((qi g).L x) + (qi g).tD ((qi g).L x) + 14

/-- Per-tag simulation hypotheses feeding `queryPrimOK_loose_tight`. -/
structure QueryTagOKTight {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : I.Tag) (q : QueryTagCodeTight I g) : Prop where
  hlS : ∀ o, (q.serC o).length = q.lS
  hlG : ∀ o, (q.guardC o).length = q.lG
  hlD : ∀ o, (q.desC o).length = q.lD
  ser_ok : ∃ (KeepS : Fin numRegs → Prop) (OutS : Nat → List Nat → (I.dom g).denote → Prop),
    KeepS regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.serC o) →
      SerFHOK (spec := wireSpec I) w M enc p o q.lS hb regX regC regQ KeepS (I.dom g)
        q.hS q.tS OutS) ∧
    (∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
  guard_ok : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (q.guardC o) →
    AGuardTagOK w M A g p o q.lG regQ regC regT q.tG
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
  hS_le : ∀ x, q.hS x ≤ q.L x
  q_le : ∀ x, (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ≤ q.L x
  len_le : ∀ x y, A g x y → (BitCodec.encode
      (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length ≤ q.L x
  mono_tG : Monotone q.tG
  mono_tD : Monotone q.tD

theorem queryPrimOK_ofTagOKTight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hw : 0 < w) {g : I.Tag} {q : QueryTagCodeTight I g}
    (hq : QueryTagOKTight w M enc A g q) :
    PrimOKC (O := O) w M enc A (codeQuery q.serC q.guardC q.desC q.lS q.lG)
      (q.lS + q.lG + q.lD + 12) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => q.tS x + q.L x + 2 * (q.L x / w) + q.tG (q.L x) + q.tD (q.L x) + 14) := by
  obtain ⟨hlS, hlG, hlD, ⟨KeepS, OutS, hKS, hS, hOut⟩, hG, ⟨KeepD, In, hKD, hD, hsplit⟩,
    hhL, hqL, hL, hmG, hmD⟩ := hq
  exact queryPrimOK_loose_tight (O := O) hw g hlS hlG hlD hKS hKD hS hOut hG hD hsplit hhL hqL hL hmG hmD

theorem queryL_ofTagCode_tight {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {C w : Nat} (qi : (g : I.Tag) → QueryTagCodeTight I g)
    (hC : ∀ g, (qi g).lS + (qi g).lG + (qi g).lD + 18 ≤ C) :
    QueryL C (QueryCode.ofTagCodeTight w qi) :=
  ⟨fun g => by have := hC g; simp only [QueryCode.ofTagCodeTight]; omega⟩

theorem queryR_ofTagCode_tight {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {C w : Nat} (qi : (g : I.Tag) → QueryTagCodeTight I g) (hC : 3 ≤ C) :
    QueryR C (QueryCode.ofTagCodeTight w qi) :=
  ⟨fun _ => by simp only [QueryCode.ofTagCodeTight]; omega⟩

/-- `QueryTagOKTight` with the answer split only required for `ValFitsW` answers. -/
structure QueryTagOKTightV {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : I.Tag) (q : QueryTagCodeTight I g) : Prop where
  hlS : ∀ o, (q.serC o).length = q.lS
  hlG : ∀ o, (q.guardC o).length = q.lG
  hlD : ∀ o, (q.desC o).length = q.lD
  ser_ok : ∃ (KeepS : Fin numRegs → Prop) (OutS : Nat → List Nat → (I.dom g).denote → Prop),
    KeepS regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.serC o) →
      SerFHOK (spec := wireSpec I) w M enc p o q.lS hb regX regC regQ KeepS (I.dom g)
        q.hS q.tS OutS) ∧
    (∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
  guard_ok : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (q.guardC o) →
    AGuardTagOK w M A g p o q.lG regQ regC regT q.tG
  des_ok : ∃ (KeepD : Fin numRegs → Prop) (In : List Bool → (I.cod g).denote → Prop),
    KeepD regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.desC o) →
      DesFOK (spec := wireSpec I) w M enc p o q.lD hb regC regT regX KeepD (I.cod g) q.tD In) ∧
    (∀ x y, A g x y → ValFitsW w enc (I.cod g) y → ∃ bs, In bs y ∧
      packBits w (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)) =
        packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ++ packBits w bs ∧
      (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length =
        (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + bs.length)
  hS_le : ∀ x, q.hS x ≤ q.L x
  q_le : ∀ x, (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ≤ q.L x
  len_le : ∀ x y, A g x y → (BitCodec.encode
      (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length ≤ q.L x
  mono_tG : Monotone q.tG
  mono_tD : Monotone q.tD

/-- Per-input answer cap `QueryTagCodeTight I g` for flat domain and `ValFlat` codomain. -/
@[expose] def valFlatQueryTagCodeTightX {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (w : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (guardC : Nat → List (RAMInstr numRegs)) (lG : Nat) (tG : Nat → Nat)
    (B_ans : (I.dom g).denote → Nat) : QueryTagCodeTight I g where
  serC := serWrapTagCode w (tagEnc g) (fun o' => serCode (I.dom g) o' [])
  guardC := guardC
  desC := desWrapCode w (fun o' => desCode (I.cod g) o' [] false)
  lS := serSz (I.dom g) [] + 11
  lG := lG
  lD := desSz (I.cod g) [] false + 7
  hS x := (1 + serLen w (I.dom g) x) * w
  tS x := serTime w (I.dom g) x [] + 11
  L x := (1 + ((I.dom g).wordEnc (max w 1) x).length) * max w 1 + B_ans x
  tG := tG
  tD := desValFlatTDW w (I.cod g)

@[expose] def valFlatQueryTagCodeTight {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (w : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (guardC : Nat → List (RAMInstr numRegs)) (lG : Nat) (tG : Nat → Nat) (B_ans : Nat) :
    QueryTagCodeTight I g where
  serC := serWrapTagCode w (tagEnc g) (fun o' => serCode (I.dom g) o' [])
  guardC := guardC
  desC := desWrapCode w (fun o' => desCode (I.cod g) o' [] false)
  lS := serSz (I.dom g) [] + 11
  lG := lG
  lD := desSz (I.cod g) [] false + 7
  hS x := (1 + serLen w (I.dom g) x) * w
  tS x := serTime w (I.dom g) x [] + 11
  L x := (1 + ((I.dom g).wordEnc (max w 1) x).length) * max w 1 + B_ans
  tG := tG
  tD := desValFlatTDW w (I.cod g)

theorem valFlatQueryTagOKTightXV {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : Nat} {M : RAMMacros} {A : AnsPred I}
    (hw : 0 < w) (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (htagDec : tagDec (tagEnc g) = some g) (htagFit : Fits w (tagEnc g))
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hcodNo : (I.cod g).NoTbl)
    {guardC : Nat → List (RAMInstr numRegs)} {lG : Nat} {tG : Nat → Nat}
    {B_ans : (I.dom g).denote → Nat}
    (hlG : ∀ o, (guardC o).length = lG)
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      @AGuardTagOK _ _ _ I w M A
        (wordSigmaCodec w I.dom tagEnc tagDec)
        (wordAnsCodec w I.dom I.cod tagEnc tagDec)
        g p o lG regQ regC regT tG)
    (hmG : Monotone tG)
    (hA : ∀ x y, A g x y →
      (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ B_ans x ∧
        ValFlat (I.cod g) y) :
    @QueryTagOKTightV S ι T I
      (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      w M sEnc A g (valFlatQueryTagCodeTightX I w tagEnc g guardC lG tG B_ans) := by
  let : BitCodec (Σ g : I.Tag, (I.dom g).denote) := wordSigmaCodec w I.dom tagEnc tagDec
  let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tagEnc tagDec
  have hmax : max w 1 = w := Nat.max_eq_left hw
  let S0 := serFlat w hw (I.dom g) hdomFlat
  exact
    { hlS := fun o => serWrapTagCode_length (fun o' => serCode_length (I.dom g) o' []) o
      hlG := hlG
      hlD := fun o => desWrapCode_length (fun o' => desCode_length (I.cod g) o' [] false) o
      ser_ok := ⟨SerKeep, SerWrapTagOut w (tagEnc g) S0, Or.inl rfl,
        fun p o hb hblk => SerI.toSerFHOK_tag (spec := wireSpec I) hw htagFit S0 rfl M p o hb hblk,
        valFlatQuery_hOut hw hS_law tagEnc tagDec g htagDec htagFit hdomFlat hdomNo⟩
      guard_ok := hG
      des_ok := ⟨DesKeep, DesValFlatIn w (I.cod g), Or.inl rfl,
        fun p o hb hblk => desValFlat_toDesFOK_tight (spec := wireSpec I) hw hcodNo M p o hb hblk,
        fun x y hy hvfY => valFlatQuery_hsplit hw tagEnc tagDec g x y hvfY (hA x y hy).2⟩
      hS_le := fun x => by
        have hsl := serLen_eq_wordEnc_length hw (I.dom g) hdomNo hdomFlat x
        dsimp only [valFlatQueryTagCodeTightX]; rw [hmax, hsl]; omega
      q_le := fun x => by
        have := valFlatQuery_qLen (I := I) w tagEnc tagDec g x
        dsimp only [valFlatQueryTagCodeTightX]; omega
      len_le := fun x y hy => by
        have hlenY := (hA x y hy).1
        have heQA : (BitCodec.encode
            (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length =
            (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length +
              (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length := List.length_append
        have := valFlatQuery_qLen (I := I) w tagEnc tagDec g x
        dsimp only [valFlatQueryTagCodeTightX]; omega
      mono_tG := hmG
      mono_tD := monotone_desValFlatTDW w (I.cod g) }

theorem valFlatQueryTagOKTightX {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : Nat} {M : RAMMacros} {A : AnsPred I}
    (hw : 0 < w) (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (htagDec : tagDec (tagEnc g) = some g) (htagFit : Fits w (tagEnc g))
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hcodNo : (I.cod g).NoTbl)
    {guardC : Nat → List (RAMInstr numRegs)} {lG : Nat} {tG : Nat → Nat}
    {B_ans : (I.dom g).denote → Nat}
    (hlG : ∀ o, (guardC o).length = lG)
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      @AGuardTagOK _ _ _ I w M A
        (wordSigmaCodec w I.dom tagEnc tagDec)
        (wordAnsCodec w I.dom I.cod tagEnc tagDec)
        g p o lG regQ regC regT tG)
    (hmG : Monotone tG)
    (hA : ∀ x y, A g x y →
      (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ B_ans x ∧
        ValFitsW w sEnc (I.cod g) y ∧ ValFlat (I.cod g) y) :
    @QueryTagOKTight S ι T I
      (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      w M sEnc A g (valFlatQueryTagCodeTightX I w tagEnc g guardC lG tG B_ans) := by
  let : BitCodec (Σ g : I.Tag, (I.dom g).denote) := wordSigmaCodec w I.dom tagEnc tagDec
  let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tagEnc tagDec
  obtain ⟨hlS, hlG', hlD, hser, hguard, ⟨K, In, hK, hD, hsp⟩, hhS, hq, hlen, hm1, hm2⟩ :=
    valFlatQueryTagOKTightXV hw hS_law tagEnc tagDec g htagDec htagFit hdomFlat hdomNo
      hcodNo hlG hG hmG (fun x y hy => ⟨(hA x y hy).1, (hA x y hy).2.2⟩)
  exact ⟨hlS, hlG', hlD, hser, hguard, ⟨K, In, hK, hD, fun x y hy => hsp x y hy (hA x y hy).2.1⟩,
    hhS, hq, hlen, hm1, hm2⟩

theorem valFlatQueryTagOKTight {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : Nat} {M : RAMMacros} {A : AnsPred I}
    (hw : 0 < w) (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (htagDec : tagDec (tagEnc g) = some g) (htagFit : Fits w (tagEnc g))
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hcodNo : (I.cod g).NoTbl)
    {guardC : Nat → List (RAMInstr numRegs)} {lG : Nat} {tG : Nat → Nat} {B_ans : Nat}
    (hlG : ∀ o, (guardC o).length = lG)
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      @AGuardTagOK _ _ _ I w M A
        (wordSigmaCodec w I.dom tagEnc tagDec)
        (wordAnsCodec w I.dom I.cod tagEnc tagDec)
        g p o lG regQ regC regT tG)
    (hmG : Monotone tG)
    (hA : ∀ x y, A g x y →
      (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ B_ans ∧
        ValFitsW w sEnc (I.cod g) y ∧ ValFlat (I.cod g) y) :
    @QueryTagOKTight S ι T I
      (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      w M sEnc A g (valFlatQueryTagCodeTight I w tagEnc g guardC lG tG B_ans) :=
  valFlatQueryTagOKTightX hw hS_law tagEnc tagDec g htagDec htagFit hdomFlat hdomNo hcodNo
    hlG hG hmG hA

theorem valFlatQueryTagLen_le_tight {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (w : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (guardC : Nat → List (RAMInstr numRegs)) (lG : Nat) (tG : Nat → Nat) (B_ans : Nat) :
    let q := valFlatQueryTagCodeTight I w tagEnc g guardC lG tG B_ans
    q.lS + q.lG + q.lD + 18 ≤
      tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 20) +
        tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 20) + lG + 36 := by
  have hs := serSz_le (I.dom g) 0 []
  have hd := desSz_le (I.cod g) 0 [] false
  rw [serCode_length] at hs; rw [desCode_length] at hd
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hs hd
  dsimp only [valFlatQueryTagCodeTight, valFlatQueryTagCodeTightX]; omega

/-- `valFlatQueryXQ_le_tight` for the per-input cap `valFlatQueryTagCodeTightX`. -/
theorem valFlatQueryXQ_le_tightX {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) {w : Nat} (hw : 0 < w) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (_hdomFlat : tyFlat (I.dom g)) (_hdomNo : NoNatTbl (I.dom g))
    (guardC : Nat → List (RAMInstr numRegs)) (lG : Nat) {tG : Nat → Nat} {cG : Nat}
    (htG : ∀ n, tG n ≤ cG) (B_ans : (I.dom g).denote → Nat) (x : (I.dom g).denote) :
    let q := valFlatQueryTagCodeTightX I w tagEnc g guardC lG tG B_ans
    q.tS x + q.L x + 2 * (q.L x / w) + q.tG (q.L x) + q.tD (q.L x) + 14 ≤
      (1 + ((I.dom g).wordEnc w x).length) * w +
        16 * ((I.dom g).wordEnc w x).length +
        B_ans x + 9 * (B_ans x / w) + cG +
        tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) +
        tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 44 := by
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have hsl := serLen_eq_wordEnc_length hw (I.dom g) _hdomNo _hdomFlat x
  have hst := serTime_le w (I.dom g) x []
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, hsl] at hst
  let nw := ((I.dom g).wordEnc w x).length
  have hdiv : ((1 + nw) * w + B_ans x) / w = 1 + nw + B_ans x / w := by
    rw [Nat.add_comm ((1 + nw) * w) (B_ans x), Nat.add_mul_div_right (B_ans x) (1 + nw) hw]; omega
  have hg := htG ((1 + nw) * w + B_ans x)
  dsimp only [valFlatQueryTagCodeTightX, desValFlatTDW]; rw [hmax]
  change (serTime w (I.dom g) x [] + 11) + ((1 + nw) * w + B_ans x) +
      2 * (((1 + nw) * w + B_ans x) / w) + tG ((1 + nw) * w + B_ans x) +
      (tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 7 * (((1 + nw) * w + B_ans x) / w) + 10) + 14 ≤
    (1 + nw) * w + 16 * nw + B_ans x + 9 * (B_ans x / w) + cG +
      tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) +
      tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 44
  rw [hdiv]; omega

/-- Closed-form linear upper bound on the extra-time function `XQ` of `valFlatQueryTagCodeTight`. -/
theorem valFlatQueryXQ_le_tight {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) {w : Nat} (hw : 0 < w) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (_hdomFlat : tyFlat (I.dom g)) (_hdomNo : NoNatTbl (I.dom g))
    (guardC : Nat → List (RAMInstr numRegs)) (lG : Nat) {tG : Nat → Nat} {cG : Nat}
    (htG : ∀ n, tG n ≤ cG) (B_ans : Nat) (x : (I.dom g).denote) :
    let q := valFlatQueryTagCodeTight I w tagEnc g guardC lG tG B_ans
    q.tS x + q.L x + 2 * (q.L x / w) + q.tG (q.L x) + q.tD (q.L x) + 14 ≤
      (1 + ((I.dom g).wordEnc w x).length) * w +
        16 * ((I.dom g).wordEnc w x).length +
        B_ans + 9 * (B_ans / w) + cG +
        tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) +
        tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) + 44 :=
  valFlatQueryXQ_le_tightX I hw tagEnc g _hdomFlat _hdomNo guardC lG htG (fun _ => B_ans) x

end Computational.Proofs.WordRAM.Compile.QueryTight
