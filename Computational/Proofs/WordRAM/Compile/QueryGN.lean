/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import

/-!
# The `query` primitive for native (bit-concatenated) wire codecs

**Not trusted.**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.QueryGN

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits packBits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt AGuardOK)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe storeSlot)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK DesFPost)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ qSeg1 TailPre TailPost qEnc aEnc
  queryTail_gen queryPrimOK_gen exact_to_loose)

/-! ## Template -/

/-- Segment 3 of the native `query` template (after the guard; `regC` = answer base, `regT` =
answer bit length `N`, `regQ` = query bit length `n`): `hp := regC + regT`, `regT := regT - regQ`.
`regC` stays at the answer base. Padded with two `regD` moves to the length of `QueryG.qSeg3`. -/
@[expose] def qSeg3N : List (RAMInstr numRegs) :=
  [.bin .sub regD regC regHp, .bin .add regHp regC regT, .copy regD regD,
    .bin .sub regT regT regQ]

/-- **Native `query` template code**: `QueryG.codeQuery` with segment 3 replaced by `qSeg3N`. -/
@[expose] def codeQueryN (serC guardC desC : Nat → List (RAMInstr numRegs)) (lS lG : Nat) : Gen :=
  fun offs dst o =>
    qSeg1 (offs.headD 0) ++ serC (o + 4) ++ [.query regHp regQ regC regT] ++
      guardC (o + 4 + lS + 1) ++ qSeg3N ++ desC (o + 4 + lS + 1 + lG + 4) ++ storeSlot regX regD dst

theorem qSeg3N_length : qSeg3N.length = 4 := rfl

theorem codeQueryN_length {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hS : ∀ o, (serC o).length = lS) (hG : ∀ o, (guardC o).length = lG)
    (hD : ∀ o, (desC o).length = lD) (offs : Slots) (dst o : Nat) :
    (codeQueryN serC guardC desC lS lG offs dst o).length = lS + lG + lD + 12 := by
  simp [codeQueryN, qSeg1, qSeg3N, hS, hG, hD]; omega

theorem qSeg3N_exec (c : RAMCfg numRegs) :
    (execs qSeg3N c).data.regs regHp = c.data.regs regC + c.data.regs regT ∧
    (execs qSeg3N c).data.regs regC = c.data.regs regC ∧
    (execs qSeg3N c).data.regs regT = c.data.regs regT - c.data.regs regQ ∧
    (execs qSeg3N c).data.regs regQ = c.data.regs regQ ∧
    (execs qSeg3N c).data.regs regFp = c.data.regs regFp ∧
    (execs qSeg3N c).data.mem = c.data.mem := by
  simp [qSeg3N, exec, _root_.MainSecurity.RAMData.set, Function.update, regD, regC, regT, regQ, regHp,
    regFp, _root_.MainSecurity.RAMBinOp.eval]

theorem qSeg3N_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs regHp ≤ c.data.regs regC)
    (h2 : Fits w (c.data.regs regC + c.data.regs regT)) : SafeAll w qSeg3N c := by
  have hs : Fits w (c.data.regs regC - c.data.regs regHp) := Phase.fits_mono (by omega) h2
  have ht : Fits w (c.data.regs regT - c.data.regs regQ) := Phase.fits_mono (by omega) h2
  simp only [regC, regT, regQ, regHp] at hs ht h2
  simp [qSeg3N, SafeAll, Safe, exec, _root_.MainSecurity.RAMData.set, Function.update, regD, regC,
    regT, regQ, regHp, _root_.MainSecurity.RAMBinOp.eval, hs, ht, h2]

/-! ## Native deserializer contract -/

section Des

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Native deserializer entry: the packed bits `packBits w (pre ++ bs)` are at `regs inp` (below
`hp`), `regs off = |pre|` is the start bit offset of the input `bs`, `regs inLen = |bs|`,
`0 < hb ≤ hp`, and `tD` words above `hp` fit the word size. -/
@[expose] def DesFPreN (w hb : Nat) (inp off inLen : Fin numRegs) (tD : Nat) (pre bs : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs off = pre.length ∧ c.data.regs inLen = bs.length ∧
  WordsAt c.data.mem (c.data.regs inp) (packBits w (pre ++ bs)) ∧
  c.data.regs inp + (packBits w (pre ++ bs)).length ≤ c.data.regs regHp ∧
  0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + tD)

/-- **Native deserializer block contract**: for `In bs v` and every prefix `pre`, deterministic,
time `tD |bs|`, exit `Codec.DesFPost`. -/
@[expose] def DesFOKN (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (inp off inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  ∀ pre bs v, In bs v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (DesFPreN w hb inp off inLen (tD bs.length) pre bs)
      (DesFPost w enc hb dstR Keep (tD bs.length) t v) (tD bs.length) (fun c => pure (some (g c)))

end Des

/-! ## Tail -/

section Tail

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **The native `query` tail on a good answer** `a`: the guard passes, `qSeg3N` sets the heap
pointer past the answer and `regT := |bs|`, the native deserializer decodes `bs` at bit offset
`|eQ|` of the answer, and the result is stored into slot `dst`. -/
theorem queryTailN {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : Nat} {tG tD : Nat → Nat}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (hA : A g x a)
    (hG : AGuardOK w M A p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs a)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w eP).length ≤ eP.length := DslWordCodecProofs.packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I)
  rw [← heP, ← heQ] at hGB
  obtain ⟨gD, hDB⟩ := hD eQ bs a hIn
  refine queryTail_gen qSeg3N_length g x a hA hGB hS3
    (fun c c1 ⟨⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩ ⟨_, _, hhp, hC, hT, _⟩ =>
      qSeg3N_safe c1 (by omega) (Phase.fits_mono (by omega) hFit))
    (fun c => let h := qSeg3N_exec c; ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    hKfp hDB (fun c c1 ⟨⟨hTl, hW, _⟩, hQ0, hC0, hb0, hbhp, _, hFit⟩ ⟨hm, _, hhp, hC, hT, hQ⟩ => by
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec c1
      exact ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
        by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW,
        by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega,
        hb0, by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩)
    hS4

end Tail

/-! ## The native `query` primitive -/

open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)

section Prim

variable {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

open Classical in
/-- **Suffix-tight `queryPrimOKN_loose`:** evaluates `tD` on a suffix bound `Lsuf x` (`|bs| ≤ Lsuf x`)
rather than `L x` (`|qEnc| + |bs| ≤ L x`). -/
theorem queryPrimOKN_loose_suf {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12) := by
  refine queryPrimOK_gen (O := O) hw g hlS hlG hlD qSeg3N_length
    (hS := tS) (tS := tS) (L := L) (tD_cap := fun x => tD (Lsuf x))
    (Qtime := fun x => 1 + tS x + L x + (tG (L x) + 4 + tD (Lsuf x) + 3))
    (Y := fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12)
    hKS2 hS hOut (fun p o hblk x y => hG p o hblk g x y)
    (fun p o hb dst x a hBG hB3 hBD hB4 ha _ => by
      obtain ⟨bs, hIn, hbs, hsp⟩ := hsplitN x a ha
      obtain ⟨gK, hK⟩ := queryTailN hw g x a ha (hG p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      have := hmG (hL x a ha); have := hmD hbs
      exact ⟨gK, tD bs.length, this, hK.mono (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩)
    hL (fun _ => by omega) (fun _ _ => by omega)
    (fun x a hle ha => by
      have := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      have : (aEnc I g x a).length ≤ L x := hL x a ha; omega)
    (fun _ _ => by omega) (fun _ => by omega)

open Classical in
/-- **The native `query` primitive (loose word-image form, one tag `g`).** As
`QueryG.queryPrimOK_loose`, but with the native deserializer contract `DesFOKN` (input: the whole
packed answer at `regC`, bit offset in `regQ`, suffix length in `regT`) and the bit-level split
`hsplitN : encode ⟨⟨g, x⟩, y⟩ = encode ⟨g, x⟩ ++ bs`. -/
theorem queryPrimOKN_loose {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) :=
  queryPrimOKN_loose_suf hw g hlS hlG hlD hKS2 hKD hS hOut hG hD
    (fun x y hy => by
      obtain ⟨bs, hIn, hsp⟩ := hsplitN x y hy
      have h1 := congrArg List.length hsp; rw [List.length_append] at h1
      have := hL x y hy
      exact ⟨bs, hIn, by omega, hsp⟩)
    hL hmG hmD

/-- **The native `query` primitive** (one tag `g`): as `QueryG.queryPrimOK`, with the native
deserializer contract `DesFOKN` and the bit-level split `hsplitN` (e.g. a native pair codec
`encode ⟨q, a⟩ = encode q ++ encode a`, with no word alignment of the query part). -/
theorem queryPrimOKN {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) :=
  queryPrimOKN_loose hw g hlS hlG hlD hKS2 hKD hS (exact_to_loose hw g hOut hdec)
    hG hD hsplitN hL hmG hmD

/-- **Suffix-tight `queryPrimOKN`** (exact `packBits` serializer form). -/
theorem queryPrimOKN_suf {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12) :=
  queryPrimOKN_loose_suf hw g hlS hlG hlD hKS2 hKD hS (exact_to_loose hw g hOut hdec)
    hG hD hsplitN hL hmG hmD

end Prim

end Computational.Proofs.WordRAM.Compile.QueryGN
