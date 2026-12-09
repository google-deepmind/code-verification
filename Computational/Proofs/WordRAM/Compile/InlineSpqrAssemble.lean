/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesAppend -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `spqrAssembleMsg` entry (lane L1c)

Untrusted. Macro-free inline entry for `AtomicPureOp.spqrAssembleMsg` (`spqrFin`, 111 instructions,
`spqrExtra = 4000`, `64 ≤ w`), exporting both `OK` and `OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop encode_varint)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp Repr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (det_lift finPost_of_tail)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xF)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (spqrFin spqrExtra spqrFin_length
  DetTB detTB_toDetB detTB_toBlockExitsTouched spqr_detTB)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT GenOKT.of_genOK genTouched_un
  InlineOp.OKT InlineTbl.OKT)

/-! ## 1. `LibsignalSpqrV1.encodeVarintLoop` facts -/

section VarintFacts

private theorem or_128_fin : ∀ r : Fin 128, (128 : Nat) ||| r.val = r.val + 128 := by decide

private theorem low7_toNat (a : BitVec 64) : ((a &&& 0x7f#64).truncate 8).toNat = a.toNat % 128 := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (0x7f#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl, and_two_pow_sub_one]
  have : a.toNat % 2 ^ 7 < 128 := Nat.mod_lt _ (by decide); omega

private theorem hi7_toNat (a : BitVec 64) :
    (0x80#8 ||| (a &&& 0x7f#64).truncate 8).toNat = a.toNat % 128 + 128 := by
  rw [BitVec.toNat_or, low7_toNat]; exact or_128_fin ⟨a.toNat % 128, Nat.mod_lt _ (by decide)⟩

private theorem shr7_toNat (a : BitVec 64) : (a >>> 7).toNat = a.toNat / 128 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private abbrev SpqrVF (bs : List (BitVec 8)) (n : Nat) : Prop :=
  (1 ≤ bs.length ∧ bs.length ≤ 10) ∧ (∀ j (hj : j < bs.length), (bs[j]'hj).toNat = vbyte n j) ∧
  n / 128 ^ (bs.length - 1) < 128 ∧ (∀ i, i + 1 < bs.length → 128 ≤ n / 128 ^ i)

private theorem encodeVarintLoop_go : ∀ (fuel : Nat) (a : BitVec 64), 1 ≤ fuel → a.toNat < 128 ^ fuel →
      (1 ≤ (encodeVarintLoop fuel a).length ∧ (encodeVarintLoop fuel a).length ≤ fuel) ∧
      (∀ j (hj : j < (encodeVarintLoop fuel a).length), ((encodeVarintLoop fuel a)[j]'hj).toNat = vbyte a.toNat j) ∧
      a.toNat / 128 ^ ((encodeVarintLoop fuel a).length - 1) < 128 ∧
      (∀ i, i + 1 < (encodeVarintLoop fuel a).length → 128 ≤ a.toNat / 128 ^ i)
  | 0, _, hf, _ => by omega
  | f + 1, a, _, ha => by
    simp only [encodeVarintLoop]; split
    · rename_i hlt; rw [BitVec.lt_def] at hlt
      refine ⟨⟨by simp, by simp⟩, fun j hj => ?_, by simpa using hlt, fun _ hi => by simp at hi⟩
      obtain rfl : j = 0 := by simp at hj; omega
      rw [List.getElem_cons_zero, low7_toNat]; simp [vbyte, Nat.div_eq_of_lt (show a.toNat < 128 from hlt)]
    · rename_i hge; rw [BitVec.lt_def] at hge; have hge' : 128 ≤ a.toNat := by simpa using hge
      have hf1 : 1 ≤ f := by rcases f with _ | _ <;> [simp at ha; skip] <;> omega
      have hshr_lt : (a >>> 7).toNat < 128 ^ f := by rw [shr7_toNat]; rw [Nat.pow_succ] at ha; omega
      obtain ⟨⟨h1, hle⟩, hb, hlast, hcont⟩ := encodeVarintLoop_go f (a >>> 7) hf1 hshr_lt
      rw [shr7_toNat] at hb hlast hcont
      refine ⟨⟨by simp, by simp; omega⟩, fun j hj => ?_, ?_, fun i hi => ?_⟩
      · rcases j with _ | j
        · rw [List.getElem_cons_zero, hi7_toNat]; simp [vbyte]; omega
        · simp only [List.getElem_cons_succ, ← vbyte_succ]; exact hb j (by simp at hj; omega)
      · obtain ⟨m, hm⟩ : ∃ m, (encodeVarintLoop f (a >>> 7)).length = m + 1 :=
          ⟨(encodeVarintLoop f (a >>> 7)).length - 1, by omega⟩
        simp only [List.length_cons, Nat.add_sub_cancel, hm, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        simpa [hm] using hlast
      · rcases i with _ | i
        · simp; exact hge'
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact hcont i (by simp at hi; omega)

private theorem encodeVarintLoop_facts (a : BitVec 64) :
    SpqrVF (encodeVarintLoop MAX_VARINT_BYTES_LEN a) a.toNat :=
  encodeVarintLoop_go 10 a (by decide) (lt_trans a.isLt (by decide))

private theorem encodeVarintLoop_u32_facts (idx : BitVec 32) :
    SpqrVF (encodeVarintLoop MAX_VARINT_BYTES_LEN (idx.zeroExtend 64)) idx.toNat := by
  have h : (idx.zeroExtend 64).toNat = idx.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans idx.isLt (by decide))]
  rw [← h]; exact encodeVarintLoop_facts (idx.zeroExtend 64)

end VarintFacts

/-! ## 2. Generic entry, wide-field accounting & table -/

section Entry

variable {S : Sig} {O : Ops S}

@[expose] def castB3 {ta : Ty S} {b₁ b₂ b₃ : S.Base}
    (h : ta = .prod (.base b₁) (.prod (.base b₂) (.base b₃))) (v : ta.denote) :
    S.den b₁ × (S.den b₂ × S.den b₃) := by cases h; exact v

private theorem repr_cast_b3 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ b₃ : S.Base}
    (h : ta = .prod (.base b₁) (.prod (.base b₂) (.base b₃))) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔
      Repr w enc hb hp mem (.prod (.base b₁) (.prod (.base b₂) (.base b₃))) (castB3 h v) x := by
  cases h; rfl

structure SpqrSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b₁ : S.Base
  b₂ : S.Base
  b₃ : S.Base
  c : S.Base
  epOf : S.den b₁ → BitVec 64
  idxOf : S.den b₂ → BitVec 32
  sfxOf : S.den b₃ → List (BitVec 8)
  hdom : O.dom o = .prod (.base b₁) (.prod (.base b₂) (.base b₃))
  hcod : O.cod o = .base c
  enc₁ : ∀ x, enc b₁ x = BitCodec.encode (epOf x)
  enc₂ : ∀ x, enc b₂ x = BitCodec.encode (idxOf x)
  enc₃ : ∀ x, enc b₃ x = BitCodec.encode (sfxOf x)
  eval_eq : ∀ v, let u := castB3 hdom v
    enc c (castCodBase hcod (O.eval o v)) = BitCodec.encode ((1#8 : BitVec 8) ::
      (encodeVarintLoop MAX_VARINT_BYTES_LEN (epOf u.1) ++
       encodeVarintLoop MAX_VARINT_BYTES_LEN ((idxOf u.2.1).zeroExtend 64) ++ (sfxOf u.2.2).take 64))

@[expose] def codeSpqr (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrFin w dst oF)

private theorem spqr_eval_detTB {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (hw : 64 ≤ w) (sp : SpqrSpec enc o) (dst oF fp hp hb q0 f0 : Nat) (m0 : Nat → Nat)
    (v : (O.dom o).denote) (hblk : BlockAt p oF (spqrFin w dst oF))
    (hdr : fp + (dst + 1) < hb) (hbh : hb ≤ hp) (hfit : Fits w (hp + spqrExtra))
    (hR : Repr w enc hb hp m0 (O.dom o) v (m0 (fp + (dst + 1)))) :
    let u := castB3 sp.hdom v
    let out := (1#8 : BitVec 8) :: (encodeVarintLoop MAX_VARINT_BYTES_LEN (sp.epOf u.1) ++
      encodeVarintLoop MAX_VARINT_BYTES_LEN ((sp.idxOf u.2.1).zeroExtend 64) ++ (sp.sfxOf u.2.2).take 64)
    DetTB (spec := spec) w M p oF 111 (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb dst m0 q0 (9 * out.length + 1) (BitCodec.encode out) c')
      spqrExtra (fun _ => hp + spqrExtra) := by
  obtain ⟨-, -, hvp, hRepEp, -, -, hv2p, hRepIdx, -, hfSfx, hbSfx⟩ := (repr_cast_b3 sp.hdom v _).mp hR
  set u := castB3 sp.hdom v
  obtain ⟨hEpP, hrEp⟩ := blob_word (by decide) hw (sp.enc₁ u.1) hRepEp
  obtain ⟨hIdxP, hrIdx⟩ := blob_word (by decide) (by omega : 32 ≤ w) (sp.enc₂ u.2.1) hRepIdx
  rw [sp.enc₃ u.2.2, enc_len] at hfSfx; rw [sp.enc₃ u.2.2] at hbSfx
  obtain ⟨hN1, hb1, h10, h1S⟩ := encodeVarintLoop_facts (sp.epOf u.1)
  obtain ⟨hN2, hb2, h20, h2S⟩ := encodeVarintLoop_u32_facts (sp.idxOf u.2.1)
  exact spqr_detTB (spec := spec) (w := w) (M := M) (p := p) dst oF hblk fp hp hb _ _ _ _ _ m0 q0 f0
    (sp.epOf u.1) (sp.idxOf u.2.1) _ _ (sp.sfxOf u.2.2) hw rfl rfl rfl rfl rfl hvp hv2p hEpP hIdxP
    hrEp hrIdx hbSfx hdr hbh hfSfx hfit hN1 hb1 h10 h1S hN2 hb2 h20 h2S

private theorem gen_spqr {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} {Γ : List (Ty S)} (hw : 64 ≤ w) (sp : SpqrSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeSpqr w ga la) (la + 111) (opReq ra)
      (fun ρ => Xa ρ + spqrExtra) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeSpqr, codeUn, List.length_append, hlA, spqrFin_length],
    fun ρ => tA ρ + spqrExtra, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSpqr, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 111 tA (fun _ => spqrExtra) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    (fun ρ hb {ι} {spec} _ _ => det_lift _ _ fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, ⟨_, _, hb0, hdr, hbh, hfit, _⟩, -, hR⟩ := hex
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  obtain ⟨g, hg⟩ := detTB_toDetB (spqr_eval_detTB (spec := spec) (M := M) hw sp dst (oP + la)
    fp hp hb q0 f0 m0 (a.eval ρ) (hlA offs (dst + 1) oP ▸ hblk.right) (by omega) hbh hfit hR)
  refine ⟨g, hg.mono' (fun _ hc => hc) (fun c _ hc hT => ?_) le_rfl⟩
  set u := castB3 sp.hdom (a.eval ρ)
  have h1 := (encodeVarintLoop_facts (sp.epOf u.1)).1.2
  have h2 := (encodeVarintLoop_u32_facts (sp.idxOf u.2.1)).1.2
  have htk := List.length_take_le 64 (sp.sfxOf u.2.2)
  have hout_le : ((1#8 : BitVec 8) :: (encodeVarintLoop MAX_VARINT_BYTES_LEN (sp.epOf u.1) ++
      encodeVarintLoop MAX_VARINT_BYTES_LEN ((sp.idxOf u.2.1).zeroExtend 64) ++ (sp.sfxOf u.2.2).take 64)).length ≤ 85 := by
    simp only [List.length_cons, List.length_append]; omega
  have hfit' := hfit; unfold spqrExtra at hfit'
  exact finPost_of_tail sp.hcod _ (sp.eval_eq (a.eval ρ)) (by rw [enc_len]) (by omega)
    (by unfold spqrExtra; omega) hb0 hbh (fits_mono hfit' (by omega)) hc hT

private theorem gen_spqr_OKT {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} {Γ : List (Ty S)} (hw : 64 ≤ w)
    (sp : SpqrSpec enc o) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) :
    GenOKT w M enc B (codeSpqr w ga la) (la + 111) (opReq ra)
      (fun ρ => Xa ρ + spqrExtra) (Expr.op o a) :=
  GenOKT.of_genOK (gen_spqr hw sp a ga la ra Xa hA.toGenOK)
    (genTouched_un (Expr.op o a) a (fun _ dst oF => spqrFin w dst oF) 111 (fun _ => spqrExtra) hA
      le_rfl (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1)
      fun p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨⟨_, _, _, hdr, hbh, hfit, _⟩, _, hR⟩ hc' =>
        detTB_toBlockExitsTouched (spqr_eval_detTB (spec := spec) (M := M) hw sp dst (oP + la)
          (c.data.regs regFp) (c.data.regs regHp) hb c.queries (c.data.regs xF) c.data.mem
          (a.eval ρ) hblk (by omega) hbh hfit hR) T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc')

@[expose] def spqrOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (_sp : SpqrSpec enc o) : InlineOp O o where
  code := codeSpqr w; len := fun la => la + 111; req := opReq; x := fun _ => spqrExtra

end Entry

section Table

set_option linter.unusedSimpArgs false in
private theorem wideSum_spqrFin {N w dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 111 ≤ N) : wideSum N (spqrFin w dst o) ≤ 62 := by
  have _ := hw; widesum_auto

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def spqrAssembleMsgSpec :
    SpqrSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) AtomicPureOp.spqrAssembleMsg where
  b₁ := .u64; b₂ := .u32; b₃ := .bytes 64; c := .bytes 32; epOf := id; idxOf := id; sfxOf := id
  hdom := rfl; hcod := rfl; enc₁ := fun _ => rfl; enc₂ := fun _ => rfl; enc₃ := fun _ => rfl
  eval_eq := fun ⟨ep, idx, sfx⟩ => by
    show BitCodec.encode ((encode_varint (idx.zeroExtend 64) (encode_varint ep [1#8]) ++
      sfx.take 64).take 96) = _
    simp only [encode_varint]
    have h1 := (encodeVarintLoop_facts ep).1.2; have h2 := (encodeVarintLoop_u32_facts idx).1.2
    have htk := List.length_take_le 64 sfx
    rw [List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)]
    simp [List.append_assoc, castB3]

@[expose] def atomicSpqrAssembleTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrAssembleMsg => some (spqrOp w (spqrAssembleMsgSpec ℓ Pt))
  | _ => none

theorem atomicSpqrAssembleTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrAssembleTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h; cases o with
  | spqrAssembleMsg => cases h; exact fun _ _ a ga la ra Xa hA => gen_spqr hw (spqrAssembleMsgSpec ℓ Pt) a ga la ra Xa hA
  | _ => cases h

theorem atomicSpqrAssembleTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrAssembleTbl ℓ Pt w) := by
  intro o io h; cases o with
  | spqrAssembleMsg => cases h; exact fun _ _ a ga la ra Xa hA => gen_spqr_OKT hw (spqrAssembleMsgSpec ℓ Pt) a ga la ra Xa hA
  | _ => cases h

theorem atomicSpqrAssembleTbl_covers_spqrAssembleMsg (w : Nat) :
    (atomicSpqrAssembleTbl ℓ Pt w).Covers AtomicPureOp.spqrAssembleMsg :=
  Option.some_ne_none _

theorem atomicSpqrAssembleTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicSpqrAssembleTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 111 N (fun _ => 62) where
  x_le o io h v := by
    cases o with
    | spqrAssembleMsg =>
      cases h; show spqrExtra ≤ 1377 * 6 + 1377 * s AtomicPureOp.spqrAssembleMsg v
      unfold spqrExtra; omega
    | _ => cases h
  req_le o io h ra := by
    cases o with | spqrAssembleMsg => cases h; show max 2 (ra + 1) ≤ ra + 7; omega | _ => cases h
  len_le o io h la := by
    cases o with | spqrAssembleMsg => cases h; exact le_rfl | _ => cases h
  genW o io h ga la ra La hA := by
    cases o with
    | spqrAssembleMsg =>
      cases h; rw [Nat.add_comm]
      exact genW_un hA (fun _ dst oF hd ho => ⟨spqrFin_length w dst oF, wideSum_spqrFin hw hN hwN (by omega) ho⟩) le_rfl
    | _ => cases h

end Table

end Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
