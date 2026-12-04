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
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `spqrAssembleMsg` entry (lane L1c)

Untrusted. Inline (macro-free) entry for `AtomicPureOp.spqrAssembleMsg` (`(ep, (idx, sfx)) ↦
(encode_varint (idx.zeroExtend 64) (encode_varint ep [1#8]) ++ sfx.take 64).take 96`, `cost = 6`).
It compiles to the operand code followed by `Templates.SpqrAssemble.spqrFin` (111 instructions,
worst-case extra time `spqrExtra = 4000 ≤ 1377 · 6`, `64 ≤ w`).

* `encodeVarintLoop_facts`, `spqrAssembleMsg_eval_eq`: byte/length characterization of
  `LibsignalSpqrV1.encodeVarintLoop` (`1 ≤ len ≤ 10`, `vbyte` match) and no-op `.take 96`.
* `SpqrSpec enc o`, `gen_spqr` (`GenOK`, every `M`, every `B`), `wideSum_spqrFin` (`≤ 62` wide
  bits), `genW_spqr`.
* `atomicSpqrAssembleTbl ℓ Pt w`: `atomicSpqrAssembleTbl_OK` (`64 ≤ w`),
  `atomicSpqrAssembleTbl_covers_spqrAssembleMsg`, `atomicSpqrAssembleTbl_bnd` (`TblBnd` with time
  `1377 cost + 1377 s` for every `s`, window `+7`, length `+111`, constant `62` wide bits).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop encode_varint)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP wideBits_const FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase bits_le_ten
  wideSum_append_small)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (det_lift finPost_of_tail)
open Computational.Proofs.WordRAM.Compile.InlineBytesAppend (bits_le_eight)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (rdCode wrCode xW xMask xD xP xA xS xE
  xB xF u1 u2 u3 u4 u5)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode spqrPro spqrPro1 spqrPro2
  sfxArm varPre p0End p1End lastIte varMid varPost varArm dispIte wrStep wrTail spqrBody spqrLoop
  spqrClose spqrFin spqrExtra spqrFin_length spqr_det)

/-! ## 1. `LibsignalSpqrV1.encodeVarintLoop` facts -/

section VarintFacts

private theorem or_128_fin : ∀ r : Fin 128, (128 : Nat) ||| r.val = r.val + 128 := by decide

private theorem low7_toNat (a : BitVec 64) :
    ((a &&& 0x7f#64).truncate 8).toNat = a.toNat % 128 := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show (0x7f#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl, and_two_pow_sub_one]
  have : a.toNat % 2 ^ 7 < 128 := Nat.mod_lt _ (by norm_num)
  omega

private theorem hi7_toNat (a : BitVec 64) :
    (0x80#8 ||| (a &&& 0x7f#64).truncate 8).toNat = a.toNat % 128 + 128 := by
  rw [BitVec.toNat_or, low7_toNat]
  exact or_128_fin ⟨a.toNat % 128, Nat.mod_lt _ (by norm_num)⟩

private theorem shr7_toNat (a : BitVec 64) : (a >>> 7).toNat = a.toNat / 128 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Byte / length invariants of `LibsignalSpqrV1.encodeVarintLoop` needed by `spqr_det`. -/
@[expose] def SpqrVF (bs : List (BitVec 8)) (n : Nat) : Prop :=
  (1 ≤ bs.length ∧ bs.length ≤ 10) ∧
  (∀ j (hj : j < bs.length), (bs[j]'hj).toNat = vbyte n j) ∧
  n / 128 ^ (bs.length - 1) < 128 ∧
  (∀ i, i + 1 < bs.length → 128 ≤ n / 128 ^ i)

private theorem encodeVarintLoop_go :
    ∀ (fuel : Nat) (a : BitVec 64), 1 ≤ fuel → a.toNat < 128 ^ fuel →
      (1 ≤ (encodeVarintLoop fuel a).length ∧ (encodeVarintLoop fuel a).length ≤ fuel) ∧
      (∀ j (hj : j < (encodeVarintLoop fuel a).length),
        ((encodeVarintLoop fuel a)[j]'hj).toNat = vbyte a.toNat j) ∧
      a.toNat / 128 ^ ((encodeVarintLoop fuel a).length - 1) < 128 ∧
      (∀ i, i + 1 < (encodeVarintLoop fuel a).length → 128 ≤ a.toNat / 128 ^ i)
  | 0, _, hf, _ => by omega
  | f + 1, a, _, ha => by
    simp only [encodeVarintLoop]
    split
    · rename_i hlt
      rw [BitVec.lt_def] at hlt
      have hlt' : a.toNat < 128 := hlt
      refine ⟨⟨by simp, by simp⟩, fun j hj => ?_, by simpa using hlt', fun i hi => by simp at hi⟩
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [List.getElem_cons_zero, low7_toNat, vbyte, Nat.pow_zero, Nat.div_one,
        Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hlt']
      omega
    · rename_i hge
      rw [BitVec.lt_def] at hge
      have hge' : 128 ≤ a.toNat := by simpa using hge
      have hf1 : 1 ≤ f := by
        rcases f with _ | f'
        · simp only [Nat.zero_add, Nat.pow_one] at ha; omega
        · omega
      have hshr_lt : (a >>> 7).toNat < 128 ^ f := by
        rw [shr7_toNat]
        rw [Nat.pow_succ] at ha
        omega
      obtain ⟨⟨h1, hle⟩, hb, hlast, hcont⟩ := encodeVarintLoop_go f (a >>> 7) hf1 hshr_lt
      rw [shr7_toNat] at hb hlast hcont
      refine ⟨⟨by simp, by simp; omega⟩, fun j hj => ?_, ?_, fun i hi => ?_⟩
      · rcases j with _ | j
        · simp only [List.getElem_cons_zero, hi7_toNat, vbyte, Nat.pow_zero, Nat.div_one,
            Nat.zero_add, Nat.pow_one]
          omega
        · simp only [List.getElem_cons_succ]
          rw [← vbyte_succ]
          exact hb j (by simp only [List.length_cons] at hj; omega)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        obtain ⟨m, hm⟩ : ∃ m, (encodeVarintLoop f (a >>> 7)).length = m + 1 :=
          ⟨(encodeVarintLoop f (a >>> 7)).length - 1, by omega⟩
        rw [hm, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hm] at hlast
        simpa using hlast
      · simp only [List.length_cons] at hi
        rcases i with _ | i
        · simp only [Nat.pow_zero, Nat.div_one]; exact hge'
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          exact hcont i (by omega)

theorem encodeVarintLoop_facts (a : BitVec 64) :
    SpqrVF (encodeVarintLoop MAX_VARINT_BYTES_LEN a) a.toNat :=
  encodeVarintLoop_go 10 a (by decide) (lt_trans a.isLt (by decide))

theorem zeroExtend_u32_toNat (idx : BitVec 32) : (idx.zeroExtend 64).toNat = idx.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans idx.isLt (by decide))]

theorem encodeVarintLoop_u32_facts (idx : BitVec 32) :
    SpqrVF (encodeVarintLoop MAX_VARINT_BYTES_LEN (idx.zeroExtend 64)) idx.toNat := by
  rw [← zeroExtend_u32_toNat idx]
  exact encodeVarintLoop_facts (idx.zeroExtend 64)

theorem spqrAssembleMsg_eval_eq (ep : BitVec 64) (idx : BitVec 32) (sfx : List (BitVec 8)) :
    (encode_varint (idx.zeroExtend 64) (encode_varint ep [1#8]) ++ sfx.take 64).take 96 =
      (1#8 : BitVec 8) :: (encodeVarintLoop MAX_VARINT_BYTES_LEN ep ++
        encodeVarintLoop MAX_VARINT_BYTES_LEN (idx.zeroExtend 64) ++ sfx.take 64) := by
  simp only [encode_varint]
  have h1 := (encodeVarintLoop_facts ep).1.2
  have h2 := (encodeVarintLoop_u32_facts idx).1.2
  have htk : (sfx.take 64).length ≤ 64 := List.length_take_le _ _
  rw [List.take_of_length_le]
  · simp [List.append_assoc]
  · simp only [List.length_append, List.length_singleton]; omega

end VarintFacts

/-! ## 2. Generic entry -/

section Entry

variable {S : Sig} {O : Ops S}

/-- Cast `ta.denote → S.den b₁ × (S.den b₂ × S.den b₃)` along nested product of base sorts. -/
@[expose] def castB3 {ta : Ty S} {b₁ b₂ b₃ : S.Base}
    (h : ta = .prod (.base b₁) (.prod (.base b₂) (.base b₃))) (v : ta.denote) :
    S.den b₁ × (S.den b₂ × S.den b₃) := by
  cases h; exact v

private theorem repr_cast_b3 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ b₃ : S.Base}
    (h : ta = .prod (.base b₁) (.prod (.base b₂) (.base b₃))) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔
      Repr w enc hb hp mem (.prod (.base b₁) (.prod (.base b₂) (.base b₃))) (castB3 h v) x := by
  cases h; rfl

/-- Generic witness that `o` has the `spqrAssembleMsg` semantics. -/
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
  eval_eq : ∀ v,
    let u := castB3 hdom v
    enc c (castCodBase hcod (O.eval o v)) =
      BitCodec.encode ((1#8 : BitVec 8) ::
        (encodeVarintLoop MAX_VARINT_BYTES_LEN (epOf u.1) ++
         encodeVarintLoop MAX_VARINT_BYTES_LEN ((idxOf u.2.1).zeroExtend 64) ++
         (sfxOf u.2.2).take 64))

@[expose] def codeSpqr (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrFin w dst oF)

/-- **`GenOK` for `codeSpqr`** (every `M`, every `B`; needs `64 ≤ w`). -/
theorem gen_spqr {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} {Γ : List (Ty S)} (hw : 64 ≤ w) (sp : SpqrSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeSpqr w ga la) (la + 111) (opReq ra)
      (fun ρ => Xa ρ + spqrExtra) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by
      simp only [codeSpqr, codeUn, List.length_append, hlA, spqrFin_length],
    fun ρ => tA ρ + spqrExtra,
    fun ρ => by
      have hA' := hbA ρ
      simp only [Expr.cost, Nat.mul_add]
      omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom
  simp only [codeSpqr, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hlenA : (ga offs (dst + 1) oP).length = la := hlA offs (dst + 1) oP
  have hblkF : BlockAt p (oP + la) (spqrFin w dst (oP + la)) := hlenA ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 111
    tA (fun _ => spqrExtra)
    (by omega) hAok (fun _ h => h.1) (fun ρ hb {ι} {spec} _ _ => ?_)
  refine det_lift _ _ (fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, hFP, -, hR⟩ := hex
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hFP
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  obtain ⟨-, -, hvp, hRepEp, -, -, hv2p, hRepIdx, -, hfSfx, hbSfx⟩ :=
    (repr_cast_b3 sp.hdom (a.eval ρ) _).mp hR
  set u := castB3 sp.hdom (a.eval ρ)
  set ep := sp.epOf u.1
  set idx := sp.idxOf u.2.1
  set sfx := sp.sfxOf u.2.2
  obtain ⟨hEpP, hrEp⟩ := blob_word (by decide) hw (sp.enc₁ u.1) hRepEp
  obtain ⟨hIdxP, hrIdx⟩ := blob_word (by decide) (by omega : 32 ≤ w) (sp.enc₂ u.2.1) hRepIdx
  rw [sp.enc₃ u.2.2, enc_len] at hfSfx
  rw [sp.enc₃ u.2.2] at hbSfx
  obtain ⟨hN1, hb1, h10, h1S⟩ := encodeVarintLoop_facts ep
  obtain ⟨hN2, hb2, h20, h2S⟩ := encodeVarintLoop_u32_facts idx
  set bs₁ := encodeVarintLoop MAX_VARINT_BYTES_LEN ep
  set bs₂ := encodeVarintLoop MAX_VARINT_BYTES_LEN (idx.zeroExtend 64)
  obtain ⟨g, hg⟩ := spqr_det (spec := spec) (w := w) (M := M) (p := p) dst (oP + la) hblkF
    fp hp hb (m0 (fp + (dst + 1))) (m0 (m0 (fp + (dst + 1)) + 1))
    (m0 (m0 (fp + (dst + 1)))) (m0 (m0 (m0 (fp + (dst + 1)) + 1)))
    (m0 (m0 (m0 (fp + (dst + 1)) + 1) + 1)) m0 q0 f0 ep idx bs₁ bs₂ sfx hw
    rfl rfl rfl rfl rfl hvp hv2p hEpP hIdxP hrEp hrIdx hbSfx (by omega) hbh hfSfx hfit
    hN1 hb1 h10 h1S hN2 hb2 h20 h2S
  refine ⟨g, hg.mono' (fun c hc => hc) (fun c _ hc hT => ?_) le_rfl⟩
  set out := (1#8 : BitVec 8) :: (bs₁ ++ bs₂ ++ sfx.take 64)
  have hout_le : out.length ≤ 85 := by
    have htk : (sfx.take 64).length ≤ 64 := List.length_take_le _ _
    simp only [out, List.length_cons, List.length_append]
    omega
  have hev : enc sp.c (castCodBase sp.hcod (O.eval o (a.eval ρ))) = BitCodec.encode out :=
    sp.eval_eq (a.eval ρ)
  have hfit' := hfit
  unfold spqrExtra at hfit' ⊢
  exact finPost_of_tail sp.hcod _ hev (by rw [enc_len]) (by omega) (by omega) hb0 hbh
    (fits_mono hfit' (by omega)) hc hT

end Entry

/-! ## 3. Wide-field accounting -/

section Wide

set_option linter.unusedSimpArgs false

/-- `spqrFin` carries three wide constants (`576`, `511`, `128`): at most `62` wide bits. -/
theorem wideSum_spqrFin {N w dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 111 ≤ N) :
    wideSum N (spqrFin w dst o) ≤ 62 := by
  have _ := hw; widesum_auto

theorem finW_spqr {N w : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => spqrFin w dst oF) 111 2 62 := by
  intro _ dst oF hd ho
  exact ⟨spqrFin_length w dst oF, wideSum_spqrFin hw hN hwN (by omega) ho⟩

theorem genW_spqr {N w : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeSpqr w ga la) (la + 111) (opReq ra) (La + 62) :=
  genW_un hA (finW_spqr hw hN hwN) le_rfl

end Wide

/-! ## 4. The `spqrAssembleMsg` table -/

section Table

variable {S : Sig} {O : Ops S}

/-- Inline entry of a `SpqrSpec` op. -/
@[expose] def spqrOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (_sp : SpqrSpec enc o) : InlineOp O o where
  code := codeSpqr w
  len := fun la => la + 111
  req := opReq
  x := fun _ => spqrExtra

theorem spqrOp_OK (w B : Nat) (hw : 64 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : SpqrSpec enc o) : (spqrOp w sp).OK w enc B :=
  fun _M _Γ a ga la ra Xa hA => gen_spqr hw sp a ga la ra Xa hA

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def spqrAssembleMsgSpec :
    SpqrSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _)
      AtomicPureOp.spqrAssembleMsg where
  b₁ := .u64
  b₂ := .u32
  b₃ := .bytes 64
  c := .bytes 32
  epOf := id
  idxOf := id
  sfxOf := id
  hdom := rfl
  hcod := rfl
  enc₁ := fun _ => rfl
  enc₂ := fun _ => rfl
  enc₃ := fun _ => rfl
  eval_eq := fun v => by
    obtain ⟨ep, idx, sfx⟩ := v
    show BitCodec.encode ((encode_varint (idx.zeroExtend 64) (encode_varint ep [1#8]) ++
        sfx.take 64).take 96) = _
    rw [spqrAssembleMsg_eval_eq]
    rfl

/-- **Inline `spqrAssembleMsg` table.** -/
@[expose] def atomicSpqrAssembleTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrAssembleMsg => some (spqrOp w (spqrAssembleMsgSpec ℓ Pt))
  | _ => none

theorem atomicSpqrAssembleTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrAssembleTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicSpqrAssembleTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact spqrOp_OK w B hw _

theorem atomicSpqrAssembleTbl_covers_spqrAssembleMsg (w : Nat) :
    (atomicSpqrAssembleTbl ℓ Pt w).Covers AtomicPureOp.spqrAssembleMsg := by
  simp [InlineOps.InlineTbl.Covers, atomicSpqrAssembleTbl]

/-- **Static bounds of `atomicSpqrAssembleTbl`** (`TblBnd`): time `1377 cost + 1377 s` (`4000 ≤
1377 · 6 = 8262` for every `s`), window `+7`, length `+111`, constant `62` wide bits. -/
theorem atomicSpqrAssembleTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicSpqrAssembleTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 111 N (fun _ => 62) where
  x_le o io h v := by
    cases o <;> simp only [atomicSpqrAssembleTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hc : (atomicPureOps ℓ Pt).cost AtomicPureOp.spqrAssembleMsg = 6 := rfl
    show spqrExtra ≤ 1377 * (atomicPureOps ℓ Pt).cost AtomicPureOp.spqrAssembleMsg +
      1377 * s AtomicPureOp.spqrAssembleMsg v
    rw [hc]
    unfold spqrExtra
    omega
  req_le o io h ra := by
    cases o <;> simp only [atomicSpqrAssembleTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; show max 2 (ra + 1) ≤ ra + 7; omega
  len_le o io h la := by
    cases o <;> simp only [atomicSpqrAssembleTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact le_rfl
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicSpqrAssembleTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [Nat.add_comm]
    exact genW_spqr hw hN hwN ga la ra La hA

end Table

end Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
