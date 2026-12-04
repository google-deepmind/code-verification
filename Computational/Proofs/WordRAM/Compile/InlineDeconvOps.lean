/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `bytes → BitVec (8 n)` / key conversion entries (lane L1e)

Untrusted. Inline (macro-free) entries for `bytesToBv128`, `bytesToBv256`, `pbytesToBv256`,
`idKeyOfPbytes`, `pkOfPbytes` (`deconvFin`, 71 instructions, `convExtra n = 44 n + 28`, `16 ≤ w`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineDeconvOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase uncastDomBase)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase bits_le_ten)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length convExtra wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length
  deconvFin deconvFin_length deconvFin_det)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r)

/-! ## 1. Generic unframing entry -/

section Generic

variable {S : Sig} {O : Ops S}

structure DeconvSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  n : Nat
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  src : S.den b → List (BitVec 8)
  enc_src : ∀ x, enc b x = BitCodec.encode (src x)
  eval_eq : ∀ x, enc c (castCodBase hcod (O.eval o (uncastDomBase hdom x))) = deframe n (src x)

@[expose] def codeDeconv (w n : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => deconvFin w n dst oF)

private theorem uncast_cast_base {ta : Ty S} {b : S.Base} (h : ta = .base b) (v : ta.denote) :
    uncastDomBase h (castDomBase h v) = v := by cases h; rfl

private theorem repr_cast_base {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.base b) (castDomBase h v) x := by cases h; rfl

private theorem finPost_cast_base {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb dst k : Nat} {tc : Ty S} {c : S.Base} (h : tc = .base c) (v : tc.denote) (cc cc' : RAMCfg numRegs) :
    FinPost w enc (.base c) hb dst k (castCodBase h v) cc cc' → FinPost w enc tc hb dst k v cc cc' := by cases h; exact id

theorem gen_deconv {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (hw : 16 ≤ w) (o : O.Op) (sp : DeconvSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeDeconv w sp.n ga la) (la + 71) (opReq ra)
      (fun ρ => Xa ρ + convExtra sp.n) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeDeconv, codeUn, List.length_append, hlA, deconvFin_length],
    fun ρ => tA ρ + convExtra sp.n, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeDeconv, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 71 tA (fun _ => convExtra sp.n)
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  let x : S.den sp.b := castDomBase sp.hdom (a.eval ρ)
  obtain ⟨g, hg⟩ := deconvFin_det (spec := spec) (w := w) (M := M) (p := p)
    sp.n (sp.src x) hb_base dst room (oP + la) (by omega) hw (blk_r la hblk (hlA offs (dst + 1) oP))
  have hval : enc sp.c (castCodBase sp.hcod ((Expr.op o a).eval ρ)) = deframe sp.n (sp.src x) := by
    have hev : uncastDomBase sp.hdom x = a.eval ρ := uncast_cast_base sp.hdom (a.eval ρ)
    change enc sp.c (castCodBase sp.hcod (O.eval o (a.eval ρ))) = _; rw [← hev]; exact sp.eval_eq x
  refine ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => by
      obtain ⟨_, _, hBlob⟩ := (repr_cast_base sp.hdom (a.eval ρ) _).mp hR
      rw [sp.enc_src x] at hBlob; exact ⟨⟨hw', hb0, hbh, hfit⟩, hBlob⟩)
    (fun c _ ⟨⟨_, _, hb0, _, hbh, hfit, _⟩, _, _⟩ ⟨hq, hfp, hhp, hmem, hdst, hblob⟩ => ?_) le_rfl⟩
  have hWl := wordsFor_le_self (w := w) (L := 8 * sp.n) (by omega)
  refine ⟨hq, finPost_cast_base sp.hcod ((Expr.op o a).eval ρ) c (g c) ⟨hfp, by rw [hhp]; omega, by rw [hhp]; unfold convExtra; omega, hmem, ?_⟩⟩
  show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb_base _ _ _
  rw [hdst, hval]; unfold convExtra at hfit
  exact ⟨by omega, fits_mono hfit (by rw [deframe_length]; omega), hblob⟩

end Generic

/-! ## 2. Wide-field accounting -/

section Wide

private theorem wideSum_deconvFin {N w n dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w)
    (hn : n ≤ 64) (hd : dst ≤ N) (ho : oF + 71 ≤ N) : wideSum N (deconvFin w n dst oF) ≤ 88 := by
  have _ := wordsFor_le_self (w := w) (L := 8 * n) hw
  have _ := bits_le_ten (v := 8 * n) (by omega)
  have _ := bits_le_ten (v := wordsFor w (8 * n) + 1) (by omega)
  have _ := bits_le_ten (v := 511) (by omega)
  widesum_auto

theorem genW_deconv {N w n : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w) (hn : n ≤ 64)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeDeconv w n ga la) (la + 71) (opReq ra) (La + 88) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨deconvFin_length w n dst oF, wideSum_deconvFin hN hwN hw hn (by omega) ho⟩) le_rfl

end Wide

/-! ## 3. Encoding lemmas -/

section Enc

theorem dB_cons (b : BitVec 8) (l : List (BitVec 8)) (t : Nat) :
    dB (b :: l) t = if t < 8 then b.getLsbD t else dB l (t - 8) := by
  unfold dB; split
  · rename_i h; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
  · rename_i h; obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    rw [Nat.add_div_right _ (by norm_num), Nat.add_mod_right, Nat.add_sub_cancel]; simp [List.getD_eq_getElem?_getD]

theorem foldr_pack_getLsbD (W : Nat) (bs : List (BitVec 8)) (t : Nat) (ht : t < W) :
    (bs.foldr (fun (b : BitVec 8) (acc : BitVec W) => (acc <<< 8) ||| b.zeroExtend W) (0 : BitVec W)).getLsbD t = dB bs t := by
  induction bs generalizing t with
  | nil => simp [dB]
  | cons b l ih =>
    rw [dB_cons, List.foldr_cons, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h8 : t < 8
    · simp [h8, ht]
    · rw [ih (t - 8) (by omega)]; simp [h8, ht, BitVec.getLsbD_of_ge b t (by omega)]

theorem encode_bv_deframe {W : Nat} (n : Nat) (hW : W = 8 * n) (v : BitVec W)
    (bs : List (BitVec 8)) (h : ∀ t, t < W → v.getLsbD t = dB bs t) :
    BitCodec.encode v = deframe n bs :=
  List.ext_getElem (by rw [encode_bv_length, deframe_length, hW]) fun i h1 _ => by
    change (List.ofFn fun (j : Fin W) => v.getLsbD j.val)[i]'(by simpa using h1) = _
    simp only [deframe, List.getElem_ofFn]; exact h i (by rw [encode_bv_length] at h1; exact h1)

theorem flatMap_encode_deframe (l : List (BitVec 8)) :
    l.flatMap (fun b => BitCodec.encode b) = deframe l.length l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, ih]
    refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
    simp only [deframe, List.getElem_ofFn, dB_cons]
    have hb : (BitCodec.encode b).length = 8 := encode_bv_length b
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by rw [hb]; exact h8)]; simp only [h8, ite_true]
      change (List.ofFn fun (j : Fin 8) => b.getLsbD j.val)[i]'(by simpa using h8) = _; rw [List.getElem_ofFn]
    · rw [List.getElem_append_right (by rw [hb]; omega)]; simp only [h8, ite_false, List.getElem_ofFn, hb]

theorem deframe_fit (n : Nat) (l : List (BitVec 8)) :
    deframe n ((l ++ List.replicate n 0#8).take n) = deframe n l := by
  unfold deframe; congr 1; funext t; unfold dB
  have hi : t.val / 8 < n := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true, List.getElem?_append]
  by_cases hl : t.val / 8 < l.length <;> simp [hl, show t.val / 8 - l.length < n by omega]

end Enc

/-! ## 4. The unframing table -/

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

open CryptoVerification.E2E (ofU8 fitVec u8Vec)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8)

@[expose] def deconvOp {S : Sig} {O : Ops S} (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : DeconvSpec enc o) : InlineOp O o where
  code := codeDeconv w sp.n; len := fun la => la + 71; req := opReq; x := fun _ => convExtra sp.n

theorem deconvOp_OK {S : Sig} {O : Ops S} (w B : Nat) (hw : 16 ≤ w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : DeconvSpec enc o) :
    (deconvOp w sp).OK w enc B := fun _ _ a ga la ra Xa hA => gen_deconv hw o sp a ga la ra Xa hA

theorem encode_u8Vec (bs : List UInt8) : BitCodec.encode (u8Vec 32 bs) = deframe 32 (ofU8 bs) := by
  change ((fitVec 32 (ofU8 bs)).toList.flatMap fun b => BitCodec.encode b) = _
  rw [flatMap_encode_deframe]
  change deframe ((ofU8 bs ++ List.replicate 32 0#8).take 32).length ((ofU8 bs ++ List.replicate 32 0#8).take 32) = _
  rw [show ((ofU8 bs ++ List.replicate 32 0#8).take 32).length = 32 by simp, deframe_fit]

@[expose] def bytesToBv128Spec : DeconvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .bytesToBv128 :=
  ⟨.bytes 16, .bv128, 16, rfl, rfl, id, fun _ => rfl, fun x => encode_bv_deframe (W := 128) 16 rfl _ x (foldr_pack_getLsbD 128 x)⟩

@[expose] def bytesToBv256Spec : DeconvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .bytesToBv256 :=
  ⟨.bytes 32, .bv256, 32, rfl, rfl, id, fun _ => rfl, fun x => encode_bv_deframe (W := 256) 32 rfl _ x (foldr_pack_getLsbD 256 x)⟩

@[expose] def pbytesToBv256Spec : DeconvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .pbytesToBv256 :=
  ⟨.pbytes 32, .bv256, 32, rfl, rfl, ofU8, fun x => (encode_ofU8 x).symm, fun x => encode_bv_deframe (W := 256) 32 rfl _ (ofU8 x) (foldr_pack_getLsbD 256 (ofU8 x))⟩

@[expose] def idKeyOfPbytesSpec : DeconvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .idKeyOfPbytes :=
  ⟨.pbytes 32, .idKey, 32, rfl, rfl, ofU8, fun x => (encode_ofU8 x).symm, encode_u8Vec⟩

@[expose] def pkOfPbytesSpec : DeconvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .pkOfPbytes :=
  ⟨.pbytes 32, .pk, 32, rfl, rfl, ofU8, fun x => (encode_ofU8 x).symm, encode_u8Vec⟩

@[expose] def atomicDeconvTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bytesToBv128 => some (deconvOp w (bytesToBv128Spec ℓ Pt))
  | .bytesToBv256 => some (deconvOp w (bytesToBv256Spec ℓ Pt))
  | .pbytesToBv256 => some (deconvOp w (pbytesToBv256Spec ℓ Pt))
  | .idKeyOfPbytes => some (deconvOp w (idKeyOfPbytesSpec ℓ Pt))
  | .pkOfPbytes => some (deconvOp w (pkOfPbytesSpec ℓ Pt))
  | _ => none

theorem atomicDeconvTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicDeconvTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := fun o _ h => by
  cases o <;> simp only [atomicDeconvTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; exact deconvOp_OK w B hw _)

theorem atomicDeconvTbl_covers_bytesToBv128 (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .bytesToBv128 := by simp [InlineTbl.Covers, atomicDeconvTbl]
theorem atomicDeconvTbl_covers_bytesToBv256 (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .bytesToBv256 := by simp [InlineTbl.Covers, atomicDeconvTbl]
theorem atomicDeconvTbl_covers_pbytesToBv256 (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .pbytesToBv256 := by simp [InlineTbl.Covers, atomicDeconvTbl]
theorem atomicDeconvTbl_covers_idKeyOfPbytes (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .idKeyOfPbytes := by simp [InlineTbl.Covers, atomicDeconvTbl]
theorem atomicDeconvTbl_covers_pkOfPbytes (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .pkOfPbytes := by simp [InlineTbl.Covers, atomicDeconvTbl]

theorem atomicDeconvTbl_bnd (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicDeconvTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) where
  x_le o _ h _ := by cases o <;> simp only [atomicDeconvTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; exact le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _))
  req_le o _ h ra := by cases o <;> simp only [atomicDeconvTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; show max 2 (ra + 1) ≤ ra + 7; omega)
  len_le o _ h _ := by cases o <;> simp only [atomicDeconvTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; exact le_rfl)
  genW o _ h ga la ra La hA := by cases o <;> simp only [atomicDeconvTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; rw [Nat.add_comm]; exact genW_deconv hN hwN (by omega) (Nat.le_of_ble_eq_true rfl) ga la ra La hA)

end Table

end Computational.Proofs.WordRAM.Compile.InlineDeconvOps
