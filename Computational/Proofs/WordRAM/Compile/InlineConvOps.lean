/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.FinVal -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `BitVec (8 n) → bytes` conversion entries (lane L1e)

Untrusted. Inline (macro-free) entries for `bv128ToBytes16`, `bv256ToBytes32`, `bv512ToBytes64`,
`bv256ToPbytes32`, `bv512ToPbytes64` via `Templates.ConvFin.convFin` (71 instructions, extra time
`convExtra n = 44 n + 28`, `16 ≤ w`, `≤ 88` wide bits for `n ≤ 64`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineConvOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP wideBits_const FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase uncastDomBase)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length
  encode_bytes_frameF encode_bv_getD encode_bv_length convFin convFin_length convExtra ConvPost
  convFin_det wordsFor_le_self closeCode)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (convLoop cbodyCode fixCode step8Code)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (rdCode wrCode xW xMask xD xP xA xS
  xE xB xF u1 u2)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r)

/-! ## 1. Generic conversion entry -/

section Generic

variable {S : Sig} {O : Ops S}

/-- Cast `tc.denote → S.den c` along `tc = .base c`. -/
@[expose] def castCodBase {tc : Ty S} {c : S.Base} (h : tc = .base c) (v : tc.denote) : S.den c := by
  cases h; exact v

/-- Specification witness that `o` maps an `8 n`-bit operand blob to `frameF n` of its bits. -/
structure ConvSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  n : Nat
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  len_eq : ∀ x, (enc b x).length = 8 * n
  eval_eq : ∀ x, enc c (castCodBase hcod (O.eval o (uncastDomBase hdom x))) =
    frameF n (fun j => (enc b x).getD j false)

/-- Code of `.op o a` for a `ConvSpec` op: child into `dst + 1`, then `convFin`. -/
@[expose] def codeConv (w n : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => convFin w n dst oF)

private theorem uncast_cast_base {ta : Ty S} {b : S.Base} (h : ta = .base b) (v : ta.denote) :
    uncastDomBase h (castDomBase h v) = v := by cases h; rfl

private theorem repr_cast_base {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.base b) (castDomBase h v) x := by cases h; rfl

private theorem finPost_cast_base {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb dst k : Nat} {tc : Ty S} {c : S.Base} (h : tc = .base c) (v : tc.denote)
    (cc cc' : RAMCfg numRegs) :
    FinPost w enc (.base c) hb dst k (castCodBase h v) cc cc' → FinPost w enc tc hb dst k v cc cc' := by
  cases h; exact id

/-- **`GenOK` for `codeConv`** (every `B`; needs `16 ≤ w`). -/
theorem gen_conv {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (hw : 16 ≤ w) (o : O.Op) (sp : ConvSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeConv w sp.n ga la) (la + 71) (opReq ra)
      (fun ρ => Xa ρ + convExtra sp.n) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeConv, codeUn, List.length_append, hlA, convFin_length],
    fun ρ => tA ρ + convExtra sp.n,
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeConv, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 71 tA (fun _ => convExtra sp.n)
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    fun ρ hb_base {ι} {spec} _ _ => ?_
  let x : S.den sp.b := castDomBase sp.hdom (a.eval ρ)
  obtain ⟨g, hg⟩ := convFin_det (spec := spec) (w := w) (M := M) (p := p)
    sp.n (enc sp.b x) (sp.len_eq x) hb_base dst room (oP + la) (by omega) hw
    (blk_r la hblk (hlA offs (dst + 1) oP))
  have hval : enc sp.c (castCodBase sp.hcod ((Expr.op o a).eval ρ)) =
      frameF sp.n (fun j => (enc sp.b x).getD j false) := by
    have hev : uncastDomBase sp.hdom x = a.eval ρ := uncast_cast_base sp.hdom (a.eval ρ)
    show enc sp.c (castCodBase sp.hcod (O.eval o (a.eval ρ))) = _; rw [← hev]; exact sp.eval_eq x
  refine ⟨g, hg.mono' (fun c ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ =>
      ⟨⟨hw', hb0, hbh, hfit⟩, ((repr_cast_base sp.hdom (a.eval ρ) _).mp hR).2.2⟩)
    (fun c _ ⟨⟨_, _, hb0, _, hbh, hfit, _⟩, _, _⟩ ⟨hq, hfp, hhp, hmem, hdst, hblob⟩ => ⟨hq, ?_⟩) le_rfl⟩
  have hWl := wordsFor_le_self (w := w) (L := 9 * sp.n + 1) (by omega)
  refine finPost_cast_base sp.hcod ((Expr.op o a).eval ρ) c (g c)
    ⟨hfp, by rw [hhp]; omega, by rw [hhp]; unfold convExtra; omega, hmem, ?_⟩
  show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb_base _ _ _
  rw [hdst, hval, frameF_length]; unfold convExtra at hfit
  exact ⟨by omega, fits_mono hfit (by omega), hblob⟩

end Generic

/-! ## 2. Wide-field accounting -/

section Wide

theorem bits_le_ten {v : Nat} (h : v < 1024) : bits v ≤ 10 := by
  unfold bits
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega : v ≠ 0) (show v < 2 ^ 10 by omega); omega

theorem wideSum_append_small {N : Nat} (hN : 15 ≤ N) {a b : List (RAMInstr numRegs)}
    (ha : SmallP N a) : wideSum N (a ++ b) = wideSum N b := by
  rw [wideSum_append, wideSum_of_smallP hN ha, Nat.zero_add]

theorem sp_convTail {N dst oF : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : oF + 71 ≤ N) :
    SmallP N ([.const xS 0, .const xP 0] ++ (convLoop (oF + 24) ++ closeCode dst)) := by smallp_auto

/-- `convFin` carries at most four wide constants, each `< 1024` for `n ≤ 64`: `≤ 88` wide bits. -/
theorem wideSum_convFin {N w n dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w)
    (hn : n ≤ 64) (hd : dst ≤ N) (ho : oF + 71 ≤ N) :
    wideSum N (convFin w n dst oF) ≤ 88 := by
  have hWl := wordsFor_le_self (w := w) (L := 9 * n + 1) hw
  have _ := bits_le_ten (v := 9 * n + 1) (by omega)
  have _ := bits_le_ten (v := wordsFor w (9 * n + 1) + 1) (by omega)
  have _ := bits_le_ten (v := 511) (by decide)
  have _ := bits_le_ten (v := 8 * n) (by omega)
  widesum_auto

theorem finW_conv {N w n : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w) (hn : n ≤ 64) :
    FinW N (fun _ dst oF => convFin w n dst oF) 71 2 88 :=
  fun _ dst oF hd ho => ⟨convFin_length w n dst oF, wideSum_convFin hN hwN hw hn (by omega) ho⟩

theorem genW_conv {N w n : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w) (hn : n ≤ 64)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeConv w n ga la) (la + 71) (opReq ra) (La + 88) :=
  genW_un hA (finW_conv hN hwN hw hn) le_rfl

end Wide

/-! ## 3. Encoding lemmas & table -/

section Table

open CryptoVerification.E2E (ofU8 toU8)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8 encode_toU8)

theorem encode_ofFn_extract {k : Nat} (v : BitVec k) (n : Nat) :
    BitCodec.encode (List.ofFn fun j : Fin n => v.extractLsb' (8 * j.val) 8) =
      frameF n (fun j => (BitCodec.encode v).getD j false) := by
  simpa using encode_bytes_frameF (List.ofFn fun j : Fin n => v.extractLsb' (8 * j.val) 8)
    (fun j => (BitCodec.encode v).getD j false) fun j hj i hi => by
      rw [List.getElem_ofFn, BitVec.getLsbD_extractLsb', ← encode_bv_getD]; simp [hi]

theorem ofU8_word256ToBytes (v : BitVec 256) :
    ofU8 (SignalPqxdh.word256ToBytes v) =
      List.ofFn fun j : Fin 32 => v.extractLsb' (8 * j.val) 8 := by
  unfold SignalPqxdh.word256ToBytes ofU8; rw [List.map_ofFn]
  congr 1; funext j; exact BitVec.eq_of_toNat_eq (by simp [BitVec.extractLsb'_toNat])

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def convOp {S : Sig} {O : Ops S} (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : ConvSpec enc o) : InlineOp O o :=
  ⟨codeConv w sp.n, fun la => la + 71, opReq, fun _ => convExtra sp.n⟩

theorem convOp_OK {S : Sig} {O : Ops S} (w B : Nat) (hw : 16 ≤ w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : ConvSpec enc o) :
    (convOp w sp).OK w enc B :=
  fun _ _ a ga la ra Xa hA => gen_conv hw o sp a ga la ra Xa hA

@[expose] def bv128ToBytes16Spec : ConvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .bv128ToBytes16 :=
  ⟨.bv128, .bytes 16, 16, rfl, rfl, encode_bv_length (k := 128), fun x => encode_ofFn_extract (k := 128) x 16⟩

@[expose] def bv256ToBytes32Spec : ConvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .bv256ToBytes32 :=
  ⟨.bv256, .bytes 32, 32, rfl, rfl, encode_bv_length (k := 256), fun x => encode_ofFn_extract (k := 256) x 32⟩

@[expose] def bv512ToBytes64Spec : ConvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .bv512ToBytes64 :=
  ⟨.bv512, .bytes 64, 64, rfl, rfl, encode_bv_length (k := 512), fun x => encode_ofFn_extract (k := 512) x 64⟩

@[expose] def bv256ToPbytes32Spec : ConvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .bv256ToPbytes32 :=
  ⟨.bv256, .pbytes 32, 32, rfl, rfl, encode_bv_length (k := 256), fun x => by
    show BitCodec.encode (SignalPqxdh.word256ToBytes x) = _
    rw [← encode_ofU8, ofU8_word256ToBytes]; exact encode_ofFn_extract (k := 256) x 32⟩

@[expose] def bv512ToPbytes64Spec : ConvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .bv512ToPbytes64 :=
  ⟨.bv512, .pbytes 64, 64, rfl, rfl, encode_bv_length (k := 512), fun x => by
    show BitCodec.encode (toU8 (CryptoVerification.LibsignalSpqrV1.coinBytes x)) = _
    rw [encode_toU8]; exact encode_ofFn_extract (k := 512) x 64⟩

/-- **Inline conversion table.** -/
@[expose] def atomicConvTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bv128ToBytes16 => some (convOp w (bv128ToBytes16Spec ℓ Pt))
  | .bv256ToBytes32 => some (convOp w (bv256ToBytes32Spec ℓ Pt))
  | .bv512ToBytes64 => some (convOp w (bv512ToBytes64Spec ℓ Pt))
  | .bv256ToPbytes32 => some (convOp w (bv256ToPbytes32Spec ℓ Pt))
  | .bv512ToPbytes64 => some (convOp w (bv512ToPbytes64Spec ℓ Pt))
  | _ => none

theorem atomicConvTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicConvTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := fun o _ h => by
  cases o <;> simp only [atomicConvTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; exact convOp_OK w B hw _)

theorem atomicConvTbl_covers_bv128ToBytes16 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv128ToBytes16 := by simp [InlineTbl.Covers, atomicConvTbl]
theorem atomicConvTbl_covers_bv256ToBytes32 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv256ToBytes32 := by simp [InlineTbl.Covers, atomicConvTbl]
theorem atomicConvTbl_covers_bv512ToBytes64 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv512ToBytes64 := by simp [InlineTbl.Covers, atomicConvTbl]
theorem atomicConvTbl_covers_bv256ToPbytes32 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv256ToPbytes32 := by simp [InlineTbl.Covers, atomicConvTbl]
theorem atomicConvTbl_covers_bv512ToPbytes64 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv512ToPbytes64 := by simp [InlineTbl.Covers, atomicConvTbl]

theorem atomicConvTbl_bnd (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicConvTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) where
  x_le o _ h _ := by
    cases o <;> simp only [atomicConvTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; exact le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _))
  req_le o _ h ra := by
    cases o <;> simp only [atomicConvTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; show max 2 (ra + 1) ≤ ra + 7; omega)
  len_le o _ h _ := by
    cases o <;> simp only [atomicConvTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; exact le_rfl)
  genW o _ h ga la ra La hA := by
    cases o <;> simp only [atomicConvTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; rw [Nat.add_comm]; exact genW_conv hN hwN (by omega) (Nat.le_of_ble_eq_true rfl) ga la ra La hA)

end Table

end Computational.Proofs.WordRAM.Compile.InlineConvOps
