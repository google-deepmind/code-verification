/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBvXor  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt  -- proof-setup: allow-public-import

/-!
# Touched-address correctness (`InlineTbl.OKT`) for scalar and word inline op tables

Untrusted, strictly additive sidecar proving `InlineTbl.OKT` for:
* `InlineWordOps` (`copyOp_OKT`, `headOp_lenOp_OKT`, `atomicWordTbl_OKT`)
* `InlineWordOps2` (`wordBlobOp_OKT`, `atomicScalarTbl_OKT`, `atomicScalarEqTbl_OKT`,
  `atomicL1bTbl_OKT`)
* `InlineScalarOps` (`atomicScalarWordTbl_OKT`)
* `InlineBvXor` (`atomicBvXorTbl_OKT`)
* `InlineCheckShortCt` (`atomicCheckShortCtTbl_OKT`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.ScalarAndWord

open _root_.MainSecurity (BitCodec RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ops Ty Expr AtomicPureOp AtomicSort atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs loadSlot storeSlot loadOff storeOff
  alloc constR)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 Src copyFin copyFin_length
  box2 boxFin boxFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.UnaryWord (SameReprSpec HeadSpec WordBlobSpec
  headFin lenOp)
open Computational.Proofs.WordRAM.Compile.Templates.ScalarWord (q6 q7 q8 q9 q10 maskCode ld1Code
  ld2Code boxCode nilBody ltBody addBody subBody)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (copyOp copyOp_OK headOp headOp_OK
  atomicWordTbl head_pbytesLen head_bytesLen sameRepr_pbytesWiden sameRepr_bytesWiden
  sameRepr_pbytesToBytes sameRepr_bytesToPbytes)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (wordBlobOp wordBlobOp_OK
  wordBlob_pu32OfNat wordBlob_u8OfNat wordBlob_u32OfNat wordBlob_u64OfNat
  sameRepr_pu32ToU32 sameRepr_u32ToPu32 atomicScalarTbl atomicScalarEqTbl atomicL1bTbl
  encode_bitVec_length)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (toNatFin toNatFin_length
  ltFinW ltFinW_length addFinW addFinW_length subFinW subFinW_length trunc8FinW trunc8FinW_length
  swOp blob_word atomicScalarWordTbl atomicScalarWordTbl_OK)
open Computational.Proofs.WordRAM.Compile.InlineBvXor (bvXor1Load bvXor1Calc bvXorFin1
  bvXor2Mask bvXor2Ptrs bvXor2Step box3Code bvXorFin2 bvXorFin bvXorLen bvXorFin_length
  atomicBvXorTbl atomicBvXorTbl_OK)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (div_self_ind cscLoadCode cscCalcCode
  checkShortCtFin checkShortCtFin_length bytes_blob_hdr atomicCheckShortCtTbl
  atomicCheckShortCtTbl_OK)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow instrsTouchedBelow_append loadSlot_instrsTouchedBelow
  storeSlot_instrsTouchedBelow framePre_win_lt_hp repr_blob_bounds repr_prod_bounds
  genTouched_un_simple InlineOp.OKT InlineTbl.OKT InlineTbl.orElse_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq (blobEqTbl_OKT)

private theorem copyFin_isSimpleAll (k dst : Nat) : isSimpleAll (copyFin k dst) = true := rfl
private theorem boxFin_isSimpleAll (s0 s1 : Src) (dst : Nat) :
    isSimpleAll (boxFin s0 s1 dst) = true := by cases s0 <;> cases s1 <;> rfl
private theorem headFin_lenOp_isSimpleAll {w : Nat} (dst : Nat) :
    isSimpleAll (headFin (lenOp (w := w)) dst) = true := rfl

private theorem copyFin_instrsTouchedBelow {B : Nat} (k dst : Nat) {c : RAMCfg numRegs}
    (hk : c.data.regs regFp + k < B) (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (copyFin k dst) c := by
  unfold copyFin; rw [instrsTouchedBelow_append]
  exact ⟨loadSlot_instrsTouchedBelow r2 r4 k (by decide) hk,
    storeSlot_instrsTouchedBelow r2 r4 dst (by decide)
      (by simpa [loadSlot, execs, exec, _root_.MainSecurity.RAMData.set, Function.update_apply,
        r2, r4, regFp] using hd)⟩

private theorem boxFin_instrsTouchedBelow {B : Nat} (s0 s1 : Src) (dst : Nat) {c : RAMCfg numRegs}
    (hs0 : match s0 with | .slot k => c.data.regs regFp + k < B | .const _ => True)
    (hs1 : match s1 with | .slot k => c.data.regs regFp + k < B | .const _ => True)
    (hhp : c.data.regs regHp + 1 < B) (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (boxFin s0 s1 dst) c := by
  unfold boxFin; rw [instrsTouchedBelow_append]
  have hb2 : InstrsTouchedBelow B (box2 s0 s1) c ∧ (execs (box2 s0 s1) c).data.regs regFp = c.data.regs regFp := by
    cases s0 <;> cases s1 <;>
      simp only [box2, Src.code, alloc, loadSlot, constR, storeOff, List.cons_append,
        List.nil_append, InstrsTouchedBelow, InstrTouchedBelow, execs, exec,
        _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
        r2, r4, r5, regFp, regHp, Fin.mk.injEq, reduceCtorEq, ↓reduceIte,
        true_and, and_true, Nat.reduceEqDiff] at hs0 hs1 hhp ⊢ <;> omega
  exact ⟨hb2.1, storeSlot_instrsTouchedBelow r5 r4 dst (by decide) (by rw [hb2.2]; exact hd)⟩

private theorem headFin_lenOp_instrsTouchedBelow {w B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hx : c.data.mem (c.data.regs regFp + (dst + 1)) < B)
    (hd0 : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (headFin (lenOp (w := w)) dst) c := by
  unfold headFin lenOp
  simp only [loadSlot, loadOff, storeSlot, List.cons_append, List.nil_append,
    InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
    _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
    r2, r3, r4, r5, regFp, Fin.mk.injEq, ↓reduceIte,
    true_and, and_true, Nat.reduceEqDiff] at hd1 hx hd0 ⊢
  and_intros <;> omega

private theorem ld1Code_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hx1 : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B) :
    InstrsTouchedBelow B (ld1Code dst) c ∧
    (execs (ld1Code dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (ld1Code dst) c).data.regs regHp = c.data.regs regHp := by
  unfold ld1Code
  simp only [loadSlot, loadOff, List.cons_append, List.nil_append,
    InstrsTouchedBelow, InstrTouchedBelow, execs, exec, _root_.MainSecurity.RAMData.set,
    _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
    r2, r4, r5, regFp, regHp, Fin.mk.injEq, reduceCtorEq, ↓reduceIte,
    true_and, and_true, Nat.reduceEqDiff] at hd1 hx1 ⊢
  and_intros <;> first | rfl | omega

private theorem ld2Code_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hx : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B)
    (hpa : c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))) + 1 < B)
    (hpb : c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) + 1 < B) :
    InstrsTouchedBelow B (ld2Code dst) c ∧
    (execs (ld2Code dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (ld2Code dst) c).data.regs regHp = c.data.regs regHp := by
  unfold ld2Code
  simp only [loadSlot, loadOff, List.cons_append, List.nil_append,
    InstrsTouchedBelow, InstrTouchedBelow, execs, exec, _root_.MainSecurity.RAMData.set,
    _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
    r2, r3, r4, r5, regFp, regHp, Fin.mk.injEq, reduceCtorEq, ↓reduceIte,
    true_and, and_true, Nat.reduceEqDiff] at hd1 hx hpa hpb ⊢
  and_intros <;> first | rfl | omega

private theorem maskCode_instrsTouchedBelow (B L : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B (maskCode L) c ∧
    (execs (maskCode L) c).data.regs regFp = c.data.regs regFp ∧
    (execs (maskCode L) c).data.regs regHp = c.data.regs regHp := by
  simp [maskCode, InstrsTouchedBelow, InstrTouchedBelow, execs, exec,
    _root_.MainSecurity.RAMData.set, q6, q7, q8, q9, q10, r2, r3, regFp, regHp]

private theorem boxCode_instrsTouchedBelow {B : Nat} {c : RAMCfg numRegs}
    (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B boxCode c ∧ (execs boxCode c).data.regs regFp = c.data.regs regFp := by
  unfold boxCode
  simp only [InstrsTouchedBelow, InstrTouchedBelow, execs, exec, _root_.MainSecurity.RAMData.set,
    Function.update_apply, _root_.MainSecurity.RAMBinOp.eval, r2, r4, r5, q7, regFp, regHp,
    Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff] at hhp ⊢
  omega

/-! ## 1. `InlineWordOps` and `InlineWordOps2` (`atomicL1bTbl_OKT`) -/

section WordAndScalar

variable {S : Sig} {O : Ops S}

theorem copyOp_OKT (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : SameReprSpec enc o) : InlineOp.OKT w enc B (copyOp o) := by
  refine InlineOp.OKT.of_OK (copyOp_OK w B sp) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un_simple (Expr.op o a) a (fun _ dst => copyFin (dst + 1) dst) 6 (fun _ => 6)
    hA le_rfl (fun _ dst => copyFin_length (dst + 1) dst)
    (fun _ dst => copyFin_isSimpleAll (dst + 1) dst)
    (fun _ => by simp only [Expr.cost, copyOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro _ dst room _ _ c hroom hP _ _
  have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
  have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
  exact copyFin_instrsTouchedBelow (dst + 1) dst (by omega) (by omega)

theorem headOp_lenOp_OKT (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : HeadSpec w enc o (fun x => Fits w 9 ∧ Fits w x) (fun x => (x - 1) / 9)) :
    InlineOp.OKT w enc B (headOp (lenOp (w := w)) o) := by
  refine InlineOp.OKT.of_OK (headOp_OK w B lenOp sp) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un_simple (Expr.op o a) a (fun _ dst => headFin (lenOp (w := w)) dst) 13
    (fun _ => 13) hA le_rfl (fun _ dst => by simp [lenOp])
    (fun _ dst => headFin_lenOp_isSimpleAll dst)
    (fun _ => by
      simp only [Expr.cost, headOp, Nat.mul_add, lenOp, List.length_cons, List.length_nil]
      omega)
    (fun _ h => h.1) ?_
  intro _ dst room _ hb c hroom hP _ hr
  have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
  have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
  obtain ⟨hxp, -, -⟩ := sp.repr hb _ _ _ _ hr
  exact headFin_lenOp_instrsTouchedBelow dst (by omega) (by omega) (by omega)

theorem wordBlobOp_OKT (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} {L : Nat}
    (sp : WordBlobSpec w enc o L) : InlineOp.OKT w enc B (wordBlobOp L o) := by
  refine InlineOp.OKT.of_OK (wordBlobOp_OK w B sp) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un_simple (Expr.op o a) a
    (fun _ dst => boxFin (.const L) (.slot (dst + 1)) dst) 16 (fun _ => 16)
    hA le_rfl (fun _ dst => boxFin_length (.const L) (.slot (dst + 1)) dst)
    (fun _ dst => boxFin_isSimpleAll (.const L) (.slot (dst + 1)) dst)
    (fun _ => by simp only [Expr.cost, wordBlobOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro _ dst room _ _ c hroom hP _ _
  have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
  have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
  exact boxFin_instrsTouchedBelow (.const L) (.slot (dst + 1)) dst trivial
    (by dsimp only; omega) (by omega) (by omega)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem atomicWordTbl_OKT (w B : Nat) (hw : 4 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicWordTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals first
    | exact copyOp_OKT w B (sameRepr_pbytesWiden ℓ Pt _ _)
    | exact copyOp_OKT w B (sameRepr_bytesWiden ℓ Pt _ _)
    | exact copyOp_OKT w B (sameRepr_pbytesToBytes ℓ Pt _)
    | exact copyOp_OKT w B (sameRepr_bytesToPbytes ℓ Pt _)
    | exact headOp_lenOp_OKT w B (head_pbytesLen ℓ Pt w hw _)
    | exact headOp_lenOp_OKT w B (head_bytesLen ℓ Pt w hw _)

theorem atomicScalarTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicScalarTbl ℓ Pt) := by
  intro o io h
  cases o <;> simp only [atomicScalarTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact wordBlobOp_OKT w B (wordBlob_pu32OfNat ℓ Pt w hw)
  · exact copyOp_OKT w B (sameRepr_pu32ToU32 ℓ Pt)
  · exact copyOp_OKT w B (sameRepr_u32ToPu32 ℓ Pt)
  · exact wordBlobOp_OKT w B (wordBlob_u8OfNat ℓ Pt w hw)
  · exact wordBlobOp_OKT w B (wordBlob_u32OfNat ℓ Pt w hw)
  · exact wordBlobOp_OKT w B (wordBlob_u64OfNat ℓ Pt w hw)

theorem atomicScalarEqTbl_OKT (w B : Nat) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicScalarEqTbl ℓ Pt w) :=
  blobEqTbl_OKT w B _

theorem atomicL1bTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicL1bTbl ℓ Pt w) :=
  InlineTbl.orElse_OKT (atomicWordTbl_OKT ℓ Pt w B (by omega))
    (InlineTbl.orElse_OKT (atomicScalarTbl_OKT ℓ Pt w B hw) (atomicScalarEqTbl_OKT ℓ Pt w B))

end WordAndScalar

/-! ## 2. `InlineScalarOps` (`atomicScalarWordTbl_OKT`) -/

section ScalarWordOps

set_option linter.unusedSimpArgs false

private theorem toNatFin_isSimpleAll (w L dst : Nat) : isSimpleAll (toNatFin w L dst) = true := rfl
private theorem ltFinW_isSimpleAll (w L dst : Nat) : isSimpleAll (ltFinW w L dst) = true := rfl
private theorem addFinW_isSimpleAll (w L dst : Nat) : isSimpleAll (addFinW w L dst) = true := rfl
private theorem subFinW_isSimpleAll (w L dst : Nat) : isSimpleAll (subFinW w L dst) = true := rfl
private theorem trunc8FinW_isSimpleAll (w dst : Nat) : isSimpleAll (trunc8FinW w dst) = true := rfl

private theorem toNatFin_tch {S : Sig} {w L hb dst B0 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {b : S.Base}
    (bv : S.den b → BitVec L) (h0 : 0 < L) (hLw : L ≤ w)
    (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    {c : RAMCfg numRegs} {v : S.den b}
    (hhp : c.data.regs regHp ≤ B0)
    (hd0 : c.data.regs regFp + dst < B0)
    (hd1 : c.data.regs regFp + (dst + 1) < B0)
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.base b) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    InstrsTouchedBelow B0 (toNatFin w L dst) c := by
  obtain ⟨hx2, -⟩ := blob_word h0 hLw (henc v) hrep
  unfold toNatFin
  simp only [nilBody, List.append_nil, instrsTouchedBelow_append, Prims.execs_append]
  obtain ⟨h1, fp1, -⟩ := ld1Code_instrsTouchedBelow dst hd1 (by omega)
  obtain ⟨h2, fp2, -⟩ := maskCode_instrsTouchedBelow B0 L (execs (ld1Code dst) c)
  have h3 := storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [fp2, fp1]; exact hd0)
  exact ⟨⟨h1, h2⟩, h3⟩

private theorem ltFinW_tch {S : Sig} {w L hb dst B0 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {b : S.Base}
    (bv : S.den b → BitVec L) (h0 : 0 < L) (hLw : L ≤ w)
    (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    {c : RAMCfg numRegs} {v : S.den b × S.den b}
    (hhp : c.data.regs regHp ≤ B0)
    (hd0 : c.data.regs regFp + dst < B0)
    (hd1 : c.data.regs regFp + (dst + 1) < B0)
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.prod (.base b) (.base b)) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    InstrsTouchedBelow B0 (ltFinW w L dst) c := by
  obtain ⟨-, -, hx2, hr1, hr2⟩ := repr_prod_bounds hrep
  obtain ⟨hpa2, -⟩ := blob_word h0 hLw (henc v.1) hr1
  obtain ⟨hpb2, -⟩ := blob_word h0 hLw (henc v.2) hr2
  unfold ltFinW
  simp only [instrsTouchedBelow_append, Prims.execs_append]
  obtain ⟨h1, fp1, -⟩ := ld2Code_instrsTouchedBelow dst hd1 (by omega) (by omega) (by omega)
  obtain ⟨h2, fp2, -⟩ := maskCode_instrsTouchedBelow B0 L (execs (ld2Code dst) c)
  set c2 := execs (maskCode L) (execs (ld2Code dst) c)
  have h3 : InstrsTouchedBelow B0 (ltBody w L).ops c2 := by
    simp [ltBody, InstrsTouchedBelow, InstrTouchedBelow]
  have fp3 : (execs (ltBody w L).ops c2).data.regs regFp = c.data.regs regFp := by
    rw [(ltBody w L).pres c2 |>.1, fp2, fp1]
  have h4 := storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [fp3]; exact hd0)
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

private theorem boxBinFin_tch {S : Sig} {w L hb dst B0 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {b : S.Base}
    {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (body : Computational.Proofs.WordRAM.Compile.Templates.ScalarWord.Body w L P f)
    (hbody : ∀ c', InstrsTouchedBelow B0 body.ops c')
    (bv : S.den b → BitVec L) (h0 : 0 < L) (hLw : L ≤ w)
    (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    {c : RAMCfg numRegs} {v : S.den b × S.den b}
    (hhp2 : c.data.regs regHp + 2 ≤ B0)
    (hd0 : c.data.regs regFp + dst < B0)
    (hd1 : c.data.regs regFp + (dst + 1) < B0)
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.prod (.base b) (.base b)) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    InstrsTouchedBelow B0 (ld2Code dst ++ maskCode L ++ body.ops ++ boxCode ++ storeSlot r5 r4 dst) c := by
  obtain ⟨-, -, hx2, hr1, hr2⟩ := repr_prod_bounds hrep
  obtain ⟨hpa2, -⟩ := blob_word h0 hLw (henc v.1) hr1
  obtain ⟨hpb2, -⟩ := blob_word h0 hLw (henc v.2) hr2
  simp only [instrsTouchedBelow_append, Prims.execs_append]
  obtain ⟨h1, fp1, hp1⟩ := ld2Code_instrsTouchedBelow dst hd1 (by omega) (by omega) (by omega)
  obtain ⟨h2, fp2, hp2⟩ := maskCode_instrsTouchedBelow B0 L (execs (ld2Code dst) c)
  set c2 := execs (maskCode L) (execs (ld2Code dst) c)
  have h3 := hbody c2
  set c3 := execs body.ops c2
  have fp3 : c3.data.regs regFp = c.data.regs regFp := by rw [(body.pres c2).1, fp2, fp1]
  have hp3 : c3.data.regs regHp = c.data.regs regHp := by rw [(body.pres c2).2.1, hp2, hp1]
  obtain ⟨h4, fp4⟩ := boxCode_instrsTouchedBelow (B := B0) (c := c3) (by rw [hp3]; omega)
  have h5 := storeSlot_instrsTouchedBelow r5 r4 dst (by decide) (by rw [fp4, fp3]; exact hd0)
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

private theorem trunc8FinW_tch {S : Sig} {w hb dst B0 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {b : S.Base}
    (hw : 64 ≤ w) (bv : S.den b → BitVec 64)
    (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    {c : RAMCfg numRegs} {v : S.den b}
    (hhp2 : c.data.regs regHp + 2 ≤ B0)
    (hd0 : c.data.regs regFp + dst < B0)
    (hd1 : c.data.regs regFp + (dst + 1) < B0)
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.base b) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    InstrsTouchedBelow B0 (trunc8FinW w dst) c := by
  obtain ⟨hx2, -⟩ := blob_word (by norm_num) hw (henc v) hrep
  unfold trunc8FinW
  simp only [nilBody, List.append_nil, instrsTouchedBelow_append, Prims.execs_append]
  obtain ⟨h1, fp1, hp1⟩ := ld1Code_instrsTouchedBelow dst hd1 (by omega)
  obtain ⟨h2, fp2, hp2⟩ := maskCode_instrsTouchedBelow B0 8 (execs (ld1Code dst) c)
  set c2 := execs (maskCode 8) (execs (ld1Code dst) c)
  obtain ⟨h3, fp3⟩ := boxCode_instrsTouchedBelow (B := B0) (c := c2) (by rw [hp2, hp1]; omega)
  have h4 := storeSlot_instrsTouchedBelow r5 r4 dst (by decide) (by rw [fp3, fp2, fp1]; exact hd0)
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem atomicScalarWordTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicScalarWordTbl ℓ Pt w) := by
  intro o io h
  refine InlineOp.OKT.of_OK (atomicScalarWordTbl_OK ℓ Pt w B hw o io h) ?_
  intro M Γ a ga la ra Xa hA
  cases o <;> simp only [atomicScalarWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · refine genTouched_un_simple _ a (fun _ dst => toNatFin w 32 dst) 17 (fun _ => 17) hA le_rfl
      (fun _ => toNatFin_length w 32) (fun _ => toNatFin_isSimpleAll w 32)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact toNatFin_tch (S := atomicSig ℓ Pt) (b := AtomicSort.pu32) UInt32.toBitVec
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => toNatFin w 8 dst) 17 (fun _ => 17) hA le_rfl
      (fun _ => toNatFin_length w 8) (fun _ => toNatFin_isSimpleAll w 8)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact toNatFin_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u8) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => ltFinW w 8 dst) 28 (fun _ => 28) hA le_rfl
      (fun _ => ltFinW_length w 8) (fun _ => ltFinW_isSimpleAll w 8)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact ltFinW_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u8) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => toNatFin w 32 dst) 17 (fun _ => 17) hA le_rfl
      (fun _ => toNatFin_length w 32) (fun _ => toNatFin_isSimpleAll w 32)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact toNatFin_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u32) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => ltFinW w 32 dst) 28 (fun _ => 28) hA le_rfl
      (fun _ => ltFinW_length w 32) (fun _ => ltFinW_isSimpleAll w 32)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact ltFinW_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u32) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => addFinW w 32 dst) 42 (fun _ => 42) hA le_rfl
      (fun _ => addFinW_length w 32) (fun _ => addFinW_isSimpleAll w 32)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact boxBinFin_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u32) (addBody w 32)
      (fun _ => by simp [addBody, InstrsTouchedBelow, InstrTouchedBelow]) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => subFinW w 32 dst) 42 (fun _ => 42) hA le_rfl
      (fun _ => subFinW_length w 32) (fun _ => subFinW_isSimpleAll w 32)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact boxBinFin_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u32) (subBody w 32)
      (fun _ => by simp [subBody, InstrsTouchedBelow, InstrTouchedBelow]) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => toNatFin w 64 dst) 17 (fun _ => 17) hA le_rfl
      (fun _ => toNatFin_length w 64) (fun _ => toNatFin_isSimpleAll w 64)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact toNatFin_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u64) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => ltFinW w 64 dst) 28 (fun _ => 28) hA le_rfl
      (fun _ => ltFinW_length w 64) (fun _ => ltFinW_isSimpleAll w 64)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact ltFinW_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u64) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => addFinW w 64 dst) 42 (fun _ => 42) hA le_rfl
      (fun _ => addFinW_length w 64) (fun _ => addFinW_isSimpleAll w 64)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact boxBinFin_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u64) (addBody w 64)
      (fun _ => by simp [addBody, InstrsTouchedBelow, InstrTouchedBelow]) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => subFinW w 64 dst) 42 (fun _ => 42) hA le_rfl
      (fun _ => subFinW_length w 64) (fun _ => subFinW_isSimpleAll w 64)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact boxBinFin_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u64) (subBody w 64)
      (fun _ => by simp [subBody, InstrsTouchedBelow, InstrTouchedBelow]) id
      (by norm_num) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) hr
  · refine genTouched_un_simple _ a (fun _ dst => trunc8FinW w dst) 24 (fun _ => 24) hA le_rfl
      (fun _ => trunc8FinW_length w) (fun _ => trunc8FinW_isSimpleAll w)
      (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
    intro _ dst room _ _ c hroom hP _ hr
    have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
    have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
    exact trunc8FinW_tch (S := atomicSig ℓ Pt) (b := AtomicSort.u64) hw id
      (fun _ => rfl) (by omega) (by omega) (by omega) hr

end ScalarWordOps

/-! ## 3. `InlineBvXor` (`atomicBvXorTbl_OKT`) -/

section BvXor

set_option linter.unusedSimpArgs false

private theorem bvXorFin_isSimpleAll (w dst : Nat) : isSimpleAll (bvXorFin w dst) = true := by
  unfold bvXorFin
  split_ifs <;> rfl

theorem atomicBvXorTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBvXorTbl ℓ Pt w) := by
  intro o io h
  refine InlineOp.OKT.of_OK (atomicBvXorTbl_OK ℓ Pt w B hw o io h) ?_
  intro M Γ a ga la ra Xa hA
  cases o <;> simp only [atomicBvXorTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  refine genTouched_un_simple _ a (fun _ dst => bvXorFin w dst) (bvXorLen w)
    (fun _ => bvXorLen w) hA le_rfl (fun _ => bvXorFin_length w)
    (fun _ => bvXorFin_isSimpleAll w)
    (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro _ dst room ρ _ c hroom hP _ hrep
  have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
  have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
  obtain ⟨-, -, hp_lt, hra, hrb⟩ := repr_prod_bounds hrep
  by_cases hlt : w < 128 <;> simp only [bvXorFin, bvXorLen, hlt, ↓reduceIte]
  · obtain ⟨-, -, hpx, -⟩ := repr_blob_bounds hra
    obtain ⟨-, -, hpy, -⟩ := repr_blob_bounds hrb
    have hlena : (@sEnc (atomicSig ℓ Pt) _ .bv128 (a.eval ρ).1).length = 128 :=
      encode_bitVec_length _
    have hlenb : (@sEnc (atomicSig ℓ Pt) _ .bv128 (a.eval ρ).2).length = 128 :=
      encode_bitVec_length _
    rw [hlena, Computational.Proofs.WordRAM.Compile.InlineBvXor.wordsFor_two_128 hw hlt] at hpx
    rw [hlenb, Computational.Proofs.WordRAM.Compile.InlineBvXor.wordsFor_two_128 hw hlt] at hpy
    unfold bvXorFin2 bvXor2Mask bvXor2Ptrs bvXor2Step box3Code
    simp only [loadSlot, storeSlot, List.cons_append, List.nil_append,
      InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
      q6, q7, q8, q9, q10, r2, r3, r4, r5, regFp, regHp,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
      at hd0 hd1 hp_lt hpx hpy ⊢
    omega
  · obtain ⟨hpx, -⟩ := blob_word (L := 128) (by norm_num) (by omega) rfl hra
    obtain ⟨hpy, -⟩ := blob_word (L := 128) (by norm_num) (by omega) rfl hrb
    unfold bvXorFin1 bvXor1Load bvXor1Calc boxCode
    simp only [loadSlot, storeSlot, List.cons_append, List.nil_append,
      InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
      q6, q7, q8, q9, q10, r2, r3, r4, r5, regFp, regHp,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
      at hd0 hd1 hp_lt hpx hpy ⊢
    omega

end BvXor

/-! ## 4. `InlineCheckShortCt` (`atomicCheckShortCtTbl_OKT`) -/

section CheckShortCt

set_option linter.unusedSimpArgs false

private theorem checkShortCtFin_isSimpleAll (dst : Nat) :
    isSimpleAll (checkShortCtFin dst) = true := rfl

theorem atomicCheckShortCtTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicCheckShortCtTbl ℓ Pt) := by
  intro o io h
  refine InlineOp.OKT.of_OK (atomicCheckShortCtTbl_OK ℓ Pt w B hw o io h) ?_
  intro M Γ a ga la ra Xa hA
  cases o <;> simp only [atomicCheckShortCtTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  refine genTouched_un_simple _ a (fun _ dst => checkShortCtFin dst) 37 (fun _ => 37) hA le_rfl
    (fun _ => checkShortCtFin_length) (fun _ => checkShortCtFin_isSimpleAll)
    (fun _ => by simp only [Expr.cost, swOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro _ dst room ρ _ c hroom hP _ hrep
  have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
  have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
  obtain ⟨-, -, hx2, hrc, hropt⟩ := repr_prod_bounds hrep
  obtain ⟨-, hpc_lt, -, -⟩ := bytes_blob_hdr ℓ Pt hrc
  set x := c.data.mem (c.data.regs regFp + (dst + 1))
  set p_opt := c.data.mem (x + 1)
  have hq_bounds :
      (if 0 < p_opt then p_opt else x) < c.data.regs regHp ∧
      c.data.mem (if 0 < p_opt then p_opt else x) < c.data.regs regHp := by
    rcases hv : (a.eval ρ).2 with _ | i
    · rw [hv] at hropt
      have hp0 : p_opt = 0 := hropt
      simp [hp0, show x < c.data.regs regHp by omega, hpc_lt]
    · rw [hv] at hropt
      obtain ⟨hp0, -, hph, hri⟩ := hropt
      obtain ⟨-, hpi_lt, -, -⟩ := bytes_blob_hdr ℓ Pt hri
      have hp_pos : 0 < p_opt := hp0
      simp only [hp_pos, ↓reduceIte]
      exact ⟨by omega, hpi_lt⟩
  obtain ⟨hq_lt, hmq_lt⟩ := hq_bounds
  by_cases hp0 : 0 < p_opt
  · simp only [hp0, ↓reduceIte] at hq_lt hmq_lt
    dsimp only [x, p_opt] at hx2 hpc_lt hq_lt hmq_lt hp0
    unfold checkShortCtFin cscLoadCode cscCalcCode
    simp only [loadSlot, storeSlot, List.cons_append, List.nil_append,
      InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
      q6, q7, q8, q9, q10, r2, r3, r4, r5, regFp, regHp, div_self_ind,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
      at hd0 hd1 hx2 hpc_lt hq_lt hmq_lt hp0 ⊢
    simp only [hp0, ↓reduceIte, Nat.one_mul, Nat.zero_mul, Nat.sub_self, Nat.sub_zero,
      Nat.add_zero, Nat.zero_add]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [hp0, ↓reduceIte] at hq_lt hmq_lt
    dsimp only [x, p_opt] at hx2 hpc_lt hq_lt hmq_lt hp0
    unfold checkShortCtFin cscLoadCode cscCalcCode
    simp only [loadSlot, storeSlot, List.cons_append, List.nil_append,
      InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
      q6, q7, q8, q9, q10, r2, r3, r4, r5, regFp, regHp, div_self_ind,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
      at hd0 hd1 hx2 hpc_lt hq_lt hmq_lt hp0 ⊢
    simp only [hp0, ↓reduceIte, Nat.one_mul, Nat.zero_mul, Nat.sub_self, Nat.sub_zero,
      Nat.add_zero, Nat.zero_add]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end CheckShortCt

end Computational.Proofs.WordRAM.Compile.Touched.Inline.ScalarAndWord
