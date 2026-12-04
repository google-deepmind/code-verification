/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Inline.ScalarAndWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBv512Lit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBeConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineKeySerOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps  -- proof-setup: allow-public-import

/-!
# Touched-address correctness (`InlineTbl.OKT`) for literal, conversion, and key inline op tables

Untrusted, strictly additive sidecar proving `InlineTbl.OKT` for:
* `InlineLitOps` (`litOp_OKT`, `atomicLitTbl_OKT`, `atomicL1eTbl_OKT`)
* `InlineFixedLitOps` (`atomicFixedLitTbl_OKT`)
* `InlineBv512Lit` (`atomicBv512LitTbl_OKT_pos`, `atomicBv512LitTbl_OKT`)
* `InlineBeConvOps` (`u32BeBytesOp_OKT`, `atomicBeConvTbl_OKT`)
* `InlineWordConvExtra` (`atomicWordConvExtraTbl_OKT`)
* `InlineKeySerOps` (`keySerFin_exitsTouched`, `keySerOp_OKT`, `atomicKeySerTbl_OKT`)
* `InlineKeyDeserOps` (`pkDeserFin_exitsTouched`, `pkDeserializeOp_OKT`, `atomicKeyDeserTbl_OKT`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.LiteralsAndKeys

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor
  unpackWords)
open _root_.ReductionDsl (Sig Ops Ty Expr AtomicPureOp atomicSig atomicPureOps)
open _root_.CryptoGames.LibsignalSession (djbType)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_cons execs_nil execs_append
  constR storeOff loadOff loadSlot storeSlot alloc loadSlot_regs loadSlot_mem loadOff_regs
  alloc_regs Safe SafeAll)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (det_loop loopG)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r4 r5)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 rdCode wrCode)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (convLoop)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  closeCode convExtra div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB dfixCode dstepCode dbodyCode
  deconvLoop dbodyG encode_bytes_dB)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (storeWords litFin litFin_length litWords
  LitSpec litOp litOp_OK atomicLitTbl atomicLitTbl_cases atomicL1eTbl)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl
  atomicFixedLitTbl_cases)
open Computational.Proofs.WordRAM.Compile.InlineBv512Lit (atomicBv512LitTbl atomicBv512LitTbl_cases)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (u32_blob_word_mod beSetup beInit beStep
  beOps allocBox37 beConvFin beConvFin_length u32BeBytesOp atomicBeConvTbl atomicBeConvTbl_OK)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (litSpec_bv512Lit
  atomicWordConvExtraTbl)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (dB_cons)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (keySerOpenCode keySerFin KeySerSpec
  keySerOp keySerOp_OK atomicKeySerTbl)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (deser_flag_zero_iff pkDeserExtra
  deserCheckCode deserValidSetup deserValidArm pkDeserFin deserM1 deserRs PkDeserInv
  pkDeser_dbody_det CheckPost deserCheck_det deserSetup_det pkDeserializeOp atomicKeyDeserTbl
  atomicKeyDeserTbl_OK)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll isSimpleAll_append
  InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append execs_touchedBelow
  loadSlot_instrsTouchedBelow storeSlot_instrsTouchedBelow loadOff_instrsTouchedBelow
  storeOff_instrsTouchedBelow alloc_instrsTouchedBelow constR_instrsTouchedBelow
  BlockExitsTouched blockTouched_of_det loopG_touchedBelow framePre_win_lt_hp framePre_win_lt_hb
  genTouched_un_simple genTouched_un InlineOp.OKT InlineTbl.OKT InlineTbl.orElse_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  simple_blockPostTouched)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.ScalarAndWord (atomicL1bTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv (closeCode_isSimpleAll
  closeCode_tch dbodyCode_tch convLoop_postTouched blockPostTouched_of_det
  execs_data_queries_goto convOp_OKT deconvOp_OKT)

/-! ## 1. `InlineLitOps`, `InlineFixedLitOps`, and `InlineBv512Lit` -/

section Literals

private theorem storeWords_isSimpleAll :
    ∀ (ws : List Nat) (i : Nat), isSimpleAll (storeWords ws i) = true
  | [], _ => rfl
  | x :: xs, i => by
    simp only [storeWords, isSimpleAll_append, storeWords_isSimpleAll xs (i + 1)]
    rfl

private theorem storeWords_tch {B0 : Nat} :
    ∀ (ws : List Nat) (i : Nat) (c : RAMCfg numRegs),
      c.data.regs r5 + i + ws.length ≤ B0 →
      InstrsTouchedBelow B0 (storeWords ws i) c ∧
      (execs (storeWords ws i) c).data.regs regFp = c.data.regs regFp
  | [], _, c, _ => ⟨trivial, rfl⟩
  | x :: xs, i, c, hB => by
    simp only [List.length_cons] at hB
    set c1 := execs (constR r2 x) c
    have e5_1 : c1.data.regs r5 = c.data.regs r5 := by
      simp [c1, constR, exec, set_regs]
    have efp_1 : c1.data.regs regFp = c.data.regs regFp := by
      simp [c1, constR, exec, set_regs]
    set c2 := execs (storeOff r5 r2 r4 i) c1
    have rg2 := Prims.storeOff_regs (c := c1) r5 r2 r4 i (by decide)
    have e5_2 : c2.data.regs r5 = c.data.regs r5 := by
      rw [show c2.data.regs = _ from rg2, Function.update_of_ne (by decide : r5 ≠ r4), e5_1]
    have efp_2 : c2.data.regs regFp = c.data.regs regFp := by
      rw [show c2.data.regs = _ from rg2, Function.update_of_ne (by decide : regFp ≠ r4), efp_1]
    have h1 := constR_instrsTouchedBelow B0 r2 x c
    have h2 := storeOff_instrsTouchedBelow (B := B0) (c := c1) r5 r2 r4 i (by decide)
      (by rw [e5_1]; omega)
    obtain ⟨h3, efp_3⟩ := storeWords_tch (B0 := B0) xs (i + 1) c2 (by rw [e5_2]; omega)
    refine ⟨?_, ?_⟩
    · simp only [storeWords, instrsTouchedBelow_append, execs_append]
      exact ⟨⟨h1, h2⟩, h3⟩
    · simp only [storeWords, execs_append]
      exact efp_3.trans efp_2

private theorem litFin_isSimpleAll (ws : List Nat) (dst : Nat) :
    isSimpleAll (litFin ws dst) = true := by
  simp only [litFin, isSimpleAll_append, storeWords_isSimpleAll]
  rfl

theorem litOp_OKT {S : Sig} {O : Ops S} (w B : Nat) (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} {bs : List Bool}
    (sp : LitSpec w enc o bs) : InlineOp.OKT w enc B (litOp w bs o) := by
  refine InlineOp.OKT.of_OK (litOp_OK w B hw sp) ?_
  intro M Γ a ga la ra Xa hA
  set ws := litWords w bs
  refine genTouched_un_simple (Expr.op o a) a (fun _ dst => litFin ws dst)
    (4 * ws.length + 6) (fun _ => 4 * ws.length + 6) hA le_rfl
    (fun _ dst => litFin_length ws dst)
    (fun _ dst => litFin_isSimpleAll ws dst)
    (fun _ => by simp only [ws, Expr.cost, litOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro _ dst room _ _ c hroom hP _ _
  have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
  set B0 := c.data.regs regHp + (4 * ws.length + 6)
  unfold litFin
  simp only [instrsTouchedBelow_append, execs_append]
  have h1 := alloc_instrsTouchedBelow B0 r5 r4 ws.length c
  set c1 := execs (alloc r5 r4 ws.length) c
  have rg1 := alloc_regs (c := c) r5 r4 ws.length (by decide)
  have e5 : c1.data.regs r5 = c.data.regs regHp := by
    rw [show c1.data.regs = _ from rg1, Function.update_of_ne (by decide : r5 ≠ regHp),
      Function.update_of_ne (by decide : r5 ≠ r4), Function.update_self]
  have efp : c1.data.regs regFp = c.data.regs regFp := by
    rw [show c1.data.regs = _ from rg1, Function.update_of_ne (by decide : regFp ≠ regHp),
      Function.update_of_ne (by decide : regFp ≠ r4),
      Function.update_of_ne (by decide : regFp ≠ r5)]
  obtain ⟨h2, efp2⟩ := storeWords_tch (B0 := B0) ws 0 c1 (by rw [e5]; omega)
  have h3 := storeSlot_instrsTouchedBelow (B := B0) (c := execs (storeWords ws 0) c1)
    r5 r4 dst (by decide) (by rw [efp2, efp]; omega)
  exact ⟨⟨h1, h2⟩, h3⟩

theorem atomicLitTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w K B : Nat) (hw : 0 < w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicLitTbl ℓ Pt w K) := by
  intro o io h
  obtain ⟨_, _, _, _, _, _, _, rfl, sp⟩ := atomicLitTbl_cases ℓ Pt w K o io h
  exact litOp_OKT w B hw sp

theorem atomicL1eTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w K B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicL1eTbl ℓ Pt w K) :=
  InlineTbl.orElse_OKT (atomicL1bTbl_OKT ℓ Pt w B hw) (atomicLitTbl_OKT ℓ Pt w K B (by omega))

theorem atomicFixedLitTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 0 < w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicFixedLitTbl ℓ Pt w) := by
  intro o io h
  obtain ⟨_, _, _, _, rfl, sp⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h
  exact litOp_OKT w B hw sp

theorem atomicBv512LitTbl_OKT_pos (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 0 < w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBv512LitTbl ℓ Pt w) := by
  intro o io h
  obtain ⟨_, _, _, rfl, sp⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h
  exact litOp_OKT w B hw sp

theorem atomicBv512LitTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBv512LitTbl ℓ Pt w) :=
  atomicBv512LitTbl_OKT_pos ℓ Pt w B (by omega)

end Literals

/-! ## 2. `InlineBeConvOps` (`u32BeBytesOp_OKT`, `atomicBeConvTbl_OKT`) -/

section BeConv

set_option linter.unusedSimpArgs false

private theorem beConvFin_isSimpleAll (dst : Nat) : isSimpleAll (beConvFin dst) = true := rfl

private theorem beOps_tch (B0 : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B0 beOps c ∧
    (execs beOps c).data.regs regFp = c.data.regs regFp ∧
    (execs beOps c).data.regs regHp = c.data.regs regHp := by
  refine ⟨by simp [beOps, beSetup, beInit, beStep, InstrsTouchedBelow, InstrTouchedBelow], ?_, ?_⟩
  · simp +decide only [beOps, beSetup, beInit, beStep, List.cons_append, List.nil_append,
      execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_false]
  · simp +decide only [beOps, beSetup, beInit, beStep, List.cons_append, List.nil_append,
      execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_false]

private theorem allocBox37_tch {B0 : Nat} {c : RAMCfg numRegs}
    (hhp : c.data.regs regHp + 2 ≤ B0) :
    InstrsTouchedBelow B0 allocBox37 c ∧
    (execs allocBox37 c).data.regs regFp = c.data.regs regFp := by
  unfold allocBox37
  simp only [instrsTouchedBelow_append, execs_append]
  have h1 := alloc_instrsTouchedBelow B0 r5 r4 2 c
  set c1 := execs (alloc r5 r4 2) c
  have rg1 := alloc_regs (c := c) r5 r4 2 (by decide)
  have e5 : c1.data.regs r5 = c.data.regs regHp := by
    rw [show c1.data.regs = _ from rg1, Function.update_of_ne (by decide : r5 ≠ regHp),
      Function.update_of_ne (by decide : r5 ≠ r4), Function.update_self]
  have efp1 : c1.data.regs regFp = c.data.regs regFp := by
    rw [show c1.data.regs = _ from rg1, Function.update_of_ne (by decide : regFp ≠ regHp),
      Function.update_of_ne (by decide : regFp ≠ r4), Function.update_of_ne (by decide : regFp ≠ r5)]
  have h2 := storeOff_instrsTouchedBelow (B := B0) (c := c1) r5 r2 r4 1 (by decide)
    (by rw [e5]; omega)
  set c2 := execs (storeOff r5 r2 r4 1) c1
  have rg2 := Prims.storeOff_regs (c := c1) r5 r2 r4 1 (by decide)
  have e5_2 : c2.data.regs r5 = c.data.regs regHp := by
    rw [show c2.data.regs = _ from rg2, Function.update_of_ne (by decide : r5 ≠ r4), e5]
  have efp2 : c2.data.regs regFp = c.data.regs regFp := by
    rw [show c2.data.regs = _ from rg2, Function.update_of_ne (by decide : regFp ≠ r4), efp1]
  have h3 := constR_instrsTouchedBelow B0 r2 37 c2
  set c3 := execs (constR r2 37) c2
  have e5_3 : c3.data.regs r5 = c.data.regs regHp := by
    simp [c3, constR, exec, set_regs, Function.update_of_ne (by decide : r5 ≠ r2), e5_2]
  have efp3 : c3.data.regs regFp = c.data.regs regFp := by
    simp [c3, constR, exec, set_regs, Function.update_of_ne (by decide : regFp ≠ r2), efp2]
  have h4 := storeOff_instrsTouchedBelow (B := B0) (c := c3) r5 r2 r4 0 (by decide)
    (by rw [e5_3]; omega)
  have rg4 := Prims.storeOff_regs (c := c3) r5 r2 r4 0 (by decide)
  have efp4 : (execs (storeOff r5 r2 r4 0) c3).data.regs regFp = c.data.regs regFp := by
    rw [rg4, Function.update_of_ne (by decide : regFp ≠ r4), efp3]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, efp4⟩

theorem u32BeBytesOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (u32BeBytesOp ℓ Pt) := by
  refine InlineOp.OKT.of_OK (atomicBeConvTbl_OK ℓ Pt w B hw .u32BeBytes _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un_simple _ a (fun _ dst => beConvFin dst) 51 (fun _ => 51) hA le_rfl
    (fun _ => beConvFin_length) (fun _ => beConvFin_isSimpleAll)
    (fun _ => by simp only [Expr.cost, u32BeBytesOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro _ dst room ρ _ c hroom hP _ hr
  have hd0 := framePre_win_lt_hp hP (j := 0) (by omega)
  have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
  obtain ⟨_, _, hblob⟩ := hr
  obtain ⟨hp2, _⟩ := u32_blob_word_mod hw (a.eval ρ) hblob
  set B0 := c.data.regs regHp + 51
  unfold beConvFin
  simp only [instrsTouchedBelow_append, execs_append]
  have h1 := loadSlot_instrsTouchedBelow (B := B0) (c := c) r5 r4 (dst + 1) (by decide) (by omega)
  set c1 := execs (loadSlot r5 r4 (dst + 1)) c
  have rg1 := loadSlot_regs (c := c) r5 r4 (dst + 1) (by decide)
  have m1 := loadSlot_mem (c := c) r5 r4 (dst + 1)
  have v5_1 : c1.data.regs r5 = c.data.mem (c.data.regs regFp + (dst + 1)) := by
    rw [show c1.data.regs = _ from rg1]; simp
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by
    rw [show c1.data.regs = _ from rg1]; simp
  have hp1 : c1.data.regs regHp = c.data.regs regHp := by
    rw [show c1.data.regs = _ from rg1]; simp
  have h2 := loadOff_instrsTouchedBelow (B := B0) (c := c1) r2 r5 r4 1 (by decide)
    (by rw [v5_1]; omega)
  set c2 := execs (loadOff r2 r5 r4 1) c1
  have rg2 := loadOff_regs (c := c1) r2 r5 r4 1 (by decide)
  have fp2 : c2.data.regs regFp = c.data.regs regFp := by
    rw [show c2.data.regs = _ from rg2]; simp [fp1]
  have hp2' : c2.data.regs regHp = c.data.regs regHp := by
    rw [show c2.data.regs = _ from rg2]; simp [hp1]
  obtain ⟨h3, fp3, hp3⟩ := beOps_tch B0 c2
  set c3 := execs beOps c2
  obtain ⟨h4, fp4⟩ := allocBox37_tch (B0 := B0) (c := c3) (by rw [hp3, hp2']; omega)
  set c4 := execs allocBox37 c3
  have h5 := storeSlot_instrsTouchedBelow (B := B0) (c := c4) r5 r4 dst (by decide)
    (by rw [fp4, fp3, fp2]; omega)
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

theorem atomicBeConvTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBeConvTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicBeConvTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact u32BeBytesOp_OKT ℓ Pt w B hw

end BeConv

/-! ## 3. `InlineWordConvExtra` (`atomicWordConvExtraTbl_OKT`) -/

section WordConvExtra

theorem atomicWordConvExtraTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicWordConvExtraTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq, Option.some.injEq] at h
  case u64LeBytes => subst h; exact convOp_OKT w B hw _
  case bytesToU64Le => subst h; exact deconvOp_OKT w B hw _
  case bv512Lit v =>
    split at h
    · rename_i hc; cases h
      exact litOp_OKT w B (by omega) (litSpec_bv512Lit ℓ Pt w v hc.2)
    · cases h

end WordConvExtra

/-! ## 4. `InlineKeySerOps` (`keySerFin_exitsTouched`, `keySerOp_OKT`, `atomicKeySerTbl_OKT`) -/

section KeySer

set_option linter.unusedSimpArgs false

private theorem keySerOpenCode_isSimpleAll (w dst : Nat) :
    isSimpleAll (keySerOpenCode w dst) = true := rfl

theorem keySerFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (l : List Bool) (hl : l.length = 256) (hbase dst oF : Nat)
    (hw : 0 < w) (hblk : BlockAt p oF (keySerFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 71
      (fun c =>
        (c.data.regs regFp + dst < hbase ∧ c.data.regs regFp + (dst + 1) < hbase ∧
          hbase ≤ c.data.regs regHp) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) l)
      (fun c => c.data.regs regHp + convExtra 32) := by
  have h' : BlockAt p oF (keySerOpenCode w dst ++ (convLoop (oF + 24) ++ closeCode dst)) := hblk
  have hOpen : BlockAt p oF (keySerOpenCode w dst) := h'.left
  have hLoop : BlockAt p (oF + 24) (convLoop (oF + 24)) := h'.right.left
  have hClose : BlockAt p (oF + 24 + 44) (closeCode dst) := h'.right.right
  refine (BlockPostTouched.param (Post := fun _ _ => True)
    (fun c => (c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.regs regFp + (dst + 1)))) ?_).toBlockExitsTouched
  rintro ⟨fp, hp, x⟩
  set B0 := hp + convExtra 32
  by_cases hValid : fp + dst < hbase ∧ fp + (dst + 1) < hbase ∧ hbase ≤ hp ∧
      x + 1 + wordsFor w 256 ≤ hp
  · obtain ⟨hd0, hd1, hbh, hxp⟩ := hValid
    have hB0_eq : B0 = hp + 1436 := rfl
    have hOpenPT : BlockPostTouched (spec := spec) w M p oF 24
        (fun c => (c.data.regs regFp, c.data.regs regHp,
          c.data.mem (c.data.regs regFp + (dst + 1))) = (fp, hp, x))
        (fun _ c₁ => c₁.data.regs regFp = fp ∧
          (c₁.data.regs xW = w ∧ c₁.data.regs xA = x + 1 ∧ c₁.data.regs xD = hp + 1 ∧
            c₁.data.regs xE = 8 * 32 ∧ c₁.data.regs xS = 0 ∧ c₁.data.regs xP = 9))
        (fun _ => B0) := by
      refine simple_blockPostTouched (keySerOpenCode w dst) hOpen
        (keySerOpenCode_isSimpleAll w dst) ?_
      rintro c _ heq _
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hfp, hhp, hx_eq⟩ := heq
      have hfpd1 : fp + dst + 1 = fp + (dst + 1) := by omega
      have hd1B : fp + (dst + 1) < B0 := by omega
      have hhpB : hp < B0 := by omega
      have hhp1B : hp + 1 < B0 := by omega
      refine ⟨?_, ?_⟩
      · rw [hfp] at hx_eq
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp +decide only [keySerOpenCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, hhp, hfpd1, hx_eq]
      · unfold keySerOpenCode
        simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
          _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
          xB, u1, u2, xA, xF, xD, regFp, regHp,
          Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
          at hfp hhp hd1B hhpB hhp1B ⊢
        rw [hfp, hhp, hfpd1]
        exact ⟨hd1B, hhpB, hhp1B⟩
    have haB : ∀ j < 32, x + 1 + (8 * j) / w + 1 < B0 := fun j hj => by
      have := div_lt_wordsFor hw (show 8 * j < 256 by omega)
      omega
    have hdB : ∀ j < 32, hp + 1 + (9 + 9 * j) / w + 1 < B0 := fun j hj => by
      have := Nat.div_le_self (9 + 9 * j) w
      omega
    have hLoopPT : BlockPostTouched (spec := spec) w M p (oF + 24) 44
        (fun c₁ => c₁.data.regs regFp = fp ∧
          (c₁.data.regs xW = w ∧ c₁.data.regs xA = x + 1 ∧ c₁.data.regs xD = hp + 1 ∧
            c₁.data.regs xE = 8 * 32 ∧ c₁.data.regs xS = 0 ∧ c₁.data.regs xP = 9))
        (fun _ c₂ => c₂.data.regs regFp = fp)
        (fun _ => B0) := by
      refine (convLoop_postTouched (oF + 24) (x + 1) (hp + 1) 9 32 B0 haB hdB hLoop).mono
        (fun _ _ h => h.2)
        (fun c₁ c₂ _ ⟨hfp₁, _⟩ _ ⟨_, _, hkeep⟩ => by
          rw [hkeep regFp (by decide) (by decide) (by decide), hfp₁])
        (fun _ _ _ => le_rfl)
    have hClosePT : BlockPostTouched (spec := spec) w M p (oF + 24 + 44) 3
        (fun c₂ => c₂.data.regs regFp = fp) (fun _ _ => True) (fun _ => B0) :=
      simple_blockPostTouched (closeCode dst) hClose (closeCode_isSimpleAll dst) fun c₂ _ hfp₂ _ =>
        ⟨trivial, closeCode_tch (by rw [hfp₂]; omega)⟩
    have hSL := BlockPostTouched.seq hOpenPT hLoopPT (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ h2 => h2)
    exact (BlockPostTouched.seq hSL hClosePT (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h2 => ⟨h2, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
      (fun _ _ h => h.1) (fun _ _ _ _ _ _ => trivial)
      (fun c _ hc => by simp only [Prod.mk.injEq] at hc; rw [hc.1.2.1])
  · refine BlockPostTouched.vacuous fun c _ ⟨heq, ⟨hd0, hd1, hbh⟩, _, _, hxp, _⟩ => hValid ?_
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hfp, hhp, hx_eq⟩ := heq
    rw [hfp] at hd0 hd1 hx_eq hxp
    rw [hhp] at hbh hxp
    rw [hx_eq, hl] at hxp
    exact ⟨hd0, hd1, hbh, hxp⟩

private theorem repr_cast_base_ks {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x → Repr w enc hb hp mem (.base b) (castDomBase h v) x := by
  cases h; exact id

theorem keySerOp_OKT {S : Sig} {O : Ops S} (w B : Nat) (hw : 16 ≤ w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : KeySerSpec enc o) :
    InlineOp.OKT w enc B (keySerOp w sp) := by
  refine InlineOp.OKT.of_OK (keySerOp_OK w B hw sp) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => keySerFin w dst oF) 71
    (fun _ => convExtra 32) hA le_rfl
    (fun _ => by simp only [Expr.cost, keySerOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  let v := castDomBase sp.hdom (a.eval ρ)
  refine (keySerFin_exitsTouched (enc sp.b v) (sp.len_eq v) hb dst (oP + la)
    (by omega) hblk).mono
    (fun c _ ⟨hP, _, hr⟩ => by
      have hd0 := framePre_win_lt_hb hP (j := 0) (by omega)
      have hd1 := framePre_win_lt_hb hP (j := 1) (by omega)
      obtain ⟨_, _, hBlob⟩ := repr_cast_base_ks sp.hdom (a.eval ρ) _ hr
      exact ⟨⟨by omega, hd1, hP.2.2.2.2.1⟩, hBlob⟩)
    (fun _ _ _ => le_rfl)

theorem atomicKeySerTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicKeySerTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicKeySerTbl, reduceCtorEq, Option.some.injEq] at h <;>
    (subst h; exact keySerOp_OKT w B hw _)

end KeySer

/-! ## 5. `InlineKeyDeserOps` (`pkDeserFin_exitsTouched`, `pkDeserializeOp_OKT`, `atomicKeyDeserTbl_OKT`) -/

section KeyDeser

set_option linter.unusedSimpArgs false

private theorem deserCheckCode_isSimpleAll (dst : Nat) :
    isSimpleAll (deserCheckCode dst) = true := rfl
private theorem deserValidSetup_isSimpleAll (w : Nat) :
    isSimpleAll (deserValidSetup w) = true := rfl

theorem pkDeserFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (bs : List (BitVec 8)) (hbase dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 16 ≤ w) (hblk : BlockAt p oF (pkDeserFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 84
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + pkDeserExtra)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c => c.data.regs regHp + pkDeserExtra) := by
  have h' : BlockAt p oF (deserCheckCode dst ++
      ([RAMInstr.branch (.eq u3 u4) (oF + 19)] ++
        ([RAMInstr.store u1 u4] ++
          ([RAMInstr.jump (oF + 84)] ++ deserValidArm w dst oF)))) := hblk
  have hChk : BlockAt p oF (deserCheckCode dst) := h'.left
  have hBr : p[oF + 16]? = some (.branch (.eq u3 u4) (oF + 16 + 1 + 2)) :=
    h'.right.left.singleton
  have hInv : BlockAt p (oF + 16 + 1) [.store u1 u4] := h'.right.right.left
  have hJmp : p[oF + 16 + 1 + 1]? = some (.jump (oF + 16 + (1 + 2 + 65))) :=
    h'.right.right.right.left.singleton
  have hArm : BlockAt p (oF + 19) (deserValidSetup w ++ (deconvLoop (oF + 37) ++ closeCode dst)) :=
    h'.right.right.right.right
  have hSet : BlockAt p (oF + 19) (deserValidSetup w) := hArm.left
  have hLoop : BlockAt p (oF + 37) (deconvLoop (oF + 37)) := hArm.right.left
  have hCls : BlockAt p (oF + 37 + 44) (closeCode dst) := hArm.right.right
  have hw0 : 0 < w := by omega
  refine (BlockPostTouched.param (Post := fun _ _ => True)
    (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem)) ?_).toBlockExitsTouched
  rintro ⟨q0, fp, hp, x, m0⟩
  set B0 := hp + pkDeserExtra
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧
      Fits w (hp + pkDeserExtra)) ∧ BlobAt w m0 hbase hp x (BitCodec.encode bs)
  · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, hmx, hbx, hxp, hunp⟩ := hValid
    have hB0_eq : B0 = hp + 1450 := rfl
    have hl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
      rw [encode_bytes_dB, frameF_length]
    have hw1 : 1 ≤ wordsFor w (BitCodec.encode bs).length := by
      unfold wordsFor
      simp only [show w ≠ 0 by omega, ↓reduceIte]
      exact Nat.div_pos (by omega) hw0
    have hChkDet := deserCheck_det (spec := spec) (M := M) dst oF hChk q0 fp hp x m0 hw hfit
      (by omega) (by omega)
    have hChkPT : BlockPostTouched (spec := spec) w M p oF 16
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
          c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
        (fun _ c₁ => CheckPost fp hp dst x m0 q0 c₁)
        (fun _ => B0) := by
      refine blockPostTouched_of_det hChkDet fun c _ ⟨_, hfp, _, hm, hx0⟩ => ?_
      apply execs_touchedBelow
      have hfpd1 : fp + dst + 1 = fp + (dst + 1) := by omega
      have hd1B : fp + (dst + 1) < B0 := by omega
      have hxB : x < B0 := by omega
      have hx1B : x + 1 < B0 := by omega
      unfold deserCheckCode
      simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
        _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
        xB, u1, u2, u3, u4, u5, xA, regFp,
        Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
        at hfp hm hx0 hd1B hxB hx1B ⊢
      rw [hfp, hfpd1, hm, hx0]
      exact ⟨hd1B, hxB, hx1B⟩
    have hElsePT : BlockPostTouched (spec := spec) w M p (oF + 16 + 1) 1
        (fun c => c.data.regs u1 < B0) (fun _ _ => True) (fun _ => B0) :=
      simple_blockPostTouched [.store u1 u4] hInv rfl fun c _ hu1 _ =>
        ⟨trivial, by simpa [InstrsTouchedBelow, InstrTouchedBelow] using hu1⟩
    by_cases hOk : ∃ rest, bs = djbType :: rest ∧ 32 ≤ rest.length
    · obtain ⟨rest, rfl, hrest⟩ := hOk
      have hflag0 : (298 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 11) = 0 := by
        rw [hmx]
        exact (deser_flag_zero_iff hw m0 (x + 1) (djbType :: rest) hunp).mpr ⟨rest, rfl, hrest⟩
      have hfit' := hfit
      unfold pkDeserExtra at hfit'
      have hl' : 298 ≤ (BitCodec.encode (djbType :: rest)).length := by simp at hl; omega
      have hsrcW : ∀ t, t < 298 → x + 1 + t / w < hp := fun t ht => by
        have := div_lt_wordsFor hw0 (lt_of_lt_of_le ht hl'); omega
      have hbits : ∀ t (ht : t < 298), sb w (deserM1 m0 hp) (x + 1) t =
          (frameF (djbType :: rest).length (dB (djbType :: rest)))[t]'(by
            rw [frameF_length]; simp; omega) := by
        intro t ht
        have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1)
          (BitCodec.encode (djbType :: rest))).mp hunp t (lt_of_lt_of_le ht hl')
        have e : (BitCodec.encode (djbType :: rest))[t]'(lt_of_lt_of_le ht hl') =
            (frameF (djbType :: rest).length (dB (djbType :: rest)))[t]'(by
              rw [frameF_length]; simp; omega) := by
          simp only [encode_bytes_dB]
        rw [← e, ← hsrc]
        unfold sb
        have := hsrcW t ht
        simp [deserM1, show x + 1 + t / w ≠ hp + 2 by omega,
          show x + 1 + t / w ≠ hp + 1 by omega, show x + 1 + t / w ≠ hp by omega]
      have hfr : ∀ j, j < 32 → sb w (deserM1 m0 hp) (x + 1) (9 + 9 * j) = true := fun j hj => by
        rw [hbits _ (by omega), frameF_getElem]
        have hlen_gt : 33 ≤ (djbType :: rest).length := by simp; omega
        simp only [show 9 + 9 * j ≠ 9 * (djbType :: rest).length by omega, ite_false,
          show (9 + 9 * j) % 9 = 0 by omega, ite_true]
      have hdat : ∀ j t, j < 32 → t < 8 →
          sb w (deserM1 m0 hp) (x + 1) (9 + 9 * j + 1 + t) = dB rest (8 * j + t) :=
        fun j t hj ht => by
          rw [hbits _ (by omega), frameF_getElem]
          have hlen_gt : 33 ≤ (djbType :: rest).length := by simp; omega
          have e1 : (9 + 9 * j + 1 + t) % 9 = t + 1 := by omega
          have e2 : (9 + 9 * j + 1 + t) / 9 = j + 1 := by omega
          simp only [show 9 + 9 * j + 1 + t ≠ 9 * (djbType :: rest).length by omega, ite_false,
            e1, e2, show t + 1 ≠ 0 by omega]
          have e3 : 8 * (j + 1) + (t + 1) - 1 = 8 * j + t + 8 := by omega
          rw [e3, dB_cons]
          simp [show ¬ (8 * j + t + 8 < 8) by omega]
      have hSetDet := deserSetup_det (spec := spec) (M := M) rest (oF + 19) hSet q0 fp hp dst x m0
        hw hfit
      have hSetPT : BlockPostTouched (spec := spec) w M p (oF + 19) 18
          (CheckPost fp hp dst x m0 q0)
          (fun _ c' => PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp)
            (deserRs w fp hp x) q0 32 c')
          (fun _ => B0) := by
        refine blockPostTouched_of_det hSetDet fun c _ ⟨_, _, hhp, _⟩ => ?_
        apply execs_touchedBelow
        have hhpB : hp < B0 := by omega
        have hhp1B : hp + 1 < B0 := by omega
        have hhp2B : hp + 1 + 1 < B0 := by omega
        unfold deserValidSetup
        simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
          _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
          u2, u3, u4, u5, xF, xE, xD, regHp,
          Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
          at hhp hhpB hhp1B hhp2B ⊢
        rw [hhp]
        exact ⟨hhpB, hhp1B, hhp2B⟩
      have hbrL : p[oF + 37]? = some (.branch (.eq xP xE) ((oF + 37) + 42 + 2)) :=
        (hLoop.left (b₁ := [_]) (b₂ := dbodyCode ++ [.jump (oF + 37)])).singleton
      have hjL : p[(oF + 37) + 1 + 42]? = some (.jump (oF + 37)) := by
        have := hLoop.get (i := 1 + dbodyCode.length) (by simp [deconvLoop])
        rw [← Nat.add_assoc] at this
        simpa [deconvLoop, dbodyCode, rdCode, dfixCode, wrCode, dstepCode] using this
      have hbodyL : BlockAt p ((oF + 37) + 1) dbodyCode := by
        have h'' : BlockAt p (oF + 37) ([RAMInstr.branch (.eq xP xE) ((oF + 37) + 44)] ++
            (dbodyCode ++ [.jump (oF + 37)])) := by simpa [deconvLoop] using hLoop
        exact h''.right.left
      have hbodyDet := fun k => pkDeser_dbody_det (spec := spec) (w := w) (M := M) (p := p)
        ((oF + 37) + 1) hbodyL (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0 k hw
        (fits_mono hfit' (by
          have := div_lt_wordsFor hw0 (lt_of_lt_of_le (show 297 < 298 by norm_num) hl'); omega))
        (fits_mono hfit' (by have := Nat.div_le_self 256 w; omega))
        (fun t ht => by have := hsrcW t ht; omega) hfr hdat
      have hLoopDet := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xP xE)
        (PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0)
        (gB := dbodyG) hbrL hjL
        (fun k c pc' hI => by simpa [PkDeserInv, goto] using hI)
        (fun c _ hI => by obtain ⟨_, _, _, _, _, _, hE, _, _, hP, _⟩ := hI; simp [condHolds, hE, hP])
        (fun k c _ hI => by
          obtain ⟨hk, _, _, _, _, _, hE, _, _, hP, _⟩ := hI; simp [condHolds, hE, hP]; omega)
        hbodyDet 32
      have hLoopPT : BlockPostTouched (spec := spec) w M p (oF + 37) 44
          (PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0 32)
          (fun _ c' => PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp)
            (deserRs w fp hp x) q0 0 c')
          (fun _ => B0) := by
        refine blockPostTouched_of_det hLoopDet fun c _ hc => ?_
        refine loopG_touchedBelow (oF + 37) ((oF + 37) + 42 + 2) dbodyG
          (PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0) B0
          (fun k c₀ pc' hI => by simpa [PkDeserInv, goto] using hI) ?_ 32 c hc
        intro k c₀ hIk
        have hpc1 : (goto c₀ ((oF + 37) + 1)).pc = (oF + 37) + 1 := rfl
        have hIk1 : PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0
            (k + 1) (goto c₀ ((oF + 37) + 1)) := by
          simpa [PkDeserInv, goto] using hIk
        have hpost := ((hbodyDet k).post (goto c₀ ((oF + 37) + 1)) ⟨hpc1, hIk1⟩
          (dbodyG (goto c₀ ((oF + 37) + 1))) (by simp)).1.2.2
        have hdbody_eq : ∀ cc, dbodyG cc = execs dbodyCode cc := fun cc => by
          simp only [dbodyG, dbodyCode, execs_append]
        have hpost' : PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0
            k (dbodyG c₀) := by
          have hdq := execs_data_queries_goto dbodyCode c₀ ((oF + 37) + 1)
          rw [← hdbody_eq, ← hdbody_eq] at hdq
          unfold PkDeserInv at hpost ⊢
          rw [← hdq.1, ← hdq.2]
          exact hpost
        refine ⟨hpost', ?_⟩
        rw [hdbody_eq]
        apply execs_touchedBelow
        obtain ⟨hk, _, hW', _, hA', hD', _, _, hS', hP', _⟩ := hIk
        have ha_lt : c₀.data.regs xA + c₀.data.regs xS / c₀.data.regs xW + 1 < B0 := by
          rw [hA', hS', hW']
          have := hsrcW (9 + 9 * (32 - (k + 1))) (by omega)
          omega
        have hd_lt : c₀.data.regs xD + c₀.data.regs xP / c₀.data.regs xW + 1 < B0 := by
          rw [hD', hP', hW']
          have := Nat.div_le_self (8 * (32 - (k + 1))) w
          omega
        exact dbodyCode_tch ha_lt hd_lt
      have hClsPT : BlockPostTouched (spec := spec) w M p (oF + 37 + 44) 3
          (PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0 0)
          (fun _ _ => True) (fun _ => B0) := by
        refine simple_blockPostTouched (closeCode dst) hCls (closeCode_isSimpleAll dst) ?_
        intro c₂ _ hI _
        have hfp₂ : c₂.data.regs regFp = fp := by
          rw [hI.2.2.2.2.2.2.2.2.2.2.1 regFp (by decide) (by decide) (by decide)]
          simp [deserRs, regFp, regHp]
        exact ⟨trivial, closeCode_tch (by rw [hfp₂]; omega)⟩
      have hA1 := BlockPostTouched.seq hSetPT hLoopPT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ h2 => h2)
      have hArmPT := BlockPostTouched.seq hA1 hClsPT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ h2 => ⟨h2, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)
      have hItePT := BlockPostTouched.ite (.eq u3 u4) hBr hJmp hArmPT hElsePT
        (fun c _ hc _ => ⟨by simpa [CheckPost, goto] using hc, le_rfl, fun _ _ => trivial⟩)
        (fun c _ hc _ => ⟨by simp [goto, hc.2.2.2.2.1]; omega, le_rfl, fun _ _ => trivial⟩)
      exact (BlockPostTouched.seq hChkPT hItePT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
        (fun c _ ⟨heq, _⟩ => by
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hq, hfp, hhp, hx_eq, hm⟩ := heq
          rw [hfp, hm] at hx_eq
          exact ⟨hq, hfp, hhp, hm, hx_eq⟩)
        (fun _ _ _ _ _ _ => trivial)
        (fun c _ ⟨heq, _⟩ => by simp only [Prod.mk.injEq] at heq; rw [heq.2.2.1])
    · have hflag_nz : (298 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 11) ≠ 0 := by
        rw [hmx]
        intro hz
        exact hOk ((deser_flag_zero_iff hw m0 (x + 1) bs hunp).mp hz)
      have hArmVac : BlockPostTouched (spec := spec) w M p (oF + 16 + 1 + 2) 65
          (fun _ => False) (fun _ _ => True) (fun _ => B0) :=
        BlockPostTouched.vacuous fun _ _ h => h
      have hItePT := BlockPostTouched.ite (Pre := CheckPost fp hp dst x m0 q0)
        (Post := fun _ _ => True) (.eq u3 u4) hBr hJmp hArmVac hElsePT
        (fun c _ hc hcond => by
          obtain ⟨_, _, _, _, _, _, _, hu4, hu3⟩ := hc
          simp only [condHolds, hu3, hu4, decide_eq_true_eq] at hcond
          exact (hflag_nz hcond).elim)
        (fun c _ hc _ => ⟨by simp [goto, hc.2.2.2.2.1]; omega, le_rfl, fun _ _ => trivial⟩)
      exact (BlockPostTouched.seq hChkPT hItePT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
        (fun c _ ⟨heq, _⟩ => by
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hq, hfp, hhp, hx_eq, hm⟩ := heq
          rw [hfp, hm] at hx_eq
          exact ⟨hq, hfp, hhp, hm, hx_eq⟩)
        (fun _ _ _ _ _ _ => trivial)
        (fun c _ ⟨heq, _⟩ => by simp only [Prod.mk.injEq] at heq; rw [heq.2.2.1])
  · refine BlockPostTouched.vacuous fun c _ ⟨heq, hP, hB⟩ => hValid ?_
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, hfp, hhp, hx_eq, hm⟩ := heq
    rw [hfp] at hP hB hx_eq
    rw [hhp] at hP hB
    rw [hm] at hB hx_eq
    rw [hx_eq] at hB
    exact ⟨hP, hB⟩

theorem pkDeserializeOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (pkDeserializeOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicKeyDeserTbl_OK ℓ Pt w B hw .pkDeserialize _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => pkDeserFin w dst oF) 84
    (fun _ => pkDeserExtra) hA le_rfl
    (fun _ => by simp only [Expr.cost, pkDeserializeOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  refine (pkDeserFin_exitsTouched (a.eval ρ) hb dst room (oP + la) hroom hw hblk).mono
    (fun c _ ⟨hP, _, hr⟩ => by
      obtain ⟨_, _, hb0, hw', hbh, hfit, _⟩ := hP
      exact ⟨⟨hw', hb0, hbh, hfit⟩, hr.2.2⟩)
    (fun _ _ _ => le_rfl)

theorem atomicKeyDeserTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicKeyDeserTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicKeyDeserTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact pkDeserializeOp_OKT ℓ Pt w B hw

end KeyDeser

end Computational.Proofs.WordRAM.Compile.Touched.Inline.LiteralsAndKeys
