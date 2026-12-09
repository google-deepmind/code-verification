/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqAnsBridge  -- proof-setup: allow-public-import PqIfaceAnsBridge and the 6 PQ answer bridges appear in statements
public import Computational.Proofs.WordRAM.Native.SerI  -- proof-setup: allow-public-import NSerI, nwSerCode, SerKeepN appear in statements
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import SmallP appears in statements
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles  -- proof-setup: allow-public-import PrimW appears in statements
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode, QueryW, QueryL, QueryR appear in statements
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import BlockTouched appears in effSalt32Ser_blockTouched
import Computational.Proofs.WordRAM.Compile.CodecSchema.Schema
import Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves

/-! # Native query serializers (`SerFOK` + `PrimOKC` + `SmallP` / `QueryW` / `QueryL`) for PQXDH -/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond RAMBinOp Fits wordsFor packBits)
open ReductionDsl (Sig Ty Ops Comp Iface SigCodec AtomicSort pqAtomicSig PTag)
open SignalPqxdh (Bytes primSpec sigAndDdhSpec prfMsgKeysSpec prfHmacSpec effectiveHkdfSaltBytes)
open SignalPqxdh.NativeCodecs (instBitCodecPrimQuery instBitCodecSigQuery instBitCodecPrfMsgKeysQuery instBitCodecPrfHmacQuery)
open SignalPqxdh.Costed (FirstMsgPTag AuthPTag pqAuthPrimIface sigAndDdhOracle pqAuthSigAndDdhIface pqPrfMkIface pqPrfHmacIface msgKeysOfV)

namespace Computational.Proofs.WordRAM.Native.PqQuerySer

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp BlobAt wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 regQ writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N codeQueryN)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_qSeg1 sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW QueryL QueryR)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB fits_mono navSteps navCode navCode_length_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc DetB.len_eq iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.DslWordCodecProofs (le_wordsFor_mul packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.Code (loopC rdBit rdFix cpN cpFrameLen rdBase putBit wrConst wrBlob putBit_length wrConst_length loopC_length)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD NoListLay layMaxK layDesLenN ndes_len_eq_layDesLenN sp_nwCode_noList)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPost)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts WrInv wrInv_init wrPost_of_inv wrConst_det rdBitN_data rdBitN_safe_of wordsFor_lt)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq NSerPre NSerI nserPrefixed nserUnit nserBool nserNat nserBase nserProd nserOpt nserSum nwSerPre nwSerPost nwSerCode SerKeepN serKeepN_regFp_regQ nwSer_serFOK_of)
open Computational.Proofs.WordRAM.Native.PqLay (uint8_encode_length bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge pqPrfMkAnsBridge pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockTouched InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves (DetBT detBT_point detBT_straight detBT_seq detBT_ite_true detBT_ite_false detBT_loopK rdBit_touched_rN wrBit_detBT wrConst_detBT detB_with_blockExitsTouched)

section SmallPieces
theorem sp_qSeg3N {N : Nat} : SmallP N qSeg3N := by simp [qSeg3N, SmallP, SmallF]

theorem primW_codeQueryN {N lS lG lD : Nat} {serC guardC desC : Nat → List (RAMInstr numRegs)}
    (hS : ∀ o, o + lS ≤ N → (serC o).length = lS ∧ SmallP N (serC o))
    (hG : ∀ o, o + lG ≤ N → (guardC o).length = lG ∧ SmallP N (guardC o))
    (hD : ∀ o, o + lD ≤ N → (desC o).length = lD ∧ SmallP N (desC o)) :
    PrimW N (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1 := by
  intro offs dst o ho hd hl
  obtain ⟨hlS, hsS⟩ := hS (o + 4) (by omega); obtain ⟨hlG, hsG⟩ := hG (o + 4 + lS + 1) (by omega)
  obtain ⟨hlD, hsD⟩ := hD (o + 4 + lS + 1 + lG + 4) (by omega)
  exact ⟨by simp only [codeQueryN, qSeg1, qSeg3N, loadSlot, storeSlot, List.length_append, List.length_cons, List.length_nil, hlS, hlG, hlD]; omega,
    by simp only [codeQueryN, smallP_append]; exact ⟨⟨⟨⟨⟨⟨sp_qSeg1 ho, hsS⟩, by simp [SmallP, SmallF]⟩, hsG⟩, sp_qSeg3N⟩, hsD⟩, sp_storeSlot_regX (by omega)⟩⟩

theorem sp_iteC {N o lE lT : Nat} {cnd : RAMCond numRegs} {E T : Nat → List (RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT) (ho : o + (lE + 2 + lT) ≤ N)
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) : SmallP N (iteC cnd o E T) :=
  Compile.CodecSchema.Schema.sp_iteC hEl hTl ho hE hT

theorem sp_loopC {N o lB : Nat} {cnd : RAMCond numRegs} {B : Nat → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N) (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) :=
  Compile.CodecSchema.Schema.sp_loopC hBl ho hB

theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) := Compile.CodecSchema.Schema.sp_navCode N π
theorem sp_navSteps (N : Nat) (π : List Bool) : SmallP N (navSteps π) := (sp_navCode N π).2
theorem sp_rdBit (N : Nat) (rb rc : Fin numRegs) : SmallP N (rdBit rb rc) := Compile.CodecSchema.Schema.sp_rdBit N rb rc
theorem sp_putBit {N o : Nat} (rb rk : Fin numRegs) (e : Bool) (ho : o + ((if e then 1 else 0) + 11) ≤ N) :
    SmallP N (putBit rb rk e o) := Compile.CodecSchema.Schema.sp_putBit rb rk e ho
theorem sp_wrConst {N o : Nat} (lenR : Fin numRegs) (b : Bool) (ho : o + 12 ≤ N) :
    SmallP N (wrConst lenR b o) := Compile.CodecSchema.Schema.sp_wrConst lenR b ho
theorem sp_wrConstSeq {N : Nat} (lenR : Fin numRegs) (bs : List Bool) (o : Nat) (ho : o + 12 * bs.length ≤ N) :
    SmallP N (wrConstSeq lenR bs o) := Compile.CodecSchema.Schema.sp_wrConstSeq lenR bs o ho
theorem sp_wrBlob {N o : Nat} (lenR : Fin numRegs) (ho : o + 27 ≤ N) : SmallP N (wrBlob lenR o) := Compile.CodecSchema.Schema.sp_wrBlob lenR ho
theorem sp_wrNat {N o : Nat} (lenR : Fin numRegs) (ho : o + 51 ≤ N) : SmallP N (Code.wrNat lenR o) := Compile.CodecSchema.Schema.sp_wrNat lenR ho
theorem sp_rdFix {N k o : Nat} (hk : k ≤ N) (ho : o + 16 ≤ N) : SmallP N (rdFix k o) := Compile.CodecSchema.Schema.sp_rdFix hk ho
theorem sp_cpN {N o : Nat} (ho : o + 23 ≤ N) : SmallP N (cpN o) := Compile.CodecSchema.Schema.sp_cpN ho
theorem sp_rdBase_listFixed8 {N o : Nat} (h8 : 8 ≤ N) (ho : o + 76 ≤ N) : SmallP N (rdBase (.listFixed 8) o) :=
  Compile.CodecSchema.Schema.sp_rdBase (.listFixed 8) o h8 ho

theorem sp_nwSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) (h1 : 1 ≤ N) (hw : w ≤ N)
    (_ho : o + (5 + S0.len + 5) ≤ N) (hS : SmallP N (S0.code (o + 5))) : SmallP N (nwSerCode S0 src o) := by
  unfold nwSerCode; simp only [smallP_append]
  exact ⟨by simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; omega, hS, by simp [nwSerPost, SmallP, SmallF]⟩

@[expose] def layPbSmall {S : Sig} : {t : Ty S} → Lay t → Bool
  | _, .unit | _, .bool | _, .base _ (.listFixed 8) => true
  | _, .opt L => layPbSmall L
  | _, .prod L M | _, .sum L M => layPbSmall L && layPbSmall M
  | _, .base _ _ | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => false

@[expose] def layDesLen {S : Sig} : {t : Ty S} → Lay t → Nat
  | _, .unit => 1
  | _, .bool | _, .natFix _ => 17
  | _, .base _ fr => (cpFrameLen fr + 8) + 1
  | _, .opt L => 16 + ((5 + (layDesLen L + 2)) + 2 + 1)
  | _, .prod L M => 6 + (layDesLen L + (1 + (layDesLen M + 2)))
  | _, .sum L M => 16 + ((7 + (layDesLen M + 2)) + 2 + (7 + (layDesLen L + 2)))
  | _, .nat => 49
  | _, .list _ | _, .tag _ => 0

private theorem layPbSmall_props {S : Sig} : ∀ {t : Ty S} (L : Lay t),
    layPbSmall L = true → NoListLay L = true ∧ layMaxK L ≤ 8 ∧ layDesLen L = layDesLenN L
  | _, .unit, _ | _, .bool, _ => ⟨rfl, by simp [layMaxK], rfl⟩
  | _, .base _ fr, h => by
      cases fr with
      | listFixed k =>
          have hk : k = 8 := by unfold layPbSmall at h; split at h <;> simp_all; subst_vars; simp_all
          subst hk; exact ⟨rfl, by simp [layMaxK, DesSlope.frameMaxK], rfl⟩
      | fixed _ | seq _ _ => exact Bool.noConfusion h
  | _, .opt L, h => let ⟨hn, hk, hl⟩ := layPbSmall_props L h; ⟨hn, by simp [layMaxK]; omega, by simp [layDesLen, layDesLenN, hl]⟩
  | _, .prod L M, h | _, .sum L M, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      have ⟨hn1, hk1, hl1⟩ := layPbSmall_props L h1; have ⟨hn2, hk2, hl2⟩ := layPbSmall_props M h2
      exact ⟨by simp [NoListLay, hn1, hn2], by simp [layMaxK]; omega, by simp [layDesLen, layDesLenN, hl1, hl2]⟩
  | _, .nat, h | _, .natFix _, h | _, .list _, h | _, .tag _, h => Bool.noConfusion h
end SmallPieces

section FlatSer
theorem noTbl_of_tyFlat {S : Sig} : ∀ (t : Ty S), tyFlat t → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => noTbl_of_tyFlat t h
  | .prod t u, h | .sum t u, h => ⟨noTbl_of_tyFlat t h.1, noTbl_of_tyFlat u h.2⟩
  | .list _, h | .tbl _, h => h.elim

theorem tyNodes_pos {S : Sig} : ∀ (t : Ty S), 1 ≤ tyNodes t
  | .base _ | .unit | .bool | .nat => le_rfl
  | .opt _ | .list _ | .tbl _ | .prod _ _ | .sum _ _ => by simp [tyNodes]

@[expose] def flatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    (t : Ty S) → tyFlat t → (π : List Bool) → NSerI w sEnc lenR t π
  | .base b, _, π => nserBase h13 b π | .unit, _, π => nserUnit π | .bool, _, π => nserBool h13 π | .nat, _, π => nserNat h13 π
  | .opt t, h, π => nserOpt h13 (flatSer h13 t h (π ++ [false]))
  | .prod t u, h, π => nserProd h13 (flatSer h13 t h.1 (π ++ [false])) (flatSer h13 u h.2 (π ++ [true]))
  | .sum t u, h, π => nserSum h13 (flatSer h13 t h.1 (π ++ [true])) (flatSer h13 u h.2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => h.elim

theorem flatSer_bits {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t) (π : List Bool) (v : t.denote), (flatSer (w := w) h13 t h π).bits v = (t.bitCodec (noTbl_of_tyFlat t h)).encode v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ | .opt _, _, _, none => rfl
  | .opt t, h, π, some a => congrArg (true :: ·) (flatSer_bits h13 t h (π ++ [false]) a)
  | .prod t u, h, _, v => congrArg₂ (· ++ ·) (flatSer_bits h13 t h.1 _ v.1) (flatSer_bits h13 u h.2 _ v.2)
  | .sum t _, h, _, .inl a => congrArg (false :: ·) (flatSer_bits h13 t h.1 _ a)
  | .sum _ u, h, _, .inr b => congrArg (true :: ·) (flatSer_bits h13 u h.2 _ b)
  | .list _, h, _, _ | .tbl _, h, _, _ => h.elim

theorem flatSer_len_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t) (π : List Bool), (flatSer (w := w) h13 t h π).len ≤ tyNodes t * (2 * (π.length + tyNodes t) + 53)
  | .unit, _, _ => by simp [flatSer, nserUnit]
  | .bool, _, π | .nat, _, π | .base _, _, π => by have := navCode_length_le π; simp only [flatSer, nserBool, nserNat, nserBase, tyNodes]; omega
  | .opt t, h, π => by
      have hn := navCode_length_le π; have ih := flatSer_len_le (w := w) h13 t h (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserOpt, tyNodes]; nlinarith [ih, hn, tyNodes_pos t]
  | .prod t u, h, π => by
      have ih1 := flatSer_len_le (w := w) h13 t h.1 (π ++ [false]); have ih2 := flatSer_len_le (w := w) h13 u h.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2; simp only [flatSer, nserProd, tyNodes]; nlinarith [ih1, ih2, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, π => by
      have hn := navCode_length_le π; have ih1 := flatSer_len_le (w := w) h13 t h.1 (π ++ [true]); have ih2 := flatSer_len_le (w := w) h13 u h.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2; simp only [flatSer, nserSum, tyNodes]; nlinarith [ih1, ih2, hn, tyNodes_pos t, tyNodes_pos u]
  | .list _, h, _ | .tbl _, h, _ => h.elim

theorem sp_flatSer {S : Sig} [SigCodec S] {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t) (π : List Bool) (o : Nat), o + (flatSer (w := w) h13 t h π).len ≤ N → SmallP N ((flatSer (w := w) h13 t h π).code o)
  | .unit, _, _, _, _ => trivial
  | .bool, _, π, _, ho => by simp only [flatSer, nserBool, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  | .nat, _, π, _, ho => by simp only [flatSer, nserNat, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_wrNat lenR (by omega)⟩
  | .base _, _, π, _, ho => by simp only [flatSer, nserBase, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by omega)⟩
  | .opt t, h, π, _, ho => by
      dsimp only [flatSer, nserOpt] at ho ⊢; rw [smallP_append]
      exact ⟨sp_navCode N π, sp_iteC (lE := 12 + (flatSer (w := w) h13 t h (π ++ [false])).len) (lT := 12)
        (by simp [wrConst_length, (flatSer h13 t h _).code_length]) (wrConst_length _ _ _) (by omega)
        (by rw [smallP_append]; exact ⟨sp_wrConst lenR true (by omega), sp_flatSer h13 t h _ _ (by omega)⟩) (sp_wrConst lenR false (by omega))⟩
  | .prod t u, h, π, o, ho => by
      dsimp only [flatSer, nserProd] at ho ⊢; rw [smallP_append]
      exact ⟨sp_flatSer h13 t h.1 _ o (by omega), sp_flatSer h13 u h.2 _ _ (by omega)⟩
  | .sum t u, h, π, _, ho => by
      dsimp only [flatSer, nserSum] at ho ⊢; rw [smallP_append]
      exact ⟨sp_navCode N π, trivial, sp_iteC
        (lE := 12 + (flatSer (w := w) h13 u h.2 (π ++ [true])).len)
        (lT := 12 + (flatSer (w := w) h13 t h.1 (π ++ [true])).len)
        (by simp [wrConst_length, (flatSer h13 u h.2 _).code_length])
        (by simp [wrConst_length, (flatSer h13 t h.1 _).code_length]) (by omega)
        (by rw [smallP_append]; exact ⟨sp_wrConst lenR true (by omega), sp_flatSer h13 u h.2 _ _ (by omega)⟩)
        (by rw [smallP_append]; exact ⟨sp_wrConst lenR false (by omega), sp_flatSer h13 t h.1 _ _ (by omega)⟩)⟩
  | .list _, h, _, _, _ | .tbl _, h, _, _, _ => h.elim

theorem flatSer_time_bits_noNat_le' {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t), NoNatTbl t → ∀ (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤ 24 * ((flatSer (w := w) h13 t h π).bits v).length + tyNodes t * (2 * (π.length + tyNodes t) + 20)
  | .unit, _, _, _, _ => by simp [flatSer, nserUnit]
  | .bool, _, _, π, _ | .base _, _, _, π, _ | .opt _, _, _, π, none => by
      have := navCode_length_le π; simp only [flatSer, nserBool, nserBase, nserOpt, tyNodes, List.length_singleton]; nlinarith
  | .nat, _, hno, _, _ => hno.elim
  | .opt t, h, hno, π, some a => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_noNat_le' (w := w) h13 t h hno (π ++ [false]) a
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserOpt, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t]
  | .prod t u, h, hno, π, v => by
      have ih1 := flatSer_time_bits_noNat_le' (w := w) h13 t h.1 hno.1 (π ++ [false]) v.1
      have ih2 := flatSer_time_bits_noNat_le' (w := w) h13 u h.2 hno.2 (π ++ [true]) v.2
      simp only [List.length_append, List.length_singleton] at ih1 ih2; simp only [flatSer, nserProd, List.length_append, tyNodes]; nlinarith [ih1, ih2, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, hno, π, .inl a => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_noNat_le' (w := w) h13 t h.1 hno.1 (π ++ [true]) a
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserSum, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, hno, π, .inr b => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_noNat_le' (w := w) h13 u h.2 hno.2 (π ++ [true]) b
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserSum, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t, tyNodes_pos u]
  | .list _, h, _, _, _ | .tbl _, h, _, _, _ => h.elim

private theorem flatSer_bits_len_le_wordEnc {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t), NoNatTbl t → ∀ (π : List Bool) (v : t.denote),
      ((flatSer (w := w) h13 t h π).bits v).length ≤ (t.wordEnc w v).length * w
  | .unit, _, _, _, _ => by simp [flatSer, nserUnit]
  | .bool, _, _, _, _ | .opt _, _, _, _, none => by simp [flatSer, nserBool, nserOpt, ReductionDsl.Ty.wordEnc]; omega
  | .nat, _, hno, _, _ => hno.elim
  | .base b, _, _, _, v => by
      have := le_wordsFor_mul hw ((ReductionDsl.SigCodec.codec b).encode v).length
      simp only [flatSer, nserBase, ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length hw, sEnc, Nat.add_mul, Nat.one_mul]; omega
  | .opt t, h, hno, π, some a => by
      have := flatSer_bits_len_le_wordEnc hw h13 t h hno (π ++ [false]) a; simp only [flatSer, nserOpt, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | .prod t u, h, hno, π, v => by
      have := flatSer_bits_len_le_wordEnc hw h13 t h.1 hno.1 (π ++ [false]) v.1; have := flatSer_bits_len_le_wordEnc hw h13 u h.2 hno.2 (π ++ [true]) v.2
      simp only [flatSer, nserProd, ReductionDsl.Ty.wordEnc, List.length_append, Nat.add_mul]; omega
  | .sum t _, h, hno, π, .inl a => by
      have := flatSer_bits_len_le_wordEnc hw h13 t h.1 hno.1 (π ++ [true]) a; simp only [flatSer, nserSum, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | .sum _ u, h, hno, π, .inr b => by
      have := flatSer_bits_len_le_wordEnc hw h13 u h.2 hno.2 (π ++ [true]) b; simp only [flatSer, nserSum, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | .list _, h, _, _, _ | .tbl _, h, _, _, _ => h.elim

theorem flatSer_time_le {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty S) (h : tyFlat t) (hno : NoNatTbl t) (π : List Bool) (v : t.denote) :
    (flatSer (w := w) h13 t h π).time v ≤ 48 * (t.wordEnc w v).length * w + tyNodes t * (2 * (π.length + tyNodes t) + 20) := by
  have := flatSer_time_bits_noNat_le' (w := w) h13 t h hno π v; have := flatSer_bits_len_le_wordEnc hw h13 t h hno π v; nlinarith
end FlatSer

section EffSaltSer
private def effByte (salt? : Option Bytes) (k : Nat) : UInt8 := match salt? with | none => 0 | some bytes => bytes.getD k 0

private def effPrefixBits (salt? : Option Bytes) : Nat → List Bool
  | 0 => [] | k + 1 => effPrefixBits salt? k ++ BitCodec.encode (effByte salt? k)

private theorem effPrefixBits_length (salt? : Option Bytes) : ∀ k, (effPrefixBits salt? k).length = 8 * k
  | 0 => rfl | k + 1 => by simp [effPrefixBits, effPrefixBits_length salt? k]; omega

private theorem effPrefixBits_32_eq (salt? : Option Bytes) :
    effPrefixBits salt? 32 = (effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode := by
  have hrm : ∀ n, ((List.range n).map (effByte salt?)).flatMap BitCodec.encode = effPrefixBits salt? n := by
    intro n; induction n with | zero => rfl | succ n ih => rw [List.range_succ, List.map_append, List.flatMap_append, ih]; simp [effPrefixBits]
  rw [← hrm 32]; congr 1
  refine List.ext_getElem (by rw [(effectiveHkdfSaltBytes salt?).toList_length, List.length_map, List.length_range]) fun i _ hi2 => ?_
  have hi32 : i < 32 := by rw [(effectiveHkdfSaltBytes salt?).toList_length] at hi2; exact hi2
  simp only [List.getElem_map, List.getElem_range]
  cases salt? with
  | none => simp only [show (effectiveHkdfSaltBytes none).toList = List.replicate 32 (0 : UInt8) from rfl, effByte, List.getElem_replicate]
  | some bytes =>
      have hl : (effectiveHkdfSaltBytes (some bytes)).toList = bytes.take 32 ++ List.replicate (32 - bytes.length) (0 : UInt8) := rfl
      simp only [hl, effByte] at hi2 ⊢
      by_cases hb : i < bytes.length
      · rw [List.getElem_append_left (by simp [hb, hi32]), List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

private theorem bytes_encode_drop : ∀ (bytes : List UInt8) (k : Nat), k ≤ bytes.length → (BitCodec.encode bytes).drop (9 * k) = BitCodec.encode (bytes.drop k)
  | _, 0, _ => rfl | [], _ + 1, hk => by simp at hk
  | b :: tl, k + 1, hk => by
      have hb : BitCodec.encode (b :: tl) = (true :: BitCodec.encode b) ++ BitCodec.encode tl := rfl
      have hl : (true :: BitCodec.encode b).length = 9 := by rw [List.length_cons, uint8_encode_length]
      rw [hb, show 9 * (k + 1) = (true :: BitCodec.encode b).length + 9 * k by omega, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]
      simp only [Nat.add_sub_cancel_left, List.drop_succ_cons]; exact bytes_encode_drop tl k (by simp at hk; omega)

private theorem bytes_encode_flag (bytes : List UInt8) {k : Nat} (hk : k ≤ bytes.length) :
    9 * k < (BitCodec.encode bytes).length ∧ (BitCodec.encode bytes).getD (9 * k) false = decide (k < bytes.length) := by
  refine ⟨by rw [bytes_encode_length]; omega, ?_⟩
  rw [List.getD_eq_getElem?_getD, ← Nat.add_zero (9 * k), ← List.getElem?_drop, bytes_encode_drop bytes k hk]
  by_cases hlt : k < bytes.length
  · rw [decide_eq_true hlt, List.drop_eq_getElem_cons hlt]; rfl
  · rw [decide_eq_false hlt, List.drop_eq_nil_of_le (by omega)]; rfl

private theorem bytes_encode_byte_slice (bytes : List UInt8) {k : Nat} (hk : k < bytes.length) :
    9 * k + 1 + 8 ≤ (BitCodec.encode bytes).length ∧ ((BitCodec.encode bytes).drop (9 * k + 1)).take 8 = BitCodec.encode (bytes.getD k 0) := by
  refine ⟨by rw [bytes_encode_length]; omega, ?_⟩
  have hd : (BitCodec.encode bytes).drop (9 * k + 1) = BitCodec.encode bytes[k] ++ BitCodec.encode (bytes.drop (k + 1)) := by
    rw [← List.drop_drop, bytes_encode_drop bytes k (Nat.le_of_lt hk), List.drop_eq_getElem_cons hk]; rfl
  rw [hd, List.take_left' (uint8_encode_length bytes[k]), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

@[expose] def cpOutBit (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) := rdBit rN rSB ++ putBit rC lenR false (o + 8)
@[expose] def cpOutK (lenR : Fin numRegs) : Nat → Nat → List (RAMInstr numRegs)
  | 0, _ => [] | m + 1, o => cpOutBit lenR o ++ cpOutK lenR m (o + 19)
@[expose] def wrZeroK (lenR : Fin numRegs) : Nat → Nat → List (RAMInstr numRegs)
  | 0, _ => [] | m + 1, o => wrConst lenR false o ++ wrZeroK lenR m (o + 12)
@[expose] def saltCheckNext (o : Nat) : List (RAMInstr numRegs) := rdBit rN rSB ++ iteC (.eq rT rZ) (o + 8) (fun _ => []) (fun _ => [.const rN 0])
@[expose] def effSaltInit (o : Nat) : List (RAMInstr numRegs) :=
  .copy rX rR :: (iteC (.eq rX rZ) (o + 1) (fun o' => [.load rN rX, .bin .add rN rN rONE, .const rSB 0] ++ saltCheckNext (o' + 3)) (fun _ => [.const rN 0]) ++
    [.const rI 8, .bin .add rI rI rI, .bin .add rI rI rI])
@[expose] def effSaltBody (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  iteC (.eq rN rZ) o (fun o' => cpOutK lenR 8 o' ++ saltCheckNext (o' + 152)) (fun o' => wrZeroK lenR 8 o') ++ [.bin .sub rI rI rONE]
@[expose] def effSaltCode (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  effSaltInit o ++ loopC (.eq rI rZ) (o + 21) (effSaltBody lenR)

private theorem wrZeroK_eq (lenR : Fin numRegs) : ∀ m o, wrZeroK lenR m o = wrConstSeq lenR (List.replicate m false) o
  | 0, _ => rfl | m + 1, o => by simp [wrZeroK, wrConstSeq, List.replicate_succ, wrZeroK_eq lenR m]

private theorem cpOutK_len_qfree_sp (lenR : Fin numRegs) : ∀ m o, (cpOutK lenR m o).length = 19 * m ∧ QFree (cpOutK lenR m o) ∧ ∀ N, o + 19 * m ≤ N → SmallP N (cpOutK lenR m o)
  | 0, _ => ⟨rfl, QFree.nil, fun _ _ => trivial⟩
  | m + 1, o =>
      let ⟨hl, hq, hsp⟩ := cpOutK_len_qfree_sp lenR m (o + 19)
      ⟨by simp [cpOutK, cpOutBit, putBit_length, hl]; omega, (qfree_lit rfl).append hq, fun N ho => by
        simp only [cpOutK, cpOutBit, smallP_append]; exact ⟨⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega)⟩, hsp N (by omega)⟩⟩

private theorem saltCheckNext_props (o : Nat) : (saltCheckNext o).length = 11 ∧ QFree (saltCheckNext o) ∧ ∀ N, o + 11 ≤ N → SmallP N (saltCheckNext o) :=
  ⟨by simp [saltCheckNext, iteC], (qfree_lit rfl).append (qfree_iteC _ _ _ _ (fun _ => QFree.nil) (fun _ => qfree_lit rfl)),
   fun N ho => by unfold saltCheckNext; rw [smallP_append]; exact ⟨sp_rdBit N rN rSB, sp_iteC (lE := 0) (lT := 1) rfl rfl (by omega) trivial (by simp [SmallP, SmallF])⟩⟩

private theorem effSaltBody_len (lenR : Fin numRegs) (o : Nat) : (effSaltBody lenR o).length = 262 := by
  simp [effSaltBody, iteC, (cpOutK_len_qfree_sp lenR 8 _).1, (saltCheckNext_props _).1, wrZeroK_eq, SerI.wrConstSeq_length]

theorem effSalt_bits_length (salt? : Option Bytes) : ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode).length = 256 := by
  rw [← effPrefixBits_32_eq salt?, effPrefixBits_length]

theorem effSaltCode_length (lenR : Fin numRegs) (o : Nat) : (effSaltCode lenR o).length = 285 := by
  simp [effSaltCode, effSaltInit, iteC, (saltCheckNext_props _).1, loopC_length, effSaltBody_len]

theorem qfree_effSaltCode (lenR : Fin numRegs) (o : Nat) : QFree (effSaltCode lenR o) :=
  (QFree.cons rfl ((qfree_iteC _ _ _ _ (fun _ => (qfree_lit rfl).append (saltCheckNext_props _).2.1) (fun _ => qfree_lit rfl)).append (qfree_lit rfl))).append
    (QFree.cons rfl (((qfree_iteC _ _ _ _ (fun _ => (cpOutK_len_qfree_sp lenR 8 _).2.1.append (saltCheckNext_props _).2.1)
      (fun o' => wrZeroK_eq lenR 8 o' ▸ SerI.qfree_wrConstSeq lenR _ o')).append (qfree_lit rfl)).append (qfree_lit rfl)))

theorem sp_effSaltCode {N o : Nat} (lenR : Fin numRegs) (h8 : 8 ≤ N) (ho : o + 285 ≤ N) : SmallP N (effSaltCode lenR o) := by
  unfold effSaltCode; rw [smallP_append]
  refine ⟨⟨trivial, ?_⟩, sp_loopC (lB := 262) (effSaltBody_len lenR _) (by omega) ?_⟩
  · rw [smallP_append]
    exact ⟨sp_iteC (lE := 14) (lT := 1) (by simp [(saltCheckNext_props _).1]) rfl (by omega)
        (by rw [smallP_append]; exact ⟨by simp [SmallP, SmallF], (saltCheckNext_props _).2.2 N (by omega)⟩) (by simp [SmallP, SmallF]),
      by simp [SmallP, SmallF]; omega⟩
  · unfold effSaltBody; rw [smallP_append]
    exact ⟨sp_iteC (lE := 163) (lT := 96) (by simp [(cpOutK_len_qfree_sp lenR 8 _).1, (saltCheckNext_props _).1])
        (by simp [wrZeroK_eq, SerI.wrConstSeq_length]) (by omega)
        (by rw [smallP_append]; exact ⟨(cpOutK_len_qfree_sp lenR 8 _).2.2 N (by omega), (saltCheckNext_props _).2.2 N (by omega)⟩)
        (by rw [wrZeroK_eq]; exact sp_wrConstSeq lenR _ _ (by simp; omega)), by simp [SmallP, SmallF]⟩

private theorem wrInv_C {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {m0 : Nat → Nat} {r0 : Fin numRegs → Nat}
    {acc new : List Bool} {rem : Nat} {c : RAMCfg numRegs} (hW : WrInv w lenR m0 r0 acc new rem c) : c.data.regs rC = r0 rC :=
  hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm

private theorem wrInv_goto {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {m0 : Nat → Nat} {r0 : Fin numRegs → Nat}
    {acc new : List Bool} {rem pc' : Nat} {c : RAMCfg numRegs} (hW : WrInv w lenR m0 r0 acc new rem c) :
    WrInv w lenR m0 r0 acc new rem (goto c pc') := hW.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)

private theorem blob_rd_at {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {m0 : Nat → Nat} {r0 : Fin numRegs → Nat}
    {acc new bs : List Bool} {hb H ptr pos rem : Nat} {c : RAMCfg numRegs}
    (hBl : BlobAt w m0 hb H ptr bs) (hHC : H ≤ r0 rC) (hbsF : Fits w bs.length) (hpos : pos < bs.length)
    (hN : c.data.regs rN = ptr + 1) (hSB : c.data.regs rSB = pos) (hW : WrInv w lenR m0 r0 acc new rem c) :
    SafeAll w (rdBit rN rSB) c ∧ WrInv w lenR m0 r0 acc new rem (execs (rdBit rN rSB) c) ∧
    (execs (rdBit rN rSB) c).data.regs rT = (if bs.getD pos false then 1 else 0) ∧
    (execs (rdBit rN rSB) c).data.regs rSB = pos + 1 ∧ (execs (rdBit rN rSB) c).data.regs rN = ptr + 1 ∧
    (execs (rdBit rN rSB) c).data.regs rI = c.data.regs rI := by
  obtain ⟨hM, hT, hSB', hR⟩ := rdBitN_data c hW.pre.one hW.pre.wr
  have hw := hW.pre.wpos; have hlt := wordsFor_lt hw hpos; have hBl3 := hBl.2.2.1; have hC0 := wrInv_C h13 hW
  have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) = bs.getD pos false := by
    have e1 := ((Bits.bitsAt_zero_iff hw m0 (ptr + 1) bs).mpr hBl.2.2.2) pos hpos; simp only [Nat.zero_add] at e1
    rw [hN, hSB, hW.mem, writeWords_below _ _ _ (by omega), e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]; rfl
  exact ⟨rdBitN_safe_of c hw hW.pre.one hW.pre.wr (by rw [hN, hSB]; exact fits_mono hW.pre.fit (by rw [hC0]; omega))
      (by rw [hSB]; exact fits_mono hbsF (by omega)),
    hW.congr h13 hM (fun i a b _ _ _ d => hR i a b d), by rw [hT, e2], by rw [hSB', hSB],
    by rw [hR rN (by decide) (by decide) (by decide), hN], hR rI (by decide) (by decide) (by decide)⟩

private theorem cpOutK_detBT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc bs : List Bool) (hb H ptr j : Nat) (hBl : BlobAt w m0 hb H ptr bs) (hHC : H ≤ r0 rC)
    (hF : Fits w bs.length) :
    ∀ (m pos rem o : Nat) (new : List Bool), pos + m ≤ bs.length → BlockAt p o (cpOutK lenR m o) →
      ∃ g, DetBT (spec := spec) w M p o (19 * m)
        (fun c => WrInv w lenR m0 r0 acc new (m + rem) c ∧ c.data.regs rN = ptr + 1 ∧
          c.data.regs rSB = pos ∧ c.data.regs rI = j)
        g (fun _ c' => WrInv w lenR m0 r0 acc (new ++ (bs.drop pos).take m) rem c' ∧
          c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = pos + m ∧ c'.data.regs rI = j)
        (19 * m) (fun _ => r0 rC + wordsFor w (acc.length + new.length + (m + rem)))
  | 0, _, _, o, _, _, _ =>
      ⟨id, ((detBT_straight (spec := spec) (w := w) (M := M) (p := p) [] o (fun _ hi => by simp at hi)
        _ _ (fun _ _ => trivial) (fun _ _ _ => trivial)).mono (fun _ h => h)
        (fun _ _ ⟨hW, hN, hSB, hI⟩ _ => ⟨by simpa using hW, hN, hSB, hI⟩) (fun _ _ _ => le_rfl) le_rfl).len_eq rfl⟩
  | m + 1, pos, rem, o, new, hpm, hc => by
      obtain ⟨hc0, hc2⟩ := blockAt_app hc (by simp [cpOutBit, putBit_length] : (cpOutBit lenR o).length = 19)
      obtain ⟨hc1a, hc1b⟩ := blockAt_app hc0 (rfl : (rdBit rN rSB).length = 8)
      set B₀ := r0 rC + wordsFor w (acc.length + new.length + (m + 1 + rem))
      have h1a := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) o hc1a
        (fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧ c.data.regs rN = ptr + 1 ∧
          c.data.regs rSB = pos ∧ c.data.regs rI = j) (fun _ => B₀)
        (fun _ ⟨hW, hN, hSB, _⟩ => (blob_rd_at h13 hBl hHC hF (by omega) hN hSB hW).1)
        (fun _ _ ⟨hW, hN, hSB, _⟩ => by
          have := wordsFor_lt hW.pre.wpos (by omega : pos < bs.length); have := hBl.2.2.1
          exact rdBit_touched_rN hW.pre.wr (by rw [hN, hSB]; omega))).len_eq rfl
      obtain ⟨_, h1b⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 8) hc1b
      have h1 := (detBT_seq h1a (h1b.len_eq (by simp [putBit_length]))
        (fun _ _ ⟨hW, hN, hSB, _⟩ _ =>
          let r := blob_rd_at h13 hBl hHC hF (by omega) hN hSB (hW.mono (k' := m + rem + 1) (by omega))
          ⟨m0, r0, acc, new, m + rem, bs.getD pos false, r.2.1, r.2.2.1⟩)
        (fun _ _ _ => le_rfl)
        (fun _ _ ⟨hW, hN, hSB, _⟩ _ => by
          have r := blob_rd_at h13 hBl hHC hF (by omega) hN hSB (hW.mono (k' := m + rem + 1) (by omega))
          rw [wrInv_C h13 r.2.1, r.2.1.pre.len, List.length_append]
          exact Nat.add_le_add_left (BitsRdBase.wordsFor_mono (by omega)) _)).len_eq (by decide : 8 + 11 = 19)
      obtain ⟨_, h2⟩ := cpOutK_detBT (spec := spec) lenR h13 m0 r0 acc bs hb H ptr j hBl hHC hF m
        (pos + 1) rem (o + 19) (new ++ [bs.getD pos false]) (by omega) hc2
      have h12 := detBT_seq h1 h2 (fun _ _ ⟨hW, hN, hSB, hI⟩ ⟨_, hq⟩ => by
        have r := blob_rd_at h13 hBl hHC hF (by omega) hN hSB (hW.mono (k' := m + rem + 1) (by omega))
        have a := hq m0 r0 acc new (m + rem) (bs.getD pos false) r.2.1 r.2.2.1
        exact ⟨a.1, by rw [a.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, r.2.2.2.2.1],
          by rw [a.2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, r.2.2.2.1],
          by rw [a.2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, r.2.2.2.2.2, hI]⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by
          simp only [List.length_append, List.length_singleton]
          exact Nat.add_le_add_left (BitsRdBase.wordsFor_mono (by omega)) _)
      refine ⟨_, (h12.mono (t' := 19 * (m + 1)) (fun _ h => h)
        (fun _ _ _ ⟨_, hW2, hN2, hSB2, hI2⟩ => ?_) (fun _ _ _ => le_rfl)
        (by simp [rdBit]; omega)).len_eq (by omega)⟩
      have hdrop : (bs.drop pos).take (m + 1) = bs.getD pos false :: (bs.drop (pos + 1)).take m := by
        rw [List.drop_eq_getElem_cons (by omega : pos < bs.length), List.take_succ_cons,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      exact ⟨hW2.new_eq (by rw [hdrop, List.append_assoc, List.singleton_append]), hN2, by omega, hI2⟩

private theorem wrZeroK_detBT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc : List Bool) (j : Nat) :
    ∀ (m rem o : Nat) (new : List Bool), BlockAt p o (wrZeroK lenR m o) →
      ∃ g, DetBT (spec := spec) w M p o (12 * m)
        (fun c => WrInv w lenR m0 r0 acc new (m + rem) c ∧ c.data.regs rN = 0 ∧ c.data.regs rI = j)
        g (fun _ c' => WrInv w lenR m0 r0 acc (new ++ List.replicate m false) rem c' ∧ c'.data.regs rN = 0 ∧ c'.data.regs rI = j)
        (12 * m) (fun _ => r0 rC + wordsFor w (acc.length + new.length + (m + rem)))
  | 0, _, o, _, _ =>
      ⟨id, ((detBT_straight (spec := spec) (w := w) (M := M) (p := p) [] o (fun _ hi => by simp at hi) _ _ (fun _ _ => trivial) (fun _ _ _ => trivial)).mono
        (fun _ h => h) (fun _ _ ⟨hW, hN, hI⟩ _ => ⟨by simpa using hW, hN, hI⟩) (fun _ _ _ => le_rfl) le_rfl).len_eq rfl⟩
  | m + 1, rem, o, new, hc => by
      obtain ⟨hc1, hc2⟩ := blockAt_app hc (wrConst_length lenR false o)
      obtain ⟨_, hg0⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 false o hc1
      obtain ⟨_, hT⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false o hc1
      have h1 := (detB_with_blockExitsTouched (DetB.len_eq hg0 (wrConst_length lenR false o))
        (hT.toBlockExitsTouched.mono (fun _ _ ⟨_, _, a, nw, _, hW⟩ => ⟨a ++ nw, SerI.wrPre_mono hW.pre (by omega)⟩) (fun _ _ _ => le_rfl))).mono
        (Pre' := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧ c.data.regs rN = 0 ∧ c.data.regs rI = j)
        (Q' := fun _ c' => WrInv w lenR m0 r0 acc (new ++ [false]) (m + rem) c' ∧ c'.data.regs rN = 0 ∧ c'.data.regs rI = j)
        (B' := fun _ => r0 rC + wordsFor w (acc.length + new.length + (m + 1 + rem)))
        (fun _ ⟨hW, _, _⟩ => ⟨m0, r0, acc, new, m + rem, hW.mono (k' := m + rem + 1) (by omega)⟩)
        (fun _ _ ⟨hW, hN, hI⟩ hq => let a := hq m0 r0 acc new (m + rem) (hW.mono (k' := m + rem + 1) (by omega))
          ⟨a.1, (a.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hN,
            (a.2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hI⟩)
        (fun _ _ ⟨hW, _, _⟩ => by rw [wrInv_C h13 hW, hW.pre.len, List.length_append]; exact Nat.add_le_add_left (BitsRdBase.wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := wrZeroK_detBT (spec := spec) lenR h13 m0 r0 acc j m rem (o + 12) (new ++ [false]) hc2
      have h12 := detBT_seq h1 h2 (fun _ _ _ q => q) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => by simp only [List.length_append, List.length_singleton]; exact Nat.add_le_add_left (BitsRdBase.wordsFor_mono (by omega)) _)
      exact ⟨_, (h12.len_eq (l' := 12 * (m + 1)) (by omega)).mono (t' := 12 * (m + 1)) (fun _ h => h)
        (fun _ _ _ ⟨_, hW2, hN2, hI2⟩ => ⟨hW2.new_eq (by rw [List.replicate_succ, List.append_assoc, List.singleton_append]), hN2, hI2⟩) (fun _ _ _ => le_rfl) (by omega)⟩

private def SaltMode (ptr : Nat) (salt? : Option Bytes) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  match salt? with | none => c.data.regs rN = 0 | some bytes => if k < bytes.length then c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k + 1 else c.data.regs rN = 0

private theorem SaltMode.congr {ptr k : Nat} {salt? : Option Bytes} {c c' : RAMCfg numRegs}
    (h : SaltMode ptr salt? k c) (hN : c'.data.regs rN = c.data.regs rN) (hSB : c'.data.regs rSB = c.data.regs rSB) : SaltMode ptr salt? k c' := by
  cases salt? with
  | none => exact hN.trans h
  | some bytes =>
      dsimp only [SaltMode] at h ⊢; split_ifs at h ⊢ with hk
      · exact ⟨hN.trans h.1, hSB.trans h.2⟩
      · exact hN.trans h

private theorem saltCheckNext_detBT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc new : List Bool) (bytes : Bytes) (hb H ptr k rem o : Nat)
    (hBl : BlobAt w m0 hb H ptr (BitCodec.encode bytes)) (hHC : H ≤ r0 rC) (hF : Fits w (BitCodec.encode bytes).length)
    (hk : k ≤ bytes.length) (hc : BlockAt p o (saltCheckNext o)) :
    ∃ g, DetBT (spec := spec) w M p o 11 (fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k)
      g (fun c c' => WrInv w lenR m0 r0 acc new rem c' ∧ SaltMode ptr (some bytes) k c' ∧ c'.data.regs rI = c.data.regs rI) 11 (fun _ => r0 rC) := by
  obtain ⟨hc1, hc2⟩ := blockAt_app hc (rfl : (rdBit rN rSB).length = 8); obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc2
  obtain ⟨hfl_lt, hfl_val⟩ := bytes_encode_flag bytes hk
  have h1 := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) o hc1
    (fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k) (fun _ => r0 rC)
    (fun _ ⟨hW, hN, hSB⟩ => (blob_rd_at h13 hBl hHC hF hfl_lt hN hSB hW).1)
    (fun _ _ ⟨hW, hN, hSB⟩ => by have := wordsFor_lt hW.pre.wpos hfl_lt; have := hBl.2.2.1; exact rdBit_touched_rN hW.pre.wr (by rw [hN, hSB]; omega))).len_eq rfl
  by_cases hlt : k < bytes.length
  · have hE0 := ((detBT_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hE
      (fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k + 1) (fun _ => r0 rC)
      (fun _ _ => trivial) (fun _ _ _ => trivial)).len_eq rfl).mono
      (Q' := fun c c' => WrInv w lenR m0 r0 acc new rem c' ∧ c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = 9 * k + 1 ∧ c'.data.regs rI = c.data.regs rI)
      (fun _ h => h) (fun _ _ ⟨h1, h2, h3⟩ _ => ⟨h1, h2, h3, rfl⟩) (fun _ _ _ => le_rfl) le_rfl
    have hI := detBT_ite_false (.eq rT rZ) hbr hj hE0
      (Pre := fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rT = 1 ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k + 1)
      (fun _ _ ⟨hW, hT1, _⟩ => by simp [condHolds, hT1, hW.pre.zero]) (fun _ _ ⟨hW, _, hN, hSB⟩ => ⟨wrInv_goto h13 hW, hN, hSB⟩) (fun _ _ _ => le_rfl)
    have h12 := detBT_seq h1 hI (fun _ _ ⟨hW, hN, hSB⟩ _ => let r := blob_rd_at h13 hBl hHC hF hfl_lt hN hSB hW; ⟨r.2.1, by rw [r.2.2.1, hfl_val, decide_eq_true hlt]; rfl, r.2.2.2.2.1, r.2.2.2.1⟩) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, (h12.mono (t' := 11) (fun _ h => h) (fun _ _ ⟨hW, hN, hSB⟩ ⟨_, hW', hN', hSB', hI'⟩ =>
      ⟨wrInv_goto h13 hW', by simp only [SaltMode, hlt, ↓reduceIte]; exact ⟨hN', hSB'⟩, hI'.trans (blob_rd_at h13 hBl hHC hF hfl_lt hN hSB hW).2.2.2.2.2⟩) (fun _ _ _ => le_rfl) (by decide)).len_eq (by decide)⟩
  · have hT0 := ((detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.const rN 0] _ hT (WrInv w lenR m0 r0 acc new rem) (fun _ => r0 rC)
      (fun _ _ => ⟨Nat.two_pow_pos w, trivial⟩) (fun _ _ _ => ⟨trivial, trivial⟩)).len_eq rfl).mono
      (Q' := fun c c' => WrInv w lenR m0 r0 acc new rem c' ∧ c'.data.regs rN = 0 ∧ c'.data.regs rI = c.data.regs rI)
      (fun _ h => h) (fun _ _ hW _ => ⟨hW.set h13 rN (by simp) 0 rfl, by simp [exec], by simp [exec]⟩) (fun _ _ _ => le_rfl) le_rfl
    have hI := detBT_ite_true (.eq rT rZ) hbr hj hT0 (Pre := fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rT = 0)
      (fun _ _ ⟨hW, hT0'⟩ => by simp [condHolds, hT0', hW.pre.zero]) (fun _ _ ⟨hW, _⟩ => wrInv_goto h13 hW) (fun _ _ _ => le_rfl)
    have h12 := detBT_seq h1 hI (fun _ _ ⟨hW, hN, hSB⟩ _ => let r := blob_rd_at h13 hBl hHC hF hfl_lt hN hSB hW; ⟨r.2.1, by rw [r.2.2.1, hfl_val, decide_eq_false hlt]; rfl⟩) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, (h12.mono (t' := 11) (fun _ h => h) (fun _ _ ⟨hW, hN, hSB⟩ ⟨_, hW', hN', hI'⟩ =>
      ⟨hW', by simp only [SaltMode, hlt, ↓reduceIte]; exact hN', hI'.trans (blob_rd_at h13 hBl hHC hF hfl_lt hN hSB hW).2.2.2.2.2⟩) (fun _ _ _ => le_rfl) (by decide)).len_eq (by decide)⟩

private theorem effSalt32Ser_detBT {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (hw6 : 6 ≤ w) (s : ℕ+)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H R : Nat) (salt? : Option Bytes) (acc : List Bool)
    (hc : BlockAt p o (effSaltCode lenR o)) :
    ∃ g, DetBT (spec := spec) w M p o 285
      (NSerPre (S := pqAtomicSig) w sEnc lenR hb H R (.opt (.base (AtomicSort.pbytes s))) salt? [] acc 256)
      g (WrPost w lenR acc ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode)) 6800
      (fun c => c.data.regs rC + wordsFor w (acc.length + 256)) := by
  obtain ⟨hInit, hLoop⟩ := blockAt_app hc
    (by simp [effSaltInit, iteC, (saltCheckNext_props _).1] : (effSaltInit o).length = 21)
  obtain ⟨hbrL, hjL, hBody⟩ := loopC_parts hLoop
  obtain ⟨hCopy, hInitRest⟩ := blockAt_app (b₁ := [.copy rX rR]) hInit rfl
  obtain ⟨hInitIte, hSet32⟩ := blockAt_app (n := 17)
    (show BlockAt p (o + 1) (iteC (.eq rX rZ) (o + 1)
      (fun o' => [.load rN rX, .bin .add rN rN rONE, .const rSB 0] ++ saltCheckNext (o' + 3))
      (fun _ => [.const rN 0]) ++ [.const rI 8, .bin .add rI rI rI, .bin .add rI rI rI]) from hInitRest)
    (by simp [iteC, (saltCheckNext_props _).1])
  obtain ⟨hbrI, hjI, hEI, hTI⟩ := iteC_parts hInitIte
  obtain ⟨hBIte, hBDec⟩ := blockAt_app hBody
    (by simp [iteC, (cpOutK_len_qfree_sp lenR 8 _).1, (saltCheckNext_props _).1, wrZeroK_eq,
      SerI.wrConstSeq_length] : (iteC (.eq rN rZ) (o + 21 + 1) _ _).length = 261)
  obtain ⟨hbrB, hjB, hEB, hTB⟩ := iteC_parts hBIte
  have hfit : ∀ n < 64, Fits w n := fun _ hn => lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two hw6)
  refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
  set m0 := c0.data.mem; set r0 := c0.data.regs; set B₀ := r0 rC + wordsFor w (acc.length + 256)
  let WI := WrInv w lenR m0 r0 acc
  let SM := SaltMode (m0 R) salt?
  let Inv : Nat → RAMCfg numRegs → Prop := fun j c =>
    j ≤ 32 ∧ c.data.regs rI = j ∧ WI (effPrefixBits salt? (32 - j)) (8 * j) c ∧ SM (32 - j) c
  have hCpy := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rX rR] o hCopy
    (· = c0) (fun _ => B₀) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ => ⟨trivial, trivial⟩)).len_eq rfl
  have hS32 := ((detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [.const rI 8, .bin .add rI rI rI, .bin .add rI rI rI] (o + 1 + 17) hSet32
    (fun c => WI [] 256 c ∧ SM 0 c) (fun _ => B₀)
    (fun _ _ => by simp [SafeAll, Safe, exec, RAMBinOp.eval, hfit 8 (by decide), hfit 16 (by decide), hfit 32 (by decide)])
    (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)).len_eq rfl).mono (Q' := fun _ c' => Inv 32 c') (fun _ h => h)
    (fun c _ ⟨hW, hM⟩ _ => by
      let c1 := exec (.const rI 8) c; let c2 := exec (.bin .add rI rI rI) c1
      exact ⟨le_rfl, by simp [execs, exec, RAMBinOp.eval],
        (((hW.set (c' := c1) h13 rI (by simp) 8 rfl).set (c' := c2) h13 rI (by simp) 16
          (by simp [c2, c1, exec, RAMBinOp.eval])).set h13 rI (by simp) 32
          (by simp [c2, c1, execs, exec, RAMBinOp.eval])),
        hM.congr (by simp [execs, exec]) (by simp [execs, exec])⟩) (fun _ _ _ => le_rfl) le_rfl
  have hSub := ((detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.bin .sub rI rI rONE] _ hBDec
    (fun c => ∃ j < 32, c.data.regs rI = j + 1 ∧ c.data.regs rONE = 1) (fun _ => B₀)
    (fun _ ⟨j, hj, hI, h1⟩ => by simp [SafeAll, Safe, RAMBinOp.eval, hI, h1, hfit j (by omega)])
    (fun _ _ _ => ⟨trivial, trivial⟩)).len_eq rfl).mono
    (Q' := fun c c' => ∀ j < 32, c.data.regs rI = j + 1 →
      WI (effPrefixBits salt? (32 - j)) (8 * j) c → SM (32 - j) c → Inv j c')
    (fun _ h => h) (fun _ _ _ _ j hj hI hW hM =>
      ⟨by omega, by simp [exec, RAMBinOp.eval, hI, hW.pre.one], hW.set h13 rI (by simp) _ rfl,
       hM.congr (by simp [exec]) (by simp [exec])⟩) (fun _ _ _ => le_rfl) le_rfl
  have mkZeroBody : ∀ j, j < 32 → effByte salt? (32 - (j + 1)) = 0 →
      (∀ c, SM (32 - (j + 1)) c → c.data.regs rN = 0) →
      (∀ c c', SM (32 - (j + 1)) c → c'.data.regs rN = 0 → SM (32 - j) c') →
      ∃ g, DetBT (spec := spec) w M p (o + 21 + 1) 261 (Inv (j + 1)) g
        (fun _ c' => c'.data.regs rI = j + 1 ∧ WI (effPrefixBits salt? (32 - j)) (8 * j) c' ∧
          SM (32 - j) c') 199 (fun _ => B₀) := fun j hj32 hZ hM0 hMN => by
    obtain ⟨_, hWr⟩ := wrZeroK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc (j + 1)
      8 (8 * j) _ (effPrefixBits salt? (32 - (j + 1))) hTB
    have hI := detBT_ite_true (.eq rN rZ) hbrB hjB hWr (Pre := Inv (j + 1)) (B := fun _ => B₀)
      (fun c _ ⟨_, _, hW, hM⟩ => by simp [condHolds, hM0 c hM, hW.pre.zero])
      (fun c _ ⟨_, hI', hW, hM⟩ => ⟨wrInv_goto h13 (hW.mono (by omega)), hM0 c hM, hI'⟩)
      (fun _ _ _ => by rw [effPrefixBits_length]; exact Nat.add_le_add_left (BitsRdBase.wordsFor_mono (by omega)) _)
    refine ⟨_, (hI.mono (t' := 199) (fun _ h => h) (fun _ _ ⟨_, _, _, hM⟩ ⟨hW', hN', hI'⟩ => ?_)
      (fun _ _ _ => le_rfl) (by decide)).len_eq
      (by simp [(cpOutK_len_qfree_sp lenR 8 _).1, (saltCheckNext_props _).1, wrZeroK_eq, SerI.wrConstSeq_length])⟩
    refine ⟨hI', ?_, hMN _ _ hM hN'⟩; rw [show 32 - j = 32 - (j + 1) + 1 by omega]
    exact hW'.new_eq (by dsimp only [effPrefixBits]; rw [hZ, show BitCodec.encode (0 : UInt8) = List.replicate 8 false by decide])
  have hInitMid : ∃ gM, DetBT (spec := spec) w M p (o + 1) 17 (fun c => WI [] 256 c ∧ c.data.regs rX = R) gM
      (fun _ c' => WI [] 256 c' ∧ SM 0 c') 16 (fun _ => B₀) := by
    cases salt? with
    | none =>
        have hR0 : R = 0 := hpre.repr
        have hTN := ((detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.const rN 0] _ hTI
          (WI [] 256) (fun _ => B₀) (fun _ _ => ⟨hfit 0 (by decide), trivial⟩) (fun _ _ _ => ⟨trivial, trivial⟩)).len_eq rfl).mono
          (Q' := fun _ c' => WI [] 256 c' ∧ c'.data.regs rN = 0) (fun _ h => h)
          (fun _ _ hW _ => ⟨hW.set h13 rN (by simp) 0 rfl, by simp [exec]⟩) (fun _ _ _ => le_rfl) le_rfl
        exact ⟨_, ((detBT_ite_true (.eq rX rZ) hbrI hjI hTN (Pre := fun c => WI [] 256 c ∧ c.data.regs rX = R)
          (fun _ _ ⟨hW, hX⟩ => by simp [condHolds, hX, hR0, hW.pre.zero]) (fun _ _ ⟨hW, _⟩ => wrInv_goto h13 hW)
          (fun _ _ _ => le_rfl)).mono (t' := 16) (fun _ h => h) (fun _ _ _ q => q) (fun _ _ _ => le_rfl)
          (by decide)).len_eq (by simp [(saltCheckNext_props _).1])⟩
    | some bytes =>
        obtain ⟨hRpos, _, hRleH, hptr, hF, hBl⟩ := hpre.repr; dsimp only [Compile.MacroWord.Nav.navFrom] at hRpos hRleH hptr hF hBl
        have hHC : H ≤ r0 rC := hpre.hpLeC
        obtain ⟨hEP, hEC⟩ := blockAt_app hEI (rfl : ([RAMInstr.load rN rX, .bin .add rN rN rONE, .const rSB 0]).length = 3)
        have hL3 := ((detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          [.load rN rX, .bin .add rN rN rONE, .const rSB 0] _ hEP
          (fun c => WI [] 256 c ∧ c.data.regs rX = R) (fun _ => B₀)
          (fun c ⟨hW, hX⟩ => by
            have hmR : c.data.mem R = m0 R := by rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
            have hpH : m0 R + 1 ≤ H := by have := hBl.2.2.1; change m0 R + 1 + _ ≤ H at this; omega
            have hpF : Fits w (m0 R + 1) := fits_mono hW.pre.fit (by rw [wrInv_C h13 hW]; omega)
            simp [SafeAll, Safe, exec, RAMBinOp.eval, hX, hmR, hW.pre.one, hfit 0 (by decide), hpF])
          (fun _ _ ⟨_, hX⟩ => by have : R < B₀ := (by omega); simp [InstrsTouchedBelow, InstrTouchedBelow, hX, this])).len_eq rfl).mono
          (Q' := fun _ c' => WI [] 256 c' ∧ c'.data.regs rN = m0 R + 1 ∧ c'.data.regs rSB = 0) (fun _ h => h)
          (fun c _ ⟨hW, hX⟩ _ => by
            have hmR : c.data.mem R = m0 R := by rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
            let c1 := exec (.load rN rX) c; let c2 := exec (.bin .add rN rN rONE) c1
            exact ⟨(((hW.set (c' := c1) h13 rN (by simp) (m0 R) (by simp [c1, exec, hX, hmR])).set
              (c' := c2) h13 rN (by simp) (m0 R + 1) (by simp [c2, c1, exec, RAMBinOp.eval, hX, hmR, hW.pre.one])).set
              h13 rSB (by simp) 0 rfl),
              by simp [execs, exec, RAMBinOp.eval, hX, hmR, hW.pre.one], by simp [execs, exec]⟩) (fun _ _ _ => le_rfl) le_rfl
        obtain ⟨_, hChk⟩ := saltCheckNext_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc []
          bytes hb H (m0 R) 0 256 _ hBl hHC hF (Nat.zero_le _) hEC
        have hI := detBT_ite_false (.eq rX rZ) hbrI hjI
          ((detBT_seq hL3 hChk (fun _ _ _ q => q) (fun _ _ _ => le_rfl)
            (fun _ _ _ _ => Nat.le_add_right _ _)).len_eq (by decide : 3 + 11 = 14))
          (Pre := fun c => WI [] 256 c ∧ c.data.regs rX = R)
          (fun _ _ ⟨hW, hX⟩ => by simp only [condHolds, decide_eq_false_iff_not, hX, hW.pre.zero]; omega)
          (fun _ _ ⟨hW, hX⟩ => ⟨wrInv_goto h13 hW, hX⟩) (fun _ _ _ => le_rfl)
        exact ⟨_, (hI.mono (t' := 16) (fun _ h => h)
          (fun _ _ _ ⟨_, hW', hM', _⟩ => ⟨wrInv_goto h13 hW', hM'.congr rfl rfl⟩)
          (fun _ _ _ => le_rfl) (by decide)).len_eq (by simp [(saltCheckNext_props _).1])⟩
  have hBodyK : ∀ j, ∃ g, DetBT (spec := spec) w M p (o + 21 + 1)
      (effSaltBody lenR (o + 21 + 1)).length (Inv (j + 1)) g (fun _ c' => Inv j c') 200 (fun _ => B₀) := fun j => by
    by_cases hj32 : j < 32
    · have hIteJ : ∃ g, DetBT (spec := spec) w M p (o + 21 + 1) 261 (Inv (j + 1)) g
          (fun _ c' => c'.data.regs rI = j + 1 ∧ WI (effPrefixBits salt? (32 - j)) (8 * j) c' ∧
            SM (32 - j) c') 199 (fun _ => B₀) := by
        cases salt? with
        | none => exact mkZeroBody j hj32 rfl (fun _ h => h) (fun _ _ _ h => h)
        | some bytes =>
            set k := 32 - (j + 1); have hk1 : 32 - j = k + 1 := by omega
            by_cases hkb : k < bytes.length
            · obtain ⟨_, _, _, _, hF, hBl⟩ := hpre.repr; dsimp only [Compile.MacroWord.Nav.navFrom] at hF hBl
              have hHC : H ≤ r0 rC := hpre.hpLeC; obtain ⟨hE1, hE2⟩ := blockAt_app hEB (cpOutK_len_qfree_sp lenR 8 _).1
              obtain ⟨hlenB, hsliceB⟩ := bytes_encode_byte_slice bytes hkb
              obtain ⟨_, hC⟩ := cpOutK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc
                (BitCodec.encode bytes) hb H (m0 R) (j + 1) hBl hHC hF 8 (9 * k + 1) (8 * j) _
                (effPrefixBits (some bytes) k) hlenB hE1
              obtain ⟨_, hN⟩ := saltCheckNext_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc
                (effPrefixBits (some bytes) (k + 1)) bytes hb H (m0 R) (k + 1) (8 * j) _ hBl hHC hF (by omega) hE2
              have hCN := (detBT_seq hC hN (B := fun _ => B₀)
                (fun _ _ _ ⟨hW1, hN1, hSB1, _⟩ => ⟨hW1.new_eq (by rw [hsliceB]; rfl), hN1, by omega⟩)
                (fun _ _ _ => by rw [effPrefixBits_length]; exact Nat.add_le_add_left (BitsRdBase.wordsFor_mono (by omega)) _)
                (fun _ _ _ _ => Nat.le_add_right _ _)).len_eq (by decide : 19 * 8 + 11 = 163)
              have hI := detBT_ite_false (.eq rN rZ) hbrB hjB hCN (Pre := Inv (j + 1))
                (fun _ _ ⟨_, _, hW, hM⟩ => by
                  simp only [SM, SaltMode, show 32 - (j + 1) < bytes.length from hkb, ↓reduceIte] at hM
                  simp only [condHolds, decide_eq_false_iff_not, hM.1, hW.pre.zero]; omega)
                (fun _ _ ⟨_, hI', hW, hM⟩ => by
                  simp only [SM, SaltMode, show 32 - (j + 1) < bytes.length from hkb, ↓reduceIte] at hM
                  exact ⟨wrInv_goto h13 (hW.mono (by omega)), hM.1, hM.2, hI'⟩) (fun _ _ _ => le_rfl)
              refine ⟨_, (hI.mono (t' := 199) (fun _ h => h)
                (fun _ _ _ ⟨⟨_, _, _, hI1⟩, hW', hM', hI'⟩ => ⟨hI'.trans hI1, hk1 ▸ wrInv_goto h13 hW', hk1 ▸ hM'.congr rfl rfl⟩)
                (fun _ _ _ => le_rfl) (by decide)).len_eq
                (by simp [(cpOutK_len_qfree_sp lenR 8 _).1, (saltCheckNext_props _).1, wrZeroK_eq, SerI.wrConstSeq_length])⟩
            · exact mkZeroBody j hj32
                (by simp only [effByte, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : bytes.length ≤ 32 - (j + 1))]; rfl)
                (fun _ hM => by simp only [SM, SaltMode, show ¬(32 - (j + 1) < bytes.length) from hkb, ↓reduceIte] at hM; exact hM)
                (fun _ _ _ hN' => by rw [hk1]; simp only [SM, SaltMode, show ¬(k + 1 < bytes.length) by omega, ↓reduceIte]; exact hN')
      obtain ⟨_, hIJ⟩ := hIteJ
      exact ⟨_, ((detBT_seq hIJ hSub (fun _ _ _ ⟨hI', hW', _⟩ => ⟨j, hj32, hI', hW'.pre.one⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).mono (t' := 200) (fun _ h => h)
        (fun _ _ _ ⟨⟨hI', hW', hM'⟩, hS⟩ => hS j hj32 hI' hW' hM') (fun _ _ _ => le_rfl)
        (by decide)).len_eq (effSaltBody_len lenR _).symm⟩
    · exact ⟨id, (Compile.CodecSchema.Leaves.detBT_vac _ _ 200 id (fun _ _ => False) (fun _ => B₀)).mono
        (fun _ ⟨hj, _⟩ => hj32 (by omega)) (fun _ _ ⟨hj, _⟩ _ => False.elim (hj32 (by omega))) (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hInitM⟩ := hInitMid
  have hInitAll := (detBT_seq (detBT_seq hCpy hInitM
    (fun c _ hc0 _ => by subst hc0; exact ⟨(wrInv_init hpre.wrPre).set (c' := exec (.copy rX rR) c) h13 rX (by simp) (r0 rR) rfl, by simp [exec, hpre.root]⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) hS32 (fun _ _ _ ⟨_, hWM⟩ => hWM) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq (by decide : 1 + 17 + 3 = 21)
  obtain ⟨_, hLoopD⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 200) (.eq rI rZ) Inv
    (fun c => c.data.regs rI) hbrL hjL
    (fun _ _ _ ⟨hj, hI, hW, hM⟩ => ⟨hj, hI, wrInv_goto h13 hW, hM.congr rfl rfl⟩)
    (fun _ _ ⟨_, hI0, hW, _⟩ => by simp [condHolds, hI0, hW.pre.zero])
    (fun _ _ _ ⟨_, hIj, hW, _⟩ => by simp only [condHolds, decide_eq_false_iff_not, hIj, hW.pre.zero]; omega)
    (fun _ _ h => h.2.1) hBodyK 32
  have hAll := (detBT_seq hInitAll hLoopD (fun _ _ _ ⟨_, hInv⟩ => hInv) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)).len_eq (l' := 285) (by simp [effSaltBody_len])
  exact ⟨_, hAll.mono (t' := 6800) (fun _ h => h)
    (fun c _ hc0 ⟨_, _, _, hW0, _⟩ => by subst hc0; exact wrPost_of_inv (hW0.new_eq (effPrefixBits_32_eq salt?)))
    (fun _ _ hc0 => hc0 ▸ le_rfl) (by decide)⟩

theorem effSalt32Ser_ok {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (hw6 : 6 ≤ w) (s : ℕ+)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H R : Nat) (salt? : Option Bytes) (acc : List Bool) (hc : BlockAt p o (effSaltCode lenR o)) :
    ∃ g, DetB (spec := spec) w M p o 285
      (NSerPre (S := pqAtomicSig) w sEnc lenR hb H R (.opt (.base (AtomicSort.pbytes s))) salt? [] acc ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode).length)
      g (WrPost w lenR acc ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode)) 6800 := by
  rw [effSalt_bits_length]; obtain ⟨g, hg⟩ := effSalt32Ser_detBT (spec := spec) h13 hw6 s M p o hb H R salt? acc hc; exact ⟨g, hg.toDetB⟩

@[expose] def effSalt32Ser {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (hw6 : 6 ≤ w) (s : ℕ+) :
    NSerI (S := pqAtomicSig) w sEnc lenR (.opt (.base (AtomicSort.pbytes s))) [] where
  code := effSaltCode lenR
  len := 285
  code_length := effSaltCode_length lenR
  qfree := qfree_effSaltCode lenR
  bits salt? := (effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode
  time _ := 6800
  bits_le_time salt? := by rw [effSalt_bits_length]; decide
  ok {ι spec _ _} M p o hb H R salt? acc hc := effSalt32Ser_ok (spec := spec) h13 hw6 s M p o hb H R salt? acc hc

theorem effSalt32Ser_blockTouched {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (hw6 : 6 ≤ w) (s : ℕ+)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H R : Nat) (salt? : Option Bytes) (acc : List Bool)
    (hc : BlockAt p o ((effSalt32Ser h13 hw6 s).code o)) :
    BlockTouched (spec := spec) w M p o (effSalt32Ser h13 hw6 s).len
      (NSerPre (S := pqAtomicSig) w sEnc lenR hb H R (.opt (.base (AtomicSort.pbytes s))) salt? [] acc ((effSalt32Ser (w := w) h13 hw6 s).bits salt?).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + ((effSalt32Ser (w := w) h13 hw6 s).bits salt?).length)) := by
  have h256 : ((effSalt32Ser (w := w) h13 hw6 s).bits salt?).length = 256 := effSalt_bits_length salt?
  rw [h256]; obtain ⟨_, hg⟩ := effSalt32Ser_detBT (spec := spec) h13 hw6 s M p o hb H R salt? acc hc; exact hg.toBlockTouched
end EffSaltSer

section PrimTagSer
@[expose] def ptagIdx : PTag → Nat
  | .x25519 => 0 | .x25519Base => 1 | .isCanonical => 2 | .pow8 => 3 | .sigPkGen => 4
  | .sigSign _ => 5 | .sigVerify _ => 6 | .kemKeyGen => 7 | .kemEncaps => 8 | .kemDecaps => 9 | .hkdfDerive96 _ => 10

@[expose] def fmTagIdx : FirstMsgPTag → Nat
  | .rootCreateChain => 11 | .chainKdfSeed => 12 | .chainKdfNext => 13 | .spqrInitSend _ _ => 14
  | .spqrInitRecv _ _ => 15 | .deriveMsgKeys _ => 16 | .aeadEnc _ _ _ => 17 | .aeadDec _ _ _ => 18

theorem ptagDom_flat (t : PTag) : tyFlat (t.dom (ℓ := 0) (Pt := Empty)) := by cases t <;> trivial
theorem fmTagDom_flat (t : FirstMsgPTag) : tyFlat t.dom := by cases t <;> trivial
theorem ptagIdx_encode_len_le (t : PTag) : (BitCodec.encode (ptagIdx t)).length ≤ 10 := by cases t <;> simp [ptagIdx, BitCodec.encode, MainSecurity.natToBits]
theorem fmTagIdx_encode_len_le (t : FirstMsgPTag) : (BitCodec.encode (fmTagIdx t)).length ≤ 12 := by cases t <;> simp [fmTagIdx, BitCodec.encode, MainSecurity.natToBits]

@[expose] def ptagDomSer {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : PTag) : NSerI w sEnc lenR (t.dom (ℓ := 0) (Pt := Empty)) [] :=
  nserPrefixed h13 (BitCodec.encode (ptagIdx t)) (flatSer h13 (t.dom (ℓ := 0) (Pt := Empty)) (ptagDom_flat t) [])
@[expose] def fmTagDomSer {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : FirstMsgPTag) : NSerI w sEnc lenR t.dom [] :=
  nserPrefixed h13 (BitCodec.encode (fmTagIdx t)) (flatSer h13 t.dom (fmTagDom_flat t) [])
@[expose] def authPTagDomSer {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) : (t : AuthPTag) → NSerI w sEnc lenR t.dom []
  | .inl t => ptagDomSer h13 t | .inr t => fmTagDomSer h13 t

theorem authPTagDomSer_bits {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : AuthPTag) (x : t.dom.denote), (authPTagDomSer (w := w) h13 t).bits x = BitCodec.encode (t.enc x)
  | .inl t, x => by
      cases t with
      | x25519 | kemEncaps | kemDecaps => exact (List.append_assoc _ _ _).symm
      | sigSign _ => change BitCodec.encode 5 ++ (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)) = _; simp only [AuthPTag.enc, PTag.enc, BitCodec.encode, SignalPqxdh.NativeCodecs.enc, List.append_assoc]
      | sigVerify _ => change BitCodec.encode 6 ++ (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)) = _; simp only [AuthPTag.enc, PTag.enc, BitCodec.encode, SignalPqxdh.NativeCodecs.enc, List.append_assoc]
      | _ => rfl
  | .inr t, x => by
      cases t with
      | rootCreateChain | spqrInitSend _ _ | spqrInitRecv _ _ => exact (List.append_assoc _ _ _).symm
      | chainKdfSeed | chainKdfNext => rfl
      | deriveMsgKeys _ => rcases x with ⟨_, _ | _⟩ <;> exact (List.append_assoc _ _ _).symm
      | aeadEnc _ _ _ | aeadDec _ _ _ =>
          rcases x with ⟨⟨_, _, _⟩, _, _⟩
          simp only [authPTagDomSer, fmTagDomSer, nserPrefixed, flatSer, nserProd, nserBase, AuthPTag.enc, FirstMsgPTag.enc, fmTagIdx, msgKeysOfV, BitCodec.encode, SignalPqxdh.NativeCodecs.enc, sEnc, List.append_assoc]

theorem sp_nserPrefixed {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool) (A : NSerI w enc lenR t π) (o : Nat)
    (ho : o + (nserPrefixed h13 pre A).len ≤ N) (hA : ∀ o', o' + A.len ≤ N → SmallP N (A.code o')) :
    SmallP N ((nserPrefixed h13 pre A).code o) := by
  simp only [nserPrefixed, smallP_append] at ho ⊢; exact ⟨sp_wrConstSeq lenR pre o (by omega), hA _ (by omega)⟩

theorem sp_authPTagDomSer {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : AuthPTag) (o : Nat), o + (authPTagDomSer (w := w) h13 t).len ≤ N → SmallP N ((authPTagDomSer (w := w) h13 t).code o)
  | .inl _, o, ho | .inr _, o, ho => sp_nserPrefixed h13 _ _ o ho (fun o' ho' => sp_flatSer h13 _ _ [] o' ho')

theorem prefFlat_bounds {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (hpre : pre.length ≤ 12)
    (t : Ty pqAtomicSig) (hf : tyFlat t) (hno : NoNatTbl t) (hn : tyNodes t ≤ 9) :
    (nserPrefixed h13 pre (flatSer (w := w) h13 t hf [])).len ≤ 785 ∧
    (0 < w → ∀ x, (nserPrefixed h13 pre (flatSer (w := w) h13 t hf [])).time x ≤ 48 * (t.wordEnc w x).length * w + 540) ∧
    (∀ x, (nserPrefixed h13 pre (flatSer (w := w) h13 t hf [])).time x ≤ 24 * ((nserPrefixed h13 pre (flatSer (w := w) h13 t hf [])).bits x).length + 540) := by
  have h1 := flatSer_len_le (w := w) h13 t hf []
  have h2 := Nat.mul_le_mul hn (show 2 * tyNodes t + 53 ≤ 2 * 9 + 53 by omega)
  have h3 := Nat.mul_le_mul hn (show 2 * tyNodes t + 20 ≤ 2 * 9 + 20 by omega)
  refine ⟨by simp only [nserPrefixed, List.length_nil, Nat.zero_add] at h1 ⊢; omega,
    fun hw x => by have ht := flatSer_time_le hw h13 t hf hno [] x; simp only [nserPrefixed, List.length_nil, Nat.zero_add] at ht ⊢; omega,
    fun x => by have ht := flatSer_time_bits_noNat_le' (w := w) h13 t hf hno [] x; simp only [nserPrefixed, List.length_append, List.length_nil, Nat.zero_add] at ht ⊢; omega⟩

theorem authPTagDomSer_bounds {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : AuthPTag) :
    (authPTagDomSer (w := w) h13 t).len ≤ 785 ∧
    (0 < w → ∀ x, (authPTagDomSer (w := w) h13 t).time x ≤ 48 * (t.dom.wordEnc w x).length * w + 540) ∧
    (∀ x, (authPTagDomSer (w := w) h13 t).time x ≤ 24 * (BitCodec.encode (t.enc x)).length + 540) := by
  cases t with
  | inl t =>
      have ⟨hl, ht, htb⟩ := prefFlat_bounds (w := w) h13 (BitCodec.encode (ptagIdx t)) (le_trans (ptagIdx_encode_len_le t) (by decide)) _ (ptagDom_flat t) (by cases t <;> trivial) (by cases t <;> simp [tyNodes])
      exact ⟨hl, ht, fun x => by rw [← authPTagDomSer_bits (w := w) h13 (.inl t) x]; exact htb x⟩
  | inr t =>
      have ⟨hl, ht, htb⟩ := prefFlat_bounds (w := w) h13 (BitCodec.encode (fmTagIdx t)) (fmTagIdx_encode_len_le t) _ (fmTagDom_flat t) (by cases t <;> trivial) (by cases t <;> simp [tyNodes])
      exact ⟨hl, ht, fun x => by rw [← authPTagDomSer_bits (w := w) h13 (.inr t) x]; exact htb x⟩
end PrimTagSer

theorem regQ_ge_13 : 13 ≤ regQ.val := by decide

structure PqIfaceQuerySer {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (B : PqIfaceAnsBridge I W) (w : Nat) where
  ser : (g : I.Tag) → NSerI w sEnc regQ (I.dom g) []
  bits_eq : ∀ g x, (ser g).bits x = BitCodec.encode (B.toQ g x)
  len_le : ∀ g, (ser g).len ≤ 800
  sp_ser : ∀ {N : Nat}, 8 ≤ N → ∀ g o, o + (ser g).len ≤ N → SmallP N ((ser g).code o)
  time_le : ∀ g x, (ser g).time x ≤ 48 * ((I.dom g).wordEnc w x).length * w + 6850
  time_bits_le : ∀ g x, (ser g).time x ≤ 24 * (BitCodec.encode (B.toQ g x)).length + 6850
  cod_pbSmall : ∀ g, layPbSmall (B.codLay g) = true
  desLen_le : ∀ (hw : 0 < w) g, B.desLen w hw g ≤ 310

namespace PqIfaceQuerySer
variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W} {w : Nat} (S : PqIfaceQuerySer B w)

@[expose] def serCode (g : I.Tag) (o : Nat) : List (RAMInstr numRegs) := nwSerCode (S.ser g) regX o
@[expose] def serLen (g : I.Tag) : Nat := 5 + (S.ser g).len + 5
theorem serCode_length (g : I.Tag) (o : Nat) : (S.serCode g o).length = S.serLen g := SerI.nwSerCode_length (S.ser g) regX o
theorem serLen_le (g : I.Tag) : S.serLen g ≤ 810 := by have := S.len_le g; unfold serLen; omega
@[expose] def serTime (_ : PqIfaceQuerySer B w) (g : I.Tag) (x : (I.dom g).denote) : Nat := 24 * (BitCodec.encode (B.toQ g x)).length + 6860

theorem sp_serCode {N : Nat} (h8 : 8 ≤ N) (hwN : w ≤ N) (g : I.Tag) (o : Nat) (ho : o + S.serLen g ≤ N) :
    (S.serCode g o).length = S.serLen g ∧ SmallP N (S.serCode g o) :=
  ⟨S.serCode_length g o, sp_nwSerCode (S.ser g) regX o (by omega) hwN ho (S.sp_ser h8 g (o + 5) (by unfold serLen at ho; omega))⟩

theorem sp_desCode (S : PqIfaceQuerySer B w) {N : Nat} (hw : 0 < w) (h8 : 8 ≤ N) (hwN : w ≤ N) (g : I.Tag) (o : Nat) (ho : o + B.desLen w hw g ≤ N) :
    (B.desCode w hw g o).length = B.desLen w hw g ∧ SmallP N (B.desCode w hw g o) := by
  refine ⟨B.desCode_length w hw g o, ?_⟩
  have ⟨hn, hk, _⟩ := layPbSmall_props (B.codLay g) (S.cod_pbSmall g)
  have ho' : o + (8 + layDesLenN (B.codLay g) + 1) ≤ N := by rw [← ndes_len_eq_layDesLenN sEnc hw (B.codLay g) (B.layW w g) hn]; exact ho
  exact sp_nwCode_noList sEnc hw hwN (B.codLay g) (B.layW w g) hn (le_trans hk h8) regC regQ regX o ho'

theorem serFOK (hw : 0 < w) (g : I.Tag) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat) (hc : BlockAt p o (S.serCode g o)) :
    SerFOK (spec := spec) w M sEnc p o (S.serLen g) hb regX regC regQ (SerKeepN regQ) (I.dom g) (S.serTime g)
      (fun n ws x => ws = packBits w (BitCodec.encode (B.toQ g x)) ∧ n = (BitCodec.encode (B.toQ g x)).length) :=
  nwSer_serFOK_of hw regQ_ge_13 (S.ser g) M p o hb regX (fun _ h => h)
    (fun x => by have := S.time_bits_le g x; unfold serTime; omega) (fun x => by rw [S.bits_eq g x]; exact ⟨rfl, rfl⟩) hc

@[expose] def nativeQueryCode (hw : 0 < w) (cap : Nat) : QueryCode I where
  gQ g := codeQueryN (S.serCode g) (pqLenGuardBlk cap) (B.desCode w hw g) (S.serLen g) 5
  lQ g := S.serLen g + 5 + B.desLen w hw g + 12
  rQ _ := 1
  XQ g x := let Lx := (BitCodec.encode (B.toQ g x)).length + cap; 2 * S.serTime g x + Lx + 4 + ndesSlopeTD (B.codLay g) w cap + 12

theorem queryW {N cap : Nat} (hw : 0 < w) (h8 : 8 ≤ N) (hwN : w ≤ N) (hcap : cap ≤ N) : QueryW N (S.nativeQueryCode hw cap) where
  primW g := primW_codeQueryN (fun o ho => S.sp_serCode h8 hwN g o ho) (fun _ ho => sp_pqLenGuardBlk hcap ho) (fun o ho => S.sp_desCode hw h8 hwN g o ho)

theorem queryL (hw : 0 < w) (cap : Nat) : QueryL 1145 (S.nativeQueryCode hw cap) where
  len_le g := by have := S.serLen_le g; have := S.desLen_le hw g; dsimp only [nativeQueryCode]; omega

theorem queryR (hw : 0 < w) (cap : Nat) : QueryR 3 (S.nativeQueryCode hw cap) where
  req_le _ := le_rfl

theorem XQ_bits_le (hw : 0 < w) (cap : Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (S.nativeQueryCode hw cap).XQ g x ≤ 49 * (BitCodec.encode (B.toQ g x)).length + 68 * cap + w + 14300 := by
  have := B.ndesSlopeTD_le w g cap; dsimp only [nativeQueryCode, serTime]; omega

theorem XQ_slope_le (hw : 0 < w) (cap : Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (S.nativeQueryCode hw cap).XQ g x ≤ 25872 * ((I.dom g).wordEnc w x).length * w + 68 * cap + w + 3693000 := by
  have hb := S.XQ_bits_le hw cap g x
  have hlen : (BitCodec.encode (B.toQ g x)).length ≤ 48 * ((I.dom g).wordEnc w x).length * w + 6850 := by
    rw [← S.bits_eq g x]; exact le_trans ((S.ser g).bits_le_time x) (S.time_le g x)
  have : 49 * (48 * ((I.dom g).wordEnc w x).length * w) ≤ 25872 * ((I.dom g).wordEnc w x).length * w := by nlinarith
  omega

theorem primOKC {O : Ops pqAtomicSig} {cap : Nat} {M : RAMMacros} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] (hw : 0 < w) (hcap : Fits w cap) (g : I.Tag)
    (hencQ : ∀ x, BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) = BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y, BitCodec.encode (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
      BitCodec.encode (⟨g', x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote) (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, [])) :
    PrimOKC (O := O) w M sEnc (B.nativeAnsA cap) ((S.nativeQueryCode hw cap).gQ g) ((S.nativeQueryCode hw cap).lQ g)
      ((S.nativeQueryCode hw cap).rQ g) (fun _ => Comp.query g (.var .zero)) ((S.nativeQueryCode hw cap).XQ g) :=
  Compile.QueryG.PrimOKC.mono_time
    (B.queryPrimOKN_of_ser (O := O) (M := M) hw hcap g hsplit (S.serCode_length g) serKeepN_regFp_regQ
      (fun p o hb hblk => S.serFOK hw g M p o hb hblk) (fun _ _ x ⟨hws, hn⟩ => by rw [hencQ x]; exact ⟨hws, hn⟩) hdec)
    (fun x => by dsimp only [nativeQueryCode]; rw [hencQ x])
end PqIfaceQuerySer

theorem authPTagLay_pbSmall : ∀ t : AuthPTag, layPbSmall (PqAnsBridge.authPTagLay t) = true
  | .inl t => by cases t <;> rfl | .inr t => by cases t <;> rfl

theorem authPTagLay_desLen_le : ∀ t : AuthPTag, layDesLen (PqAnsBridge.authPTagLay t) ≤ 301
  | .inl t => by cases t <;> simp [PqAnsBridge.authPTagLay, PqLay.ptagLay, PqLay.pbLay, layDesLen, cpFrameLen]
  | .inr t => by cases t <;> simp [PqAnsBridge.authPTagLay, PqAnsBridge.fmTagLay, PqAnsBridge.msgKeysLay, PqLay.pbLay, layDesLen, cpFrameLen]

theorem desLen_le_of_lay {w : Nat} (hw : 0 < w) {t : Ty pqAtomicSig} (L : Lay t) (hL : LayW w L) (hpb : layPbSmall L = true) (h : layDesLen L ≤ 301) :
    8 + (ndes w sEnc hw L hL).len + 1 ≤ 310 := by
  have ⟨hn, _, hl⟩ := layPbSmall_props L hpb; rw [ndes_len_eq_layDesLenN sEnc hw L hL hn, ← hl]; omega

theorem prefFalse_authLen {w : Nat} (t : AuthPTag) : (nserPrefixed regQ_ge_13 [false] (authPTagDomSer (w := w) regQ_ge_13 t)).len ≤ 800 := by
  have := (authPTagDomSer_bounds (w := w) regQ_ge_13 t).1; dsimp [nserPrefixed]; omega

theorem prefFalse_authTime {w : Nat} (hw : 0 < w) (t : AuthPTag) (x : t.dom.denote) :
    (nserPrefixed regQ_ge_13 [false] (authPTagDomSer (w := w) regQ_ge_13 t)).time x ≤ 48 * (t.dom.wordEnc w x).length * w + 6850 := by
  have := (authPTagDomSer_bounds (w := w) regQ_ge_13 t).2.1 hw x; dsimp [nserPrefixed]; omega

theorem prefFalse_authTimeBits {w : Nat} (t : AuthPTag) (x : t.dom.denote) :
    (nserPrefixed regQ_ge_13 [false] (authPTagDomSer (w := w) regQ_ge_13 t)).time x ≤ 24 * (false :: BitCodec.encode (t.enc x)).length + 6850 := by
  have := (authPTagDomSer_bounds (w := w) regQ_ge_13 t).2.2 x
  change 16 * 1 + (authPTagDomSer (w := w) regQ_ge_13 t).time x ≤ _; simp only [List.length_cons]; omega

theorem prefBase_time_le {w : Nat} (hw : 0 < w) (pre : List Bool) (hp : pre.length ≤ 2) (m : ℕ+) (msg : Bytes) :
    (nserPrefixed regQ_ge_13 pre (nserBase (S := pqAtomicSig) (w := w) (enc := sEnc) regQ_ge_13 (AtomicSort.pbytes m) [])).time msg ≤
      48 * ((Ty.base (S := pqAtomicSig) (AtomicSort.pbytes m)).wordEnc w msg).length * w + 6850 := by
  have h := flatSer_time_le (S := pqAtomicSig) hw regQ_ge_13 (.base (AtomicSort.pbytes m)) trivial trivial [] msg
  simp only [nserPrefixed, flatSer, tyNodes, List.length_nil, Nat.zero_add] at h ⊢; omega

theorem prefBase_time_bits_le {w : Nat} (pre : List Bool) (hp : pre.length ≤ 2) (m : ℕ+) (msg : Bytes) :
    (nserPrefixed regQ_ge_13 pre (nserBase (S := pqAtomicSig) (w := w) (enc := sEnc) regQ_ge_13 (AtomicSort.pbytes m) [])).time msg ≤
      24 * (pre ++ BitCodec.encode msg).length + 6850 := by
  have h := flatSer_time_bits_noNat_le' (S := pqAtomicSig) (w := w) regQ_ge_13 (.base (AtomicSort.pbytes m)) trivial trivial [] msg
  simp only [nserPrefixed, flatSer, tyNodes, List.length_append, List.length_nil, Nat.zero_add] at h ⊢
  change 16 * pre.length + _ ≤ 24 * (pre.length + ((nserBase (S := pqAtomicSig) (w := w) (enc := sEnc) regQ_ge_13 (AtomicSort.pbytes m) []).bits msg).length) + 6850; omega

@[expose] def sigDdhChalSer {w : Nat} : (c : ℕ+ ⊕ Unit) → NSerI w sEnc regQ (sigAndDdhOracle.dom c) []
  | .inl m => nserPrefixed regQ_ge_13 [true, false] (nserBase (S := pqAtomicSig) regQ_ge_13 (AtomicSort.pbytes m) [])
  | .inr () => nserPrefixed regQ_ge_13 [true, true] (flatSer regQ_ge_13 (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ [])

@[expose] def pqAuthPrimQuerySer {w : Nat} (hw : 0 < w) : PqIfaceQuerySer pqAuthPrimAnsBridge w where
  ser t := authPTagDomSer regQ_ge_13 t
  bits_eq t x := authPTagDomSer_bits regQ_ge_13 t x
  len_le t := le_trans (authPTagDomSer_bounds regQ_ge_13 t).1 (by decide)
  sp_ser _ t o ho := sp_authPTagDomSer regQ_ge_13 t o ho
  time_le t x := le_trans ((authPTagDomSer_bounds regQ_ge_13 t).2.1 hw x) (Nat.add_le_add_left (by decide) _)
  time_bits_le t x := le_trans ((authPTagDomSer_bounds regQ_ge_13 t).2.2 x) (Nat.add_le_add_left (by decide) _)
  cod_pbSmall := authPTagLay_pbSmall
  desLen_le hw' t := desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)

@[expose] def pqAuthSigDdhQuerySer {w : Nat} (hw : 0 < w) : PqIfaceQuerySer pqAuthSigDdhAnsBridge w where
  ser | .inl t => nserPrefixed regQ_ge_13 [false] (authPTagDomSer regQ_ge_13 t) | .inr c => sigDdhChalSer c
  bits_eq | .inl t, x => congrArg (false :: ·) (authPTagDomSer_bits regQ_ge_13 t x) | .inr (.inl _), _ | .inr (.inr ()), ⟨_, _, _⟩ => rfl
  len_le
    | .inl t => prefFalse_authLen t
    | .inr (.inl _) => by simp [sigDdhChalSer, nserPrefixed, nserBase, navCode, navSteps]
    | .inr (.inr ()) => le_trans (prefFlat_bounds (w := w) regQ_ge_13 [true, true] (by decide) (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ (by decide)).1 (by decide)
  sp_ser _
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho (fun o' ho' => sp_authPTagDomSer regQ_ge_13 t o' ho')
    | .inr (.inl m), o, ho => sp_nserPrefixed regQ_ge_13 [true, false] _ o ho (fun o' ho' => sp_flatSer (S := pqAtomicSig) regQ_ge_13 (.base (AtomicSort.pbytes m)) trivial [] o' ho')
    | .inr (.inr ()), o, ho => sp_nserPrefixed regQ_ge_13 [true, true] _ o ho (fun o' ho' => sp_flatSer regQ_ge_13 (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ [] o' ho')
  time_le
    | .inl t, x => prefFalse_authTime hw t x
    | .inr (.inl m), msg => prefBase_time_le hw [true, false] (by decide) m msg
    | .inr (.inr ()), x => le_trans ((prefFlat_bounds (w := w) regQ_ge_13 [true, true] (by decide) (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ (by decide)).2.1 hw x) (Nat.add_le_add_left (by decide) _)
  time_bits_le
    | .inl t, x => prefFalse_authTimeBits t x
    | .inr (.inl m), msg => prefBase_time_bits_le [true, false] (by decide) m msg
    | .inr (.inr ()), ⟨a, b, c⟩ => le_trans ((prefFlat_bounds (w := w) regQ_ge_13 [true, true] (by decide) (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ (by decide)).2.2 (a, b, c)) (Nat.add_le_add_left (by decide) _)
  cod_pbSmall | .inl t => authPTagLay_pbSmall t | .inr (.inl _) | .inr (.inr ()) => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)
    | .inr (.inl _) => desLen_le_of_lay hw' _ _ rfl (by simp [pqAuthSigDdhAnsBridge, PqAnsBridge.pqAuthSigDdhCodLay, PqLay.pbLay, layDesLen, cpFrameLen])
    | .inr (.inr ()) => desLen_le_of_lay hw' _ _ rfl (by decide)

@[expose] def pqPrfMkQuerySer {w : Nat} (hw6 : 6 ≤ w) : PqIfaceQuerySer pqPrfMkAnsBridge w where
  ser | .inl t => nserPrefixed regQ_ge_13 [false] (authPTagDomSer regQ_ge_13 t) | .inr s => nserPrefixed regQ_ge_13 [true] (effSalt32Ser regQ_ge_13 hw6 s)
  bits_eq | .inl t, x => congrArg (false :: ·) (authPTagDomSer_bits regQ_ge_13 t x) | .inr _, _ => rfl
  len_le | .inl t => prefFalse_authLen t | .inr _ => by change 12 * 1 + 285 ≤ 800; decide
  sp_ser h8
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho (fun o' ho' => sp_authPTagDomSer regQ_ge_13 t o' ho')
    | .inr _, o, ho => sp_nserPrefixed regQ_ge_13 [true] _ o ho (fun o' ho' => sp_effSaltCode regQ h8 ho')
  time_le | .inl t, x => prefFalse_authTime (by omega) t x | .inr _, _ => by dsimp [nserPrefixed, effSalt32Ser]; omega
  time_bits_le | .inl t, x => prefFalse_authTimeBits t x | .inr _, _ => by dsimp [nserPrefixed, effSalt32Ser]; omega
  cod_pbSmall | .inl t => authPTagLay_pbSmall t | .inr _ => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)
    | .inr _ => desLen_le_of_lay hw' _ _ rfl (by simp [pqPrfMkAnsBridge, PqAnsBridge.pqPrfMkCodLay, PqAnsBridge.msgKeysLay, PqLay.pbLay, layDesLen, cpFrameLen])

@[expose] def pqPrfHmacQuerySer {w : Nat} (hw : 0 < w) : PqIfaceQuerySer pqPrfHmacAnsBridge w where
  ser | .inl t => nserPrefixed regQ_ge_13 [false] (authPTagDomSer regQ_ge_13 t) | .inr m => nserPrefixed regQ_ge_13 [true] (nserBase (S := pqAtomicSig) regQ_ge_13 (AtomicSort.pbytes m) [])
  bits_eq | .inl t, x => congrArg (false :: ·) (authPTagDomSer_bits regQ_ge_13 t x) | .inr _, _ => rfl
  len_le | .inl t => prefFalse_authLen t | .inr _ => by change 12 * 1 + (1 + 28) ≤ 800; decide
  sp_ser _
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho (fun o' ho' => sp_authPTagDomSer regQ_ge_13 t o' ho')
    | .inr m, o, ho => sp_nserPrefixed regQ_ge_13 [true] _ o ho (fun o' ho' => sp_flatSer (S := pqAtomicSig) regQ_ge_13 (.base (AtomicSort.pbytes m)) trivial [] o' ho')
  time_le | .inl t, x => prefFalse_authTime hw t x | .inr m, msg => prefBase_time_le hw [true] (by decide) m msg
  time_bits_le | .inl t, x => prefFalse_authTimeBits t x | .inr m, msg => prefBase_time_bits_le [true] (by decide) m msg
  cod_pbSmall | .inl t => authPTagLay_pbSmall t | .inr _ => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)
    | .inr _ => desLen_le_of_lay hw' _ _ rfl (by simp [pqPrfHmacAnsBridge, PqAnsBridge.pqPrfHmacCodLay, PqLay.pbLay, layDesLen, cpFrameLen])

end Computational.Proofs.WordRAM.Native.PqQuerySer
