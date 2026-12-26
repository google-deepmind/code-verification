/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline `Plain ℓ` entries (`plainDefault`, `plainToBytes`, `fitPlain`, `bytesToPlain`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlinePlainOps

open _root_.MainSecurity (BitCodec RAMInstr RAMCfg Fits wordsFor)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps bits)
open _root_.CryptoGames.Ratchet (padOrTruncatePlain)
open RamLib.Spec (BlockAt)
open RamLib.Instr (condHolds)
open Interface (numRegs regHp regFp)
open Prims (execs)
open ExprCompile (codeUn)
open MacroWord.Nav (fits_mono)
open MacroWord.Ser (sEnc)
open MacroExt (opReq)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Templates.BitStream (sb unpackWords_eq_iff_sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 fits_two_pow_le forLoop_detBT4 seqC)
open Templates.ConvFin (frameF frameF_length convFin_length convExtra closeCode closeCode_detBT4
  wordsFor_le_self div_lt_wordsFor)
open InlineConvOps (ConvSpec codeConv convOp_OK convOp_OKT unaryParam_both detBT4_str1 mask_eq)
open Templates.DeconvLoop (dB dB_of_ge deframe deframe_length deconvLoop DeconvInvOff
  deconvFin_length encode_bytes_dB)
open InlineDeconvOps (DeconvSpec codeDeconv deconvOp_OK deconvOp_OKT flatMap_encode_deframe
  deframe_fit optBlobM1 optBlobRs deconvInvOff_of_regs optBlobIte_detBT4)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT InstrsTouchedBelow InstrTouchedBelow)
open RamSymExec.DetBT4 (iteBlk maxFields maxFields_append)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

private theorem encode_plain_eq_deframe (ℓ : Nat) (Pt : Type) [BitCodec Pt] (m : (atomicSig ℓ Pt).den .plain) :
    @sEnc (atomicSig ℓ Pt) _ .plain m = deframe ℓ m.toList := by
  change m.toList.flatMap BitCodec.encode = _; rw [flatMap_encode_deframe, List.Vector.toList_length]

theorem encode_plain_length (ℓ : Nat) (Pt : Type) [BitCodec Pt] (m : (atomicSig ℓ Pt).den .plain) :
    (@sEnc (atomicSig ℓ Pt) _ .plain m).length = 8 * ℓ := by
  rw [encode_plain_eq_deframe ℓ Pt m, deframe_length]

private theorem encode_plainDefault (ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    @sEnc (atomicSig ℓ Pt) _ .plain (List.Vector.replicate ℓ 0#8) = List.replicate (8 * ℓ) false := by
  rw [encode_plain_eq_deframe]; change deframe ℓ (List.replicate ℓ 0#8) = _
  refine List.ext_getElem (by simp [deframe_length]) fun i _ _ => ?_
  simp only [deframe, List.getElem_ofFn, List.getElem_replicate, dB]
  by_cases hi : i / 8 < ℓ <;> simp [List.getD_eq_getElem?_getD, hi]

private theorem three_mul_succ_le_pow : ∀ k : Nat, 3 * (k + 1) ≤ 2 ^ (k + 2)
  | 0 | 1 => by decide
  | k + 2 => by
    have := three_mul_succ_le_pow (k + 1); rw [show k + 1 + 2 = k + 3 by omega] at this
    rw [show k + 2 + 2 = (k + 3) + 1 by omega, Nat.pow_succ]; omega

private theorem wide_three_le (ℓ : Nat) {v1 v2 v3 : Nat}
    (h1 : v1 ≤ 9 * ℓ + 2) (h2 : v2 ≤ 9 * ℓ + 2) (h3 : v3 ≤ 9 * ℓ + 2) :
    (2 * bits v1 + 2) + (2 * bits v2 + 2) + (2 * bits v3 + 2) + 20 ≤ 88 + 2 * (ℓ / 32 + 2) := by
  have bm : ∀ {a b}, a ≤ b → bits a ≤ bits b := fun h => by unfold bits; have := Nat.log_mono_right (b := 2) h; omega
  have hlt : 9 * ℓ + 2 < 2 ^ ((ℓ / 32) / 3 + 11) := by
    have := three_mul_succ_le_pow ((ℓ / 32) / 3)
    have : 2 ^ ((ℓ / 32) / 3 + 11) = 2 ^ 9 * 2 ^ ((ℓ / 32) / 3 + 2) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  have hb : bits (9 * ℓ + 2) ≤ (ℓ / 32) / 3 + 11 := by
    unfold bits; have := Nat.log_lt_of_lt_pow (b := 2) (by omega : 9 * ℓ + 2 ≠ 0) hlt; omega
  have := bm h1; have := bm h2; have := bm h3; omega

@[expose] def zeroBodyCode : List Instr := [.store xD u2, .bin .add xD xD xB]
@[expose] def zeroLoop (oL : Nat) : List Instr := .branch (.eq xD regHp) (oL + 4) :: zeroBodyCode ++ [.jump oL]
@[expose] def plainDefaultSetup (w ℓ : Nat) : List Instr :=
  [.const xB 1, .copy xF regHp, .const u2 (8 * ℓ), .store xF u2, .bin .add xD xF xB,
   .const u2 (wordsFor w (8 * ℓ) + 1), .bin .add regHp regHp u2, .const u2 0]
@[expose] def plainDefaultFin (w ℓ dst oF : Nat) : List Instr :=
  plainDefaultSetup w ℓ ++ (zeroLoop (oF + 8) ++ closeCode dst)
@[simp] theorem zeroLoop_length (oL : Nat) : (zeroLoop oL).length = 4 := rfl
@[simp] theorem plainDefaultFin_length (w ℓ dst oF : Nat) : (plainDefaultFin w ℓ dst oF).length = 15 := rfl

@[expose] def btpExtra (ℓ : Nat) (bs : List (BitVec 8)) : Nat := if bs.length = ℓ then 44 * ℓ + 50 else 20
@[expose] def btpLen (w ℓ : Nat) : Nat := if 9 * ℓ + 1 < 2 ^ w then 77 else 4
@[expose] def btpNoneFin (dst : Nat) : List Instr := [.const u1 dst, .bin .add u1 regFp u1, .const u2 0, .store u1 u2]
@[expose] def btpCheckCode (ℓ dst : Nat) : List Instr :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .load u2 xA, .const u3 (9 * ℓ + 1), .const u4 0]
@[expose] def btpValidSetup (w ℓ : Nat) : List Instr :=
  [.bin .add xA xA xB, .copy xF regHp, .bin .add u3 xF xB, .store xF u3, .const xE (8 * ℓ), .store u3 xE,
   .bin .add xD u3 xB, .store xD u4, .const u2 (wordsFor w (8 * ℓ) + 2), .bin .add regHp regHp u2,
   .const xW w, .const u2 (w - 1), .bin .shiftLeft xMask xB u2, .bin .sub xMask xMask xB,
   .bin .add xMask xMask xMask, .bin .add xMask xMask xB, .const xB 511, .const xS 0, .const xP 0]
@[expose] def btpValidArm (w ℓ dst oF : Nat) : List Instr := btpValidSetup w ℓ ++ (deconvLoop (oF + 30) ++ closeCode dst)
@[expose] def btpSomeFin (w ℓ dst oF : Nat) : List Instr :=
  btpCheckCode ℓ dst ++ (.branch (.eq u2 u3) (oF + 11) :: .store u1 u4 :: .jump (oF + 77) :: btpValidArm w ℓ dst oF)
@[expose] def btpFin (w ℓ dst oF : Nat) : List Instr := if 9 * ℓ + 1 < 2 ^ w then btpSomeFin w ℓ dst oF else btpNoneFin dst
@[simp] theorem btpFin_length (w ℓ dst oF : Nat) : (btpFin w ℓ dst oF).length = btpLen w ℓ := by
  unfold btpFin btpLen; split <;> rfl

private def ZeroInv (fp hp L W : Nat) (m0 : Nat → Nat) (q0 k : Nat) (c : Cfg) : Prop :=
  k ≤ W ∧ c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp + (W + 1) ∧ rg c xF = hp ∧
  rg c xB = 1 ∧ rg c u2 = 0 ∧ rg c xD = hp + 1 + (W - k) ∧ (∀ a, a < hp → mm c a = m0 a) ∧
  mm c hp = L ∧ ∀ j, j < W - k → mm c (hp + 1 + j) = 0

private def BtpCheckPost (ℓ fp hp dst x : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : Cfg) : Prop :=
  c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0 ∧ rg c xB = 1 ∧
  rg c u1 = fp + dst ∧ rg c xA = x ∧ rg c u2 = m0 x ∧ rg c u3 = 9 * ℓ + 1 ∧ rg c u4 = 0

section Table

variable (ℓ : Nat) (Pt : Type)
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def fitPlainOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .fitPlain :=
  ⟨codeDeconv w ℓ, (· + 71), opReq, fun _ => convExtra ℓ⟩

@[expose] def atomicPlainTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .plainDefault => some ⟨fun ga la => codeUn ga la (fun _ dst oF => plainDefaultFin w ℓ dst oF), (· + 15), opReq, fun _ => 9 * ℓ + 16⟩
  | .plainToBytes => some ⟨codeConv w ℓ, (· + 71), opReq, fun _ => convExtra ℓ⟩
  | .fitPlain => some (fitPlainOp ℓ Pt w)
  | .bytesToPlain => some ⟨fun ga la => codeUn ga la (fun _ dst oF => btpFin w ℓ dst oF), (· + btpLen w ℓ), opReq, btpExtra ℓ⟩
  | _ => none

private theorem plainDefaultOp_both [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    let io : InlineOp (atomicPureOps ℓ Pt) .plainDefault :=
      ⟨fun ga la => codeUn ga la (fun _ dst oF => plainDefaultFin w ℓ dst oF), (· + 15), opReq, fun _ => 9 * ℓ + 16⟩
    io.OK w sE B ∧ InlineOp.OKT w sE B io :=
  unaryParam_both (O := atomicPureOps ℓ Pt) (o := .plainDefault) (plainDefaultFin w ℓ) 15
    (plainDefaultFin_length w ℓ) (fun _ _ => rfl) (fun _ => 9 * ℓ + 16)
    fun {_} {spec} _ _ {M} p dst _ oF hb q0 fp hp m0 _ _ hblk hdr _ hbh hfit _ => by
      set N_sm := maxFields (plainDefaultFin w ℓ dst oF); set B0 := hp + (9 * ℓ + 16)
      have hw0 : 0 < w := by omega
      have hW : wordsFor w (8 * ℓ) ≤ ℓ := by
        unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
        rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ; simp; omega
        rw [Nat.div_le_iff_le_mul_add_pred hw0]; have := Nat.mul_le_mul_right ℓ hw; omega
      have hNp : maxFields (plainDefaultSetup w ℓ) ≤ N_sm ∧ maxFields (zeroLoop (oF + 8)) ≤ N_sm ∧ maxFields (closeCode dst) ≤ N_sm := by
        have h0 : maxFields (plainDefaultFin w ℓ dst oF) ≤ N_sm := le_rfl
        simp only [plainDefaultFin, maxFields_append, max_le_iff] at h0; exact ⟨h0.1, h0.2.1, h0.2.2⟩
      have hS := detBT4_str1 (spec := spec) (M := M) (B := fun _ => B0) (plainDefaultSetup w ℓ) oF N_sm hblk.left rfl hNp.1
        (Pre := fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0)
        (Q := fun _ => ZeroInv fp hp (8 * ℓ) (wordsFor w (8 * ℓ)) m0 q0 (wordsFor w (8 * ℓ)))
        fun _ ⟨hq, hfp, hhp, hm⟩ => by
          have fm : ∀ {k}, k ≤ B0 → Fits w k := fun h => fits_mono hfit h
          exec_simp [plainDefaultSetup, ZeroInv, InstrsTouchedBelow, InstrTouchedBelow, hq, hfp, hhp, hm]
          refine ⟨⟨fm (by omega), fm (by omega), fm (by omega), fm (by omega), fm (by omega), fm (by omega)⟩,
            by omega, le_rfl, by omega, fun a ha => by rw [ite_eq_right (by omega)], fun _ h => by omega⟩
      have hL := forLoop_detBT4 (spec := spec) (M := M) (cnd := .eq xD regHp) (body := zeroBodyCode)
        (Inv := ZeroInv fp hp (8 * ℓ) (wordsFor w (8 * ℓ)) m0 q0) (gB := execs zeroBodyCode) (B := B0) (N := wordsFor w (8 * ℓ))
        hblk.right.left hNp.2.1 rfl (fun _ _ _ hI => by simpa [ZeroInv, RamLib.Instr.goto] using hI)
        (fun _ _ hI => by simp [condHolds, hI.2.2.2.1, hI.2.2.2.2.2.2.2.1]; omega)
        (fun _ _ _ hI => by have := hI.1; simp [condHolds, hI.2.2.2.1, hI.2.2.2.2.2.2.2.1]; omega) (fun _ => rfl)
        (fun k _ ⟨hk, hq, hfp, hhp, hxF, hxB, hu2, hxD, hlow, hhpL, hzs⟩ => by
          exec_simp [zeroBodyCode, ZeroInv, InstrsTouchedBelow, InstrTouchedBelow, hq, hfp, hhp, hxF, hxB, hu2, hxD]
          refine ⟨fits_mono hfit (by omega), by omega, by omega, by omega,
            fun a ha => by rw [ite_eq_right (by omega)]; exact hlow a ha, by rw [ite_eq_right (by omega)]; exact hhpL,
            fun j hj => by by_cases hjeq : j = wordsFor w (8 * ℓ) - (k + 1); · subst hjeq; simp
                           · rw [ite_eq_right (by omega)]; exact hzs j (by omega)⟩)
      have hC0 := closeCode_detBT4 (spec := spec) (M := M) (B := B0) (fp := fp) (val := hp) hblk.right.right hNp.2.2
        (fits_mono hfit (by omega)) (by omega) (Pre := ZeroInv fp hp (8 * ℓ) (wordsFor w (8 * ℓ)) m0 q0 0)
        fun _ h => ⟨h.2.2.1, h.2.2.2.2.1⟩
      refine seqC (t := 9 * ℓ + 16) hS.toEx (seqC hL (hC0.mono' (fun _ h => h) ?_ le_rfl).toEx rfl le_rfl) rfl (by simp [zeroBodyCode, plainDefaultSetup]; omega)
      rintro c _ ⟨_, hq, _, hhp, _, _, _, _, hlow, hhpL, hzs⟩ ⟨hq', hfp', hhp', hm'⟩
      refine ⟨hq'.trans hq, hfp', by rw [hhp', hhp]; omega, by rw [hhp', hhp]; omega,
        fun a ha hne => by rw [hm', Function.update_of_ne hne]; exact hlow a ha, ?_⟩
      rw [hm', Function.update_self, hhp', hhp]
      dsimp only [Interface.Repr, AtomicPureOp.eval]; rw [encode_plainDefault ℓ Pt]
      refine ⟨by omega, by rw [List.length_replicate]; exact fits_mono hfit (by omega),
        by rw [List.length_replicate, Function.update_of_ne (by omega)]; exact hhpL, hbh, by rw [List.length_replicate]; omega, ?_⟩
      rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [List.length_replicate] at hi; rw [List.getElem_replicate]; unfold sb
      rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 1 by omega) (Nat.le_add_right _ _))),
        hzs (i / w) (by simpa using div_lt_wordsFor hw0 hi), Nat.zero_testBit]

private theorem bytesToPlainOp_both [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    let io : InlineOp (atomicPureOps ℓ Pt) .bytesToPlain :=
      ⟨fun ga la => codeUn ga la (fun _ dst oF => btpFin w ℓ dst oF), (· + btpLen w ℓ), opReq, btpExtra ℓ⟩
    io.OK w sE B ∧ InlineOp.OKT w sE B io :=
  unaryParam_both (O := atomicPureOps ℓ Pt) (o := .bytesToPlain) (btpFin w ℓ) (btpLen w ℓ)
    (btpFin_length w ℓ) (fun _ _ => by unfold btpFin; split <;> rfl) (btpExtra ℓ)
    fun {_} {spec} _ _ {M} p dst _ oF hb q0 fp hp m0 bs _ hblk hdr hb0 hbh hfit hR => by
      obtain ⟨-, hfbs, hmx, hbx, hxp, hunp⟩ := hR; dsimp only [sEnc] at hfbs hmx hxp hunp
      have hw0 : 0 < w := by omega
      have hhl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by rw [encode_bytes_dB, frameF_length]
      set B0 := hp + btpExtra ℓ bs
      have hB0_gt : hp < B0 := by simp [B0, btpExtra]; split <;> omega
      by_cases hℓ : 9 * ℓ + 1 < 2 ^ w
      · simp only [btpFin, hℓ, ↓reduceIte] at hblk ⊢; set N_sm := maxFields (btpSomeFin w ℓ dst oF); set x := m0 (fp + (dst + 1))
        have hblk0 : BlockAt p oF (btpCheckCode ℓ dst ++ iteBlk (.eq u2 u3) [.store u1 u4] (btpValidArm w ℓ dst oF) (oF + 8)) := hblk
        have hN0 : maxFields (btpCheckCode ℓ dst) ≤ N_sm ∧
            maxFields (iteBlk (.eq u2 u3) [.store u1 u4] (btpValidArm w ℓ dst oF) (oF + 8)) ≤ N_sm := by
          have h0 : maxFields (btpCheckCode ℓ dst ++ iteBlk (.eq u2 u3) [.store u1 u4] (btpValidArm w ℓ dst oF) (oF + 8)) ≤ N_sm := le_rfl
          rw [maxFields_append, max_le_iff] at h0; exact h0
        have hChk := detBT4_str1 (spec := spec) (M := M) (B := fun _ => B0) (btpCheckCode ℓ dst) oF N_sm hblk0.left rfl hN0.1
          (Pre := fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0)
          (Q := fun _ => BtpCheckPost ℓ fp hp dst x m0 q0) fun _ ⟨hq, hfp, hhp, hm⟩ => by
            have fm : ∀ {k}, k ≤ B0 → Fits w k := fun h => fits_mono hfit h; have hfd : fp + dst + 1 = fp + (dst + 1) := by omega
            exec_simp [btpCheckCode, BtpCheckPost, InstrsTouchedBelow, InstrTouchedBelow, hq, hfp, hhp, hm, hfd]
            exact ⟨⟨fm (by omega), fm (by omega), fm (by omega), fm (by omega), hℓ, fm (by omega)⟩,
              ⟨by omega, lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (le_trans (Nat.le_add_right _ _) hxp)) hB0_gt⟩, rfl, rfl⟩
        have hIte := optBlobIte_detBT4 (spec := spec) (M := M) (S := atomicSig ℓ Pt) (enc := sE) (cb := .plain)
          (.eq u2 u3) (btpValidSetup w ℓ) (BtpCheckPost ℓ fp hp dst x m0 q0) (oF + 8) dst N_sm B0 hb fp hp x q0 0 ℓ 19
          (btpExtra ℓ bs - 8) bs ((atomicPureOps ℓ Pt).eval .bytesToPlain bs) m0 hw hblk0.right hN0.2 rfl hunp hxp
          hfit (by omega) hb0 hbh hB0_gt
          (fun _ ⟨hq, hfp, hhp, hm, _, hu1, _, _, _, hu4⟩ => ⟨hq, hfp, hhp, hm, hu1, hu4⟩) (fun _ _ h => h)
          (fun v hv => by
            dsimp only [AtomicPureOp.eval] at hv; split at hv <;> cases hv; rename_i hbs
            have hm_eq : m0 x = 9 * ℓ + 1 := by rw [hmx, hhl, hbs]
            have hfit' : Fits w (hp + (44 * ℓ + 50)) := by simpa [B0, btpExtra, hbs] using hfit
            have hB0_eq : B0 = hp + (44 * ℓ + 50) := by simp [B0, btpExtra, hbs]
            have _ := wordsFor_le_self (w := w) (L := 8 * ℓ) hw0; have hwf : Fits w w := Nat.lt_two_pow_self
            have ⟨hm1, hm2, hm3, hsh⟩ := mask_eq hw
            exact ⟨fun _ ⟨_, _, _, _, _, _, _, hu2, hu3, _⟩ => by simp [condHolds, hu2, hu3, hm_eq],
              bs, by omega, fun _ _ => by simp, encode_plain_eq_deframe ℓ Pt ⟨bs, hbs⟩,
              fits_mono hfit' (by omega), by omega, by omega, by simp [btpExtra, hbs]; omega,
              fun hbS hmS => ⟨_, detBT4_str1 (btpValidSetup w ℓ) (oF + 11) N_sm hbS rfl hmS
                fun _ ⟨hq, hfp, hhp, hm, hxB, _, hxA, _, _, hu4⟩ => by
                  refine And.imp_right (And.imp_right deconvInvOff_of_regs) ?_
                  have fm' : ∀ {k}, k ≤ hp + (44 * ℓ + 50) → Fits w k := fun h => fits_mono hfit' h
                  exec_simp [btpValidSetup, InstrsTouchedBelow, InstrTouchedBelow, hq, hfp, hhp, hm, hxB, hxA, hu4, hm3]
                  exact ⟨⟨fm' (by omega), fm' (by omega), fm' (by omega), fm' (by omega), fm' (by omega), fm' (by omega),
                    hwf, fits_mono hwf (by omega), hsh, hm1, hm2, by unfold Fits; omega,
                    fits_two_pow_le hw (by decide), by unfold Fits; omega, by unfold Fits; omega⟩,
                    by omega, by simp [show hp ≠ hp + 1 + 1 by omega], by simp,
                    fun a ha => by simp [show a ≠ hp + 1 + 1 by omega, show a ≠ hp + 1 by omega, show a ≠ hp by omega]⟩⟩⟩)
          (fun hv => by
            have hne : bs.length ≠ ℓ := fun heq => by dsimp only [AtomicPureOp.eval] at hv; simp [heq] at hv
            have hm_ne : m0 x ≠ 9 * ℓ + 1 := by rw [hmx, hhl]; omega
            exact ⟨fun _ ⟨_, _, _, _, _, _, _, hu2, hu3, _⟩ => by simp only [condHolds, hu2, hu3, decide_eq_false_iff_not]; exact hm_ne,
              by simp [btpExtra, hne]⟩)
        exact seqC (t := btpExtra ℓ bs) hChk.toEx hIte rfl (by simp [btpExtra, btpCheckCode]; split <;> omega)
      · simp only [btpFin, hℓ, ↓reduceIte] at hblk ⊢
        refine ⟨_, (detBT4_str1 (spec := spec) (M := M) (B := fun _ => B0) (btpNoneFin dst) oF _ hblk rfl le_rfl
          (Pre := fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0)
          fun _ ⟨hq, hfp, hhp, hm⟩ => by
            have fm : ∀ {k}, k ≤ B0 → Fits w k := fun h => fits_mono hfit h
            exec_simp [btpNoneFin, InstrsTouchedBelow, InstrTouchedBelow, hq, hfp, hhp, hm]
            refine ⟨⟨fm (by omega), fm (by omega), fm (by omega)⟩, by omega, le_rfl, by omega, fun a _ hne => by rw [ite_eq_right hne], ?_⟩
            rw [hhl] at hfbs; have hne : ¬ bs.length = ℓ := by unfold Fits at hfbs; omega
            rw [show AtomicPureOp.eval ℓ Pt .bytesToPlain bs = none by dsimp only [AtomicPureOp.eval]; simp [hne]]; simp [Interface.Repr]).mono_t
          (by simp [btpExtra, btpNoneFin]; split <;> omega)⟩

private theorem atomicPlainTbl_both [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (h : atomicPlainTbl ℓ Pt w o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with
  | plainDefault => cases h; exact plainDefaultOp_both ℓ Pt w B hw
  | plainToBytes =>
    cases h
    let sp : ConvSpec (O := atomicPureOps ℓ Pt) sE .plainToBytes :=
      ⟨.plain, .bytes 32, ℓ, rfl, rfl, fun m => by rw [encode_plain_eq_deframe ℓ Pt m, deframe_length], fun m => by
        change BitCodec.encode m.toList = frameF ℓ (fun j => (sE .plain m).getD j false)
        rw [encode_plain_eq_deframe ℓ Pt m, encode_bytes_dB, m.toList_length]; congr 1; funext j; rw [List.getD_eq_getElem?_getD]
        by_cases hj : j < 8 * ℓ
        · rw [List.getElem?_eq_getElem (by rw [deframe_length]; exact hj)]; simp [deframe]
        · rw [List.getElem?_eq_none (by rw [deframe_length]; omega)]; exact dB_of_ge m.toList j (by rw [m.toList_length]; omega)⟩
    exact ⟨convOp_OK w B hw sp, convOp_OKT w B hw sp⟩
  | fitPlain =>
    cases h
    let sp : DeconvSpec (O := atomicPureOps ℓ Pt) sE .fitPlain :=
      ⟨.bytes 32, .plain, ℓ, rfl, rfl, id, fun _ => rfl, fun bs => by
        change sE .plain (padOrTruncatePlain ℓ bs) = _; rw [encode_plain_eq_deframe]; exact deframe_fit ℓ bs⟩
    exact ⟨deconvOp_OK w B hw sp, deconvOp_OKT w B hw sp⟩
  | bytesToPlain => cases h; exact bytesToPlainOp_both ℓ Pt w B hw
  | _ => cases h

theorem atomicPlainTbl_OK [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    (atomicPlainTbl ℓ Pt w).OK w sE B := fun _ _ h => (atomicPlainTbl_both ℓ Pt w B hw h).1
theorem atomicPlainTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w sE B (atomicPlainTbl ℓ Pt w) := fun _ _ h => (atomicPlainTbl_both ℓ Pt w B hw h).2
theorem atomicPlainTbl_covers_plainDefault (w : Nat) : (atomicPlainTbl ℓ Pt w).Covers .plainDefault := Option.some_ne_none _
theorem atomicPlainTbl_covers_plainToBytes (w : Nat) : (atomicPlainTbl ℓ Pt w).Covers .plainToBytes := Option.some_ne_none _
theorem atomicPlainTbl_covers_fitPlain (w : Nat) : (atomicPlainTbl ℓ Pt w).Covers .fitPlain := Option.some_ne_none _
theorem atomicPlainTbl_covers_bytesToPlain (w : Nat) : (atomicPlainTbl ℓ Pt w).Covers .bytesToPlain := Option.some_ne_none _

theorem atomicPlainTbl_bnd77 (w : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicPlainTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicPlainTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v)
      7 77 N (fun o => 88 + 2 * (atomicPureOps ℓ Pt).cost o) :=
  TblBnd.of_entry fun o _ h => by
    have hW8 := wordsFor_le_self (w := w) (L := 8 * ℓ) hw
    have hW9 := wordsFor_le_self (w := w) (L := 9 * ℓ + 1) hw
    have hwt := fun (a b c : Nat) ha hb hc => wide_three_le ℓ (v1 := a) (v2 := b) (v3 := c) ha hb hc
    cases o with
    | plainDefault =>
      cases h; exact TblBnd.unEntry (W := 88 + 2 * (ℓ / 32 + 2))
        (fun v => by show 9 * ℓ + 16 ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .plainDefault v; omega)
        (by omega) (by omega) fun _ dst oF hd ho => ⟨plainDefaultFin_length .., by
          have _ := hwt (8 * ℓ) (wordsFor w (8 * ℓ) + 1) 0 (by omega) (by omega) (by omega); widesum_auto⟩
    | plainToBytes =>
      cases h; exact TblBnd.unEntry (W := 88 + 2 * (ℓ / 32 + 2))
        (fun v => by
          have := hs _ v rfl; have : ℓ / 32 ≤ (atomicPureOps ℓ Pt).ioW .plainToBytes v := by show ℓ / 32 ≤ (ℓ / 32 + 1) + _; omega
          show convExtra ℓ ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .plainToBytes v; unfold convExtra; omega)
        (by omega) (by omega) fun _ dst oF hd ho => ⟨convFin_length .., by
          rw [Templates.ConvFin.convFin, CodeSize.wideSum_append,
            CodeSizeCompile.wideSum_of_smallP hN (p := Templates.ConvLoop.convLoop (oF + 24) ++ closeCode dst) (by smallp_auto), Nat.add_zero]
          have _ := hwt (9 * ℓ + 1) (wordsFor w (9 * ℓ + 1) + 1) (8 * ℓ) (by omega) (by omega) (by omega); widesum_auto⟩
    | fitPlain =>
      cases h; exact TblBnd.unEntry (W := 88 + 2 * (ℓ / 32 + 2))
        (fun v => by
          have := hs _ v rfl; have : ℓ / 32 ≤ (atomicPureOps ℓ Pt).ioW .fitPlain v := by show ℓ / 32 ≤ _ + (ℓ / 32 + 1); omega
          show convExtra ℓ ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .fitPlain v; unfold convExtra; omega)
        (by omega) (by omega) fun _ dst oF hd ho => ⟨deconvFin_length .., by
          rw [Templates.DeconvLoop.deconvFin, CodeSize.wideSum_append,
            CodeSizeCompile.wideSum_of_smallP hN (p := deconvLoop (oF + 24) ++ closeCode dst) (by smallp_auto), Nat.add_zero]
          have _ := hwt (8 * ℓ) (wordsFor w (8 * ℓ) + 1) (8 * ℓ) (by omega) (by omega) (by omega); widesum_auto⟩
    | bytesToPlain =>
      cases h; exact TblBnd.unEntry (W := 88 + 2 * (ℓ / 32 + 2))
        (fun v => by
          have := hs _ v rfl; by_cases hv : v.length = ℓ
          · have : ℓ / 32 ≤ (atomicPureOps ℓ Pt).ioW .bytesToPlain v := by show ℓ / 32 ≤ ((v.length + 31) / 32 + 1) + _; omega
            show btpExtra ℓ v ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .bytesToPlain v; simp only [btpExtra, hv, ↓reduceIte]; omega
          · show btpExtra ℓ v ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .bytesToPlain v; simp only [btpExtra, hv, ↓reduceIte]; omega)
        (by omega) (by unfold btpLen; split <;> omega) fun _ dst oF hd ho => ⟨btpFin_length .., by
          by_cases hℓ : 9 * ℓ + 1 < 2 ^ w
          · simp only [btpFin, btpLen, hℓ, ↓reduceIte] at ho ⊢
            rw [show btpSomeFin w ℓ dst oF = (btpCheckCode ℓ dst ++ [.branch (.eq u2 u3) (oF + 11), .store u1 u4, .jump (oF + 77)] ++ btpValidSetup w ℓ) ++ (deconvLoop (oF + 30) ++ closeCode dst) by simp [btpSomeFin, btpValidArm, List.append_assoc],
              CodeSize.wideSum_append, CodeSizeCompile.wideSum_of_smallP hN (p := deconvLoop (oF + 30) ++ closeCode dst) (by smallp_auto), Nat.add_zero]
            have _ := hwt (9 * ℓ + 1) (8 * ℓ) (wordsFor w (8 * ℓ) + 2) (by omega) (by omega) (by omega); widesum_auto
          · simp only [btpFin, hℓ, ↓reduceIte]; widesum_auto⟩
    | _ => cases h

theorem atomicPlainTbl_bnd (w : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicPlainTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicPlainTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v)
      7 87 N (fun o => 88 + 2 * (atomicPureOps ℓ Pt).cost o) :=
  (atomicPlainTbl_bnd77 ℓ Pt w hw hN hwN s hs).mono (fun _ _ => le_rfl) le_rfl (by omega) (fun _ => le_rfl)

end Table
end Computational.Proofs.WordRAM.Compile.InlinePlainOps
