/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline key-deserialization entry (`pkDeserialize`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps

open _root_.MainSecurity (BitCodec RAMCfg RAMInstr Fits wordsFor unpackWords)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps)
open _root_.CryptoGames.LibsignalSession (PublicKey djbType)
open RamLib.Spec (BlockAt)
open RamLib.Instr (condHolds)
open Interface (numRegs regHp regFp)
open ExprCompile (codeUn)
open MacroWord.Nav (fits_mono)
open MacroWord.Ser (sEnc)
open MacroExt (opReq)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Templates.BitStream (sb unpackWords_eq_iff_sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 seqC)
open Templates.ConvFin (frameF_length encode_bv_length closeCode wordsFor_le_self)
open InlineConvOps (unaryParam_both bits_le_ten detBT4_str1 mask_eq)
open Templates.DeconvLoop (dB deframe deconvLoop DeconvInvOff encode_bytes_dB)
open InlineDeconvOps (flatMap_encode_deframe optBlobM1 optBlobRs deconvInvOff_of_regs optBlobIte_detBT4)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT InstrsTouchedBelow InstrTouchedBelow)
open RamSymExec.DetBT4 (maxFields maxFields_append iteBlk)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

private theorem word0_and_511 {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat) (t : BitVec 8)
    (rest : List (BitVec 8))
    (hunp : unpackWords w m0 a (BitCodec.encode (t :: rest)).length = BitCodec.encode (t :: rest)) :
    m0 a &&& 511 = 1 + 2 * t.toNat := by
  have hlen : 9 ≤ (BitCodec.encode (t :: rest)).length := by
    change 9 ≤ (true :: (BitCodec.encode t ++ BitCodec.encode rest)).length
    rw [List.length_cons, List.length_append, encode_bv_length]; omega
  have hsb := (unpackWords_eq_iff_sb (by omega) m0 a _).mp hunp
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi9 : i < 9
  · simp only [hi9, decide_true, Bool.and_true]; have hbit := hsb i (by omega); unfold sb at hbit
    rw [Nat.div_eq_of_lt (by omega : i < w), Nat.mod_eq_of_lt (by omega : i < w), Nat.add_zero] at hbit
    rw [hbit]; cases i with
    | zero => simp [Nat.testBit_zero]; rfl
    | succ k =>
      rw [Nat.testBit_succ, show (1 + 2 * t.toNat) / 2 = t.toNat by omega]
      change (BitCodec.encode t ++ BitCodec.encode rest)[k]'(by rw [List.length_append, encode_bv_length]; omega) = _
      rw [List.getElem_append_left (by rw [encode_bv_length]; omega)]
      change (List.ofFn fun (j : Fin 8) => t.getLsbD j.val)[k]'(by simpa using (show k < 8 by omega)) = _
      rw [List.getElem_ofFn]; rfl
  · simp only [hi9, decide_false, Bool.and_false]; symm; apply Nat.testBit_lt_two_pow
    have := t.isLt; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 9 ≤ i by omega); omega

private theorem deser_flag_zero_iff {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat)
    (bs : List (BitVec 8))
    (hunp : unpackWords w m0 a (BitCodec.encode bs).length = BitCodec.encode bs) :
    (298 - (BitCodec.encode bs).length) + ((m0 a &&& 511) ^^^ 11) = 0 ↔
      ∃ rest, bs = djbType :: rest ∧ 32 ≤ rest.length := by
  have hlen : (BitCodec.encode bs).length = 9 * bs.length + 1 := by rw [encode_bytes_dB, frameF_length]
  refine ⟨fun hz => ?_, fun ⟨rest, h, hrest⟩ => by
    subst h; have hw0 := word0_and_511 hw m0 a djbType rest hunp
    rw [hw0, show djbType.toNat = 5 from rfl, show (1 + 2 * 5) ^^^ 11 = 0 by decide]; simp at hlen; omega⟩
  have h2' : m0 a &&& 511 = 11 := Nat.eq_of_testBit_eq fun i => by
    have hi := congrArg (·.testBit i) (show (m0 a &&& 511) ^^^ 11 = 0 by omega)
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi; revert hi
    cases (m0 a &&& 511).testBit i <;> cases (11 : Nat).testBit i <;> decide
  cases bs with
  | nil => simp at hlen; omega
  | cons t rest =>
    rw [word0_and_511 hw m0 a t rest hunp] at h2'
    exact ⟨rest, congrArg (· :: rest) (BitVec.eq_of_toNat_eq (by change t.toNat = 5; omega)), by simp at hlen; omega⟩

theorem encode_pk_of_take32 (rest : List (BitVec 8)) (h : 32 ≤ rest.length) :
    BitCodec.encode (⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h]⟩⟩ : PublicKey) = deframe 32 rest := by
  change (rest.take 32).flatMap BitCodec.encode = deframe 32 rest
  rw [flatMap_encode_deframe, List.length_take, Nat.min_eq_left h]
  unfold deframe; congr 1; funext t; unfold dB; simp [List.getD_eq_getElem?_getD, show t.val / 8 < 32 by omega]

@[expose] def deserCheckCode (dst : Nat) : List Instr :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .load u2 xA, .bin .add xA xA xB, .load u4 xA, .const xB 511, .bin .and u4 u4 xB,
   .const u5 11, .bin .xor u4 u4 u5, .const u3 298, .bin .sub u3 u3 u2, .bin .add u3 u3 u4, .const u4 0]
@[expose] def deserValidSetup (w : Nat) : List Instr :=
  [.const u5 1, .copy xF regHp, .bin .add u3 xF u5, .store xF u3, .const xE 256, .store u3 xE,
   .bin .add xD u3 u5, .store xD u4, .const u2 (wordsFor w 256 + 2), .bin .add regHp regHp u2,
   .const xW w, .const u2 (w - 1), .bin .shiftLeft xMask u5 u2, .bin .sub xMask xMask u5,
   .bin .add xMask xMask xMask, .bin .add xMask xMask u5, .const xS 9, .const xP 0]
@[expose] def deserValidArm (w dst oF : Nat) : List Instr :=
  deserValidSetup w ++ (deconvLoop (oF + 37) ++ closeCode dst)
@[expose] def pkDeserFin (w dst oF : Nat) : List Instr :=
  deserCheckCode dst ++ (.branch (.eq u3 u4) (oF + 19) :: .store u1 u4 :: .jump (oF + 84) :: deserValidArm w dst oF)

private def CheckPost (fp hp dst x : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : Cfg) : Prop :=
  c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0 ∧ rg c u1 = fp + dst ∧
  rg c xA = x + 1 ∧ rg c xB = 511 ∧ rg c u4 = 0 ∧ rg c u3 = (298 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 11)

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicKeyDeserTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pkDeserialize => some ⟨fun ga la => codeUn ga la (fun _ dst oF => pkDeserFin w dst oF), (· + 84), opReq, fun _ => 1450⟩
  | _ => none

private theorem pkDeserializeOp_both (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (h : atomicKeyDeserTbl ℓ Pt w o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with
  | pkDeserialize =>
    cases h
    refine unaryParam_both (O := atomicPureOps ℓ Pt) (o := .pkDeserialize) (pkDeserFin w) 84 (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => 1450)
      fun {_} {spec} _ _ {M} p dst _ oF hb q0 fp hp m0 bs _ hblk hdr hb0 hbh hfit hR => by
        obtain ⟨-, -, hmx, hbx, hxp, hunp⟩ := hR; dsimp only [sEnc] at hmx hxp hunp
        set N_sm := maxFields (pkDeserFin w dst oF); set x := m0 (fp + (dst + 1))
        have hblk0 : BlockAt p oF (deserCheckCode dst ++ iteBlk (.eq u3 u4) [.store u1 u4] (deserValidArm w dst oF) (oF + 16)) := hblk
        have hw0 : 0 < w := by omega
        have hN0 : maxFields (deserCheckCode dst) ≤ N_sm ∧
            maxFields (iteBlk (.eq u3 u4) [.store u1 u4] (deserValidArm w dst oF) (oF + 16)) ≤ N_sm := by
          have h0 : maxFields (deserCheckCode dst ++ iteBlk (.eq u3 u4) [.store u1 u4] (deserValidArm w dst oF) (oF + 16)) ≤ N_sm := le_rfl
          rw [maxFields_append, max_le_iff] at h0; exact h0
        have hl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by rw [encode_bytes_dB, frameF_length]
        have hw1 : 1 ≤ wordsFor w (BitCodec.encode bs).length := by
          unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
        have hC4 := (detBT4_str1 (spec := spec) (M := M) (B := fun _ => hp + 1450) (deserCheckCode dst) oF N_sm hblk0.left rfl hN0.1
          (Pre := fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0) (Q := fun _ => CheckPost fp hp dst x m0 q0)
          fun _ ⟨hq, hfp, hhp, hm⟩ => by
            have hand : m0 (m0 (fp + (dst + 1)) + 1) &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
            have hxor : (m0 (m0 (fp + (dst + 1)) + 1) &&& 511) ^^^ 11 < 512 := Nat.xor_lt_two_pow (n := 9) hand (by norm_num)
            have hfd : fp + dst + 1 = fp + (dst + 1) := by omega
            have fm : ∀ {k}, k ≤ hp + 1450 → Fits w k := fun h => fits_mono hfit h
            exec_simp [deserCheckCode, CheckPost, InstrsTouchedBelow, InstrTouchedBelow, hq, hfp, hhp, hm, hfd]
            exact ⟨by repeat (first | constructor | (apply fm; omega)), ⟨by omega, by omega, by omega⟩, rfl, rfl⟩).toEx
        have hIte4 := optBlobIte_detBT4 (spec := spec) (M := M) (S := atomicSig ℓ Pt) (enc := sE) (cb := .pk)
          (.eq u3 u4) (deserValidSetup w) (CheckPost fp hp dst x m0 q0) (oF + 16) dst N_sm (hp + 1450) hb fp hp x q0 1 32 18 1434
          bs (PublicKey.deserialize bs).toOption m0 hw hblk0.right hN0.2 rfl hunp hxp hfit (by omega) hb0 hbh (by omega)
          (fun _ ⟨hq, hfp, hhp, hm, hu1, _, _, hu4, _⟩ => ⟨hq, hfp, hhp, hm, hu1, hu4⟩) (fun _ _ h => h)
          (fun v hv => by
            cases bs with
            | nil => simp [PublicKey.deserialize, Except.toOption] at hv
            | cons t rest =>
              simp only [PublicKey.deserialize] at hv
              by_cases ht : t = djbType
              · subst ht; by_cases hrest : 32 ≤ rest.length
                · simp [hrest, Except.toOption] at hv; subst hv
                  have hf0 : (298 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 11) = 0 := by
                    rw [hmx]; exact (deser_flag_zero_iff hw m0 (x + 1) (djbType :: rest) hunp).mpr ⟨rest, rfl, hrest⟩
                  have _ := wordsFor_le_self (w := w) (L := 256) hw0; have _ := wordsFor_le_self (w := w) (L := 8 * 32) hw0
                  have hwf : Fits w w := Nat.lt_two_pow_self
                  have ⟨hm1, hm2, hm3, hsh⟩ := mask_eq hw
                  exact ⟨fun _ ⟨_, _, _, _, _, _, _, hu4, hu3⟩ => by simp [condHolds, hu3, hu4, hf0],
                    rest, by simp; omega, fun _ _ => by simp [List.getD_eq_getElem?_getD, Nat.add_comm],
                    encode_pk_of_take32 rest hrest, fits_mono hfit (by omega), by omega, by omega, by omega,
                    fun hbS hmS => ⟨_, detBT4_str1 (deserValidSetup w) (oF + 19) N_sm hbS rfl hmS
                      fun _ ⟨hq, hfp, hhp, hm, _, hxA, hxB, hu4, _⟩ => by
                        refine And.imp_right (And.imp_right deconvInvOff_of_regs) ?_
                        have fm : ∀ {k}, k ≤ hp + 1450 → Fits w k := fun h => fits_mono hfit h
                        exec_simp [deserValidSetup, InstrsTouchedBelow, InstrTouchedBelow, hq, hfp, hhp, hm, hxA, hxB, hu4, hm3]
                        exact ⟨⟨fm (by omega), fm (by omega), fm (by omega), fm (by omega), fm (by omega), fm (by omega),
                          hwf, fits_mono hwf (by omega), hsh, hm1, hm2, by unfold Fits; omega, fm (by omega), fm (by omega)⟩,
                          by omega, by simp [show hp ≠ hp + 1 + 1 by omega], by simp,
                          fun a ha => by simp [show a ≠ hp + 1 + 1 by omega, show a ≠ hp + 1 by omega, show a ≠ hp by omega]⟩⟩⟩
                · simp [hrest, Except.toOption] at hv
              · simp [ht, Except.toOption] at hv)
          (fun hv => by
            have hnz : (298 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 11) ≠ 0 := fun hz => by
              obtain ⟨rest, rfl, hrest⟩ := (deser_flag_zero_iff hw m0 (x + 1) bs hunp).mp (hmx ▸ hz)
              simp [PublicKey.deserialize, hrest, Except.toOption] at hv
            exact ⟨fun _ ⟨_, _, _, _, _, _, _, hu4, hu3⟩ => by simp only [condHolds, hu3, hu4, decide_eq_false_iff_not]; exact hnz, by omega⟩)
        exact seqC (t := 1450) hC4 hIte4 rfl (by simp [deserCheckCode])
  | _ => cases h

theorem atomicKeyDeserTbl_OK (w B : Nat) (hw : 16 ≤ w) : (atomicKeyDeserTbl ℓ Pt w).OK w sE B :=
  fun _ _ h => (pkDeserializeOp_both ℓ Pt w B hw h).1
theorem atomicKeyDeserTbl_OKT (w B : Nat) (hw : 16 ≤ w) : InlineTbl.OKT w sE B (atomicKeyDeserTbl ℓ Pt w) :=
  fun _ _ h => (pkDeserializeOp_both ℓ Pt w B hw h).2
omit [BitCodec Pt] in
theorem atomicKeyDeserTbl_covers_pkDeserialize (w : Nat) : (atomicKeyDeserTbl ℓ Pt w).Covers .pkDeserialize :=
  Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicKeyDeserTbl_bnd84 (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicKeyDeserTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v)
      7 84 N (fun _ => 88) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | pkDeserialize =>
      cases h
      exact TblBnd.unEntry (fun _ => le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _)) (by omega) le_rfl
        fun _ dst oF hd ho => ⟨rfl, by
          rw [show pkDeserFin w dst oF = (deserCheckCode dst ++ [.branch (.eq u3 u4) (oF + 19), .store u1 u4, .jump (oF + 84)] ++ deserValidSetup w) ++ (deconvLoop (oF + 37) ++ closeCode dst) by simp [pkDeserFin, deserValidArm, List.append_assoc],
            CodeSize.wideSum_append, CodeSizeCompile.wideSum_of_smallP hN (p := deconvLoop (oF + 37) ++ closeCode dst) (by smallp_auto), Nat.add_zero]
          have _ := wordsFor_le_self (w := w) (L := 256) (by omega)
          have _ := bits_le_ten (v := wordsFor w 256 + 2) (by omega); widesum_auto⟩
    | _ => cases h

end Table
end Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps
